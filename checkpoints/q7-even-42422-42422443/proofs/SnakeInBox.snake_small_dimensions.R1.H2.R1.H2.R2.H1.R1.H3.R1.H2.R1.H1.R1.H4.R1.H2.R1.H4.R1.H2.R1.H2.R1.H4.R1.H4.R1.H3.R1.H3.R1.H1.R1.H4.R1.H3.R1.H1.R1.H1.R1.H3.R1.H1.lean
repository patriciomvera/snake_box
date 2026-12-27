import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 10773132748219717271556) (lf 131953475846196) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 15235530972) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 7674692312553558081592) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646737) (lf 1080981567373705302) (lf 1646737) (lf 1646737)) (node (lf 12684927117) (lf 14362034262) (lf 12684927117) (lf 12684927117)) (node (lf 1080978823225868432) (lf 720654009865863182) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2056371)) (node (node (lf 1812111379) (lf 1080981565829988380) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995749) (lf 1022431474152505358) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384921) (lf 7674692292762348781588) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 837756402512576650) (lf 8486529181489698734110) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16980091061) (lf 16845635616) (lf 16980091061) (lf 16980091061)) (node (lf 108203214782563847118798918) (lf 990900780007997466) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743))) (node (node (node (lf 1597573) (lf 783713205641134110) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1144016568389845050) (lf 15503532199) (lf 15503532199)) (node (lf 112163810721930) (lf 6936642381429482881036) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523735119) (lf 13288128574) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624270987) (lf 1080990363466727526) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 1135039055815114842) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 8560136005003482988558) (lf 14832836805) (lf 14832836805)) (lf 8523800679)) (node (node (lf 10182836931263069331460) (lf 16107044892) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416606359) (lf 1130511268542185492) (lf 12416606359) (lf 12416606359)) (node (lf 123710025162911) (lf 693636810148102166) (lf 123710025162911) (lf 123710025162911)) (lf 3326229)) (node (node (lf 18144022454295) (lf 9297996778346138517550) (lf 18144022454295) (lf 18144022454295)) (node (lf 12349472928) (lf 124805710331942) (lf 12349472928) (lf 12349472928)) (node (lf 62129454243881) (lf 990893083829141536) (lf 62129454243881) (lf 62129454243881)) (lf 3211609))) (node (node (node (lf 1220741) (lf 95666571952174) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 9372026955618059157562) (lf 11342766245) (lf 11342766245)) (node (lf 8707854109071898132676) (lf 87970325725196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507191877809) (lf 114362497499206) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 87420906365067) (lf 1035914782559158300) (lf 87420906365067) (lf 87420906365067)) (node (lf 1369155862660448272) (lf 9298240003512342544486) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1761367) (lf 127552879132686) (lf 1761367) (lf 1761367)) (lf 1711436586065756268)) (node (node (lf 14429708439) (lf 9297969747952281223198) (lf 14429708439) (lf 14429708439)) (node (lf 1515701) (lf 138003474464790) (lf 1515701) (lf 1515701)) (node (lf 123710025212065) (lf 122055857520662) (lf 123710025212065) (lf 123710025212065)) (lf 3211559)) (node (node (lf 87421577519247) (lf 1144009971320176686) (lf 87421577519247) (lf 87421577519247)) (node (lf 15369543875) (lf 1022431476971077688) (lf 15369543875) (lf 15369543875)) (node (lf 909421) (lf 127554087092256) (lf 909421) (lf 909421)) (lf 3506533))) (node (node (node (lf 204817) (lf 1080962875541815348) (lf 204817) (lf 204817)) (node (lf 1400971) (lf 1135024762163740750) (lf 1400971) (lf 1400971)) (node (lf 62128917192783) (lf 14765096972) (lf 62128917192783) (lf 62128917192783)) (lf 974899)) (node (node (lf 3288604689) (lf 112155421147164) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 1022420478901846028) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 7674566191972782178324) (lf 135804653068439) (lf 135804653068439)) (lf 140204310388959)) (node (node (lf 14563877015) (lf 86867459031070) (lf 14563877015) (lf 14563877015)) (node (lf 102816351084699) (lf 16845586458) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859779) (lf 999887088541499418) (lf 1859779) (lf 1859779)) (lf 3440955)) (node (node (lf 10625756950164884619280) (lf 963869282075787316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 8486466154191170060422) (lf 15235317828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 11140579366) (lf 2056431) (lf 2056431)) (lf 3424627)))) (node (node (node (node (lf 155655) (lf 86870478536709) (lf 155655) (lf 155655)) (node (lf 15369281699) (lf 9372080995515052818484) (lf 15369281699) (lf 15369281699)) (node (lf 15638012101) (lf 1859806) (lf 15638012101) (lf 15638012101)) (node (lf 15906676941) (lf 14765457464) (lf 15906676941) (lf 15906676941))) (node (node (lf 7379454317793767374980) (lf 737285) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1062952877965000868) (lf 126458199326806) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 6107619411) (lf 87970459942926) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450)) (node (node (lf 12013707411) (lf 131948912263196) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1044959917650018318) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008925627905540248) (lf 120956211675156) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326221)) (node (node (lf 102264984453258) (lf 8855473070163815612446) (lf 102264984453258) (lf 102264984453258)) (node (lf 69823216705567) (lf 1022420480512458788) (lf 69823216705567) (lf 69823216705567)) (node (lf 135805324288167) (lf 999917874867535898) (lf 135805324288167) (lf 135805324288167)) (lf 3457357))) (node (node (node (lf 1204363) (lf 963857190736281630) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 9298122885732774887482) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 81373255860236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114734831) (lf 1802302) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887580933094851559428) (lf 1135039056553410672) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403519221927) (lf 1144052852273938522) (lf 131403519221927) (lf 131403519221927)) (node (lf 14564237461) (lf 1044913185855356942) (lf 14564237461) (lf 14564237461)) (lf 17114783959)) (node (node (lf 1237015) (lf 17046683676) (lf 1237015) (lf 1237015)) (node (lf 12013854871) (lf 138003474448404) (lf 12013854871) (lf 12013854871)) (node (lf 123160269340830) (lf 6125039690877872898070) (lf 123160269340830) (lf 123160269340830)) (lf 3277079)) (node (node (lf 34636831121431) (lf 95663552053294) (lf 34636831121431) (lf 34636831121431)) (node (lf 13356277955) (lf 1044959919260631078) (lf 13356277955) (lf 13356277955)) (node (lf 132506789404901) (lf 122056528609312) (lf 132506789404901) (lf 132506789404901)) (lf 3342681))) (node (node (node (lf 188423) (lf 1080959575597105157) (lf 188423) (lf 188423)) (node (lf 11879653541) (lf 963882476215320652) (lf 11879653541) (lf 11879653541)) (node (lf 8707854107422429315212) (lf 96766418878476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1085498367919587536) (lf 8560262142076933308496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 711647915559436422) (lf 1144001175226662940) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11879702673) (lf 139654083887216) (lf 11879702673) (lf 11879702673)) (node (lf 122610110882003) (lf 82473304375316) (lf 122610110882003) (lf 122610110882003)) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 837756398149779486) (lf 2214797335) (lf 2214797335)) (node (lf 1515673) (lf 16845553686) (lf 1515673) (lf 1515673)) (node (lf 123709890961617) (lf 990900779739562006) (lf 123709890961617) (lf 123709890961617)) (lf 3457327)) (node (node (lf 720663361889681550) (lf 131953073193006) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1630279) (lf 15235219512) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 990893084097576996) (lf 892971) (lf 892971)) (lf 3506535))) (node (node (node (lf 598057) (lf 1080966174210916410) (lf 598057) (lf 598057)) (node (lf 12550758563) (lf 138546787336270) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 8559955861018387841038) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 111830139851395718072385586)) (node (node (lf 10805715087) (lf 13690830876) (lf 10805715087) (lf 10805715087)) (node (lf 1466531) (lf 1022435872064864268) (lf 1466531) (lf 1466531)) (node (lf 9076798002144061571222) (lf 87970862596116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1148555360443678942)) (node (node (lf 12416458905) (lf 1134993975838097438) (lf 12416458905) (lf 12416458905)) (node (lf 9224218816401005428890) (lf 1022418281220735008) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076773038304280612) (lf 999895884634652698) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162431)) (node (node (lf 15100813471) (lf 1144013269854961716) (lf 15100813471) (lf 15100813471)) (node (lf 4899528773) (lf 124809469542470) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 990893084902883376) (lf 1859755) (lf 1859755)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 102263641554972) (lf 548875) (lf 548875)) (node (lf 8412526037914533249156) (lf 112162668904506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 5903597691702104670220) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941709) (lf 107764756545596) (lf 1941709) (lf 1941709))) (node (node (lf 1812062219) (lf 139646903238746) (lf 1812062219) (lf 1812062219)) (node (lf 1062952877964951692) (lf 138552827412566) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14430134467) (lf 8560036925811680657422) (lf 14430134467) (lf 14430134467)) (lf 7852564533)) (node (node (lf 14161207443) (lf 1080987063388209180) (lf 14161207443) (lf 14161207443)) (node (lf 134702322458773) (lf 1022401787740766228) (lf 134702322458773) (lf 134702322458773)) (node (lf 12765696388194831515674) (lf 990906277163565076) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260687)) (node (node (lf 15944730714125) (lf 138549069316126) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685090993) (lf 1022435873675477028) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394310) (lf 14765211674) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457359))) (node (node (node (lf 1597587) (lf 10604290078) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 1135009369000984634) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301381) (lf 6936669403027247153164) (lf 121510062301381) (lf 121510062301381)) (node (lf 17114718383) (lf 108864805060676) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758472331) (lf 1144052852743716988) (lf 13758472331) (lf 13758472331)) (node (lf 1071953480082866342) (lf 138553498501216) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 16443482261) (lf 990906276760911886) (lf 16443482261) (lf 16443482261)) (lf 2023639)) (node (node (lf 10256777031044749778950) (lf 95668115193886) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 135252279705750) (lf 1022401787874983958) (lf 135252279705750) (lf 135252279705750)) (node (lf 1843297) (lf 999887088273063958) (lf 1843297) (lf 1843297)) (lf 3211553)) (node (node (lf 34636696870927) (lf 1135002771931119662) (lf 34636696870927) (lf 34636696870927)) (node (lf 8338874188302428700867) (lf 1022435874480783408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789388489) (lf 990900780410650656) (lf 132506789388489) (lf 132506789388489)) (lf 3473755))) (node (node (node (lf 1237127) (lf 1135002772535476270) (lf 1237127) (lf 1237127)) (node (lf 15637815465) (lf 13690945612) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 9395748876) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1085498367650955440) (lf 127557308317776) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187857) (lf 12080021532) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 1022398488668962828) (lf 1450129) (lf 1450129)) (node (lf 122610110881943) (lf 990876590349172756) (lf 122610110881943) (lf 122610110881943)) (lf 1139548160517701820)) (node (node (lf 3825410069) (lf 9297996769550045495326) (lf 3825410069) (lf 3825410069)) (node (lf 33539064422427) (lf 1022418280818081818) (lf 33539064422427) (lf 33539064422427)) (node (lf 1013431976714764496) (lf 122060555862038) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3424565)) (node (node (lf 999886538786652302) (lf 837768491972378676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217785703672605851654) (lf 15235252284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 114360215797796) (lf 614443) (lf 614443)) (lf 3457387))) (node (node (node (lf 1384583) (lf 1144016568860000314) (lf 1384583) (lf 1384583)) (node (lf 11476967565) (lf 15435874382) (lf 11476967565) (lf 11476967565)) (node (lf 132505178579145) (lf 675618013592076302) (lf 132505178579145) (lf 132505178579145)) (lf 2007251)) (node (node (lf 11879456909) (lf 123151745400860) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 16845471756) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 990882087907393556) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 1269787) (lf 9371909846634584522782) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 1022425977802244128) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307497435301) (lf 990895282449776666) (lf 130307497435301) (lf 130307497435301)) (lf 3178821)) (node (node (lf 1335331) (lf 9371909858729212428340) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 124809469624400) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 107763951239216) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3391869)))) (node (node (node (node (lf 77978150488493595035746308) (lf 229383) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1008908577555464250) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6107553867) (lf 78074720927756) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 118759872987196) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 15301640197) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994343) (lf 15301640282) (lf 34637904994343) (lf 34637904994343)) (node (lf 14564352149) (lf 8560081961807954444302) (lf 14564352149) (lf 14564352149)) (lf 2007269)) (node (node (lf 1220629) (lf 1144039658134208540) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1022413882368851988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218701) (lf 14765162516) (lf 139103322218701) (lf 139103322218701)) (lf 3195157)) (node (node (lf 33537319477269) (lf 98967723868206) (lf 33537319477269) (lf 33537319477269)) (node (lf 103366442483872) (lf 15235055652) (lf 103366442483872) (lf 103366442483872)) (node (lf 1908841) (lf 90170691190816) (lf 1908841) (lf 1908841)) (lf 3424599))) (node (node (node (lf 172037) (lf 1144001175831429150) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 9371972912422530613306) (lf 7046766629) (lf 7046766629)) (node (lf 130306155323533) (lf 6493974566855176880140) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 8560262135479863541828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 43433863553039) (lf 963857187447488540) (lf 43433863553039) (lf 43433863553039)) (node (lf 1450033) (lf 138553766936676) (lf 1450033) (lf 1450033)) (node (lf 1098999269854691476) (lf 118756785979406) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1007675)) (node (node (lf 14429659287) (lf 810734799580200990) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 1022418280549646358) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 96767089967126) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195173)) (node (node (lf 122606352326811) (lf 117659421818926) (lf 122606352326811) (lf 122606352326811)) (node (lf 11953940559313576148996) (lf 15235153968) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855486620552901755048) (lf 114359947362336) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 204807) (lf 98964972617780) (lf 204807) (lf 204807)) (node (lf 3959775243) (lf 139651667968076) (lf 3959775243) (lf 3959775243)) (node (lf 53331750412365) (lf 114358605185036) (lf 53331750412365) (lf 53331750412365)) (node (lf 958547) (lf 1818844) (lf 958547) (lf 958547))) (node (node (lf 5435957263) (lf 1080966172666970140) (lf 5435957263) (lf 5435957263)) (node (lf 16174686353) (lf 1022407284762116108) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631447) (lf 6125039689778361270292) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544902529086)) (node (node (lf 5973155865) (lf 8265060166213724373022) (lf 5973155865) (lf 5973155865)) (node (lf 94905178115550791936065562) (lf 1022435873004388378) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 6936696432321592819738) (lf 827491) (lf 827491)) (lf 3309881)) (node (node (lf 53328528777233) (lf 102266661453876) (lf 53328528777233) (lf 53328528777233)) (node (lf 127008023060679) (lf 127558583386174) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 999895885439959078) (lf 2056429) (lf 2056429)) (lf 3457393))) (node (node (node (lf 1384581) (lf 1089614) (lf 1384581) (lf 1384581)) (node (lf 15906250917) (lf 16912449614) (lf 15906250917) (lf 15906250917)) (node (lf 132506252353737) (lf 990876589946519566) (lf 132506252353737) (lf 132506252353737)) (lf 2023635)) (node (node (lf 14027202705) (lf 138546787237916) (lf 14027202705) (lf 14027202705)) (node (lf 33538661720085) (lf 1022405085873045518) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 96766955749396) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211529)) (node (node (lf 50031738740763) (lf 10603937822) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548475) (lf 124809469231136) (lf 1548475) (lf 1548475)) (node (lf 9003056068993060733092) (lf 120956614328346) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293509)) (node (node (lf 12013838499) (lf 1144013269855060020) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 124809335472216) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 122060556075056) (lf 7584194637) (lf 7584194637)) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 9298239976024551850036) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 1859804) (lf 15638012103) (lf 15638012103)) (node (lf 16175177933) (lf 103366441533496) (lf 16175177933) (lf 16175177933))) (node (node (lf 1384601) (lf 14362001413) (lf 1384601) (lf 1384601)) (node (lf 15906152589) (lf 1135024762163773526) (lf 15906152589) (lf 15906152589)) (node (lf 1080987069898653840) (lf 7674566188674247294990) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795)) (node (node (lf 1812127763) (lf 14362001436) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995733) (lf 1022435872199081998) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709622509769) (lf 990895282047123476) (lf 123709622509769) (lf 123709622509769)) (lf 3195149)) (node (node (lf 86871821664394) (lf 8855464062964560855070) (lf 86871821664394) (lf 86871821664394)) (node (lf 2072765) (lf 1022408385884373028) (lf 2072765) (lf 2072765)) (node (lf 108203214782563297027211302) (lf 999913476820959258) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293511))) (node (node (node (lf 1138823) (lf 810734803271188510) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 963872580879171642) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 7231790286609372577804) (lf 1679437) (lf 1679437)) (node (lf 8523735087) (lf 13959299134) (lf 8523735087) (lf 8523735087))) (node (node (lf 11476885643) (lf 15435874309) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 1144046255204073562) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443482329) (lf 103363622961166) (lf 16443482329) (lf 16443482329)) (lf 8523800663)) (node (node (lf 12147925139) (lf 1135039055815114780) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 1022425976996937748) (lf 12416508055) (lf 12416508055)) (node (lf 140202833862815) (lf 990876590483390486) (lf 140202833862815) (lf 140202833862815)) (lf 3162391)) (node (node (lf 18144022454287) (lf 918829986730311726) (lf 18144022454287) (lf 18144022454287)) (node (lf 103366442483872) (lf 1022425978204897318) (lf 103366442483872) (lf 103366442483872)) (node (lf 62129454227529) (lf 990895282852429856) (lf 62129454227529) (lf 62129454227529)) (lf 3227993))) (node (node (node (lf 1351813) (lf 963865986829303854) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 138550948364346) (lf 11879653543) (lf 11879653543)) (node (lf 8117504253868195217548) (lf 90169349013516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057856721) (lf 14765572166) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 96217938927759) (lf 1080950779503951900) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450159) (lf 138553901154406) (lf 1450159) (lf 1450159)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 7895918115861830975622) (lf 9371756724247253647390) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622761) (lf 124809469149206) (lf 12416622761) (lf 12416622761)) (node (lf 123710025179345) (lf 10066837526) (lf 123710025179345) (lf 123710025179345)) (lf 3227943)) (node (node (lf 122606218076311) (lf 8855446057362144362542) (lf 122606218076311) (lf 122606218076311)) (node (lf 13758963909) (lf 1022435875017654328) (lf 13758963909) (lf 13758963909)) (node (lf 893027) (lf 990888686051000356) (lf 893027) (lf 893027)) (lf 3408231))) (node (node (node (lf 335889) (lf 12080685108) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 1144031961552699470) (lf 11745452195) (lf 11745452195)) (node (lf 62127843434513) (lf 14899314700) (lf 62127843434513) (lf 62127843434513)) (lf 811091)) (node (node (lf 5436088337) (lf 1008918473160097820) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 124803965501452) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 7969714097152671875092) (lf 135804116066455) (lf 135804116066455)) (lf 140204511772910)) (node (node (lf 10805780629) (lf 1008893184392675358) (lf 10805780629) (lf 10805780629)) (node (lf 1126003273486450858) (lf 1022407286104293408) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1859747) (lf 8560009910810986151962) (lf 1859747) (lf 1859747)) (lf 3473723)) (node (node (lf 10625756950164750401552) (lf 1080962874132250676) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1035945575462789254) (lf 16845930564) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958091) (lf 14765309990) (lf 1958091) (lf 1958091)) (lf 3473779)))) (node (node (node (node (lf 548871) (lf 86870478536732) (lf 548871) (lf 548871)) (node (lf 12148088997) (lf 918836583800078394) (lf 12148088997) (lf 12148088997)) (node (lf 14564335817) (lf 2056414) (lf 14564335817) (lf 14564335817)) (node (lf 1941733) (lf 14899675192) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 1089626) (lf 1138699) (lf 1138699)) (node (lf 1062946280492531852) (lf 9298194958719975735382) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1761491) (lf 8560027918612425900046) (lf 1761491) (lf 1761491)) (lf 2007157)) (node (node (lf 14161191059) (lf 737308) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 15234875406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547387064394) (lf 9932619796) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3162383)) (node (node (lf 18143888236565) (lf 126454441230366) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823216607263) (lf 124805576114212) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108608413863) (lf 118757591285786) (lf 128108608413863) (lf 128108608413863)) (lf 3359055))) (node (node (node (lf 1335435) (lf 86870479028254) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 9371909862027747311674) (lf 1384489) (lf 1384489)) (node (lf 121510062301387) (lf 5903633720499123699724) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194287) (lf 1818686) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000833945388945089052676) (lf 16912523388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 125359358771296) (lf 131403519221903) (lf 131403519221903)) (node (lf 16443449493) (lf 9529966606) (lf 16443449493) (lf 16443449493)) (lf 2089207)) (node (node (lf 10256524826167014998022) (lf 1144052852273938460) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16577257623) (lf 124809469132820) (lf 16577257623) (lf 16577257623)) (node (lf 1144037465621446814) (lf 6789122477532624715798) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3293463)) (node (node (lf 34636831121423) (lf 1008901980485697582) (lf 34636831121423) (lf 34636831121423)) (node (lf 13624713411) (lf 15235072038) (lf 13624713411) (lf 13624713411)) (node (lf 128108608659657) (lf 10737926176) (lf 128108608659657) (lf 128108608659657)) (lf 3359067))) (node (node (node (lf 319495) (lf 1080959575597105159) (lf 319495) (lf 319495)) (node (lf 12416524453) (lf 13690847308) (lf 12416524453) (lf 12416524453)) (node (lf 8707854109071898083468) (lf 990893082486964236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1085498367919587504) (lf 118761215164496) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 783705509597364358) (lf 11677319196) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16174686383) (lf 9372081028500401651824) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 5903651739295679725588) (lf 119311441748119) (lf 119311441748119)) (lf 139104664395965)) (node (node (lf 3825410071) (lf 8412553054010376405022) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1022405086678351898) (lf 12416622761) (lf 12416622761)) (node (lf 123709890961569) (lf 990906277297782806) (lf 123709890961569) (lf 123709890961569)) (lf 3178801)) (node (node (lf 999887088878043286) (lf 9298239972726016966702) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 56630151012419) (lf 1022431477239513148) (lf 56630151012419) (lf 56630151012419)) (node (lf 909387) (lf 7674692301558441803812) (lf 909387) (lf 909387)) (lf 3342697))) (node (node (node (lf 79791760605869320014184452) (lf 12483338298) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 139646433181774) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298454544) (lf 81373390077966) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2023669)) (node (node (lf 11879456911) (lf 1135019264605519900) (lf 11879456911) (lf 11879456911)) (node (lf 1466515) (lf 124809469067276) (lf 1466515) (lf 1466515)) (node (lf 9076770979996205891734) (lf 6789140490831622602772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195139)) (node (node (lf 14563942553) (lf 1144001175227056158) (lf 14563942553) (lf 14563942553)) (node (lf 1126002723126591642) (lf 1022420480244023328) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132933) (lf 96767358402586) (lf 130307766132933) (lf 130307766132933)) (lf 3309887)) (node (node (lf 15100813465) (lf 963869282344288308) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 1044959921408114758) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 101166881374256) (lf 2056395) (lf 2056395)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 112155286536199) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9298077849736501100602) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 6493893502061884063756) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 108864268189756) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 1035953267547095140) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 91268994875406) (lf 14430134419) (lf 14430134419)) (lf 16980549861)) (node (node (lf 12013756563) (lf 15033171996) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 1022405086275698708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696388194831515674) (lf 114359142055956) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293455)) (node (node (lf 33537051025429) (lf 139648580960286) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685090977) (lf 138003474579492) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394278) (lf 14899429402) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490127))) (node (node (node (lf 1597603) (lf 10604306462) (lf 1597603) (lf 1597603)) (node (lf 7046766631) (lf 1144016568389943354) (lf 7046766631) (lf 7046766631)) (node (lf 114912724033677) (lf 7674539165976971395084) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 7969930296323065118788) (lf 1974385) (lf 1974385))) (node (node (lf 13758505101) (lf 810734797835190300) (lf 13758505101) (lf 13758505101)) (node (lf 1071953480082866318) (lf 139653010145376) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 16443285653) (lf 999913476015652878) (lf 16443285653) (lf 16443285653)) (lf 1024123)) (node (node (lf 10256777031044682629126) (lf 9297942726354516951070) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1107986675349635222) (lf 1022405086409916438) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 53332287299617) (lf 87970996813846) (lf 53332287299617) (lf 53332287299617)) (lf 3244321)) (node (node (lf 34636696838159) (lf 1144009971320078382) (lf 34636696838159) (lf 34636696838159)) (node (lf 1613893) (lf 124809335144496) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 108862389141536) (lf 132506789388457) (lf 132506789388457)) (lf 3490139))) (node (node (node (lf 1368199) (lf 1135002772669693998) (lf 1368199) (lf 1368199)) (node (lf 15637881001) (lf 1144026463994593356) (lf 15637881001) (lf 15637881001)) (node (lf 12322920481182758518798) (lf 107761535320076) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1085497268139327664) (lf 14765719640) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1140973581) (lf 1144013269854748700) (lf 1140973581) (lf 1140973581)) (node (lf 1974449) (lf 1022399588180606988) (lf 1974449) (lf 1974449)) (node (lf 119311441649815) (lf 999883789603913748) (lf 119311441649815) (lf 119311441649815)) (lf 9335178535360133824700)) (node (node (lf 5972893717) (lf 9371783745845017919518) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 1022420479841370138) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714764448) (lf 14765178902) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178809)) (node (node (lf 1318945) (lf 7896044232040197341236) (lf 1318945) (lf 1318945)) (node (lf 98531217821732469624815622) (lf 16845865020) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 14765293604) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3285391))) (node (node (node (lf 1646727) (lf 13691297868) (lf 1646727) (lf 1646727)) (node (lf 12684976269) (lf 1144040757645852750) (lf 12684976269) (lf 12684976269)) (node (lf 132506252353741) (lf 999881590177972238) (lf 132506252353741) (lf 132506252353741)) (lf 2007219)) (node (node (lf 14026940557) (lf 126450682937372) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286629) (lf 1022398488803180558) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348809) (lf 8560027921910960783380) (lf 53332287348809) (lf 53332287348809)) (lf 3514795)) (node (node (lf 32437673631771) (lf 1026907583170691102) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860061) (lf 1022431475360464928) (lf 68723570860061) (lf 68723570860061)) (node (lf 9003074085041039229124) (lf 999902481704517658) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205)) (node (node (lf 2617548835) (lf 1080962874132348980) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 1044959922079203408) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 108863462883376) (lf 1941613) (lf 1941613)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 1105948) (lf 1138821) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1080966172667134010) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214667) (lf 5682263784414951669772) (lf 5302214667) (lf 5302214667)) (node (lf 8523735143) (lf 14765490236) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624254603) (lf 15301910628) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1080990361923141722) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832787653) (lf 96766553096206) (lf 14832787653) (lf 14832787653)) (lf 16443547829)) (node (node (lf 83417800140907063963435012) (lf 1080990361923141660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 1022418280415428628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16980353229) (lf 14899380244) (lf 16980353229) (lf 16980353229)) (lf 3227925)) (node (node (lf 33537319477261) (lf 9297969756748374245422) (lf 33537319477261) (lf 33537319477261)) (node (lf 12617973936) (lf 1022413883576811558) (lf 12617973936) (lf 12617973936)) (node (lf 62129454243941) (lf 7674638256163890004000) (lf 62129454243941) (lf 62129454243941)) (lf 3473751))) (node (node (node (lf 303109) (lf 810743599364210734) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 126456320278586) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629957) (lf 6936696424625011425292) (lf 130306960629957) (lf 130306960629957)) (node (lf 13577312605488510992432) (lf 14765555780) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863667727) (lf 86867458637852) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369121227842846736) (lf 139653278580836) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1098997070428668052) (lf 122060555796494) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2072827)) (node (node (lf 10671546515) (lf 810734800385507358) (lf 10671546515) (lf 10671546515)) (node (lf 1405154423310975000) (lf 1022425977131155478) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1585320401054597152) (lf 990893083158052886) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260709)) (node (node (lf 88521357582479) (lf 1080959575597465646) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940561512800755716) (lf 16845766704) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1049465172316979368) (lf 1044956070567280672) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408225))) (node (node (node (lf 335879) (lf 963869285229969460) (lf 335879) (lf 335879)) (node (lf 1433771) (lf 117653784674382) (lf 1433771) (lf 1433771)) (node (lf 62127843434573) (lf 990910674673270796) (lf 62127843434573) (lf 62127843434573)) (node (lf 958515) (lf 15571058792) (lf 958515) (lf 958515))) (node (node (lf 2214731789) (lf 12482723868) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 1022408384273760268) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 6789122476433113088020) (lf 118211661586583) (lf 118211661586583)) (lf 1720444884832141374)) (node (node (lf 10268893333) (lf 112160789856286) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 124809469181978) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 720660606935629850) (lf 843875) (lf 843875)) (lf 3326265)) (node (node (lf 10625473221738958618640) (lf 9297996781644673400884) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 127008023044291) (lf 811070) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941707) (lf 96768163708966) (lf 1941707) (lf 1941707)) (lf 3482023))) (node (node (node (lf 1646725) (lf 1105998) (lf 1646725) (lf 1646725)) (node (lf 12685025421) (lf 17046683726) (lf 12685025421) (lf 12685025421)) (node (lf 132506252353681) (lf 999883789201260558) (lf 132506252353681) (lf 132506252353681)) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 139646433083420) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93089501971846011145191444) (lf 1022407284896333838) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054346862616) (lf 7674674278363839266836) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3227913)) (node (node (lf 50031738707979) (lf 1134993975838195742) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 1044959918857977888) (lf 16980091067) (lf 16980091067)) (node (lf 9003074083391570215076) (lf 122056125956122) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342661)) (node (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 124809469689944) (lf 7047159881) (lf 7047159881)) (node (lf 8389501029) (lf 14765391920) (lf 8389501029) (lf 8389501029)) (lf 3359103))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 548869) (lf 548869)) (node (lf 10773348927599102173188) (lf 138550545711156) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 14027399365) (lf 2056412) (lf 14027399365) (lf 14027399365)) (node (lf 1974509) (lf 990906279579484216) (lf 1974509) (lf 1974509))) (node (node (lf 1646745) (lf 14362386518) (lf 1646745) (lf 1646745)) (node (lf 15906349197) (lf 1144031961552732246) (lf 15906349197) (lf 15906349197)) (node (lf 1080987069898621072) (lf 990879888481452046) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 1859763)) (node (node (lf 10134659219) (lf 1135024762163740700) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 124809334865934) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272265) (lf 8560136008302017871892) (lf 15101272265) (lf 15101272265)) (lf 3244301)) (node (node (lf 102265185853586) (lf 125354929586206) (lf 102265185853586) (lf 102265185853586)) (node (lf 34638576082975) (lf 1022413883442593828) (lf 34638576082975) (lf 34638576082975)) (node (lf 131407277777095) (lf 114359544709146) (lf 131407277777095) (lf 131407277777095)) (lf 3342663))) (node (node (node (lf 1204359) (lf 837756401169678366) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 8855401027962940342330) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 7674512144379207122956) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449731119) (lf 14496235582) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624369291) (lf 15436128358) (lf 13624369291) (lf 13624369291)) (node (lf 97318524510351) (lf 16912449626) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836757) (lf 120955809021966) (lf 14832836757) (lf 14832836757)) (lf 7986798679)) (node (node (lf 12147957909) (lf 1144046255204073500) (lf 12147957909) (lf 12147957909)) (node (lf 16577405095) (lf 1022431474555158548) (lf 16577405095) (lf 16577405095)) (node (lf 140202699579551) (lf 999883789738131478) (lf 140202699579551) (lf 140202699579551)) (lf 3211543)) (node (node (lf 34636831121435) (lf 8265060175009817395246) (lf 34636831121435) (lf 34636831121435)) (node (lf 1597507) (lf 1022431475763118118) (lf 1597507) (lf 1597507)) (node (lf 62129454227497) (lf 8560136014899087638560) (lf 62129454227497) (lf 62129454227497)) (lf 3277145))) (node (node (node (lf 1613957) (lf 95666572050478) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 139650460008506) (lf 12416524455) (lf 12416524455)) (node (lf 8707800064226900869260) (lf 7674638245168773726220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 14899789894) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 96217938911371) (lf 10603446300) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686383) (lf 9372081023002843512934) (lf 16174686383) (lf 16174686383)) (node (lf 12618104419557713788998) (lf 6789077440436839301140) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 1711436586065756220)) (node (node (lf 1253401) (lf 7527109338470707314718) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1044959918186889238) (lf 12416622745) (lf 12416622745)) (node (lf 123710025179297) (lf 7305793441184017317910) (lf 123710025179297) (lf 123710025179297)) (lf 3260711)) (node (node (lf 122606218076303) (lf 123156980039726) (lf 122606218076303) (lf 122606218076303)) (node (lf 15369609413) (lf 138003474743352) (lf 15369609413) (lf 15369609413)) (node (lf 1007725) (lf 96768029491236) (lf 1007725) (lf 1007725)) (lf 3424615))) (node (node (node (lf 598033) (lf 12080021511) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 131948912263246) (lf 12550791339) (lf 12550791339)) (node (lf 62128917192781) (lf 127552744914956) (lf 62128917192781) (lf 62128917192781)) (lf 811059)) (node (node (lf 5436219409) (lf 1035940071326973980) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 1022425976460066828) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 990879888884105236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204511772894)) (node (node (lf 12416393365) (lf 1080950779504345118) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450842) (lf 1022408385615937568) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 87971265249306) (lf 1876069) (lf 1876069)) (lf 3506491)) (node (node (lf 10805829785) (lf 12080234548) (lf 10805829785) (lf 10805829785)) (node (lf 1035945575395639430) (lf 1022431477910601798) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1958059) (lf 14899527718) (lf 1958059) (lf 1958059)) (lf 3506547)))) (node (node (node (node (lf 155659) (lf 95666571690012) (lf 155659) (lf 155659)) (node (lf 15369314469) (lf 7896125300132025040954) (lf 15369314469) (lf 15369314469)) (node (lf 15638077641) (lf 15571116136) (lf 15638077641) (lf 15638077641)) (node (lf 16980484301) (lf 127555697705016) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 737287) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877965000844) (lf 131955757547606) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 1728707) (lf 90169483231246) (lf 1728707) (lf 1728707)) (lf 8389566565)) (node (node (lf 10403111059) (lf 138546787336220) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 16845488142) (lf 134702591025317) (lf 134702591025317)) (node (lf 1558312547387064346) (lf 107762072190996) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3211535)) (node (node (lf 18143888236557) (lf 131951999451166) (lf 18143888236557) (lf 18143888236557)) (node (lf 1432179320012783646) (lf 1022425978070679588) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 131407143297191) (lf 122060555894810) (lf 131407143297191) (lf 131407143297191)) (lf 3408207))) (node (node (node (lf 1597579) (lf 1035914784774340638) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 1080966172667232314) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 82472767504396) (lf 114912724082829) (lf 114912724082829)) (node (lf 17114718439) (lf 15570108478) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797105876965343236) (lf 17046741118) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 131403384938639) (lf 126458870415456) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482309) (lf 107761669537806) (lf 16443482309) (lf 16443482309)) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 783713202621235230) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101167016493206) (lf 1044959918052671508) (lf 101167016493206) (lf 101167016493206)) (node (lf 139653010940062) (lf 720658407912374294) (lf 139653010940062) (lf 139653010940062)) (lf 3326231)) (node (node (lf 17044242358287) (lf 1080959575597367342) (lf 17044242358287) (lf 17044242358287)) (node (lf 13624729795) (lf 1022418282294476848) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404873) (lf 990899680899006496) (lf 132506789404873) (lf 132506789404873)) (lf 3391835))) (node (node (node (lf 581639) (lf 11677319173) (lf 581639) (lf 581639)) (node (lf 15637749925) (lf 1144026463994495052) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 103363488743436) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 14765654096) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 783713206245908614) (lf 1135002771930857500) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1450153) (lf 139654889193596) (lf 1450153) (lf 1450153)) (node (lf 122610110881991) (lf 6936669407425293664276) (lf 122610110881991) (lf 122610110881991)) (lf 1139548161054703836)) (node (node (lf 5972893719) (lf 8855274911780210950174) (lf 5972893719) (lf 5972893719)) (node (lf 1531963) (lf 1022407285701640218) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 114359276273686) (lf 123709890896033) (lf 123709890896033)) (lf 3244337)) (node (node (lf 999887088878043278) (lf 139649654702126) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 56630687948871) (lf 124809469460540) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 103365099356196) (lf 909355) (lf 909355)) (lf 3359083))) (node (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (node (lf 11879669925) (lf 15033172046) (lf 11879669925) (lf 11879669925)) (node (lf 101553901350691461164236816) (lf 5682272792713718054926) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056437)) (node (node (lf 14026940559) (lf 1144026463994478620) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 1044959917515800588) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061472918) (lf 7231862348601457147924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260675)) (node (node (lf 14564139161) (lf 8855401012569777553438) (lf 14564139161) (lf 14564139161)) (node (lf 1548349) (lf 124805307678752) (lf 1548349) (lf 1548349)) (node (lf 134705812644005) (lf 990893083426488346) (lf 134705812644005) (lf 134705812644005)) (lf 3350935)) (node (node (lf 15100813457) (lf 117659824472116) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 15235334214) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 103365904662576) (lf 2056363) (lf 2056363)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 9060335644) (lf 548883) (lf 548883)) (node (lf 10846892702916925472774) (lf 9371864826031473524794) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302231115) (lf 7674485122781442850828) (lf 5302231115) (lf 5302231115)) (node (lf 7584211047) (lf 990906279847919676) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 1035953267681312868) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 15033172058) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832836819) (lf 7674638246268285353998) (lf 14832836819) (lf 14832836819)) (lf 2072821)) (node (node (lf 14161240211) (lf 1080989262411497500) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 1022407285298987028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305037) (lf 118757188632596) (lf 15101305037) (lf 15101305037)) (lf 3326223)) (node (node (lf 33537051025421) (lf 9372080983420424912926) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685025441) (lf 124809469263908) (lf 12685025441) (lf 12685025441)) (node (lf 9076843046387410583718) (lf 127553684439066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 7158066364012550996100) (lf 1134993976576671774) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 123157785346106) (lf 3288670245) (lf 3288670245)) (node (lf 130306960662733) (lf 990876589812301836) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722695761) (lf 8560226106682844512324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 918821190502694940) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071953480082833550) (lf 126459138850916) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1098999269854691524) (lf 114358739402766) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1040507)) (node (node (lf 10671562903) (lf 6862999530218191224862) (lf 10671562903) (lf 10671562903)) (node (lf 135252279607446) (lf 1022407285433204758) (lf 135252279607446) (lf 135252279607446)) (node (lf 193520556769360) (lf 90170020102166) (lf 193520556769360) (lf 193520556769360)) (lf 3277089)) (node (node (lf 88521357615255) (lf 963865983809404974) (lf 88521357615255) (lf 88521357615255)) (node (lf 11953832472922519257092) (lf 124809469362224) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1080992019110461640) (lf 990906277968871456) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539291))) (node (node (node (lf 1630343) (lf 1144009971790233646) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 126457528238156) (lf 1400875) (lf 1400875)) (node (lf 12322920480632667160590) (lf 108861046964236) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 14899937368) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 918836583665713180) (lf 2214731791) (lf 2214731791)) (node (lf 16174686353) (lf 1022401787203895308) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415255) (lf 8559982885914686996500) (lf 135804250415255) (lf 135804250415255)) (lf 2089087)) (node (node (lf 3825475609) (lf 918821190637289502) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 1022425977399590938) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976446263456) (lf 14899396630) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227961)) (node (node (lf 53328528793629) (lf 837768492777685044) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768226848774) (lf 124808529051710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 14899511332) (lf 1958125) (lf 1958125)) (lf 3375473))) (node (node (node (lf 1187973) (lf 117656804573262) (lf 1187973) (lf 1187973)) (node (lf 12685025445) (lf 16107044942) (lf 12685025445) (lf 12685025445)) (node (lf 123709085556881) (lf 82472901722126) (lf 123709085556881) (lf 123709085556881)) (lf 2056439)) (node (node (lf 11879587985) (lf 131948912164892) (lf 11879587985) (lf 11879587985)) (node (lf 33538930286613) (lf 1022399588314824718) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348761) (lf 90169885884436) (lf 53332287348761) (lf 53332287348761)) (lf 3383707)) (node (node (lf 50029859676187) (lf 1035914782559649822) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570810909) (lf 1022435873407041568) (lf 68723570810909) (lf 68723570810909)) (node (lf 9003074085041039229092) (lf 8560136011600552755226) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227973)) (node (node (lf 11208532131) (lf 12080332852) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 15235416144) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 114361021104176) (lf 7584194661) (lf 7584194661)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 138547525812252) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 12482887738) (lf 11342766243) (lf 11342766243)) (node (lf 13758980291) (lf 5903624713299868942348) (lf 13758980291) (lf 13758980291)) (node (lf 7449927759) (lf 14899707964) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403045515) (lf 15301640199) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 15435874394) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787605) (lf 8560117990604973473806) (lf 14832787605) (lf 14832787605)) (lf 2007221)) (node (node (lf 10182728842672787832836) (lf 15435874332) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9002857885867424645268) (lf 1022420479438716948) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553499295948) (lf 127553281785876) (lf 138553499295948) (lf 138553499295948)) (lf 3277077)) (node (node (lf 33537050976269) (lf 837765193437495342) (lf 33537050976269) (lf 33537050976269)) (node (lf 12617973920) (lf 1022418281623388198) (lf 12617973920) (lf 12617973920)) (node (lf 57731273498665) (lf 990888685782564896) (lf 57731273498665) (lf 57731273498665)) (lf 3490135))) (node (node (node (lf 565253) (lf 810743599498428462) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 131953878499386) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 7674566187574735667212) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510795824) (lf 14899773508) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 81604190059559036492267526) (lf 1008893184392282140) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369155862660497424) (lf 9372081021903331885156) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098999269451923604) (lf 14765113358) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 2089211)) (node (node (lf 118208171532435) (lf 8855247890182446678046) (lf 118208171532435) (lf 118208171532435)) (node (lf 1405154423310975000) (lf 1022431474689376278) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123710025212121) (lf 101165136543766) (lf 123710025212121) (lf 123710025212121)) (lf 3309861)) (node (node (lf 122606352326807) (lf 11677679662) (lf 122606352326807) (lf 122606352326807)) (node (lf 13758931139) (lf 1022420481854636088) (lf 13758931139) (lf 13758931139)) (node (lf 1080992019110232232) (lf 14765260832) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440993))) (node (node (node (lf 598023) (lf 1008905281503756340) (lf 598023) (lf 598023)) (node (lf 1400995) (lf 1080981565829988430) (lf 1400995) (lf 1400995)) (node (lf 53331750412361) (lf 122060555780108) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 15571075176) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1135009369000722460) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 1022413881831981068) (lf 3959857203) (lf 3959857203)) (node (lf 135804653068487) (lf 6936696429023057936404) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884832075838)) (node (node (lf 10805780631) (lf 9298077834343338311710) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 1044959918455324698) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876195) (lf 7674566195271317061658) (lf 1876195) (lf 1876195)) (lf 3359035)) (node (node (lf 87046200935750735069642768) (lf 9371783757939645825076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 963880284776317062) (lf 1859646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1941675) (lf 101166210285606) (lf 1941675) (lf 1941675)) (lf 3506545))) (node (node (node (lf 1253521) (lf 138547525812302) (lf 1253521) (lf 1253521)) (node (lf 15906349233) (lf 1144052852273938510) (lf 15906349233) (lf 15906349233)) (node (lf 1080987069898653896) (lf 84671925010446) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2056419)) (node (node (lf 1204243) (lf 117653784674332) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 1022413881966198798) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272279) (lf 990893083023835156) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 102815008776339) (lf 1144001175227154462) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107381) (lf 10738229280) (lf 12685107381) (lf 12685107381)) (node (lf 1892455) (lf 10335272986) (lf 1892455) (lf 1892455)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 125356405981236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 1044959922616074328) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 14899609648) (lf 8389501005) (lf 8389501005)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 12148056227) (lf 139650057355316) (lf 12148056227) (lf 12148056227)) (node (lf 14564270277) (lf 127558584352872) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 122060556140600) (lf 16980484325) (lf 16980484325))) (node (node (lf 1646761) (lf 14362402902) (lf 1646761) (lf 1646761)) (node (lf 846773498378748044) (lf 123159664394326) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8855446076609772716176) (lf 999887087736193038) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1728691)) (node (node (lf 10403094675) (lf 126450683035676) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 124809469083662) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101272217) (lf 103364025614356) (lf 15101272217) (lf 15101272217)) (lf 3260685)) (node (node (lf 102265185853578) (lf 9371972897029367824414) (lf 102265185853578) (lf 102265185853578)) (node (lf 69823216705583) (lf 1022418281489170468) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777063) (lf 990910675612794906) (lf 131407277777063) (lf 131407277777063)) (lf 3375437))) (node (node (node (lf 1335431) (lf 86870478929950) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 117660227125306) (lf 15503581351) (lf 15503581351)) (node (lf 12249124497688531386436) (lf 990873291277369356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16175194343) (lf 14899970110) (lf 16175194343) (lf 16175194343))) (node (node (lf 7453250302387237781643) (lf 15435874311) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 17046683738) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 122055320649742) (lf 16443449541) (lf 16443449541)) (lf 17114783975)) (node (node (lf 810731505810817156) (lf 16912449564) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16577405079) (lf 1022435872601735188) (lf 16577405079) (lf 16577405079)) (node (lf 139653010940118) (lf 84672461881366) (lf 139653010940118) (lf 139653010940118)) (lf 3227927)) (node (node (lf 18144022421519) (lf 963865983540903982) (lf 18144022421519) (lf 18144022421519)) (node (lf 4765294659) (lf 1022435873809694758) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 103364830920736) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3293529))) (node (node (node (lf 122887) (lf 1008901983103090734) (lf 122887) (lf 122887)) (node (lf 15637749927) (lf 9372080998813587701818) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132620) (lf 990888684440387596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132506789224625) (lf 127556637229126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6420178585566483398790) (lf 1134993975837704220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879702697) (lf 138554572243056) (lf 11879702697) (lf 11879702697)) (node (lf 12618104419007622332438) (lf 7969669061156398088212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1711436586065690684)) (node (node (lf 1677910037) (lf 837756397344473118) (lf 1677910037) (lf 1677910037)) (node (lf 1515689) (lf 15234940950) (lf 1515689) (lf 1515689)) (node (lf 123710025113761) (lf 107762206408726) (lf 123710025113761) (lf 123710025113761)) (lf 3309863)) (node (node (lf 122606218043535) (lf 8855473078959908634670) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412634141899923931268) (lf 1044959920468590648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 7674674287159932289060) (lf 893003) (lf 893003)) (lf 3457383))) (node (node (node (lf 335897) (lf 1144013270325116980) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 737358) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192721) (lf 990873291411587086) (lf 62128917192721) (lf 62128917192721)) (lf 679987)) (node (node (lf 9731956877) (lf 1080976068271767580) (lf 9731956877) (lf 9731956877)) (node (lf 1532083) (lf 1022431474018287628) (lf 1532083) (lf 1532083)) (node (lf 8191327264458147414166) (lf 8560009907512451268628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 140204511707358)) (node (node (lf 14563877013) (lf 10603839518) (lf 14563877013) (lf 14563877013)) (node (lf 1126003273486385306) (lf 1022413883174158368) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 57731139018789) (lf 990888685379911706) (lf 57731139018789) (lf 57731139018789)) (lf 3522875)) (node (node (lf 10805829777) (lf 1135006070466002996) (lf 10805829777) (lf 10805829777)) (node (lf 1646665) (lf 1022435875957178438) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 127554489745446) (lf 1859787) (lf 1859787)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 98965106622492) (lf 286731) (lf 286731)) (node (lf 15369412773) (lf 8265060181606887161914) (lf 15369412773) (lf 15369412773)) (node (lf 15638143177) (lf 16846225512) (lf 15638143177) (lf 15638143177)) (node (lf 2072813) (lf 12616974396) (lf 2072813) (lf 2072813))) (node (node (lf 1812045835) (lf 1106010) (lf 1812045835) (lf 1812045835)) (node (lf 1062952877562298508) (lf 9298239994716249522262) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1728659) (lf 999890386271125518) (lf 1728659) (lf 1728659)) (lf 8389566517)) (node (node (lf 12013723795) (lf 139646433181724) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 1022399588717477908) (lf 103915996881045) (lf 103915996881045)) (node (lf 1558312547386998810) (lf 108861583835156) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3244303)) (node (node (lf 33537319477275) (lf 9298239963929923944478) (lf 33537319477275) (lf 33537319477275)) (node (lf 1432213954964701214) (lf 1022431475628900388) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 135805189808295) (lf 1044956070164627482) (lf 135805189808295) (lf 135805189808295)) (lf 3440975))) (node (node (node (lf 1335443) (lf 1080950781048127518) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 12482986042) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 5903651734897633214476) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 990900782826569796) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797112474236461060) (lf 1144052852273938437) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 792729753094504590) (lf 131956428636256) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832672917) (lf 108861181181966) (lf 14832672917) (lf 14832672917)) (lf 2023655)) (node (node (lf 10256777027746147745798) (lf 8855220868584682405918) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 135252279705766) (lf 15234924564) (lf 135252279705766) (lf 135252279705766)) (node (lf 139652943757470) (lf 7969714098252183502870) (lf 139652943757470) (lf 139652943757470)) (lf 3178785)) (node (node (lf 34636696870935) (lf 11677581358) (lf 34636696870935) (lf 34636696870935)) (node (lf 14161600707) (lf 1022431476434206768) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 107762877497376) (lf 132506789404841) (lf 132506789404841)) (lf 3440987))) (node (node (node (lf 1171591) (lf 11678031918) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 9371909871923351961676) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551622) (lf 120955674804236) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1085498367919390896) (lf 14899871824) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 783713206178758790) (lf 1080962874132037660) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16174686377) (lf 1022395190134030348) (lf 16174686377) (lf 16174686377)) (node (lf 135804653084887) (lf 7674539170375017906196) (lf 135804653084887) (lf 135804653084887)) (lf 1139548161054703804)) (node (node (lf 2214797333) (lf 102265185058846) (lf 2214797333) (lf 2214797333)) (node (lf 34638710399003) (lf 1022408385213284378) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622460577) (lf 118757322850326) (lf 123709622460577) (lf 123709622460577)) (lf 3309873)) (node (node (lf 999887088878010510) (lf 9372080992216517935150) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 98530627489893313900199942) (lf 1044959920737026108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 990906278237306916) (lf 811051) (lf 811051)) (lf 3391851))) (node (node (node (lf 1253511) (lf 1135009369739460666) (lf 1253511) (lf 1253511)) (node (lf 11879669901) (lf 15301640270) (lf 11879669901) (lf 11879669901)) (node (lf 123709085556937) (lf 5903633721598635327502) (lf 123709085556937) (lf 123709085556937)) (lf 2007267)) (node (node (lf 10805715085) (lf 6040436764) (lf 10805715085) (lf 10805715085)) (node (lf 12550824083) (lf 15234859020) (lf 12550824083) (lf 12550824083)) (node (lf 9076798001593970114710) (lf 7674584206371291693076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326211)) (node (node (lf 7969822190145161576596) (lf 117658348077086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33539064504349) (lf 1022424878290599968) (lf 33539064504349) (lf 33539064504349)) (node (lf 128108474179749) (lf 999900282681229338) (lf 128108474179749) (lf 128108474179749)) (lf 3547567)) (node (node (lf 1008894837821472912) (lf 9298122882434240004148) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7047028807) (lf 1022435876628267088) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 11811668016) (lf 1663147) (lf 1663147)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 1089564) (lf 548899) (lf 548899)) (node (lf 88859811084653856798556166) (lf 963872580610670650) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 990869992742436876) (lf 6107537483) (lf 6107537483)) (node (lf 8523751535) (lf 114361826410556) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 1080989263955099748) (lf 10403029131) (lf 10403029131)) (node (lf 26941189349391) (lf 1035953265466703962) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352197) (lf 999895883829346318) (lf 14564352197) (lf 14564352197)) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 15301640220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1022408384810631188) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16980386013) (lf 122060555845652) (lf 16980386013) (lf 16980386013)) (lf 3178773)) (node (node (lf 18143888187405) (lf 6862999539014284247086) (lf 18143888187405) (lf 18143888187405)) (node (lf 12416589985) (lf 1044959919126413348) (lf 12416589985) (lf 12416589985)) (node (lf 9076870067985174806694) (lf 6493992592248802672672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342673))) (node (node (node (lf 106501) (lf 1144001175697211422) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 9298185936127558189114) (lf 3825541157) (lf 3825541157)) (node (lf 121510062301325) (lf 84671790792716) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 114362363281476) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171471) (lf 86866653331484) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 131956697071716) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 990910679371776148) (lf 990910674807488526) (lf 990910679371776148) (lf 990910679371776148)) (lf 1007707)) (node (node (lf 118208171548823) (lf 7527082316872943042590) (lf 118208171548823) (lf 118208171548823)) (node (lf 135251876954262) (lf 1022408384944848918) (lf 135251876954262) (lf 135251876954262)) (node (lf 193520556703776) (lf 990888685111476246) (lf 193520556703776) (lf 193520556703776)) (lf 3178789)) (node (node (lf 88521357615247) (lf 8855401021365870575662) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 1044959919931719728) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080992019110461608) (lf 8560226086891635212320) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3318163))) (node (node (node (lf 139271) (lf 1144009971924451374) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 131955086458956) (lf 3959808043) (lf 3959808043)) (node (lf 1712209) (lf 990906276626694156) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 127557845188696) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 102260621656092) (lf 3288473615) (lf 3288473615)) (node (lf 16174686377) (lf 1022405085738827788) (lf 16174686377) (lf 16174686377)) (node (lf 122609976631495) (lf 84672327663636) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884832141422)) (node (node (lf 5972959257) (lf 7896125284738862252062) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550600218) (lf 1022431474957811738) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013430876934635680) (lf 127553416003606) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277113)) (node (node (lf 53328528777241) (lf 8855274923874838855732) (lf 53328528777241) (lf 53328528777241)) (node (lf 118210990497987) (lf 124809065988158) (lf 118210990497987) (lf 118210990497987)) (node (lf 1941731) (lf 127554355527716) (lf 1941731) (lf 1941731)) (lf 3408241))) (node (node (node (lf 1253509) (lf 131950455947342) (lf 1253509) (lf 1253509)) (node (lf 11879620749) (lf 1135039055815114830) (lf 11879620749) (lf 11879620749)) (node (lf 132505178579089) (lf 693632412101591054) (lf 132505178579089) (lf 132505178579089)) (lf 2023651)) (node (node (lf 14027071633) (lf 639004) (lf 14027071633) (lf 14027071633)) (node (lf 31339638464533) (lf 1022401787338113038) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 990888684977258516) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178761)) (node (node (lf 50031738724379) (lf 1080950779504443422) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 124809335013408) (lf 12685107381) (lf 12685107381)) (node (lf 8707908163813707907236) (lf 103364428267546) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3260741)) (node (node (lf 11476967587) (lf 1135006070466101300) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 16846028880) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 118759067680816) (lf 8389533805) (lf 8389533805)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 139646903238684) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1135009369000886330) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 6051198665889813790732) (lf 13758980235) (lf 13758980235)) (node (lf 7449927727) (lf 127555966140476) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 1144039658604183652) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 16107044954) (lf 34637770711055) (lf 34637770711055)) (node (lf 14161584277) (lf 101164599672846) (lf 14161584277) (lf 14161584277)) (lf 2023543)) (node (node (lf 10182836929063844724740) (lf 1135033558256893980) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416606375) (lf 124804502372372) (lf 12416606375) (lf 12416606375)) (node (lf 140202833862871) (lf 5903651740395191353366) (lf 140202833862871) (lf 140202833862871)) (lf 3293461)) (node (node (lf 1302559) (lf 102266258800686) (lf 1302559) (lf 1302559)) (node (lf 12617908384) (lf 1022420480646676518) (lf 12617908384) (lf 12617908384)) (node (lf 62129454243913) (lf 96767761055776) (lf 62129454243913) (lf 62129454243913)) (lf 3178841))) (node (node (node (lf 1155205) (lf 837765197262700590) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 9298239979323086733370) (lf 7046897705) (lf 7046897705)) (node (lf 130306960629901) (lf 990879888347234316) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192074449) (lf 127556503011396) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 81605370651179753903570950) (lf 1026907583170199580) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11216124826914795094032) (lf 131956831289446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269854576788) (lf 14899331086) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 2056379)) (node (node (lf 14429642899) (lf 98966650126366) (lf 14429642899) (lf 14429642899)) (node (lf 171527639466008) (lf 1022435872735952918) (lf 171527639466008) (lf 171527639466008)) (node (lf 123710025212113) (lf 103364159832086) (lf 123710025212113) (lf 123710025212113)) (lf 3162407)) (node (node (lf 122606352326799) (lf 1135002771931217966) (lf 122606352326799) (lf 122606352326799)) (node (lf 125907840311491) (lf 1022425979412856888) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080992018976014504) (lf 14899478560) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3514795))) (node (node (node (lf 139269) (lf 1035926879268028468) (lf 139269) (lf 139269)) (node (lf 1532075) (lf 14362001486) (lf 1532075) (lf 1532075)) (node (lf 62127843434569) (lf 1044956069225103372) (lf 62127843434569) (lf 62127843434569)) (lf 974931)) (node (node (lf 5435957261) (lf 1144016568389681180) (lf 5435957261) (lf 5435957261)) (node (lf 1482931) (lf 1022418279878557708) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 720657308400746516) (lf 122609976533143) (lf 122609976533143)) (lf 14093884496544902529086)) (node (node (lf 12416393367) (lf 9371864810638310735902) (lf 12416393367) (lf 12416393367)) (node (lf 103916399583387) (lf 15234973722) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892579) (lf 990879889286758426) (lf 1892579) (lf 1892579)) (lf 3391803)) (node (node (lf 10625756950164884652056) (lf 112162266251316) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1035937878814244998) (lf 2056254) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958115) (lf 103365233573926) (lf 1958115) (lf 1958115)) (lf 3391859))) (node (node (node (lf 1384593) (lf 1035945571099918422) (lf 1384593) (lf 1384593)) (node (lf 15906250893) (lf 1080981565830021206) (lf 15906250893) (lf 15906250893)) (node (lf 1008921229187940496) (lf 6493974567954688507918) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2056403)) (node (node (lf 1543675923) (lf 1035945568885194780) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1022425976594284558) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 8560117993903508357140) (lf 14564384969) (lf 14564384969)) (lf 3293449)) (node (node (lf 102815008776331) (lf 123155906297886) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548469) (lf 15235022880) (lf 1548469) (lf 1548469)) (node (lf 57731273252903) (lf 107762474844186) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)) (node (node (lf 1351717) (lf 126455917625396) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 15235481688) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 127555160834096) (lf 16175177957) (lf 16175177957)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p28004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c2c94f7d8082011425d84f10a693dee31582cb0c953d1e173832e8df71f9c37d806a88d711ac7a3806a800f01ac00382008f471f9c3d184fa9ef3057c0444f77899a134c0e74f758f3e1c8e3f587229ee71f1c3d84f5982d23d623efc7f30fbe19a243ac4c310e93d7e7af87268f431e8438cc7ed0e313dc67ae86f89edf1e8c3f38f6d8e66078a7b5c0ff02593b4e0ed87039da61c0a7b4c47b01113d9e0288053066d3d9634887e18fd21f843344f638e5e1c2e3f5870a9ec31e8c7afc7e70e653d763f687029eb705ac7acc0f50111001e00386f89eaf13ec37ec06b0dfa1e927a3cf470df53d563d18f478fce1e5279ac0ed0111061e0b68088830b061c01481849d4b0b6416b80888ecf0b14289c62b056512fe1ab87670a2512de25b8671097d1dbe35e8ea48ecf1d9c3b787b49dcb1af4353862d0dc51ff635d8ee48be717cc77f89d88f9f17742ec85d51e6a1b8a3ccc7e90f3117ce2f9860f1409174e30c845b0ba61f3c22747938f7e1e4a3fdce3d0ace37523d5c0f901111b9e3b787668be71b9c30889df0d723d5450385f30fde1ff43d589f50ff6105c7a3893e8dcf1b9c5038f5593ea18444ef8f1313c93d4e16182b28f8f1f6c3e34f518bb2175435586e28ff714944f689e508323d2a36cc7fb0eba1ad436c866106a53d3e75087ee9e9b18ec15c82b08dcf17642ea86e68be71ae42f986c10d1a182c4fe4f4b8912142a7a4c6b91e8f05e42874f458fe61eea7a1c7ef0f171ff43c54eeb8ab63baa7a0c6a10c361b5a79fc0eb01913a661328e988b030f342c04f059e463c12367c6010d9d3cf620480889e771cd479cc6fd00d51d563f387548f9f1f3c3f9878c8f4f1e9c3acc7b70eb13cae27e8f2a9e2f185c78b4f378dea1b5a79ac67b06c53cce30b86d69dcf18ac32747d18fa2174a378c6f10fe11bd635b87fb0ffe1bd437887ef0f5a3b9c2e386c69df71adc20b85fd1df53cc637a87ef0d853cbe13285f09e5b3c2c2f84f178d6e3c8c78b8f049e57122c2744f178f561b5c37a86551e2d3ca63fe87aa9e0b1adc287850d0b963c1236ec6b50db93c9e040808503dd3c9631086dc9e471acc3fd87ff0dea1bc43f787ad1e4539b635f8e6c9e47143c28685c70cb21b022dbc5e50b6d399e35f8e669e43123424780349e3f05040e545b78d7e16da276c6b102820cda273c4ed0cf2139a78ec6b50d42186c36c45838ab6160a78dc247048215d278cc55f0ac608a23e6c6f50f9a174a75cc5d30fde1ff43e647b38c0a3ae414482c504511bce37987b29e2f1fbc3604f158d7e0daa789c5fd1e231ad478786c11d171fbc37a87ab0ff63a2a787c4190c421ad432a86590dae120c2854f0d8fe61eb2785c41f083a00d2241c4830f593c2601881829e0f05c474d48018f8a2002782c65f0dad3c0e2b0856300693a6635f8e989e031a8c36b47898fb61e2228cc5190c1a1b4277fc25f06f239e23ebc7f10fe61f5a77ece630fa93ad63088eb49df71ffc37887ad0ff61bd43f786c10cb2142a77cc6b50db13bde3f786f50ff61b5a77ac6b102820cc2779cedf0ff53bc61988eef8d0e13ba3e2c7e90f893bb61c18ea29dd70f342c14ee98ba61ec43ed87d09d2b17942f083628dbf3a5436f4ee78d6e142c32c86c4852f17242e8863d052e114236bc6b50dad3b9628b86950d993b8e28584290f561ff43c34ee18f563b7e3fe87ee8e931f6c3a44edd819e0334014807d02851bf63e986fc9db70bac344811106613b661d483de9daf014c2c382a904510c76021824103ea0842189c3130ce60c720efc14f0202046c0ef8ed58e323b4e3f687309da3036c0ed4ecf821604243444ecd8d62050a765c2df06613b2602082df05d6049a730c6af1cc13b1e1ff84809d8b132426786889b6f0fec1fb8db69d8701040b280889d83157c2c685f09d7f1a7418b4ebd8a8611fa75dc05304b609741144eb9848609041444eb7875a0f7275ac6bf04be17c26cbc23d0472365a759c053048a0222758c107024d3abe11d833a89bb041c0b2812689af137426b86889d5b0ffc2424eab80aa100c0444ea99b8218dc6dc4ea78abe1af435386888e7302d43088288800f1fb439c40018022001c000806b079e1bdc3bec7eb0ef911be23780888d931acc3ae87650dea1bcc3f787b30a1a143c32c85c70d913a9631886e29d471aec30386930d9d1d8620680888b87170c2e4866906a61f843f487609d431ff43ae4e9f83820cda241c6f10ffd11f623e808109053a760a081d09d371afc12f8e9986f20d9a740c6bb0d2a3a02560ce9315813a5e307838305193a5673a83569cd71a5417386bf06f639ac3674e938d76183c34a83830d9d3a460a084e88ae715742b94e8f8e4e1f9c3874e8d8d621a22745c6b50c42106436b865f0a153a260bc835a9d0f0b9c3444e8585c20d8a741c6bb1d03183c3674e7f841e39f62ae83c50af539ee12f8e798d7e0b9c1b14e778d6a1b6c36e86550b821b0a739c6b502e639cc37a87ef0d8a195432d86db06aa39d63ff875f8fe61d7a739c6b50eba1fec1aa86610db539c616e83529cdf1aec3674e6d85ce09941b14e6b8bba0d8a369c6bb0c1e1b4a734c6b50f561eb437a86f10fde1ffc36085c10dad399e17383649ccb1af43734e638ffa1fea730c55f0c5e089c2cb4e5f875a0f922dbc6ab0dd116d62da80870b6d) (ReplayFast.packedGroup 6 0x3e9605d86251f4940ae2f7828ca053106405d862508a1280e077844493af275c501836f147d275e1ba837313ad409e03f808303dd3a5633586731d2a1b8a812c081078d408e25c84b70d320f1a810c48b0971407e770850ea03b0ef425a501b80fa121a80cc2e1062d405e38c86f6a02b083c305857aa0270b741ac501184be0d8a807c2e10d1140362fd868d0d81402e12f9004a01309a41358f20a00f081c144500586ee3a1277bce690a16171c2e58ef70d81400e2cc83c90b213bce77986c2a0030ea41ee4fff8c5a1a9c200840f0b213ff631686a70b2e164412385be9ff7122c25a4ff98342350a7fbcdb91b6611346444ff59e1a142a7f9c3b50eda01aa7f8c7df0ffd3fbe1b686c28f930274063479d84a616f23c9c41909121f0c3e48f0d0f261e742888455035a131a7f6c74f0df13fae11986fa9fd305940934fe784ca0d8a7eecfdd0a1d033e04e80ce9f9718247e54fe58aba0f1425d8fe39d9e049a7f0c6f90e9e0afa7efc76907693f7677086c29fb71bac3864fd9825e3f5e39186ee9fab1a642b94fd3813a0322164c2c9058e02227e8c6311cc93f3e2fe86c09f9b182434c8fcb878a15ca7e4c5fd1f4e3f1e77086c09f8b03b40664fc38f221ec27dec60d0a361b327d9c0f703dd3e9e2448f9b882e142a7cacc89035231d27c1c2510b713dae20c850a9eb30b44166808885831be43a782c09e97095c1ad4ee384a216f276ec1a71b7d3af63c7879909893a4607580cc9d130ea41f0446b809a11aa739c0371f0512fe35c84be8ba710542e942978c4a0a5a738c6b71dc535660278fbc986315747d347b385d63e6a39cc0530f65077e0c581de8b8b00fc39c45c38b8a170a2c0c6a50b011fce1b98e728fdb1ae474447eb88563eca3f4c6b11d210dae35f836a8fcf066461847e58d7239c23f1c0491ed51f6e3028f948fb3093c7ac47d38d6a35623e8c6b71e951f2e0288edc8f7f102c75e43578d720d5a08dc0390235080e01d8202840300ec10043b7807a0eda1dac03d07690ee601e83b8815b00dc05640a9806e02a2055c037015502be01b80ae825f0124097412d809204b2099c049026504c6024813082570124095411f8072047a05ec047017902fe02380be842f012c10b42198096086210ac04b0429048601c8120877700f41dd42058076081210dc04b0435047601c811c87a301341e843d3809a0f4a1e7c04d079d0f5602683d48db71ad436d46ed8fa61bb23bbc7d30eed1d163e987448e771f4c39d47078fa61c1a388c7d30e211e063e987808eeb1f9c3ba47438fce1d0a393c7e70e4d1c6e3f3871a8f3b1efc3ce47b78fb61f423bdc7db0fb11d463f487508edb1db43bd47a98eda1f2a3cbc76d0f511e163b687968ee71db43c2476b8f6e1daa3a7c7b70e9d1d1e3db87468e7b1edc39e46eb8fda1baa3b4c7ed0ee51cfe3f587688e031fac39f46698fca19a237fc7e30cd101ae380806a8df31bfc03546f78df201aa377c6f700d5006637780188ddb1bb400c46eb8dd6006236fc3870c461ad40bb82570dbd1eb61c4817906aa199c35a83570ba219842e68ef90ffe1fcc3d685109e4b1ad479243538d720d4a1adc6b906b50d5635c835486b31ae41ac46c18d661b02363c6b30d8d143e35b850e8a171adc285450d8d6e1432288c6b70a2115a62ac85689f5f01547d74fad809e3eb27cfc5611f3d3e0635e8f809e7f013c79f4f7f8abe3dfa7c7c6031f1d1d9e12d87668d9f1aec3674ecd80a23b3276bc2431dad3c6e2ae8f1a9db3015476c45198d7614627e0c6211e013a1635f8e849cbf015472f4eb780aa3ada26ec04109b93ac60208eb08453014c11443e180aa0f821f2c05507c90f7e02a83de87bb01541ee43e380aa0f8a372c6bd0dc91b8e35e86e28dd31af437440b5807e02d20fec56303f90ec62b083b0824f010409340cb809e032a067c04f019d165e2af8596828701440a140cd809e0332063c04f018d032602780c88aeb15742ba45798aba15e22cac55f0b29164e2af85928b23157c2c84211808608421e3c045078d0d8e35f836286cb1afc1b243678d7e0d9a1b4c6bf06d115de2ae85768af715742bd46d18d761b42366c6bb0d993ec60278fb09f571acc7d54f9980863e627c4c6051f113c660298f189f7f02ec1e68cae88d703941f5846a9f7b031c04f8fbb814217c268fc3e10ac20ebc3444c2b9856330c0c88d1e9f731a2408b8fb48923124424980349f6f369c70b85331c313ed62f485e7014e3c0a7d9c53f08fd3ec60768fac9f5f0eb41ef4fad814203227d5c6b70d6a2aa27d4c05509cd3e9e2b185e904220a2a7d2c41508b21142748c5211d213786655829b1bc13e8e6b5818d18913e8624584ba9f3f100420383b09f3b062c0cb8c349f373d9c017810d04520cda7ccc071004e08427a2c023004a060a3aec6b30eb914ee29d87f19e8a1fc27cbc1e907413e5616982908db31acc36c4f938d1a17ec361c6b30d853e466e68d0705ee380a7c7c03f008a11cc2254f8d83222d2a362c6b30d8939c612b8e709f1733a4798cc410322359276fc6270c953566244850c8db31b0c76f86d88f231f6c3c84c3b986230ec0c88d589863062c0cb8c308ebb3cc43ae4f89807e010c162825b05153e1e2f2864e9f0b08b45d44f719ee201aa1b5c2a506d53e0e0358f71015d3e0631486e29eff)) (q (ReplayFast.packedGroup 6 0x431618e82b0a07703cc23f4d1f849608425a1cbe917f6130c5a1446b889a11aa586c107012e3c0a432caef032e2cba3d4c7b50dce0d523d3c4190a1d1d6e20686470dfb03e424245a78d3640ea02cc04900b231d22c7c6fd09ed136e19f87a709f101762ea85dd0565016e3c087a480b3163c2b2804b19260c8c64f804d195e136c2c58cc10afa016402e805b0b4e1ea43ad833e8b1f461c0258c930646327c5858b0d009a32bc26d858f1a3e44cc18e8c8d10ca461417b812718d5347e0268caf0096324c26d858b1982461c34c8323063a327c8c68c8c89b7461c0258c93009a32bc0288b0d16160cac1948323193e347c86284da9a3f327c0258c93009a32bc68f90c58d320c7464690c5231a3302862c247231d347e0268caf1d12012c6498b0d1a3e100c862831d2323182c2b950c5998232b464685792189463e20185baa31b1a648628cad10ca12cc17b8c6aa3170414093518986ee399a8c3d18705e2012c649800900b2016c635811f0e3e1d64191833d193d461e34e804b19262c34585832b06521a2424e8cbca18b159c44e44e38eee1e9226dc4db09c61a22766cecd218946160ad815f18d60bdc64f4fbd8d2a3ef28c1c2e70d5e0cc28c0c211063a09342c9517f85da09a41b1517d82c6049a8bdc57b049a15ca4d1c46508c2268a8bcc1671d61280e07b8a02a2ef03bc223517581d21f228b9c6450c8217c28b8c051009e07428b7c4890a2145b625d843d097141c624590709def1a8c2448ef69de73bcc36b46538912459a328c6530baa19422c0c55b0b0145ae3149074a2d305740a151678d823b847b5516582e241ca743c6ab1d0d458e35486e4a2c31fd43bd86389edb1bec7b6515f8d2a39ba743c6bf1d0d457636287ef1cc63d0273ec6991cf9456e34d820f06fe0c528acc229065d455e16f91558d620cc2368c51b0da1454e30087fc8dff1edc37f51518c1e1ff28a7c791089d1fa624587e8a29b3dac379914b8fee1b1a8a4c6bd0d56434a8a3c6af0d111b4e34a86d2a28b0a2414782d1016939fe3088e7ea2870ef41d851418bee1b1a89fc20f0c160a22170c5f7119644f436386c106da44fc4cf82e1202144fe3478998a27b0dcc363513b8bee1b0289cc68f06e21b0a77ecefd0dad44de1e284bca077182c81d513581aa068c0ed51338222043c3445131802a003422680bf079e1c563b98714a25f056c093869d1d9a3b24344512d8c5e0ac2895c0ff023d112e2ea85e30889110e22585db088544a621f842f0be1449e08d833b0eb21c7a892c3e9074e047487383b4a2470ab487451218afe085a88fc60b0ae944763918701025608540cf8293018d446e01b80df0ddd44662c283dea22f036c01b804901fe1bdc38c91148c87190c31f85f0a22b065c08e51138202062c08e511180d2019c0318f6f9ede13da887c40f0b7615ec2de910d8bfe16ea885c5490c9d4426304860321b1441e201858b07bd44163b9872ca2070e9c1da51018a66395287fc3b50e131db438450fd8b7a43ee0418508a1f303e424350f780fa142287ac437090d43ce0798484a1e304ac0098214a1df100c1f150ed8cd619e425c50eb8baa178c22350e98c224122873c76d0e4143960b58508a1c718dc72e50e1810e01fc24250df8b360eda86ec3ef0df5436e35586e49ddf1ac40a08eef09d919ee357862f044e164a21cc42d087217c219ac237007601240a58f38865b0cd433d832ca1b3094c8364497892e129c344435d8226025c1ae8188a1af044c34450d581fe0472869c2df0d1107e60fc8210a1a30c140934311849a00bc7678311219f15b410850cd8ade16fa865c11b2193003405450c7864e0c8434450c586521a22861c10103220472860c4df07b942fe04b80b4a17b028c0c150bb811a02fc05590b99eba1c3285bc11b211604b285ac2eb0069426684c870ea167025407380c886671a1433b8332a1633be4857ce7506a542b604c90ab81e602d2854c2490421429e0d38149213a040c387872702593cf60228f3c964300e401e8b20a14b1a7479084baa14719841a950a1820604aa84fc0d701aa366a84ec091017d426e07180d918fd4266393812aa12f1abc2cb509587ee2fca849c49109d1424634384e89d130ff4744420183e60802847c6bf05ce3a32846c0e90199422e38c8724a113025c0c15087813a060a842c6231df132060d68c80a1070b9c198508184723ce2839c2e720e641d21b3c36506ce19ec2f286e2a0ff1c1c38e507d9e721e9427c507b844e0cda83cc10d028541de3d982290056060a83ac6ab0dc541ce2f28f14a0e31a7434450698f6a1bcc373880520d141be3079054a0db103c2df47ed8ffe1d7c3f6506b87161b6a834c3890dba1b6c2e6866106b5417e1c5905ea0cf0d04832c2df1d7d418e3308ef8a0c30dc43f2505f8c461b7282ec34107393a561bc90108f9f0dec74a87cf1cdd416e355876ea0b303d40f750578d2e0e047375055870639ba829c2e9045141461c282570fd9413e2e486c2a09b096c146504b84b60aca824c25b0be1411e0bc8358a08b10643128454a0870d743445041812a00d281fc2c3073d40f61b986c90f5939a63478e691e0940ee1078574a0730b841b24f239e461b6a81bc5d10a1d40d61358366a06716642c94e7f8d3239fa818c375205f1a3c3624f3b9e76076a816c6fb0e1d) (ReplayFast.packedGroup 6 0xd048ad4187849e061a983c2510b7d138e0a683a709860ee427184f8a60b0ffc1f1528b88124a2a981c0df084a1c261dd8709015d4c062618103025d07060e08fd280b7016c27b52078092053437d4fbb81d6032c9038fbaa5ff145429652fd81da4bee0e28fd2a5f315bc10852f7847e4bd60ac86faa5e7056427d52f181d61f22977c0f3086e42fa976c4cd0a114bae38e811ea5d33ff42da52e78346306a972c5d50bca0a22971c0ed01951d861288760a5c3029405185f0a54303cc95042e385c600d296fc4cd0a514b76076847ea5b7180c2f85289a5120ed287bc6a91f01403e35f900e9ab30a940758d58884f105421347d78fae18f284ec3ff07bd426684e810321310ad604090f6855f0ad42f282aea5b3096c161805d0519201e40386dca5af1a3c77952d585860e6a969c61108814b460748fd2a59f0d0476552c988c24b22966c67306614b2e1b78354a59302ec65a52c78c0609443238f3d08814b162fb9138a58702c413080a6a3df03fc8f750d5828e4352960c4df02854afe2ff8574867b0cf4905812aa57b0bac08b50d7822a435a95bc08d256d4aee2da8e7d8c1239f294fc29f253d4ae60848ef4a56f034c0554017802e080a95ac3f51e714ace0f98214a56300f41f88f38a55f0e9c1f483b4a36f46dc05552ad88020222955c09124714a5e01b80e3029206840249296a55306c491c52a7837a07ba952c1c721654a8e0df90b28f4304743d084f8a54310cc05a47359e721cd40ee51db81e6476a94fc57f04354a760c581a103b94a6e200816b099a15142844f718322023c06f8f7124e9484617b9210a533103c94652979e720a46394812a850f0a1c2ee8290a52b01348f550a585e20cea00ec029004a007401790a4a52704bc948d10507a54a3e178811ea51b05ac9145147805e08a417591468b0f161c114862b0b794a2e2b785baa513138c27b528787fe0f72942cf5f03c14a0e0c89272a5031a64108527fa322084293ec0ef24f710f405a527981de02d293bc43308fd49d606f8425015549ce04780aaa4e30fac1e7526f84a60222936c14b047e49ae095833f24171d6439551ef828e482c8f75269836a41e2933c08d01a602fa932c40107b9498e39881e2a4c30714859525f812a039c05a525d838248b292dc24d1d5520e624c84ab218d20de41c883701114966205854f0a11437602690dca4af00740128088a4ab006c0118088861b0c3417e8688a483070c92050cb9eba432a929c04903423cea928c40b01ee11fa927c3ab078d49363ef87c30b05492e00680aaa49301341d38ff2a48f094c2dd524586123fa2889c14f2225490e18484dc8133026404d85f0a4831344916523f8ade0f1a91ec29f017948ee39981daa473113405f5237835a48d614d80bca13b06b484e51eb807247aa919c3a70afe0f42918c08d084a02b216ac60505a948be28b86d2a45b058483c522b891613ba914c03f01de02223bfc3e9074e0f3c1da87690efd0a9615282ab0be1489e0e19078a44b130c0965223810602142c585bca44308c419d50cd881243327b0c1dd1ec213da90fc54103dd48762b6831ca43705842688142a4331d6419d42198e8e086290bc03b029a01241fd9080a42b054c08e87a109ed484e26c81110285484611b833aa41f00b4065520d84a6092c2ba520ba1160472002c7811e7200141e75209890a11fc3018448a40f027c15280caa40b077476a811ca0030ff4800476181f21d82901c2a7045200ac0655201807a0fcc79c4c1b812202f23f3c7e71836063c61046978d2e1a4c1084b5396a6066c0c78ad4a3ff130c5a251fd813a3c0a853c0d5214d47ee5ac853316ad47e62f491f8963b2c745c38bbd05f22c6a580c0d516014156307866f20a947e614790a9051947de31b8b72a3eb1a0c33783b3097547ce17a8151023547c60a391ef81fe04aa7c2c55d13f92e0e5c18f85172d080617c8200a3db055c0a78b26a3d73ce438e811ca3d3039c04a80c6a36b46d40ed4b5396a6063457051e7977a066c56f51e5808600fc14751e39e721d5a8f0c0db011e02a2854c55d0ac642a28efc0e501ae2c028eec1c3030946f68de89fe963b477458e82f31629477617a82f717111d5e3ab833ca3b710dc05a4b83847208cc5c1400783e6001a8ecd1d90332063c58851d9963a062c5a951d781b6038c57350cb8e32432a8e3d1c715c2065c58e51c78332471a8eac02300da02d28e9c28923a30c2c8d951cf97e614cc5fe51cd85120d048d951cb812a032a8e4c66f1cdd471e0cd8ad097372e6c5db822f17512e6e11e82331735468e20091a2a38b2fc42998bfaa3872c9c2998b24a3832dcc0c58b56961f2c8c2618b0ea37f46546064f75825a3dd427b51bd8b3628028ddc0d31e71462e0ad918aa3731c2c05e51b78e0607728dac72f0e4604aa8d9c55d0ac6347a8d8c02901692dbe2b38b6ea35f052409651ad81c20b028d5c04d00922cea8d4c0b50052049a8d3c6770d06157c2b083df09d54696244850c85ab0b5432751a38abe158426683e0a3433d74054519f97fe2fd42998b7ea33b10c48cdc405078d2c360208b0ca33319dc3428330a32f2e5c59682f7178d46562ae855f2327245c490859b1239463e292840b21ee12128c6c06b0eda0eea8c3c40501e610cc24351858ffe1d7c1aa50f581e643d27f6cfed0575))) (q (q (ReplayFast.packedGroup 6 0x4ee60b18eb0a02f054c08090169ce3122473853b789123daa9dac1770f4d048676a8120a76703fc8f544bf871212fa9bdc55d26f50ede1fa83b6a61f09a4987433f847e0cfa954c091255148de06b9236a2630fac8985135831e44d29bfc37f26fd160e3508582a0931aec82453b1881e1e729d7c07f0b7d4eb69a780eb039d4eae353876e8b5317fc2d486ad0c4e192c324859105b20f6423f5343881611fa3f0c6a72685173e3d787b50fc21b9c2e78358a58f180c32492c70c9d4d0604293aa8c0f181c9a0513f85a60dfc34d820f227e4b943ed826125424c429d5c07d090118e630c84610c714d1e3549346a16f03fc85b53a984ae0d4a9d3c3a9078d464634c9190a74318147bd4f75829a3dd2231c463089d049634e84b509720f0c09252cb82ee4b2a91fc1f5247d4d462f18448a15b1ae431182570f6d415e9a893a0824b049404447ad8c0a1eb273ac60f20ad1eb6169828725ca0a248569310897f1eb473a84bea74b0b2c7cb53a384b618ac16282b0a02f405c08f49e38c42278a9d0c6211df14e663119398a73f0dbc4a0499b86de266a9cec26d04f217c29cdc19518814e6631089b0a72f11cc32845ad8b5a1ab431383d90b210efe2488f0b077e00d29cac0bb194d4e4e05d9044a723181432553758c4e4dd29c6c5d527193d4e3188f52a71f0714843538da1d611242028484a717093c761538982d207ba9c3c051009e07229bfc2c326fd4e160bb850ca7071aa43b75381805e0602801c4150c72400c22753758bfe4dd23e6c2570f994dfe12d913e8fa71f4c9bec4831e014b869708188a6f7157c2da8c0ca4f3025c93c51858c424612773c2cb1dcd42c61c3862304ae42c28c2c1730712461477c5379816e0ada9bbc2df06820cba133c267056d4dd62d4864a8f9b189420a87cca6e7074c1d0533788324cda9b8c6ab26df14a4372536d85a60e7a9b5c2cb055d4da67af8130a6cf179414643bfa6460efc1d853658c421b5a30dc6050519160e30d8582a10b0e1c842536385ba4d8612b8358a6170dc4985535f84b60b0c896535d8bea1eda901c24324054c061c29300a6b703a406450b585d242d20ffc25b03fd4d66354868886030c043444faf89de10047d7426382b6098a9abc17920d214329aac25b0c0a0b1498f4f7f8d5e3dfa9a9c24104514d462418f6aa69f073c0e5809d01954c2e98587e4a69b023406980ac8b9718ac2e5534b8ce213ba797c6bd0c623cba9a4cdbd1a32065c63053478a4a1b921afc35f0be14d169709032985f067461753438c5a1642824c60f20aa4122374c6a90c6214943745341808a010c2bd533f83ea0a2a99ec55b0c3a10643db533b827e124c08b533982f205cc48743b78ace0eda65dc1ad19754cde31287b68b2f014c02a8596a66b17bc1454745842a1d143945333810e08a2998c1f504514cbe7b181dca36f023c06d818d236d16de17385b683fb0ba40fe442788b6109a996c5211e3d4cae04b8188a067435c0c447498ed61caa31dc17712f90a863a4877b054218ec1099032a65318b435385928f270f343c98580a64f010c01f8286a64b05cc0bc890c87570eac2104d67883214422dbc5b71e2933de67b8d670322311a8a2c09901693c268a28097051d35b62ea85e3088133f60168f08989733f46b6819118954c8e02a83db006909161228228a6433f4c157512d844e44b283dc6af20f54c7e146925f20954c76028804f039d4c6e1588f3f056d4c6601680c8a61f0bb49878f148ae745ec2de85729e373c6c11453178c3a0f343c98582a62b182c13a85750af610247714ff59e0212247fa87fea6271bcc287531185a6407e302864ea00f0974803456982be050a131c105028507fe31582c50c0a192c144859903fe15a20fec263044607f22b4c5fb0d1a15a223ac417203e4032237c47508dd3c8e0bc8f229e9b181412f82888cf718bc33d82270b323d322e5c25b0c0a17c225fc1790dba1b6c2e685cb0cbe12fa987c02b005e060a7eec4171fb94c362ea866b0dc50d6e35a862304ae0e1c3db87630f620d6c981c6670a213da623c8f68a60344e47a79060a49b156c92652538292494a26dc15909b53f9634c8fe4a5db150c976528987e64a22902c14f24091e860a987a0a4930fa4924433d82960cf2002c04d0009449e0a891268ba717e42e94e71882e39c2271c3ed09c54be61f89302867f056419f52f787f64bda84cc1ad21314a7e119929ea553036495451479e32451a94bc103252d48de0489236a53b052494e513181b244c288bc149222d44d60aa9134a25f0414897510f84a6443a87ec40f21f930c62eb8c3083bf00e40ef52f3829a4c02961c3fb25e54aae06c92aaa473036491c523387ea48ca2c3c2470b0d48960a69224a4630364918528b8372487a100c22d0401480e0759202a22b053c88a50bb81a642ea881c3ed220549660a6912aa24308cc8905251849a4a2a91fc24d25f1433e12690cea3f305ac92c51e1883e4b0a00ec1230039433612690cca397102491f51b98a9e494288cc5d723f143060c691e0a13f100c88c45818c3a160284dc3ff2181405606c909e8fc7039484d474b828e1f8a15fc0d7057e46e43a54059808e0162368c0e723951a6e34d90148c1b18343684ed987fa3b62171c2e505c54136162904ca6171b9c3fc86c4a61305dc287515b85be) (ReplayFast.packedGroup 6 0x13c99c4a358abe158451a53ef8ac6158401f93eea83b090c1538f18a423054490850a98e32444a18bc6850cde09d418b90a8a83708c410a52ad8bbe17a415992aca09303540708afc859f177c2eb82cf20924ab432550498bae3dec77382472091505e2cd85b695eb505c0d081a315e950660278053056d505e59981ad15f14ce602085630ac2027408380348c774ce431d88c8a82b065c56c54138e5e076a8fbc6850cde4f9c18a831704ee47daa08d40f141227741b988d2a81f503c1ba836f148d503e495837111bd479e59b8b450afe2cea5decbbd16d206648f38b0d16355036a058be4a81350245b85095a12a0fec1fc8beea12b42545fe519d8aba15848ce540b97e615fc5d2540996ca15fc5bd5407981a2eac2bf8beca80b30345f0856717312dbe5b78b7aa80705f40bf8f02a3633fa428a91b0a803103c9fd4f8d9f1a4ffe0cb818d16214ff61299048a7f7094436c53f98bd2175c14753f7a2da0f1a9f9c30705194fc65988af7034e2d2a9f5c24704513e367c68b12a7c7090c78c53d78cee1a1419785df0aba175c2af864f0c96103412385baa7a30b2c1d053cf881a4c429bfc433078d4de62af856109a60f829aec515078d2dbe5b78b62859f0b141678f18a393175c8e4512785ee449a96ac1c7243529ce30a861914e54b2e5cc8bc905ee2cba956c2471e31496e31b8bb8a3fb19dc34282a7065d47de0828fb4a35b2dec8fb8b66a297101c25c50af801a4452851c10d23f9425e12183a0a0c7103c2dc504f881612127a5c55d1e95412620686d8a02717742f2864a9fdf147c3724fcf81b6053c0cb81da9ee7342c67c829d18d53d2e2458699211d3cd62fb8ef29e4b13ac1e485829df3122c2754eed88163cd2775c5f71e21160e7a088010b053a366de8e530a663932621caef165e065c5bf4ac99886065c6cc4ac787ea3f5a55fd0b51d192aae7278e45089a32fa54fcf0d0de23e6c32c8fce952b01bc2844a8d8c5a1a9c2cb4a8788323fd253ac3750855295e021925a947b00c41ee4a0180a2015427749c98d620ba4344498d80aa4ab2490c23b2359183622c8e4c8b6f2a7c7498ac70c1a28f42db86f30fee2484818900b140118362db86f30fee24841b98aaa8b6f18344e48a3d12422a1c0b88175131a2a342db49c992424ed453a460d92422b2477f8a3d13924f8456389211dfe28f40bb83830c19272677f8a3d15921bcc4028f41152a2afc1c3935f1391183628784170c1a295a75cc21326f11f4620c87d11ee6271274bc15f244d2a362928a8d276e29d21c0c381245d359e1bb90671cce39e408390bc956f3b6427346d38c461b4a559c7ff0cb64f42558c51f21b52aae3638aab0d892abe20c93b71f861152556c1a3194d2aae3478a010d1a2adc2fe8e7f14ad2a567928a748b9b173477c4a878a1e106453a4a6d8912359a51ac3ff07c127ee1bf93d6938b1a94775497f844a425a489c17720251f762ac935c8f8315642fd8eb91f251d763ae83588db3157c2ae85ba83ff244c77f8a3503fe1bcc54a817727e11b4e36c86d30cb642ba369cef90caa1b62334c37f06824b520ffceff146a19a455890a303fd19ee772822883ff07fc5578669156217dc8a54669952a244c77f8a3512fe27ec1b7866915661f041c389c503fe2abc30b86d3100a1f743b2817706b209542e4867b14d925fe3348ab31dfe28d43e0838912fe07fc5578617100a0b7c74b47c18cd22acc40293f28cd3244c3e086d30eca3bfc51a866925962a52334c6d31dfe28d435c90db27d63b944bf8aad0a4a156c5438a950d4a1224334868b20dd1b4e77f8a3505ba27ec3698e7515611b4e77f8a35214607fc369865b0fee2aac3618ab09d2f4f3c7808a8695573bfc51a82dd0f8339d44fd46d39dfe28d416e89fb155e17d48ad8aaa885717dc36141ff8fee3bfc51a8f4b152a07fc5558eed15624dfc4fd82dd06e21a3c82787651dfe28d49fb835883ff3d2c16590490bb617bc7738f7b081a07fc55886d31d2e10ac81d41ff9e961fdc3e085fb03fe1a347f750499e9618ac3fb8eff146a412455889130bf61a349f14f4b938a20143b28eff146a45ac5598623070e2a5483193f91e9529b655686a126ca29b29fcceff146a4fde0bb8912a7eb34fc0d38ca287830f0425e53f39e4a29b2775c61d1dd54fc6287841914d94fbe04b80348da70e0c36953ed87123be29f5c38520b627129f4c1cb013a073a9f3c69d0086010418c53e585be4f3a732c69d1cca177c8a440078096001a828c6b920a1411e0bc90470cce1432981c48902f21442828c17908324f743b187b1260641429f1c3730d854136302904c8f9b1ae43e652d1836e4b42499c3871265486690c872a933b1884311899ca7c305dc78253df8d46240a851c37312251b7636e86db0b9a428a9eec257266d4f6e2dd8650a7b3166c4c553d786820e6a9eac59b0b011e4e3528792a7a717ec8b353d18ebe1bc48278356a79f0d0477a53cd8a461b9255cc59b15714f2e20083e08c370b4c30d4fc78bfa197c32a8fc71f354f2683f90d4a4df103493746c1882e3fd229ac4610bee14d43f886c0a78f148c86d53c5826a0d2419845758d3215d29e1c49303111fa627e87e8a78343ac9dfc4a108954ef6015802f0311001e1168006a1e31c9c3a190f0a777023405e529d834e035494e8f631835)) (q (ReplayFast.packedGroup 6 0x12bc8ce8215170e07fc0718b010a2a497c57343178bbe15742eb855f22ee0c5c3268898913b2f84601919d0bbe15742eb855f113a229c3249416970f300c10a8be10dee01ac38c879725862c9c5749113204a2d6243acf6d047a08fc11c8bad10ea2e1a7b6cbc7047608dc5db8875172d2db610a8be1032e12bc5964819a192085492d8be11806467484a881916da12bc5934b6d842a036c01b8be10aba15840ff8b6d095e3d5c0268b229033432410a80db006e496c5f08c03233a42540cb88191ed9432610a925b17c2300c8ce90950abe47148e788a323864a545e1823f21922f9c74484df222e2cfa864c23f042a065c06d8037009a437437b87050e32432488a5295842a2f84601919d239e228c8e18197238a14c406d803724b642542998bc1047e4a549fb8be5009a1bdc03587190f2e435427c8b3d0982070c29453f7842a2f842af8e8909be445c59e5295842a065c5f08c03233a036c2af91fb252a3b645f2529582024a52451cbe1095e300a44cc8a3282e2262057c703015d4ece1298f3ca6ff2b648e88adea6bb0144a134f5587ee11a47aa84f6a65f068c95552f78342300256ec0e101b62b72956c15702922cfa5d1c04d00962e8a92dc15723ff05545e151bd84563c645c151ad83464cbc9734b0181c62c028bbc03900762c527c2cbfd23fe2faa600c1031ee92feea0e92f690eb12bc18b4215842a21d45bf4b9584a63b0a43acbe1172a21d45858bfb18112e56601854118112c1692d8c0c90eb12a4250887522ee3e142a78b05172a06fc60051778bce175c07b91769f07158c2b0804f012a3e0a7c2c4a1095221d402285e70bae158c2b084471616013c04a90b31f0700d43418685037606dc08b4d978abe46f47c24bfb837e03a433b855f1db203343b7942496db0ff49ae446b837e3022160c649237d08565f082c11b2e08545f08b6d17f611ac25781630abe3b642ae91ad0bae179c2ae8561078e111c07786770bbe1a147b392c697f7157c76c84091f0519f65fd919488d7157c76c94490d0619bc23584b90a8219f4a27852c9f730d8c0c2467d8d0a157c76c944903721a0c33b81bd016e011433e866f255a3d9c7dc52ad8abe3b6423593f71f072fec7c1446b8abe3b642359448a35b16d47c1d19517e611345f5446b8a8a12842f385d70aba158420383c7088e11ac077816b008a46b433b86851ecd2db65f08b6d0d06467433784b91f06101407b937f255942de0a390b6a6ff014c97bc6770d0a0cda97ac5df0bae4ff41cb864aa55b1a0c33784b902d601148d6d1ad01110afe04682bea35b0d1c8cc4f83880a03dc2a7816b26fe4674a198051016e01147da90e5027a2e52235c1bd08d52db65f0937f0abe3b6405b804502c62db40288105235a3ed25b6cbe10952157c76c86830cee13ac5b68b4312052f36a03887e96db12a42af8ed90d0619dc275840501ee151c2428f810a4d1c6e2a39434842b157c76c855d0ac22dc42268b7316f210148ce937f078e2b5c21192b70e0a1c6c5e684a916ea1d0c56b80d3006e011c05b8b6d16f636dc9568b6716ca0a6c11782151f0607cc5b491d116c52f3633b85df0d0619bc58984b921aa150c59984d117994a7e538941714dd46b693480f70cee1a0c25484e50a8e50ca8a5c14727651c4e3a38712972b2e540f74db78aba157c6db4f8387da4bd26dbc6471f052db61f78743008e1a0c33784f125ee12e45b491d116c608e49038b3306462db494f8b649b2f0b0447b48758d0615742b0866f22960f1a235c4d10a510b065f0943f08d62d2c43a8b7726fe2dcc06c8047094212bc5ba93f7162636dc0a98b7b0072064c5b5828104f62d9c6cb91ad058121d656b8f8d095e2dda235d43f17c211ac60184af10e9514e2db9451981a496c5fa487597c2300ca25887528a2177c33b94530a822f32a29cb2b03222baaa28d44b094219dc341855d0ac2139427581bd0a823c9c1e392ff289f19dca26c5df0dc5512e2af8ed890eb2f84601919d16ae12845ac80b7008a19dc34186850cfa15742b0866f16aa1134257944b078e51342758fb910ea2cc2a26c51517c2177c25080450cee1a0c0288fb5289a139409e86e325fd51365ad81bd0a51512e5f080450cee1a0c342867d0cde01cc04080851f722d6ca1bc541254d507e2618f7497f7177c2eb864897d308dc2c74b95808a1a0c2ae8561010a020c037807d02d62e541e3446b97c2157c76c943f08d62f846018541087a507a5e6c6e30a4d2e5609286830cde0f0c25c816324ae049a235cbe126fe2d6c5f48bf128962f34a1b8b2b00723004250843d27ee2fec603815320aa0a0413d851d172a2ed429882350c6e11aaa25c193286e2caa9fdc5df0aba175c2af85b527f6193a9bfc55d0ac210149bf543fa87e3022a24cbf1089a2fa2934c15d24d140962ae8561012e10f4812927aa88f014408693eea88b150c0dc944381ee51060b581eea87f2dfc0dc818506f217a43428362a87b41d4296543b81de07ba9fbc6830aba1584337840927ed50e66b38184a86f12bc600543582c606e47d95433836a07baa18d0b901514de62009378a85f19dc341805100aa13aa820c04f208150b614e82bea857059ca14c40b0a11509e0828f02a5ab041496a54258cee1a0c2968527038e13aaa11c2f123155086341866f0969507e82a851ca673) (ReplayFast.packedGroup 6 0x344065829308d2013c01f8f0301fa50743ca827700c2018c5a28ba916ba2e5c9ae8b2d0316206408d87170e024aca40ccb2d04ee2e5c17c919707222f3a0bdc005007a15742af81f30ace1bac0bd8a968f2b10346db446988d2067c8594469812a034423480ca8f0b0e9c1e74469862e09dc04a804f007e3c0ca0e806305261e1439584690e8e2d3c9598b4c8f0b03f43a2c061025511a618b829304f6507413b80630e561dac3a3874508d22e2c9598ba08e8b2e7c9598b8888d30d3c1c643d58e8a04aa18bc0e101c6412456e8baf012a476c5d94307847a08fc11c8795175900165f080050942300a10ac0db222641fc44c40678202068c902401587de3ce2002cbe118064674002840927f5001610a855f0ac6001411588a300ce2ff400a823d047208cc5d88ba704ee2064234822880cf228c002822b062e2f84601919d212a08542ef85e90aba175c2af85630ac20f5411c8067087a0f1c1fe878504520c8c43a91b304ee0c1c98f4875962a2e3c5c58b35171a14cc07f81a9283d1e165cd82771705019e00283d50466228c18b8be11806467410a8785174a14cc0334785842a228c00283d504720c5c115823d0f2a206403183230f0920668e38275282a2c523cac5e90bae2e149f991b28f0b157c2b1822905260854a0e8469162a2b645c58b3515f606a49dd867d9d1e47c2234c275209a4652033c46900ce018c58b8adb17062cdc0cb91b305e2432c39881dd03522e82234c06700c60c8c58b8adb170646cc17881970cf90f56451800500ce018c18b8be11806467410a91cf165a0f548d982f1060e2f3c0cc846915da19f6865926288d3228c596821518060c5c0028be1233a473c1ea91b3060e2f3c0cc855d0ac210f413b83c717360ff488883231f090f56031821517c22e0c8de8b97052608d41918bd9176e2d140d4941d23e22c24394929d0e222d749dd902515d900565fe8239172100165f08c03095e0014593821523da0c5c43a846917c2300c8ce8bef01c6425444e8b59002a40945744015800a08545f08c03233a42548f68b2717de038c18b887508d222745ac803917fa2f9c86e8733002a01140cb911703ba2cfc02890a3160606ac5eb4015800a2f84601919d212a08542af91c507aa2ba400a8e8909be12bc59f91172385005618b833907aa1e540028ae9042a2f84601919d17de038c84a846917ce00542118be11806467410a84af23da470c37b81971eba02ac00691ea802b08545f08c03233a47145f780e30aba15841e384af010a47b48e186f700d6065c88b889d1eba1dcc8f58b3f23f6003400a92270156130422c927087ab08545f08c03233a00145f780e3062e42542ae8561095e10f48f691c3078e02041fe8469113a42fc8fd400597c2300c8ce821507aa08540028533062e2f84601919d212a21d423481570aba158433e80390dee01ac7ae87190ee61e141e38081114e22748fd8819217e2b9a40ccbe5222a445c00a8b3d07a60c8ca06478597c2300c8ce82150a66108c21e8ae7032e42bc055467d842a00145f08c03233a12bc8e1446d8dee3d7444c4005862e2f84601919d212a21d42348819042a055c19c855d0ac2001421183c7095e021423687850f2a1bec2c78733098219f45688b0f1656489c9ff8b1103ba069458f467d88d2055c19c87950b1e021444e84c116be19f40cb8ae509862b4c9138aea8f0b300c5f0919d212a0c5c43a85610aba001421184af08da1e141e38085010211a410a8157204a497c05a802901162b7c01c889d0df6163c5aa8af70e1e130426192391662067c0a14adf82ae2c8c5888af3265e1e8c387478588d208540ab8be1233a229c59280390b1d11b65f0919d042a2c0492f91d6800b2f84601919d042a0f546018be1233a425418b881910ea0014234821502ae0ce456f8b1b0f2a2bbc37b806b1eba1e1444c846d095e2c8a236d19d095e2c94588846d089a18dc5798b2b163203ac97d4b1b97c24674257843d164a2c8c226925f15e52b7e6018be1233a425418b887508d208540ab80391ead22660c692728f2b00e401d803726fe2b42234cba3064646aa002c21502ae2f848ce80051132229c23487a30f29229e260821502ae2f848ce8be5009a130c5f88b3d02be489c5ab889d095e2c9244ec18b114d22665f0919d042a0f560688b0123ae025493d400582ae13dc3cf877d000a038c0708b0117ca2ebc1ea941d2815001627b87a51eaa00145f24875a8962f8240ccbe10abe3b6410a815717c2300c8ce91cf10322bb45b68bf301c642545f5804d006e1bec39981dd033e1bdc38c8317095e163c59684c11f0a44540af80fd028520665f5804d042a2f84601919d17e6038c8e78157212a12bc596803911310c5e5f08c03233a425410a855d0ac2496c43a8819062e2ff45f98aed239e038c257843d165a0f1c01c83fd17d6013444cc58f0dee3e1438c944722262d7218bcbe1180621d440c821524b6467484a855d0ac212bc18b8bc317822b7c58d853301c610f401c83c707fa2efc026858f0dee130c38c8b392226511c5a8431797c2300c8ce84af062e21d440c821524b6425444e8c0317c212bc8ce821511322fbc5938ae901c640945c386f7215247ea44ccc0317c212bc8ce821503a6226429991c315ce10f4812925f238247ec58088a7820247aa44ccc0317c2)))) (q (q (q (ReplayFast.packedGroup 6 0x16dc30b84651fea22142458f7d0f761ee47868e631f36197c799497392e601da569c6211de525ce7de88ab1063010c73e889b10f217ec788888a80ef01dc45645ff8086011434c85ff0af515662ac8f6480ef25cc03b80410086011403d8ad3115620c42458509096e221443c888b276e1bcc3fb900d113639f428e483195ba2b6403b8041008a01ec25d85090dd220c256ecad311562b64345869910621ba444288791136222c24493d295b712248a64ad9833e01d400d825b01923d4a4b9c041008a1dbc7e8866b0cf225cc29e84ba95a701dc020804500f61a543b786790d52142425d4acf9e9217448234a978bfa3f7251ac1ad1a61260634384bc92e70104022894b8cd619e425e48bf8d0e12ea453cd5b190234b23d4c7a90a19228e6108cdd031a3332449c08d01a650c49dd481980ba3b9a3cac5bd0aed1a4e020804509fa12da303c6930c0d1e0e16f834127cd1d06029804f0bde178c15b43b78d6248aa00bc567002e0eda39bc3fd274d0286065802d0056027c0508ec126660f7a38fc0ed07fe483c1ef446b854e480c2c68fba88d300dc02391ba86d718dc1fc8fe086d306c460d431781b24ac210cc2430659085e0d08149236901967af81da80b71264255868880af0db49b64019968e466402b801900b64154032854d017310dc28e4065803200141d986830bd2175c3378393072e0a248e884bc80af006402d805703e6019405c803f0d0617a434280611f06045c1c98fb883e70da4002406580ae006402d803f01a200141d985df0d061a1433784bb02d6152c0f78f8300ca09dc1ca8319163a4c442ae855f0b6a365c58480d917e5015e00c805b00ae175c2f38005076603440f98029016a11040b1851503de085c1cd82d303fe16dc2338bf4842f09ec235806483e7058c342866f00c2049c0328277072a0c5202bc01900b6015c03080b9872e01968ef8afd01b22eba02bd1d10032016c06885e900520e4c1cb85c48033046c33b868500ca046c10c8b4b0206006408d805b0052476c5bb401982362d2c02d803f01a2018457c80d701222d9c13b879516c6015c00c8055146a0ffc234831680af157413b800507661e545b78b4b00c22bd49f18e990392252c45f817712e50066002811b16e20e9c5bd805700c600f45b2940903e6006437587730e8248cc05c82168433016c08d8005076615742af821916e60dac9f7806100a6015457c80d716ce09dc3ca8b6f281222521b5c0050236016c10c8b7325de041c1b4c3b30cde0daa10cc11b01b2039457c8bfb16cd01965b980d901ca2be45b3941d066d018601f85630ac2410202dcaef00b60da403080dd01a62bf408d8b6701a208040b181ef037e2ed2030d19915de034c08d8061283a0e5c57c4061a3321c7c3ca8369062e28d408d806100ca018c0028737072e2dd45b2940916e20e9c26183d325261e0c00982188e6f466408d839716650c5e33b8683062e13aa38fcaef01ba037c08d8b7302f62eba1b4caef01be2fd402d80d108160da424292f523310da608d8b7e80b72bbc08d805b06d2153c2a18b7886d3037c5fa405b95de037c33b868300b613ac43a8bf480b72bbc08d800507661a0c33783690e3e206402d8737166520665ba854d17f1016e29880dd01a6046c0308065000a206457c8b6716e21e54a0e83a70986502402d83d2903300141d986830cde1cde2a684b48e3f2bbc06f811b16e61c7c2a08bf08e3f00141d9942086d3157c2b083e4862f0ffc8d3420382c607ba100d1f50009077e0b1921e82f70e5c8cc411b80ca034400280db01aa0c5c08d91d7159e1e54a0e8aed15b621d457283a70afe05ec569820315aa040c0d081df04020f4c88291ae840321d457280050766179c2618aeb15d2150c20584a52411077e08d80db02f62b4c03291d701aa2b3c18b941d15b61e54576887515ca15fc1018ad50342077c00283a7009e0344568820109862ba4205846884074bf45754201a5221d2a0bdc0db02360c5c8eb879515da0354567941d15b621d4572857f03be013c851817a83bf00142ae855f0086224c2b38ad882f7036c08d8ad5062e035456791d702f609d408d80db062e0354567941d15b62b6400291d70f2a2bb42b3887515ca15fc2ae855f15c606944c081c715d505ee56a941d15b61e5457685e90d0a2b841b48ae30abe0d3c51d857f10ea2b9208dc31701c6018400283b30bd21a142af866f007e09dc0bd8b0104f62e3c0278095283a2f2c7818ba501fa080c2b38bf30e6e08045ab836910324d7408d831b164a2f5438f82f9069e06943ac81df126a48840e38bc1221e4712100c277171e2c341008b24903305ec18b8bfb16011cde071817b062e09dc5c78b01283a2e940f9804f007e025478180fd04f6018403180d10e6e1cec38e811b223a2cf208dcbcb007e046a101c0e3062e09dc0bd8b8f160250745d281f3009e00fc04a8f0301fa09ec5e5806104061cdc39d871d10322cf408dd44726ba476459282f902352066030806301a24472101c1f300c6080a0bdc0d502f62c2a234c187233105ee0bd866f25de00141d9804f161a0dae34184bc82f7013c01f80951e060c5ca0e879504ee015c068868508d23cfc065829306d6206443a813b01fa00142af8b31166a2cdc59d91e703e60e9c8908a3b02f61d0243ac55f0ac2427240cc317012a) (ReplayFast.packedGroup 6 0xdc41a94805a4ea109487f45c18d8e1b142e086551e6d0f5616f831486d708f41b5400f845e43c438780bd001a003c1ea47a989a21d960de82628cc306a409845cd87fe4b721abc4cd0a4d0d560bb88050eca0d5433387a906ae19842e64b5784824cc25aad3e916592d4674792668b5f08842d78f7e969f1a5425d43db881a121a133c1411cc2089c317907b07b62cb40628266969b079c0f28088968b10741d84b3f962a0ec2400c037007600f401c8cf1183e10f4676448181e612021bec58110023f02107c60b04be0df48c4820f1cfe3c2259ec00d0006036481680be967706bc0a58afd24163aba59cc0e1042d1d160d681030e161c8c3a28c1a966f1a941e6861d0832122475e844e8037006c9ae4b3580363bb2598c01b2805263600d898c957f006c55f4125803604921dfc01b077d2cb600d90b49657006c991446f803611ba593c01b1ed10b8e00d82e2830f006c0c3476180361d82592c01b20112c8e00d90928923006c24842c980360b2258fc01b18612c7600d8fb49637006c7ac47d980361f6258cc01b1d492c5e00d8f0a962b006c7904b1180363aca587c01b1d5500d600d80348113006c04444218d7e0612052c0a508412c2635e9358960718c431682288cf7416c33d46978d2e39ba3d5c01b08161eaa580cf95036606ac6994afd829604aa448d26909162242428c16b10a111aea0e846a842f040c10b40178472005a3e0c6b30f81001e01d800695f71adc9ee40678316019a2bcc45b0af10c5e023831695f30574a194af782ba4a9a579c15d286d27262b189c894eb1a3c53a4aed8c424fb23c9c61d0f251e161f4878495d708b49594ae981aa4b9a573c6ab259d2b9606993ba95c70bac99d4ae18d3a406256fc69d201d0c5634e831486371a7418d4add836e45d256cc2d306f23d3250cc5e3271922c61c48f2288c7186423148ad87164e52455c68f2615229635b9336913f1034976489b807a4922213c5f9084d226600d840f04a23d6a448c1b5225d222e9098ecc90e31a7490e479b884a17d23afcdbf1c5606ac65f43538de21d7c16e91390b920d4a2b4c489098e41143c8879a82230cdc19781110ad121ae764805a90cf354c0d68cbc8cbf05e49ab9069206e197a431caab104d218665f8edd1aa9217e14c822f21e10c6634e831890bb057c90990c68fdb006c85a84ec8db7006c76d8f2c888f1124223840501da121232fc3890cbe199c3f686da90ab0b7c42a485b8b5e3b7a064cfb1019a0324242847f013e18ac96d4859803649ba42ac6b120e12146793850888db00dc236406781aa019a427c0d523590f3e3888781017e00441e7483b846a0a649594831874e0fa41dc430d84961a2418690cf0ada16fc923862712fd208e95091db096d207e06d80e318b1205e9b8852a8e9304ac3a4838c8fcb02d413f80988fb71ac427284eb028214b23cac08100fe16f23c1c32d20a60cc234fc6a1153917d606d88988b7300e401b8c1c8b3718643bd879108b6400a2bcc4150c32113a2bbcd07032e31320fbc02d0062062203dc3f3076901e6308826101620a2a03bc19923e501d601d9080803f063400f4045829a04b2021c46508b62862020c7650dce1bcc3fc85110b8e1b1a01fc60f050e0a340fb82108043006c0288f78803f00dc06d925280371e0c2fa8077007e007c010801b109d007e02180450af24c342bb401b807e007c03c80770bea3b941148041003500fe2fa8ee5007e01e403d869f0b710106716829f1bcd00862fa8ee50f2a22942cd889a8037006c03a8077019632a400f807900ee17d47728229003601d406580210082010c6488c8b18d20a6417c82f7193232841c88c9c8f2b00fc2db469f8086011403c807b0c161e52348c5ef088909562fb9300804300fc430825510ce01d4010807b0d22217434f885b1dca121442c83dd10be1d8e23083cd1c811a7e348885d007e218403b883b04aa219c03a801b00f64d1c0638823090a4b2442c46918d3e09544338fef0d211a7e12a86ab10cd1a4642d80771076095443380750036008403d93cd0196216477283dd10463efc42f45ff8d563d1a01fc03f06f20954348916b0bfe227a348d16b0fb61d8c01f825510e2095c16e869f04aa22c42fd869106da207c36187ef1d420d640bb88908fb7095403b916b10a91d8e12a916b10cd1a7e1c185f50d561b8c2ea85e523c9181e17383368beb095445642a18d3a452212ac8310f06218c1c1860f23ca097c435825506de205a12ac85110620e0c30791e504be21ac1c3860711361f6c2db85f50bca095499382b90f06218c31188730fca1a7c350876305422292418c831115521e60c88d6a90e70b7485847db90e600fe01f80430fb521ce41883831155214641880771d262142369c3870da520c643c883110e522162328e4c8da7095c36947fb870e41823ddcea11cc60e2436e47b982820cb2349c049229501de3fd87b900ee1a4c28b888b0f7622aa349c7fb0f7201dc349888515ba226c2ff8ad895bb1ee434988850ff601dc56e88ab22a62b6256ec7fb0f721a4c442868d1f92222a56cc5b70c2e1b0444547fb8f72010401f8043008a01e403d88731cfa145444d84b708863e3c2a185bf0ff639724b9c0491fb11ee603b89730f7222ac439887991161eee78988788f7325cc439807703fe1a5444584171f12)) (q (ReplayFast.packedGroup 6 0x2b520eac1d515693c6678c805a9d4f1af42af86a71d4e3c661818f189ec709445c840af815e3b427b0c92711b60dc44684f5f8d1e14d27a6c2871ea63d327adc02b04213d66679832c93fb2ae44fe8f558c662ae40ff8535253d3d4e2eb85e905193d360b38ecf21a2016a7a4c6bd02861aac8994f47a5a602d27a1c5db20553cde2ea93669d8318cc8c94cc59ffe3b02641ccc51905238e31988e3122211844704f2d88020f8a0eac1d503fd3c8e24b84429e43101c1e34cfb831633ea78cc1671fc53b0635e93290fc23adc76049fd8d1a1a3c4fe4f0b993a1c5a76fc2e90db529ce30b8a7287831a641e04ed586622cb41de89809c031a6488f4dcb8bb64cd259fcb3f00693406940927e99f739fc76a911285e70bcc67d8d0105ee372a677c15123d50bce67d82f505e633ba6e3c5f722c210aa55ccab9158522760a7889c88571a3c2154cfb9b8e33ec17c8e009d6700ac9c04c23807200f401b8c229a8b49fc0fc8ede8b470c7c34485e90b45305660a8eb299b70fac1f88d449907320c661814b19b5256675e8958982b038460a4eb3982a039406e8c3c956b4f644c245a385663c622cfc5a30b3e2ad2453c8a71d6526063398980927325a44a3837112713c2635587829e0702446ee4eeda3220c723f1c0e10fc51c2638487e2998b053c6624eab82924da40ed470981ca3aaa2b3c3f50ace1c220d3c08d034e3b448d0873099c333842528db49dbf158c3444edd81fe449267fc03b0ace0fd48c64cf380a6090c0444ceb99e633fc11c8cea99e708dc11f8cf29863367c0d08d3896032c046558dab034e350a275cc3109d5370e11f8dc29b37037c0718c40992b038c64a4d2b89fe0222641c151029e051c6954c7f97762ee434443b987e20ee2636c71d0e0e4a0a622c0e31be916962d285a1156902a66448c41011a02a25c8c04f17211e6e6b58c490f3637c25fec0530111229e4538bfd035606a4636433d82060cf261ccc391ca20fbc7204c3987f20fac72343138492093c1894c15982a036c0718c44982b30e406f8d9a9827304c63f80d31871304660a8c1119053af6232846112a9304606f80d91821320e61e80d31905305606d80e301aa3052759cd65191206b46994cc582aa05246624cb5809e039c0444c9581aa32d23f1d0150fc63252090c14f0242076a609c0db01aa304a4d5c40f0a1102a66208ce9015234ca4d2cd851b7206846a64153829e054a4d1c633134626ac4d24eab81ae320a752c43323953a2602a83fd011139fe0a781da90bf052442f4e2d81ae03746084de9a862499a6f3c0ff025d34be14e889282a7054c0a38d2e90bf06a442f4ddd817e1c2ca094cc78292055c6634dc99a3a33c46ab4015809a00526e1c3fb23c536de14e8c3a9ab703cc2434d31a1ea461c20584ba9a43040c59d40138026506a02ecf7b05960172005c14f2226227438e800b0eee0ed268bc1a123dd33c628484c119db1d2c84590d499bb10042698ccd82c21422654c03d1fe521fe261887e99431a0433a8330993b1c8c8f84c99872e09dc18a4c9189de0d1c4c64c8b8bd6176435d851d0942280a640c3f11ee120161f883a7100931de2eb85e708891c5622692ab0e2a1e12055c0df0dde1bec385870524ce11640554c7188422d62637c69d060a1a22634cc691bd208d46e44c69846e08ec6e14c5d9bba08bc6f54c3b83b63d8c05e4c3183861392610c147243247c260fd03500691f9e451819b0fcd307635684ea9803064c0ca8c1c914730ec4514bfd9a42356c0d38c76914f229c0d881a5035e31ba453c8a703460684638400f8536003a5fdc18d031630a251acbfb146a06846394bfb9ac228d464340a9a79202a25fcc14d21312fce7268c61084a38ea5f8cc9b089a37ca5f3cc19089a31525f2cc6b089a343a5f0c2370476371243cc87918912f661de803497af118430c8419089e3d0c89d4bd585fe13725e7cb171d692f2e0b480f710b1182e12d855d0c1617c25e1cfaf16450c0634e83009783122c27f84ba977f041c8444b35809e2cd25dbc14b01fe0bd408f4bb587ee30021e8c44d25521c541e84bb381d206fc98c83dc972b01542018b9496b32d641314bb1886603cc202816325424754044802d041a466a5d7c0f3080a49da5d6c1571ec12e9e1e3842304292e96076804f02da21622b7c1f51dae014c204856f273a2c5c9274ba1a26645a251ac1a314692e7e0c58d1a86ab105c1aa4b9b8c76254a5cbc5331b0905be0f2816e972303ac0444b6d99d2335c6148b6d1991278e30b89e2971f31746c681911a2d2e3607480eb07412e2e0288b8980a60cb25c3c053048e02225c2cd1b031636fa1aac17706de4c4c1aa4b83836e0e7a4e1d1011c9d26ae4e1845b13552446232845911e923c60ca8c6291c72444471845b11e1283e02480ff1fb1010e0218a0f08c2282a5bdcd6b1b0a18dc6ca4aaf879a2aba5bbc5dd0baa50623e9c1770fa52dce92a92570311142e28584170a1a23540ba894496e3265c1c5893491570dbc43947f18da207222e0c387115514de9f086f30fee1702177c5370fe21b1a15bd14f0f6105f6177817d06c909963178265044e3a6498d809d056d2dbe042901a96db063410b4b678202449a42fc85f24752d9601b80dd1e712d8e02492f307da3f5a5aec0e925f52d6642a918a8ba7156c1e685d286a7) (ReplayFast.packedGroup 6 0x435c34c83dd16dd119e21f80430f9e18cc23344958a463dfa233d0bf1dca1e5221fc0430f9e025c4a5853d23b60ad47b4927b092a128c85f8423085e10fc7de8ba704f609bc13b80430f9e46447b48a95012e49042788cc51e5a0ec42338ea713fa355c7238d1d190238fc0a48edc9d4f0b8c18d446799d237046998db91b6636bc0ff85a5028e119c44d4ba7a8a20e7c35e835d1d521b84344494b92963a9c0218f450a86141c2828b1b1ed9252e3e786331296102c879494b9eaa3f34753804324823b944a584071efa2e9a753c0430c6606e4291918f1f6a252c3e784070a1205b47534fb58a463d5602182b5217e1f3e02187cf038a3d527bcd05b04511f3e3e786331ef23b942de4f799f6a3de40218cfd24ca14f47b492411f761f845d34fbb9f9a1f3a7dac5291ef31f3c3198523231e0ad46dd907496df103c97447cf8f9e010c5b7852303092dbe749863300863da428e8b6f0edd3da60dc854510a11e76772840f1dc61e7245ccd39035237ba3e7c7cf0a46010c29e854524823b947aa88b8974f2c045d348b989e22c0445c4f55a0b6033a45cd34911711f3e7aa816d0a12101c3e7851d13023a527aac0431dca490456a8f8e8fc71a2424a87e29d4f3a9c1ce4f31832e3122176c2ed0069320670f81991a3931666dc88a398b2065c689476f9b7a31847268c811a31010e3b78523114614f42a1854500863d548598f309eab098c3198ee50b7a229c7728fcd174f2ad472d45bd881e16f412692ba9147010c3b785230a8a150c29e8ba7216607cc4a584a71146229c75e88c4987b18dc71b4ba780861dbc2a1853d0a8a110c80084070c660ef41e28c3d25d230047608c651b8234745d38d949ea3062c0cc8d769d53184413985f08e071c0c2fa4a03940637fa6d0cce116f63aa40c58da09e6312a42214af595ea4fc2716c0e11c591dbe3b7937096db2db47a88f30957306440c98c4c929735b44a586e28edf18cc8c780431ef2010c3198ee521fa3f34796876f1ed2463c54a82b51f7a108c2788fb5073a061c2038ab91a3a36546e08e471c7e053c080818b22492ae67608f55157207fc791868d08c229ba7dacf69037a0e5c56a8f959dca3e3a7b4d05b0d563da27c1c61105193da602186330ede2b548c78f69152a0ad435e86e30bc636ec368839f1efa101c6b684951f3e128c34491e116593de625484a51ada41d23b7c6ab0edd3d465b6818b1b63065c61b4d8f98ca34746e082151b291dbe0218d8f0ede18cc8c782b50dc636ec6d88ea784f60e826ddd3bf143136c62ef86bd02da1424203844b1ada1b4425184951f05363e56a8f7d037a0e4c7ff8f8e98bf05240aa8d3c963b355c69c86371a99280e6ed857f1be51f8e2ea93508e131f8c38442c78bc6175407b80ef058d0d9e17b8c20801f035c00742c79b62280a021c0430a7a128c1638b1c80870b1c02185230a8a141c2828367073e3e24462839d1ef2229a1b3c0430a8a0b1c62f4043858e18cc5b783671c52386c6c88e4d069e010a433c8671b213416741851c98bf36f470d818f1b21221645a8885117930c66708b7b0342269461886371aad2c7628e8f511cdd23060c7818b1a090b1e7da85050a8a230458e8263093212942558f9502ce18cc278827b1d4e3b8c98a8c5f058e229a62fc8b9156a36ec62f8d8e9f733e346b28d33035e36aa7dac8c1163a059c2848fff15aa098c7ca83911f1d317e0c68c5e963b3e54460852307220e540b385091ffe2a5456a849904f62c7496a8f8e963b07248c58105163a0a827cac63316de3e542a2853d1eda103c3ce4faf89563c627cecc4918ca18dc62c4f95918218cc5b78ad51ed212ac35e86ab1e313e3e82d8f089f1b3e346be81a91a4d3e360d28ff8952b01cc54a4f83a18e07227bfcee521f923061c188c0986730cc67c48c1918214f428e48c19efe1414283852311823e241638f829f13014458d4f8391820e5413d8f7f0a46229c60088c49eff18cc460839516de09ec6008f649efb15148724b6f8816150c5b785088f3b3b943ce83a09867347431b8d12966f068c65548c19efa15142a185050c663b941d0879d1ed922e645b8c33117622e459b88c09efb18cc15a84871dca43f47b64f79849e2e420d3c14918c2069c65e4f7184763cea7b6ce4d1bf618dc72d42c797220b1c74844878816121a7b4c6330abe157483194509ecb238c7264f499dca3c226d0ccf90c6e3472618cc311ad530be6d08d9d047630ba791cdb91a26062c6c24c01980236f275ecd191b7a062c6c84ea996f633840c58d129347238c4ac89a3008605cc1c28d7c9abb33e40c58d6a9a9306f41964ce19d52367a479c8f3094612542508c770d1123ce0f98f22801f052c00746918bba1a4220fc41f014d185630a861911e5333e0248d48987b40041e28ffc986722dc22d88b4984b30f46198c25031a333a619c18b032e30ca61ecd5d187a06446704db58bae179c2204db1894243aa5eccb1717b22cfa60fd17f02fa307a6d6c1931abd332e1718ebe92c745fc01a49599d7a256422d89629903065c4714b0383ea2c0a62bcc57112632c2617cce5187e36846da8d5f1b5a36c40a8804d1901309e1808d4498033e74668818d184d228e0b08f488fcf1f9c4518c01185e332a56ac08721f514ee55c81ff0bee14ec3634ad19f1a2b5c9ff8ad10316))) (q (q (ReplayFast.packedGroup 6 0x2dec2c88215032233847608cf1288203a466046f78e960f3c394406b809a1bdc03587690ee62b1a000c0590df60004377870f0efa02fc3c28cac98ab315434990bb195d111e223823d01c2013461186ef0dee1df43b48ac71c79343e2fa8f5d0e623f3a686cc53032e3432563c3a721be0f4a349cd0f032e31522dcc5b9009231046748dc11b3e36bc0a3874b047a037456340758292012467c8c491bfe37c43a580db032e0fd43948e3100ea1a4c1788dc504660c746ed4ceb81c20524211863321ea33ac6328d1d032e368a675c0e10292012431990f50862308c211823d19d636d46148d0d07ea1bdc3778f5d0e4604b400680ac9b6b0524024874b032e1ca495a8c5299d703840a4863321ea108c2188ceb1b4630a2675c23d01c205243a586930e460fd43978ed118a528d66758a350292368e0ed8c458e5e1cc43918f5d249604b2618cda1186630c40708c4498632c742608c311b6928d66938467146933ae6168885186d28d676985f4910b0524381c10300ca04b2243c7031da1028e60180a2834f13345f640a38c66368c0d38487091638b444284212882409c3ca906d0d5a1a647d78dbb097a435c866856b0302028c14548858c66368c0d3848728821e543568e3b0c66069c6d18487204e41b4a21848b1c5a33ac7aa44879cb2133c26481a71b4618cc51a86331b46069c207848721e6133c71d8ebd1109121e2438e5896df122c51a83a10d5a4ec2243c1a71b4618cc26484cf090e28d67b483a10d324362243c487099e069c6d18cc5110a12a4255844117e623a2442c4cd09a21324319888519d62dbc2964885946a2212243ce590c66069c7fc84c909a2133c2438e3b980a3eba243cceb090d38b60779440834f069c27f8f6d0c6643ca6cacab51cb9069e0d385011b4636546388fb31ed931c66628c71269136560d384d10a02368c6ca8fb31a0536560d384d11a063ed40d384d11b461d7c46241a79eda069c2808da31f6533066ab8cc1035a36520d3cf6d0a0213fc6d181a71c5a06141bb83a11d624d24462875f01da1f2458893209c5b069c6d18e2d095238ec72d8dbd1aa637ec6308d9107ea08f400f4e2d9d7a332446241a79b4618cc2678e2d201210847d79349034d40263198e2d198a069a801c10d21113ffe86a8de78e2e356e3918de6890f102c3198d5b090e4d2407681a69ff343848364ff59c52354c0d98cbc986330c47f9c4d11a052cb6596833083ab075429d41118d0e0442645c54b19153fbe35b933c8cc305243304fdd8bee18e210cc34704313f6635293169faf051c8954de7828e379a1e0c48d07813f5635590829fa3058ca1d4cc7829e331a581c24116051b6e5c586da9f7f00e480b446d81b611b21b5c0e506d53d7e02891f6916722dc46388bd1ebe22ca7b4cdbb0309368e7b48da307260c2425584a92316490c3198ee30396133c716844124be3d966628f649b473da41c98da29f7736cc3bf8dae9b4718cc7b484ff0916368c0b68fb51f7643641298ceb196a1dba7ddcda31eda3ed63198e2c9b473da41c98fb51b463b8c70081f309163da4319835d1eda436434c8c050d113ed631984ff21e6368e9a4819f1b453dfe2f085909b471f3c7148c611a3236f46fd8da31979069e3e781a69b47053c6d14f7d837a37f2667c04d199d11262ec85eb08913da631983a103ce3c640a0850109fe0cb45c38f6c9b933b046e44f559c9a107c4714f1988163bf607b84849dc7072426881cc9dbb19ac9a54ea7970e0ac271fc1f707bd2d466308d19197a354c5a8874a834f069c6de4e319a7242dc67c4e2d81da413a700c4cf09aa073a6e5c6731de936ee35f90428007000c8d74db78c22372c2244db19b621d2a6dac74b0e461cbc73f4db18e4a3d749a64dad8282073a6d1c08d1b6d30f671f8c3d1be135c664490bb18812cee68c8e091bf6354c7148d911ba6040417b8b3a98db037c63646758cee19d47544d039c9e438c6fe4ceb8d3244da672c5d50bba0ac2106c20d1c0132ce07180d5196533466758d0319ca063c6684d0399d606646d64ceb9a06368c0c58d70888336d478c85d90bd61102180c22b19d60c040fc4c799dfa18f2633cec90661305e6338c17032231e26a2c02b03f61712664cdbf1b2606846aa4cc59b7a31840c68d909903041c0c44573881e15cc2da4c13881e3b8a5fdcd5d1b3d2e9e06c80e5193528d66c88d53034236f2021c04321b5286606e80df1be915de2bb8da693fb3e2c4a5cbfb1b62335a3f1cc2d032e33223e7ce2d182516f60cd8199185112662a4847c834f069c6a94467829e0524664444787ea0fbc718443f946a364a20fcd911a32064463042e3860a1a1c2f185e50baa107c25084450762413c59a82e2883f178c2f285d50892286422383bd05c701b420f82e2860b01fc8708dba851f177c24b87e280871af4021843f020e119c1478097060a12a40b38107024e025c25282b5152a50ac7a38b0d1ada176c80592e088cf010c21f8107051e025c85f82b5060b148c0c1428fa89e1aac021843f09321af425586891e320a3c291846715be0612147c43f093212ac25481670d7a2b544d586e30baa17947ea828f060a351224ad3f51b4d119e21f9179008510fe02187cf24c218cc21f849508ce14f429444678c66010c21f84950f9e07cc23385bd0d4e422420786bd0062) (ReplayFast.packedGroup 6 0x5049d641e19f5a0a92090d2b721722b92065c2ab1d21028e006839507220c1c051827b02422e3402784ff0a020b24065809d0a3a3d92090c00d014609ec1ca830703c20484267852d0d7a3ebc28e876e824330443af89591b72393427884a51a26228c09082f11165078600680a304f60e5418384c1033e3ddc700830509a2147471d81e0860b00341ca8dac860313fc280925483c332f47218e4d089a2d42051c4ff001a078402780a31d22140416440a3801a0c1c1c8839503c22e3402784c1033e028c26884cf099a4bec28082c919e63d8c3688fcd0b2a0c0425284ab09521102180cdc90602366c5b640a3801a0e441ca81e1171a013c21186330a020b246798f6317221b4406593ad1f9a0c1404e84d50b2614ec25280a28a77363c760844992963e2a223cd1b032e318a180cdb91a9a207c4518eaa851f069471541e189fe003418381e1099e0a3c371827b27810a3e0f0852d099e13440068395033e072413d828f095212942248fae851f00341ca830704f6304426684cf09a2132421183910c66130464184470a764d2425184a11b76308c22580111f760a3c9a288f318aa18241f580010efe4c1c61883008a7716446b8444798223fdc2c888a317ca065c5f341e1801a0e541c88307088e073c8b184c1160236fc7278e2b1aaa32fc6598c5f0cc21c8c39781e108c225844b4896b214e119e2fb8f16888f00340b08f8887a317dc3eb9140860f1404006840b060e0e4407c8f58860f00340b0805108162c6a163c673065d028e26a8e3a801b003482a80a3001a0b1ca28840b094a18cc87a8b05000a15742af836d09e20f446068aef060e0fd429d8b47222e2cba1e8c63328a2102c87a84a1098213449bc847d08463c645dc8c0d16fe2cbc5f6814f088d0efe2ae855f0c663b049bd42c78c66028c00684a10cde175c2af857280eb0bdc6e2400d8146122c00680750c660e4c1df9441204e1e5483686ad07061474251944119161a240368e2d02d63ecc25082c70d22182476f43bf80ea103c006816b03ce2e1c1c987b885c7378414c829d19250a3e71b877f1c8108566f58d39184233e2104c3eb07a1030643c8cf8815b02b406081af036231d2060cc7d0366349a056ccab1a8606b46be400d818201d40518633001a128c2508209015a1ab43b940ad814618cc03a80c1001a128c25082090916103c87a84a509820a3c0cf80ac841342fc03f8285050215ec83640ad894636ec250809708460d740c4903318fe03f40868b2116922fdc5c08be301c246bc024814907e21c9439487691e720eec115856520d900360068ac7014502a6110832c801b028c250848b0946030403a86330ee61ab46dd800d089600443089344802317642f58444801b18cc03a80c1014612845b784a30ee61ab40a0848b1b7607dc0cf857d0846140425284c11ff228d42b287cf209e01b47bb80a905c6119c34987e3015a022c0068011157e4a4c1f48be2815b1a4c3f181310e4a3d743b480ad1062314a054c0a908ce1642060c0a3158e18cc03a80c1074243641408e7c8183085405180c100ea129431983bf074243649d886ad15c63d2c10484c10ace269466484cd1cc2268a2b3c959184a159a104c4a10896442473e8597088a082458b47738b6a18242b94215842a18cc03a80a301822b1c7fc84a10a02128c25286091cfa28d42b986ad0f3a2b8c97f820923c22cac91542158c6601d405184990c6614042528423146a08521dfc0a3094613442458c0b0ee5030603a80c10a020e842078253196a3b8a060c0a3094214040a08075081e129431981cb099a0e8486c93b104a63b8c9c38ae3174a022406083830a3a112c4bf83be946b128c2508ff9086a45ec59a494b973e364a442c3a707d20f4a2c8c59103b516e67988cf88b231cbc39887231eba164495b8c4518e91646614874b1859159e60a8d4d1b7222146c2451b884a30da10ac4d104290a3e04b842121ae060a10ac28f042a36fa171cce9188234cc6d88c88842b346c6318d0f1b2501d631982151e32085403a863308f9075629d8dc080eb07540cf80a30942122c25182150816129431990f50982108c7e6848521c2034417186ad028216e403a8c2d1aae351c5a487e30ace309c69a40758c66102c87a807485c708540518501094207547e6819f0982050420584a50c6643d42dc8dc90fc601d6675807483ab0854319847d0146122c25182151f9a3ed40ea8f69099e135435688611b290756051821508ae18cc20590f5094a128c28d8fb50a020db451a84d509a233740ea828f89a21d7a0eacfcd084618cc27881d51b7e16444a588b30bc20b8c1474a358c66085420580a308ae43d425284231f9a146c2508fb50f9e0db427884c1146a10fc266852d1ffa07560ea8d8e946b16e46158a3483ab07547604c31832e314a2dcc5b91a6530ae4a585b9185508560518215158f0e0c28e4773a18e0e8210acff30846028c2608b1d1a06133410a843d0ee6067c2528c330e9630e461e87250ed20ed41d38e411c8e18dc6f947738146085468184cf099238b467084a3094a3da461842159a062c740518f9d042a067c27f8501094a30cc3b98cf103721e160c88b7a8ee7067c2608b1d18661d2c391872f1f3a3f3c670421581463e7468184cd099e132458e8423094613fc2808fcd094212947b4844b1866)) (q (ReplayFast.packedGroup 6 0x11942d0868b15251446331865d0cca1442345c17706e629ec364868b139a4d8489f82dd140d1a2e1b993b70de61fdc31acf93157516862328aa68b0311cc988446586e611940d38a5f06e61a8c36f89ae88cb2a044de86a306e6421443987ff06e61bc47c989f522b62a62231c1e908ca0d2422fcb2726210b860448b1910b5089e0ff93c705c22a4c170822708be29845458a291e821d74541445f85c2117c1b98a5f034e2a0222fca25142e3bac51142e1844e067c170868b158a29f44578a4715962aa412cc3cd0c3a1a942ad8489083229b43d887af0f221f1c3cc8455089e118c2c084c5098e18d422f85a1240e2bec7f7870f04b202f2345c2e1044e16dc3f88a21147628cc1e685f7276e1ec43c887c70af24f542c08653142a28e42cc868b1f950b8617087cd14ee188451f8aa10fa74df453647cd85c2290c11382e114e626a43e98a6886fb0dbc1b681e920ba279a170c2270b6e29cc3e685f70d460dcc3e98a671f823bcc4018a9d0d1a1e441e6837d153215e42cc8fcd14a1089e1138a9305c22a423aec7ff1e1a4ed2170c2e114fe289452e86d386e6069a170c5f705c2288c7888a1685c317dc1b986d326be17dc4d38f111369089e0ff82e10eba26cc53e8a4715961abc9bb8227139e095c55486190d72106453687b10fba456c55e49b3948629e44d4cfc10ffe3c345368aa48ebb0b8456686a30eba287c31086d714621ffc455c4891e1a3daa3aec8ab14ee18843ae48ab8c2e1d7635186d70ffe3c3453c8a6d13ee22ac9af89be85c31d741708a4505c216dc3f8c3730bee29ec56d8aa685c30b843e6ca1d1f821ffc78693b7145d0b862db83730bee185c36987d30f9a3f043ff86f118ee0b823e6cc7713511d764f1875d13ba2884520868f0bee194c519475d93c607a49af83730eba12240bb804113662b6c2fb85b68ebb0dcc4fc8aa314d6270434782dd0bee29d412b87f50fde1d743c481710f9a3af4662918b0fe11f3628a8a53082a116c3e68429031a2df24d9c9e926c626ca4f1c9e3145e3bdc34789d893c7278c35189f326be26f24f9c37311561b4c2fb89f293c71a8c0bb87d31cd2278a592cb1b074127461ba837313a12c0e0bb85d10b8e143a56fd005164a2b7a361c6d1038a06fc4fe466796060c622e8c6c30fde3ca40bb850f0a1a1744333875c99630f342bc45cf8d1e194a288c5cf0a21120e2418f1c994f106477493b6993b1a3c54b4c8b891a4072642c245066d166e2fc859a8b9f1ae42e74a6d82ee29b2641c2d313f5320616589c50b02084c2cc8ce51ef531de357822726ed160e1e6858298e731cc0c7819319cd31ce66a81991ac523066ba88c11b49316672684a518b1317e8ec8b6a98ab18ac162901e98a7341c6d3818b1aed313e7d18d9e988f129472c4b85970a364a622c5b91b3d268e4d18e1a9873369c7a88d071863129470d4305a63a0c12616c29d053e37623c2cc330f0a3e72615ce291aa638246fd8d211b2130a65c58b2c984f034c84c4c25834642ea610ccc702a6338a609c2310476376a5fac2d327212fae4bd894906e224ea5f3c40324462e1a5f2c005076631da5f1c24b06592ee639b820d1d112e7e042807d09090bd66888e0505ea38525cbcb9f171a06bc63949c3972e3592305c60b04b643122d9c9c31b7d16c62d985b101110a3e1478dbe974b3ec432286411ab12e7e0d88b8c8c9b02440d8942c8bc73c6c18e45db8bb6178c3264b9181ca08ec7394b8d994e35ec0d68d4096df10245c34b6d981644a2556cb6d034a2ab25b6cd7b035631ea1edc0f90c8e0f6a5aacd65191206c46d54865834621925a8ce2b035235525a4c08d1bd12cc604b8c809657025c41142078682081c1ea4b2186e61b4a582c07f04212bd613b8398946b28d465b4ad19ca6354c2618e42958f42f473c4a35996214cc64248e389861bda057c0db015d1a4e4718692934736f40cc8d18933719ac966497f86de287a46cd40f13ba0dcc50448cf93ae233c491837111b1258604093ae92b31a74869494b81aa3772499c1591b85244664e872e919b503c46943b1880a0ffc1d848b386920d1c04448a3914625441c589a091470e244994895919a266c4d0487988ee11c4044425d84ba00d2432c0d51e0520c67878ef6903f176c2f1864e901717a43428b311e29201e03c8bd88faf004422593448f3b11dc07d477f9b26318c0c88d1a8ee702c45ec476f9a1235e40c88c4e8d9b0b4c15f85968d6b3b947c7909706591a4e48888e68c03180436646298c4e15cc9ed46098bbe175c9fd8648819303b406445eb8c52407a2cfcd51197636322cbc25b274218ac7534595881e102c326459387d60fc471745918b22367406e8c3e8b23038406d8c468af7336414c8cde8ae7103c20586508acf00141fa83e917d514ee0a084d5843e0cb2232c3470741075630181d488830094011804f00a2060c5688af5101500062268000860f1b9c403430596aa0cc2164c6b50d423fc47a042bf8c56030c82541d58896193a0d3cf0f1d161b12051c29d057d01aea038894801b003405182750aba157c319836d07220e549bd859f00d60754601406b800a00f431984c117322f245bf937b17ea08e40aa811b03fe119403581a718110756319855f182613c422b840b21ea43e42528fbd0aba157c1df886503a9028e1c180a28557) (ReplayFast.packedGroup 6 0x6ec19642cf81260d9c1678e9c86cf024c1d081e513522684319819f06cd1d9e301828b1b6e2dbc80946cd881a1b321b3c76f18950b3e1d081bd0126269c167839b134207a40f381e5033e1d9c14089af016a26a4634802b01360d9c447862727d608a4328808708fd26be04983a1134e06f402989a103ca26a48f086b11da926a695c81268bbb17747c349a781263a746a483a093430e840f4809303ce147430189a102821ac44448ca1065a074491585730d9a02824d0c3a103d2024c28e848b268e06fc0de89a1099e0d5c2508b4523c230a24d0c093074207a40f381e5268e06f477a8673015101d610a807519f10756328860503aa4944145400f9aa6378c7048dfb001e32f24cecb61031a2bc2137c0f104dd18e6245863892c7258c0c4486f9dfe21ba137c26f22891d763ae8bb883f707ec99f430581263bfc3588141039607dc18249978b164faa2f1c5e3048216b45a6497f847233fa1b3cb29178a2d041b38b9292271bec810416f8a0205ba3b7c76f19ee305c11d864d285a023461a47e98fd21472460c8c10df612ea460c4a1156d1e0e3588782915f4ae48be4895808e22521afc6bf06bd054e6638152912b0a747f0453593a225fc29a488f84e60a142f8488389ce015459144f59dea1a1c358814109ea13ba37dc66b0ce213a2001c0490e5e1ccc39180030df521be0fb81410d620c1209ed31d02821ac409e415382a630840a68cc28e97220c4378e4907ea38ca2bdc88f0af60a643a58d2c911f34a43a58cd8911b2f9c2c5879491070fdc441413da7d204f2444c6b11099220e1f883f91c7121be1f983fb1c6904f69de8b23027a0622426c14121223bd2405c0ed1d5916360e185210d623bfc19691990fb64d140fb858d07bd1fc61a383491d121f6a3f0cb5316d511ae196846b0fb502a624586b10fb6319c05484ba8b471ac41a38abf0fda177c2d147d797ca004476747b782820722054ced901523a223dac1f51a891d362998bb48daf07dc1ef83ff1db21f5c43a8be48ccb31cc4604639a3161294274459987ee163a29ac9d113cd13d639b898088a73c2c7eb4445895e1112137c26f22510f461e88d768827058c7f143d19572341a14dc62b26a907662938e1c83af3ce405ec72915f9024e749809313da024c50280930cca160405e81d713ea4edc3d887910dde106430c8461089e0f344ff41d78c5a1a9c5468f8113ea16dc9db86f30fee1ec42af85f72282166c89e836d13be27648bf817d179d02f64f2809385362a44332829b08261604540819f012645ac229409388320dd434786b30c3217dc53a846117ae453417787f51b8e0f4433181d903ae1e443bd823d0f6e114414b8093017a1c3c44190dc88a740c43f78f290f4e4ed40b88e9b1449104e5308a5b082645ac52e44138bee0dd434785d11dfe285a14dc6650dae0a6c209441b8a62147423e8e8c8827160477f8aa5276e1ec43c884130d4e3e042db93b70f6a1b9c3d8877b0f22106430c8461089e290c1e4836f0fc2244c2cc85c90c71104e37784190c32118422783cd15850a6e2c086650dae104c37790310fde3ca49db8ea10fea1dec3c883750d1e067c30c85f708c23f7429a863d05de166427984f5047a0764517888d11120a6c37d8a9d0e9a1f841e4845305760a74830429b85721f1c3c883cd138a106c229804b04261c3c05b829b0df60abc4264413a0621fbc79493b70fea0dd434784130ddf45ac2db44138ef61e442c0819f0c3217dc2308fdd0a6a18f4177859907f613d411e81d9111e2234444880b0dde1c2c20d8a9d0c5a1a9c2cd87e114a20f2422784131d69106e3e38791079a27142278453083648d236bca790dae40c43f78f2906ea1a3c5338b0314391b5e81887ef1e52299c78391a48ccb199436b89e113de27c477f89d306e6069c4f546d78cca1b5c4f38a091f821ffc78693b713ed1b5e33289e50dae20c44fa46d7940e19963328a910cca40c43f78e631d423bfc36b8f4115124d7c3f846d7a0621fbc7948a2b14c64ed454246cd85960e840f286cc8ccb1b5c3328a791f821ffc78693b715491fee3b385b68daf2b34332c6650d4640c43f78e631f823d0436b862314e24d7c4d74665a0621fbc7948a7b276e2a9a183c387060e4ea230dc25f06f2199473392790c351fc651387fb13711f7692f8c008fa722541ba8373132d1f366f28e0b197e003c6aa407580ea37aa3aec08317160cb4633824100f23b5209dc1f71716062409d8b2c8dbf18445b6828c875f0ebc1f246c980660f82345c68f13d919761e6865c8ccb0de49b645af8c3a0f343c887c708aa3ae44e245819dfe089a0fec1fd044609d474f82ae8ab3281c3478acc8a234d248bc8cc488cb106420b8a0a8593156c164422783fe4544113435b82ee105c1ad86570a21118e6d38c4d031a35da1becc611c36067468c4227844e45ac11381ff06fa117e9d282cb0c56118c1a480730d990df60ff82271f5611941be8a471462320c51484890d46268450f866508be28ec1e685590f621e443e3865c8ab328a49db8a1e88bf276c313845f0b02284a22fcf9b08be28dc169937488bf1ebc35785af0c4e21bc2ac82db278a117a332c4890d46415a1bec465159a07fc5528a9127321a8c3e989b106fa1b7a232c22708ca29145178a27133a2a1c50e465d938a168614f904488cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9460a8c450b1a31641dc87790ee21d3c39182bd088e15ea008c09300f204ec042804f01ce00420a9c001039504ee00081ce80f3024c000813b00f2027405c413b827627f4000918b039504ee00080930276025c05cc1410d623bfc05c413b80023c7c04940798126000403c40b9a77a220a03cceff027a1eda00ac233002901861c989fc802313fc45940019d260214049852100c213740dc800101420e4477f93bd03ee0d241a386b1038a070c9a4851d0846184405c80110862163409d8079051639f40c485ed01fa054c5b98ead03f5054e2459349188a01643e784c1033e01b44b085a30946054c0ea87e3235e1cac39287290e7a1da40f98ac9032e005c63241f39a2a347490b8cf483ab36646e0823519fd04ee049848b0a42021468f82d901f700342db40118c22122c9de80fb16e60f0c27f869100223f9468f828a81731e745b985ad08e20752000ce93012602140308eff265600941a483470d621374290800105862c6c3d983d903f5000603081b9073e0a04142809701263bfc0fb932b004a1fb40e281c3010a13742908525033e4cac089802506920d1c35884c101720d5c27f88b301a203cc059851d03e637ec68c8cbd1b7a30146e98e4d1c86125c01c814f046a164c00040b980b24cac249809703ee1f6c41191070e120f142ba81ff02a64cac07e84c11d1a106c21e84230166200409d874b16e60f642db8b1d19c225cc29985a51cad00fe751803e80c3024c042806102d20e5c1c981e7017206fc1b5828725b2024c24581e7010a0d1c1c98397037e05a477f85210a4a0f4416784ff0fe21f6c5a7837b161e0ffc3c289d6859f0f4477f808511662c447cc82cf1d46214c1b9883e86d7024c245808500c205a41cb839303ce02e457181bf1dfe1484292819f0b520dac03984ff0fe21f6c5a78bc107ae1474339869923c213b418e8d4500690dae1a3839702d213044599255162201548ea91db24fa0abc1b38fbd10da0b8c4298841108a1b4c42b40b9868e14842928fe909163b24017802924ae13b427f87f10fb62e541ec8d011d7617141434061812605040428347069207241b58061070618041cf4061828207249c385210b7a018430882d310f23b9c98886d109e9018624585210282072457189fd1d7a1b0c05c8cb500c20b0c81f84ff0502178a1b5ce93012602141a48ec909da3fa4018848b028207241a385210a4a0dac88387db09fe129465a8cc486d7024c04283491fd200a4245814103924e1c1a386b10a42149435686cb0a3a129425884af0fb6202c3eb86d105860daa365ccc5196a13fc3ed81ff10163a321b5cfe9005200c4764848b0d62147425284b1095e1f6c63f880b0fae1b4414985b728a2338458e8c3d157e0524024803d181e0dac5fb46ad85a618143288f7b25c519b68b6851c8c030b0c36887e68bc716f473e825b13fa3af48b6866d225218bc2da8da10b6d16f628e87dc8b1b34346d744eb9c1a347417b8dd688d711ac9cd8d6488d7063c0cd8c36878b194432784030c4e0f7a1dbd2510ca10c1657e8e8f06d10c0697780a084fb4dec9658d9682df3d440c98d64814315dc2de8c41033a33a2042c0850142024c0b781e503ce0504358832d109a13fc679416f810a0c12054c18f19ad021604980a1268e02a4168827d072a050419682431dea1a1c33982eb17161484042816f09d502160a08ca123321ac429081271f5e0214235858d039102a6050809302820cb41218ef50ce62e2c2909347073a07940f380a916990b661e28699097504ee6e88e3712fe3942051c2f71a6902861cd838301260e841db80a105b2028c0f381e50bc5028677f83a1014206d41db81e703d2024c28e86b102760cb4426807904820c02050c3a10146024c1db82d903ce079405085e382821ac477a884d065a1ac49158981131a22343ae40a1876e45c41d081e703ca024c05086b1109a14ec69540a18126050404983a103d20edc0f381d10a3a18443588ca1065a028491545a99a3236440c98e1a89d70224054c4ff01510ede1d081bd0372024c16c81e703ca07a49a38ef517160cb457182e90ce602a41ab84ff169a0904403851d16750d9e2f18df485b3024c45783a085af26745c040a38126050405141fb891613fc275866b21da2f041e1851c814716a404980a306ce0b5c16c81fb03ca0e5436786fb131a3b720fdc5a903f621bc049437b80aa079c0f28b0f169a0ffc32843678146024c7cb85a90742079c0fd839b06f64ee42458fbd06ce1b2c30082470f71028e0fd80930d5a45e41db80550802028c0b78b18814707ec1d086ad076e0e6c7cb805508022d343669279045606dc319819f0a3a37ec65e8c61014638a2366c05508022d34301885b06f238fa1dbc0930b520eda356c5a91112024a1b3c48b09d21ab41b346cb82de13fc5b945a983f606e416983a089eb189c0eac5dd03a90d9e24588c1122507ee169809303f616a427a8093074207ec1cd81e903ce0794365848b06ce22bc3008b8716de2f02300c651268611fc2028b4e8bc737cc64d8df10e2a35aa2d4cdcb0c0113d67de81fa86cf1ee404942cf85c603020fdc3a103ca07a404989a1059e06fc1b385e324be26a430281fb0d9a3bd427a86730b523c6a2f1c603009e079c0f286cd0da21d9c0fd8ef50ce6178a366cf7b0d9a3b9a1b3c3a1059e) (ReplayFast.packedGroup 6 0x310c053411b8036129400d85d70236177c34283e504ee500418d864904fa006c2ef85d702360f94a0086490a7a152c12786770abe10449f782c30f6510462c6841087cb006c08d854b0bae0e8c2f491cc8237006c252827b0036152c1d0801b02360de41f293ef02da177c2eb910b0cee14f429885e90abe0d1c3d982b3196a140c0c285810823465460343e5803614f42a585310a2a497c5978b7916b6019c583411b8bbe15742eb855f0c9e16d2053c55d0abe16d48df401b8bd2046c20883e50b26080400d81b51cf2061200dd18b003619dc2f385e90d0a029c1a085eb283a0cba208c11b0d0a164c1f28411231632642f544118b26046c2ef86850bd64c4464c839704ee09f21f2c11b0a821a0c33b84e90402058c00283b30bbe15742af8561262216d42f58b1b07ca10422c9c11b072a17aa08dc5550b2617b408d82011ea64fe48e886010b8b3bfc8ee45ad96fe066c5774593823617b4100919923a24fe208dc5ed04022c342d685930036462c04a82f10bd609dc7af832316fe2ffc5cc8bab0236055c0034593a33217b41008b0d0bbe175c2c98649237e16f65bf8bd1031e2d7a2c9c5ed040217ac2e282f10aba158c13b8593003217a42d6855f0b6a1ce42de42c18bbe175c16045ed8b5a14c42aa85ed040217ac13a83910b46183c99c8c112332056c91384c109be16ec002803d17fe2e645f48bc88c1f17b410085eb072215548cc86018bce17a400d80a701d647f40e380cc8bd7177c2ae85d70abe17aa2f6c5df0aba175c2af827b0bd7193c2da94528bcb179411f8233173917965e38231175101ae00283b30aba157ca02806a8bc7501448a45bb8b7650745d145c5a3a217a42eb91b101e20a222decb99000e2eaa2c9d2ad0b25168e2d191ff16e916ee026804715fd16b600283f107e62fba2d2c4c30e29168e0ac815716d1164e5ba814d1665163662f91d91696064c589457b96a61f8456b81951695089e2988521044d106e007844b20b90bf634e841b1f420bf488745759d960f5419686af26a514460c290bd1d0913d61a083d486d7177c2eb81b9072a3c9c813836a88e3056c02885e716321114238851c8787177c2eb83c28927177c2eb84930c9513be03980710db112ce5bf8b2f032e09ec5774493a7fa193a18cc2df1d960c64196447797c2478a235d25921ce440a231ce230a66389218cc6af26620c621e1c4d10785112e1bf800e888f2c5425c44458a3a1844222441b9d8a3e821e8cc1318b90f165aa81ab034a31f21e1c59519990ee68e38ad716d60674589437b990a0cc21b5c6d90c95003e77f800e86bb03dc7564349865a460c1144337a3163f5216ac9c31b1505be0bb894e8153314c0b780a919d10b3e6d58d0b031635f20a9c8d902a61f4a15ec43708f907e621b903a83e71944886864e83ab451c76641cf86ea0dcc49a4153870e228c1ba8b708277193c32886270b75026638c8bb680c301fc04191a8801f00040c2800f00c20e5c1c880110002003c0308391072e093c04c81531dca03c4161827704fe0b4c8f4915f00020614668851d1cfa10f421b85b50276229c010881709a2137c208413b8b6a19940008ab50275054e8c58fe9005e04240a9410f8ee61472030c061001e03d457b8001204e3e5404c40e7821e253a030c061000206144fe839d04f6003a030c00f23160b0c1668f490131003e000818501ce003c0e7806101ce000440b86b101323cdc37141cf801e3fa4084802f2316000404c8153868e205c358867b066d00462358462801f039c0008185039e004428e841f02a601f403f800101ce073c008851d013206148c58127005e07540748ee510ce3de400741d58002061466241538002039c0e780110a3a06140ea841e8023026400080e703e601fc15e801101ee07e477287951f9a054a15ec4770bd507ce04c80010022409c0f941f9a1d607e20a9c15303f31b8c354852882a718442f286e108960a2c9b784ad093607e40a9401181ce0044000818513f907ee58a82d880230264073800103aa01fc03e8b1f024e00bc24781090a522c2425884b30d3200420ead18b0132000410186b4839f0e0c01f90270745043e0bb897881cf3a4c0738001030a073c0fd839303aa073c0fd83930502039c000818501663af40008099021e0e4c1b6843d086e10bc73e82bd0c62026400086e126de184c0c280e71dca16d46d091e9068e0b3c45384d109be104401042cf929a25dc4c7892f12ca260c12b84190f810af633a86e283f7026400083a1204e03bc0f9caf71f29075628e8ebc839f00041cd839f031303bc9c440e7a31602640738fe91dca00bc084905b048a1aac19b41538d525134584410fa1ee14a2073c0011fa20e8204cc0010a59024e0a1802f021e4562008c2111b6d000600881e70001021660f817f0069000604281690002024c0a086b1068e122c915898d09d101e682a860f25ca0262008c093010a000403c80e709fa004209dc9d718a5039e0b6824f02821ac477f81cb039e4fa4075898d278613ba008c093028201e400885110276013c042807902da000404980e7012a054c5c1835d1d2a4ef424886b11921004609d80790002021404984a502a600440b68347166a2e0c00684a1009e13fc45985b701861ac491584a3091613040cf82d50ca218142f086290b0a427c4e485651e36)) (q (ReplayFast.packedGroup 6 0x249c77f8411a622315431388e91216231447b88db119624742fe855b20a10e8e00e80571dfe0b2e49493df1216240c1c588f709121ec482b87c706663204165891d0bba44b21c5c8e912163e9c48140578a62015c2c085210aa902168bf808485fb3c4c4a340578822007417e8057132618147738eff13220d6e4ad89791262253c2fe835a85fb0bf402b860526223b9c31383a3154a29e4561838b09050e8e1c583a314a2292c52a848382ea120c3d343a38bfa0e8c20a831b0d3e2a744de906b0ab6200c8568eff145d0e2e30d838a8747299c1d18175193a1a6c4f243a394ce29bc0ba868d152d0c6e0ba8a970cb2195482b42fd8aaa0c6c1b6931105a61eb42f086270ca20e8c17e8eff11b10bf6002830b05f90c6e5538acd14b20c6c0ba8c9d0de6281c3fb913f0c690e2e1c4838b133d10462978554803b16dc20884ef00391046285801d092624ac30b87e90821142e00e84ef0926242c249841689df148c2aa449389260072259d18906ee05fc4b1401d803a16da23ac9251e2623d200ec01d124e242c46284170aaa147c47488f71206116c7d387b10f2215e481483cd11964eac48e441791d2046c494431b82ea1e9c28784171499007600e8aa50aaa0c6c4c8817509de06145b08475059d0c6e2aa831b1321110677f818486373bfc220401d800a155400e831b0a3e25e427781850966142c1e28fb924be0b5c5ac82ce8a171fcc51744b3830a12cc519863b1b0913be35f84751f4219cc74a44b394a6116c5354475800a2d642a4431b8aaa3bfc0c2831b12f111060c2831b859e098c2a4401d8bee0074788811b08ce05d44aa401d8aaa007428f8474803b17dc18d8441003a06140548f2306da45043f78f290966196424485d1141a116c50b44b3a70a142a00ec01d09de256c0ba84b30fde3ca48d287a7149112ce53a89de888311044c981751ace156489d87ef1e5246942598a4e8637155413184750aba061418d8fb912b50c6e2fb85310a360c6c6dc8e4b1c6e35346c2818d07e639c497b451b82ea229c4d28d7f24be146a2aec2630bee0074277854912ae24dc2e789548a932c047dc850d820e4e3a277cee5082e13bc8b2850e89df1ec437987910fee44ec53a868b13ca32c44ff401d803a0ddc288918888eb3bfc220c4e9088223641b98475142913a60ba8b9a8967105c7e4850f02ea25c223ac4750d362aea249c53108e31fa42c044418bee45043f78f290a1e143420b86590ba22852208c90d11d61b0448243e5917622d4463811b11910f0e49588ed121e234c46f88cd0c7632720f0c00501d607821dfc37f20cd0ee66d0836b815209ec4fe433391b60e1c465431b92b6116c4b34315862a2ab46b081b1190d0c565568da8859f27f4167925f07890c1e4b4845b12b90b1630b862111e90b063118306857f05c45cb427d8a8e3bf213ac18d1849081e0698b4884030b1415f418781c2217a088c679022105ee1bf820682373bec7e38f32822f308c61740ab808e02aa087ca011785029e06a8c3a8013002459e406b829a2d8a00dc23716cd00661788932800b300c002806f003201b43418677021e152c03990e514024a2c053844b001e46245e88bdd10da0d3c5af4019800a006400d806a821f0014a1784ef00aa014c028855f17fe2d1ca03887f17d901ae02a80510cee1a0c5008a951686221a00dc0a7000a008c00d91db00d5029e40d800480d70064002806f00da01c403985e90d0a112c2bd836316e5006e00c800509de0b04225801b094a0c6c1cf401ba33e07fa00cc00509de015402980510cee1a0c2af80191402006c2a48b431799006e002804f00aa00643418677140214c42aa84a50a2a2c2c8ea94490882160440a4019800a13bc02a805300e614f429f86090032514400d806b181a2f4413b85ad2329006e29f800509de14f403986090032514402a805304ea01aa00cd42f09de0154028855d0abe220444b88a1282e3e12002cc09014e001407a8af302f5001619985d70cde39bc00c80a70236006c08b800504fa09dc1df85b708e24662002c019022e029c08d91d1000a0ecc2ae83bf05a6178a00cc117021e21d42b380a70b76046c00d84a50666001401e85e90d0a003c1788187062a168c13b857b177a0b0c9f185e506c6477400c91e2830f046c8e8833327f22c342de410f822e0b0419985d70cde39bc08d8333021e16f208dc11b014e0ccc342836b030e3afc88c4187814e046c10080f9030d0dae00d86830cde0b4c698411b8036029c199811b06371a1400783b904ee0c6a199c0a70036112c08b827504fb00141d9855d280a245a0c3c40b030d046e16081178abe157405382d30b69029e08b80a70bd2175c8e9839a822f006c225827d0aba157c2da849327ad043e00d8b0d17ca1472053c0a702364722053c0a704020ccc0b591a300361a0c34285631ea603bc579928b022e043a053c3330402468c00d85df0d061a142eb844b07ca16541e1836b022e09f436c824d014d0f962ae855f0b6a09f2199c39f0237046c00d844b04fb177c2eb864b237d046e100840f0db2091c00d855f0aba16d41e192470665029e00d85e90bae158c087828a8037006c29f8c088037006c252811b0bbe006c2a585d7014e5004324827d077246fa13ed4010a96177c2eb8649096646fa053c11b0bbe006c2a585d72216) (ReplayFast.packedGroup 6 0x37dc6fd853d8a7a37f20c5ccf9084e367c071845700fa37ec29884f107ee15540c58d6b24c2046c64d80551be62fc4471418b99f203fc071807d031648122a9c3f71ee9145e1858eec8997021c11583dd074a32a2255c4512655109e6fd83218a8237f2186c107036e421a0e0c32324ba37bc6ed8c9b055e0a7c46541439a72070c6fe407d80fa22e209cc3f707d60fc46fb8df31be21334800407d9bfa132c6fb85171ad601f42998df525fa050a03ec19f099637dc03e84c109be37cc2d18cf9007207041f6804d095604e42c741c181b6035462492a5193504e60cf807d09b2145c6b58553177607046f583d1047e2f846ff88710272109a0e0c07d09c2136426f8bbb06460c846f78ddb035608b41198c9b1b8a37fc18680810381168e5dd851a8b43040490a4143993606ac6f7407d833e154c0a1807d1bde06940d58d6b0382326a2a9c10d1ad6145e0d28dee899737bc0d28d6b248237f2255cbbb02ae05540a4814f1bee37ac69c8cf904c60c9c19084ab09960bf228acbb7050237b2240c0ff066a0bdc975447b84a62c3a23cc1ed03d60222239c08d008e036c01b80ab0e6911c60d5829d014d0f3e3178ed8874706cc33e923c84ff046c2a9426f84fe09ba00ec5410a7a00721b5c0511f510d6e352835a85bf2b9c355907526ee0b7c1a082630ccd0d7e1c483710f760d4c3f787ff1ced0d6e1e6855b0d72122420c87df249a1bfc3c685a10b850d562fb86528027052c910829f0ea61c8c380801315f90cce62881951af90c06180829b0c0a00040de82d3200e0cc61a08574862b0d0400043018906106a167c2e31bdd0976130825c851f036422683ce82df14f408d413d851e364a09ac2391b99046e28b801c81db05d40b740a5860202a200ec01d014a14fc86d40a5814a046c55240a5803a03b423c847b0a7e04d408d890b003a03b4052811b0a7e04f4553897906d628bc1c481731af504f623c847b0662061209ac8b327a23e5c9a781351631029600e80ed08e6046c29880a50b0204f2052c473014a04f647e890f11de1a8c1aa87ff26c902964bc853f08e611e423d88b3154e029409e8a8114ce28bc351837307122bb48c28173156504f674c89791f8a0c52052c18519fa0e8405286410c8a0d7c1ce40ed8a2a04f400e80ed059e0004245853f0d62139431c83ff090227f405082d786f20612167c01d0a7e03b424587e90d62135c272842107fe120416b40ed8a2a03b409ec11b121503b62988581023625e400e93410a62160429f80ed1816332428d814313fa00a485540ed81da41e443040ed81da3f4a08dc2cf124e145400e853f1dfe046c09e811b1dfe0b3c00e892906b611ec23c93df11ee240c2449057066622cc9d2411b9dfe0b3c00e853f074611c408d847b08f21ac44598f2b02722c921d1c471118a4f7c1d14471830a232446f81791b250b3e28a853108e23bfc167801d0a7e06146c9859382ea05dc4a84005800a190a0eac00503a90d7e002835e84df00141374413800a104a2c6c0050dbd15ee002886a8af3001456f456f800a2e922b3c00518dd158e00289588ac300147d7455f800a3aa22aec00518e115660028ba08a9300142b7451b800a2d62285c00525c113be002888a89d3001442e44d7800a2152256c0050fc9126e0028890892f001436d4493800a4e72064c00501910c36002830c80b7001402d4475800a20e2233c0051e5d119600285ca854b00141524451800a435a21cc00522e510a60029132884f00147664417800a448a208c00521d10a8600282a08623001418843e5800a125a1e9c005211d0f0e00284388773001476d43b7800a135a1c5c0051d890c6e00285f085fb001434442cf8a2a14c4238801d0a7e115c77f8185076e0b3c1c5817705fa2512167c1751ac20b3c5088465143a17f428786210f621e243c8842908a2066c0d5831a876f007429f8eff09d20e2e0c28d9286d711ec23c833185ce22cc35883a1065e0cc409c8cf2803b145400e4307879a4e4a09ec13d26590b3e0ba903c85970e9c1e94067a7ca000200ec01d05960b3c1b585550a46061425783b322d616dc29888f70c3223a422d83071a2636e40338d8486d70074256849b059600147434307882a109c22d87870f161142165c2cf003a12bc1b582cb076e155208dc3070716242c08d817911a90ede29083b70772104449343b9924e242c08d841711cd0ede1df83c285970dac167892905960d6a1d1c8b111b50dae00e82cf06d50e2e1f288c28237046c23a436b800a12b424d908f12520edc1add3df0b6e0d543ff8f3286ab3c341c54307924e0c1c484847511cd0c1e233890a859f0c1c00e849b059e00042918e64859f0c1c00e8355000a0614256849b095e1af48b586ab20b61a2437182e9059e16dc49889fd06d60ee492f8bfb0812161c1714355800a0074256849b1d0e0c1e2aa83a3003a124c2778307090612bc62a82d3073e0efc1b6850b06b625ec4ae894112a2228c1aa4307890612bc79180a913260db4241830712ce069c4bc450b92be26544be88d9128613a464e44ef8926007425784ee860f0c1c4c744ef86f202a2249c48308810ede1db9310890714c42908580876f0b4c56c8627076d0e8e77f801d033e061425782ce86ef0ddc570405782ea4c94518401d80ae45ac00e40578aaa015c00e83a30a42))) (q (q (ReplayFast.packedGroup 6 0x2eec278816b002601d422b80f701122ff46ed82af053e211c4218745026614e426784c90e2e2e2c2768eff0ac61cac3de833905b621b4000883d0e8e1d441a790d515d60bea03ac19f1bfa06e40df8013000601d402a8b4c80eb37f40df8df5174e109c69c81b91936067c6f98367067a0fac37b85c28027102c203840106cd00266ed82af053e210a001c0031ad6157c2e240038006367c2138d39020601d4115819f1a72052c93540038026000c004800b886e37ea004c009193603540098003031607fc6fa8423045614cc6fd8df7087a37c41f884a5001633e2004c013000601fc00486d080ff10bc6fd4009801201d419c80871776104420b862f0f720f8a035c095085a202c23292e28027000c211817100ea067c62480131b3e313c0aa84868027172c624800900ea08ac0cf8c9b00d6367c2138d390296040c00984690179004e0098df507e20fdc6f88df7200213346fe406b9936016462480030846002403a822b010601fc0cf818b02aa09d48db846d08ba37d4756860310b63b646f883f507e637fc6fb889f1bf9000e004807500fe021c0cf818b00d6326c0eb847f1b3e05540b8822b00fe021c6fa81390006367c6248c4f08e5000e6cf80b5005a0f7426080031a72137c6fe400381aa055408191af00061ca489a83351bda0a046e241d780d6326c02c800900ea08ac041807f010e067c0c584271a72052c08181d7189202d4016903b1bea2e9c09c83dd098204b439492b1066a37c46e2824d1771075e03a827d01a600dc03a84271a72052c115819f03ae04e61f883f71be237dc2508dfa80d701ac2e58d9e80d700240c585cd1bea497c624822b1bfa071c69c8139252d002603a8087033e062c6f982150b7235ac0048d9f084e34e408185d10e521c440358c491bfa06fc64d92ab207637d2035cdfd006e01d46f980091b3e16e46b584271a72040c2e887290e220854115819f037e326c06992ab00d637d48dc8df68ba3109c69c819f15f900262dc8df3009a01d4115819f02aa00246248fa3006e036c2e88df507d63cea2e8c19f010e01fc11580751be608542dc800918923e8c2e88c9b03164b722e8c1550bae17446fa45d787d611ca2e8c18b08fd173e10b8d38801337ec03a815503a608546f9822b010e067c0c581f924be14746fa8c9b0b9e0fac5f880088b9f08546f9804d00ea08ac043818b03f2497c73a8df50e12000403083eb19de33e22dccdfb0b9e08546f9807f217e16e42af8d9e8b73312469c819f01b617442618df7094a33e42dc91ee8ba301d469c814b0456067c6f786611d561cac00087592149173e21385c580ea0ce49b98d9e8b8712a467c45bd9936071c6fe4215842a37ea13ec0131be908566f9804d00ea08ac0cf8215189200dc13e8d9f084e34e40a585bd1bea28641f58f390abe1ca46b5810315f916f603a827d1b3e109c69c84231be6067c2188df107d20e9c2af8d6b02062bf47ef87248abf06e46fe427d842a31242118df300ea08ac0aa80db04fa37d4218889b1be109f66f9804d033e0fac236911b1ad61c2c13e9267002f005c64d427d802e2fc210ac4231be601d421b843d1bea37c410a827d1b3d08566f98075084e34e40a582150b962e9a19ec5cb17e109f60aa80e3042b08ac44d40c19892367c2dc8c4f0336490c6f64075868e37aa00ccd6b002f07146fe40138456109c19c8013189217140cf801707360a041bc8b3100e9005e0438339002631242e28bbb0032109c69c8d6b0206067c0a5822b02561cac39287590e7a1da419d82f100c2108c21684331be237f41cd82810abe371413e80170c7e37fa00cc19f084e34e467c80c123dd004e041818b1f660cf42138d39029608ac041808701ee067c00c8dff049a2e1c6e28ddb002635ac081812b0e561d649088cf9095e37ea009c19f0672109c69c81b7193637bc03a801305e24ee200cc19f006e0ce411584271a7217446b581b71936034c00c8cf9042a170c8f74019884e34e402484a9277200646fb433d8456109c69c8df10b7a37fc1fa85c5033e173c00082f10bae0cf46b545d7806e109c69c814b009206dc64d80d323c5173e0cf83f5006e109c69c814b045601242e88d6b036e326c2e780d323de478c07e8cf905e245f22e8c19f084e34e408185cfa4da34e22e5c1bf1bf91716041818b1f6516f6041818b1f66020c04380f7170e376c2138d39033e16f408180ff1ad633e40db93b9193637bc17880128b7b067c2138d390106021c07b8b871bb609346e2814b045604ac39587470eb22bac908833b052633e41788127005237bc14f92e31935109e0c584271bea03dc2de40c1831603040fc8dfa8b870bc400044278316109c2decaf71bf9109e2138def0b8635ac0ae808101d203bc0f385bd193603040d888b68b8717146fe45bd97e237f496084df1479168e1438f371e86182a29ec1bb0a35109e5dd8f7d0a350e862068b868317062c6fd43218f461cca0c5c18b0a7a37da0e0c1c10741062e0c58d3900a213c4190811a812f043404b81b50305062e6fd818b1bea14fc6fe418b831637dc1fb85a31936109c6cf807d1bf614c408d80551be6130c8988f748317062c2528dfa8b47013c2d1818a8b7749d42d6c4af1be1168e2138dfb094a046a0c5c4271b3e038c0a4807d0a6233e40c585b90aab24440ee418b8316) (ReplayFast.packedGroup 6 0x2b946ed829303ea2e7c5ab863f0b124dd418c918080fb000c0048d9f0726109c6f58d3901fe37bc57e872b0eb248446e287290e221c9438c876b002e37dc9368dff0072053402483f701be3ce41e881f500ee326c8618d6b15ba0a4c1c6834d030901de046923915ca37cc149899680c71c4400180091b3e062c7939027084e34e400b8df7029a01247d981ef245237d406880e918920fdc64d8f39011a48e457283d11be60a4c0fa8996802f00246cf84271a72000c0c5816b1bf6018c6f58fb303de37d407480ef193631242528cf901fe2bf4394871124ce005c6fe40638316000c0048d9f1bf6129467c816b084e34e47938189072631246f6819d19e100661c58528802f000c0c592df17e10026004807d00062312004cdfd03160024624819b00fd00266fe818b001235ac0c7807e80271614877400b898214a2004c00303162efc67c819900fd000e0318c9b0032018c64d80171bea00246cf800b1892036c0098f5d000637dc04a8d390292067c0c58103031a17d421185cd1be601960329224802f002c0098f5d000637dc04a8d390012367c0cf80171ad61e6c3a684c1098640046f9400b800637dc0048d9f017e018c64d800b0982000c6fb80951a72130c6f990011be2004c3b4818b00eb1734943842300e9002e0318c9b24be000c6fb80091b3e025469c819f002e35ac3a6800b1be9005e031801680271c940048d9f012a34e40318c9b033e004c00c40039bf612940318c9b001237f40e28bfb0012367c0318c9b000637d46fe81c51ad6038c04a85ce800700246cf80951a72018c64d8003033e2cd40b3816d19f237ac07f91f10e561c9439187590e321cbc90880771f9e37146f68281189102562de8063818202f404a80631ad6002409981c11a7104ce6fd80bd094a33e404a8131833e47ba05ec0bd018313040318d6b1bfa070c69c80091b3e025406a819f1d5502f60318d6b0012367c6fd80bd1bea4bbc624808d1bee055c04a819f129603040318d6b0012367c6fd80bd1bea4bbc624808d006e37f46f781c31a7237dc0ab8095008e000c0cf818b0a4e416c4658ee5053e4c146ed8df30452130c0f88f9511fe04c492183cb0e4a33e407f86ea818300241cf40bd8012367c05e8df6812b018c6b581430012367c6fd818b012a37dc2528cf9033237b42258dfc812b018c6b580091b3e37ec04a8deb01824bbc05fcdf5017b062c05e40958012367c0a4800105e237ec0318d6b01aa011c0c58095094a37dc05e8df525de31240cd8ded061e2f843ab92010b5902f629981fe812b0004178819f08a633e203dc4c10e05018e05e807b02e202dc0048d9f177637bc0e4829f1bb60cac1918deb02aa02546fd800100c612c424e83d506060bf204ac19f0012367c06a8171016e07340e4807b1bde0a7c6ed80bf0e5e1cfc0c58deb012a050429386d5071d02560048d9f01aa02f40b880b7039201ec6f7829f1bb602fc39987550e623d741a78ded012a2f84a11833a817f00246cf819f064637ac0aa81da817b05c40048d9f01aa067c67c8bfb017a1c643988e7e817b33e400491131b3d01ee0048d9f033e2ba4387872700f6004c69c409585024304624407b80f600246cf8ae90e161cbc0b880d5016e067c0c581cd064637ac0aa913503b601fe2258dec80f702dc1578ddb0012367c574870f0e862bac6e288cb00c705c40048d9f000235740c7830f1bd9004e0a490a08013067c2138d391bfa06e40df8d6b193637bc08180131bb60abc14f80090e1e1c9c3a18afd23e22bac6f58cf91b8a0c2c00088ca8013067c2138d391bfa06fc0dc8d6b1bde00240098ddb00c637dc0b58c9b053e13040c58c1b174e50a46fa406399360a7c260814d098642846f9872b0e521d1c3888c1b00c62e9c10d8df50afa4c12009cdfd0026416c00484c10316149a009cdfd1bde06fc64d81b91ad6000c0098df700fe08a42be80950816101c200807a812b05ac00484c10316142203fc0131bee05ac00484c1084e34e46fe81b91ad6040c0df8c9b0092067c0c5803303e207d46e2803b044a4f2c6f985090122102c2038df51be24aac1d38fda80f737cc6fa8df1074e0822009cdfd037235ac2138d390206067c0a68291001213042138d39098637cc0098dff1bfa06fc001818b00f60ffc6fa8ba7242e37140fa807e80f701ec03fc67b0a4d01ee019822507c1004e20189970b161b22004c0031bfa06e46b5819f084e34e408180131bee01143948711037e326c0048df5255637cc02a8ba71bde024491e8ddb18360a4c03d8b4d08060f646ff8b57242e371203dcdfd037235ac0cf84271a72040c0098df7008a1c940048df5176a06fc64d87290e2202445d380bf08b211849558df30ed205348008df1062e01ec2018dff0ca208fc48083151bd501ee6f88df707ba01d61d2807a801337f46f781bf193601d403f8053001101fe03f8003169901fe03a819f084e34e46fe81b91ad6040c0098df7008a1ca43c081bf19360244024800303160f9c206840507fe37c46f9803d074e0b2c376857d140607c47bc852680eb37f4009818b0a4a01d41ff848b0fb501d66fe80f7033e109c69c81b91ad6040c0098df7029a37bc0df8c9b000607945a68bfd1bb60abc14f8845101a05dc3a44013884e34e46fe81b91ad6040c6f781bf1936074c001819f0316)) (q (ReplayFast.packedGroup 6 0x1c0fd4215800e111a104c0071699076e003857883af001c17041cd800e16c20e0c0072715067600388b28337001c4034199800e332a0cbc007167d06360038bd88317001c9d94187800e1fb20c1c0070f55059e003928c8287001c44c4125800e216208cc0070249044e00392c6817f001c23740bd800e2c9a044c007245101ce003929880e3001c3b0406f800e3cf2036c0070921019e0038b1a80ab001c3ec4053800e2c62028c007162d013e0038b14806b001c7614027800e00d2012c0070111008e6a78d330a663532003c87b000e008c02a804f1555001e40d8007030e0002003c025000e14ac01280bf03fe2a344168827017e001c4148027105e008c02a8762804b001c05f8027103601bc036807100e60094028882f101220a4029883680a3120c40d40259036120c00386d50a5d001e05f802700aa01440038067105e02f42738e93004902f627e800680cf019c40d40078046009c40d8055009e001c225836b001a2aac43b4007817a3a0408c881b00de01b4038807303fe001c0898b730151001e027881b000e008c0138055115221a443b83731c2e04e62268e128227008c7408113027221f42308bf709ad04e640d8119027221b425283731c3504e601180bd0232206c7db837310d9046608986bf09ad044e01180bf103601540278001001e218a05ec81b00de01b403381ee80473a4c05f881b0226050c08c8809032e0094414802300a72a3441688271056096405e88248047044c0a18119032e009405f80231042014c02782e302cd009605f88350bee01bc036807100e6147c41b882b1e22209a011c197017e046441a8143022601bc036807100e620ac011851f031620da011c0bf0232008c40d8025009e014c15782b9030620ac08981970a8614fc4148167031a04e40bb8824832f046405f8835028601bc038806d00e6436c41b882b03173bac4134167817e01bc038806d00e6046441b88290d46050c41a85f708ae059a08cc1190225050e08980bf004e206c4178483004e02fc417811300aa014498e854f0a9a139c0a188808227009c03680730909029605289a2817f01bc036819f022607bc05f4113817e062c0cf8023004a060c089418f836634920c6c05500a2361c6c084c31a45062e2a0804f00a23fd2013c027004a008c0278051030602b40138832823314c440d805500a6120c7778580804f046440d802700a200041bf8330830f0d045c541678c2e31e20a1c05500a22b4209cc74116ee119a099ce23089a388208cc053009e4daa089c04f00a2001c6aa81ad1b25030600482af05c6232a05fc19f1e8a013c02888a6817b0b9c3558f668157044c176818080ff095c1ad407d80fa28142f9807f0ffa07fa03fc07f1dfe06144ec893f11a205cc2988095801e364a03ec9f500fa281c0558eff13b2095c03e8a07017a24fc77289ff0c3e01f4503934713da45ac4f280950b6d02f603e8a071dfe27641c2916b13ca2f6c2db85f720a101f64688eff13b20dcc03e40aba0b6266203ec0010dea01f204cc54102dd02562fb86b7194e195c1aa407f8002234203ec93f097e276449f905f1e82266413289fe80ef118c6d540639b562cdc6be400780c6327c0288c7500da0094011807d016a01dc03f8ca3012a32240a4819918d632f47f480bd000d025603f8ca300ee018c64f8053072e002415782e306823bfc41e836f107d01fe0318c9f072602ac644407780c6327c03b8ca307260254644407780de01c4036807d004602d43088025004e0db403f8127101e31ac17c8c8d0d2e0262003c2f100c6327c02a8caf00a6324c1858077000e323205ec437192902ae0298c9300fa018c64f8281191a08b40288c75004a4914635814700da09ec0048023016a108c02a8caf01c232f493d889b195901f603e8c89183201bc012807f024e31ac0cb880f012a328c17c8c8d1f323a8c04cc81d06e23bfc408409580c6327c0298c9300a231d41c88cab030e002203fc0630682327a03ecc1900c6327c012807d18d63fa41858309072e0a1a03ec063193e014c1c9839719460024157819d05c6203203bc3e907da32b42548cb880c7014419c8b8880970fdc0ac86f8802f012c7f540098012367c2138d390006005c6b581af1bdd005e0048d9f25a200246cf84271a72000c64d81b31bdd000e0048d9f084e34e400b8df7029a0124001818b00c633e40b18fd104063ecc62480d101d237d401b8c9b07ee01dc6f683931bd601f49dc81271ad600c407e8c2715fa49b45f887291bfe441c1e8846880fb0bc4187847680ef062c00180091b3e018c67c8fd118920db403b81951ad650e49dc40778316000c0048d9f00c633e47e88c49040603a464d808d002e37dc0b18fb31bea0fdc01b84271a72053445e8287015637ec03e830b1bd60f4411f81f51bfe01dc3868f5d0b7501f60048d9f0316000c0b18fb31fa2409c7a1803f0889018e00180631bda01f4624819d118901f60318ded000600246cf818b084e34e40c48deb01fe2bf404c872480c700246cf84271a7203fc1c98deb15fa1cac39287590e3248446e285150072000c0048d9f03160e4c2138b8b1a7203fc6f5926d1bfe2bf4394872b0eb248446e280631e4e409c5dd8c4900fa37d403f80c9193501fe0048d9f084e34e407f8deb1bde2bf439487110232062c04680d30746) (ReplayFast.packedGroup 6 0xfb401b804d00423ce438e80f31aee005c0de8bd32186146c683402181e635dc04780a70076380c00b815d047608fc0828ded1c3e00840388e1681e7005c08681bd158e477201dc017037a2f4c27486730076029c08691dd217a0d8a053c017037a2f4c28d8d071aee16a455c80a181de2bca01dc03b1946005c70783231bbe0a7c4658397055d00ee00b80e915e6386a010c8051c21005e6d380a102b600ec053853101e638647db8e1b069a0e7474b8d771c1e04dc0b0815f02ae328c04884711bda00840388e111c3e00f40d283690e1e005c18140f381e6071c9208d770142369c09b88c481e749046bb8da71946068c9208d771b4e056c70d8cfb094a341a053c03b1b4e02845e980a71c260e7474b8d771c1e060c0798ca30356053c23a8d068357213c0d2c29f0605060e6d3803b073a3a5c6bb81371c1e056c0508e1902ae0774397870b02c2328c048923d060505860e388c481e710040e383dd0062486a053c0f3248235dc0538d070202369c0ad80a1026e4812053d2411aee058401d80a117a6098c96a819f1c1e328c05383270af5029e0488da71c06055443280a708e2113414f8ded1c2e060c6ef40f39c320fb46d3815b014203ca09bc1a51c1d03ce0798e18820b380c11b81e081e7369c0ab832103c500ee6d3815b0142130426884df1c32384c0ab804d07da00ec683803901e604dc0d58c4d038604120f0c2e51b99070e70c83ed009a369c0ab8bd30a623edc70d822703c2070c651842308624adc70887050eea4aba113cda71c323edc7018d0702ae00241ad823b16ca4bf438e90c31aed070e7018d07007238641ed8e1f047e41f20d5c03b1a0e134470c84df1c260fb46d384c102b602840d58fb71c364bbc17e41ab9c320fb46d3815709823dba09bc0f30076341c01c8da702b604dc11340f38356050407990031aed03ce079803b1a0e134470c84df1c260fb426080a10b4103ce0d5803b09a2386426f8e1307da01346d3815702b602847db92a51c36328c9778d77012203cc1aa800881e7057c07981251c3e341c13b827d1b9906ae01d8d0709a2386426f8e1307da130405081ab03860bf66bb81010f4106ae62684d101420bfc7db81ab05fa383a0d5c15f0076341c01c84d11c32137c70983ed1b4e055c0ad80a125fa383c1918ca31bbe06ac046923d08e21c3c6f6801700e2387a17fc4d11c36046c0ff42fd9b4e35dc0d288c4820b44442c7403b89c213646d3815b17a600ec082814109d212c470d403b97a600ec6e685672315056e06d80d5189a4a9465141059c06056c2688e1909be384c1f684c1044e041426d8e02820b056c0828bd3046208fc11b8ddf1c3e373443884ee844f380c2688e1909be384c1f6804d1b4e055c26080a1033e2eb47b88fb71bda01c479d823f1c3d02866d38bd30142146c8c581c3038e30e434e9039002201646518e19044e03540ab8e1b095e0cec24e8e11007a0dac19e84e10f4a159c17e8f391b9a0bfc11b8e02814302a405081c320050dae1ce8bd31d2e02a48c58e1b064e12742b1436787ee0bb484d8e1686b7328c6d38e0302aa0024046835588e2383a1a6c3f307f60fb41768e111c3e384c2188737213a0f6c9ba847c854b384427180491c3e3844261814d07de0a943be879f09f10a961528ded07de00dc442857d0afe16746ef907d2406034c65142a587de00dc06e823d20f905160a2814b004a0d1c70140e397a6038c07080d51c2e37b4651925f0c2210b415286d0867b386c2608e1902360cec27b8fb7086e341219dc3e707ee07e470b42e59c062f4c118823b047e377c6f682e51c3d0ce602690011c250cd65e980df01a6385c6518319837e0322181c3231bbd0b9691f854905ca048c75f42ed87da0fcc70983a91c21066670f832510e22f4c22883110852123c95e4115833204541cb8e028333050c70c80f510e209245e98163020a041c0858a5700e234fc6bb91471c26385c15384c3194602b438a4115828638640ac833907e603f4014803103ea3b5c1248bd31a0e066410882770926159462681151c2e0bb421183db05f7153470d42ed87761dd43b687050e424d3408e8ca300023ec208acc4d03ea08442b28d0710e22f4c21292f905c600046bb8115030a39b48a342e398da430a002c005257d0b860cf80c884a3489488284c311090086127840501f20082037c25100dd0b7e2a594408307090c0c1405b8656016a0f0c56f08fa3f1421a81e085b7059c33684b8852b0a5449488f71d26249c789890a852b3a4c49390db11ee0b6c319829511960b8448182e30f1a3c3416f42e3882a186422783c9079a398448e42e18846147c23e81ff0a3a183214ac2951206147c29281ff118a242c7d28a9f0f190a5635984150c3217e4170891d0ba60f34227878f0f161f143ea89c5052a18f2170c6a70c5a166c3d882df9f4e242a143c47d09320a1a16dc45b11ed0b2e74988f8859317f42fd88ed1f9a2462042c17d01090a1e2a6811a84b3148412c427f89120b2213ec239113909061208be284eb4f3c5fa426786824ddc19686b104c5099655893c705bd09762ee821b202502ae0288410800f001c0554099800e02620b7c00702dd0966003827e84af001c23c424d800e099a00ec007003908b6003825c8237001c08d4085800e0212112c0070965086e0038bca83f7)))) (q (q (q (ReplayFast.packedGroup 6 0xf66bb801f1a0e05ac01e8055157203bc0f79067000100f600b803d1a7d01ee0d48e0e80e302a468b406b807247ac79c800f0e3a4a3a032c0171a7e007c68380ff028e1304266812d1c261ca41f5828e80bf102c02f8021002e34fc00f8d0700ca369c0b580f7026207ba032c05f1aee102c01080171a7e013410b40219aee007c68380210b51017e205801f00be02940b580f7004a07bc000831306960e6a030c0171a7e007c7ff8d0680bf018407b805f0982007c68380171a7e51040cf8cec80c3017c260801f1a0e005c69f8ced002e125497e8e1c80bf007c02f840b21ca029202fce1d25fa005ca22849500ab007c683801723de34fa022c40d0549007e00f80651c2e00546bb871b1c39005600b8d3f002a00f60d78e0e802b005c69f8103003e019470b80f7002a00f42058145025500f600f80651c2e03dc0228163002e34fc70c92251c3a384c2a383ff260a0d7423f860303ad005604680171a7e053400a8ca300aa38441f9872d0f2e019470b803d07fe384c26184f8807b1c9400b8d3f029a005465180551c220fcc030803d0e52007c0328e1701ee058c024802500be08ac79c406180ca385c17d801e80bf1da40328e17003e2f4c02f8c4d24be01ac21192af1c25017e19a8e1c80ab019470b801f17a6101470e85470631005600b8d3f0206007c0328e1701ee058c048801500be034c06b8c4d1bda01c402a8e11080a10cc950802500c200b42d383c680ab019470b801f02c601c470f872b0eb21c9400b8d3f00f6377c06d8e1307fe015419f8e0281b715fc128407b803e019470b80f702c6005c69f804917a633cc12183ff1c260e9c12886eb0afa07c411482a905460f0c25640158122005c69f814d0e521c443928103003e019470b80f702c6012460d829300f637b40388e1f242e37341248025080a0ffc7088e13007a0e9c12880150dd615f46ef81f1045101ee00b8d3f029a1c4400f80651c2e03dc0b18049246e377c1d08e1f07f608f490b920108d237347088bb118990196022801f00f635dc03280d101d203bc6518c4d1862386406d844d1c26400470880e10e4a3d7491840e180f635dc032801f01d2328c6188e19002e34fc0a680e281b7005c5fc8d3e80cb30c400f8e1b01c238641fb80171a7e0124032814d01b6313488d872300f635dc071c103035a04aa06dc0651c36386400b8d3f029a01ec6bb8103095e384406d8ca3035a0c5c14840db803e028685981bf1c39019670d8e1900f635dc00f8163002e34fc11580a1189a12bc70880651c3e2c3c70980db01c3387465181bf03bd036e0d685a48143386c0508425095e3842053c1351c3d028670d80db0456007c00b8d3f1c32053403d8d770206058c29880a703de38740df8e0f19460284701926d1c3e309c58781388143007c00b8d3f072e002414e823501423734185800081b7387404c81fe814306b4090407b803e01ec00f81070a224ee2022c01f008a4ee405081070a21032e2a68fb28143007c022807b83723872022ce1d003e02846bb807b1c22005c69f8103186238641f9814d0982029c022872d0f2e13e2053c01f002e34fc0cf81ad040603a465140a18a82386a00fc01f011b30c470c401f803e384403dc4af1c35019611e8239026d007e2788da7009a007c00b8d3f02920ecc1f980651bda03c403d808d1c060594050847b024a384c7db84c3074e4bdc9448d77084642fa050ce1f047208cc6e685171bbd023600f8237021901966d380e100f608ec0328e0280f713c400f80a1002e34fc6d381490092480439481ff1f6e386c9778d7703f2040c0d083ff244a384a032c23d046a08bc6e68ddf061606647f4401f802e34fc6d38149189a036c70d84a5095e386470883f3014e3edc0468d770022040c0d0807b0196007c0328e12803f0024982801f047a08bc70f858b1bbd007e00b801f1a7d032e03d8e1b094a029c7db8e19095e38441f98da7189a036c05080171a7e052402480f90196130c70983ff0eb60f740e0847f1c3e0e947018423047e32a2065c07b011a0044481407b989a02346bb8da7002e34fc0d0801101b6052403d408d9c3612940538fb7095e3864258849d189a028470e80171a7e369c0a48bd3020e1434651808d01c6032c70784711bda03e43ad82a51c260ffc1db8ead0fd611fc301864108720d8428540e3811a005c69f814901c607647078ee508e24c146f68e130eb60a92071c1d90a520a8400040cb9c3a028420d40a783fe028670e816f1c35023e8008e10809b036c0718c4c802f005c70e403b957235da010c1f91571005e00b81bd02ba00ec70180f3014e00842a287a92436341c07e81512536384c026808f1c2e0fac06580a1189a03bc57b40cb9c0608c411d823f046e04146ef8ded1c3e373408a8e108143037c8f5408f89a250a2010c017037a00840478c4d01a6037c06e8ca31c2e37b406585472879023e00b80a11c35008670c8017037a2f4c0108c4d0a3603cc6bb8d07020200ec7018159014e023c709804d07da47ac11d8237026f37b4086c2771b99023e0798d770202005c077803b1c060564053815d25460d9c02c91eb045608fc5878e1e804300ec7018e1902b203cc0538d77002e05740de80211c26137c1b392c10eca00c407e8d072136385c17184251c220ce408291ea804300ec7018e1902b2) (ReplayFast.packedGroup 6 0x3d4026815d03de000457c8af7072a004c27a827700d723c46c94061891613fc1ec8c1c80bf02b4555893880ab19cc45f404d80be01ac1ca922f00aa018402682c303d20614005806982a601a2037c1850b51017e1ca922f00c2013402f406b809a0b0c0f583972316049c10c899b19420cb4085914680ab0b0c0f581e9072e1af455886ab00aa090c10c80650ab101a66be81931a150156355805480cb19ac1634061872a39ea02fcf61002501565588ee501263e52026c397072a013402a869d058607ac0f480f509ea099c1248bfd16ae07d428286af0662146c131867f1ff60f6404c84e480af039c0768173145d015634e8ebf0d0e26042a584ba809b0e541cb906501ea07ac037839700ce0ff41668395058607a424f869d02f6099c2ba822903aa0cac7bf4045839e2312001c0452166000a022c04500930dfc0004045800601140e990b300420002022c003008a357c85981bf1b19011600180452166000417884f5068209dc1cc81bf1c0e389c6fc8d211aa1011600190b3000206ec010c4f506822bd200ac0570041000e6c88e29083e33146028c61032a005400182f1061214f41ca8c2a8007065400a803702c603a4000918b024e080c6a9802901fa0e541c98049035e031c0018e09047603740a58afd0e523ce41f384d504ad00ee2078b868043164c4bd401f9d924552005c00b002601346d340138016015400f8bd30026328c06c80d301ae385c6268ded1c3a151c00b8baf096d005e13786410579004e050800b189a037c70b8bd31c3a06fc2a38f270191002e0308531002e34fc00f8d0701fe051c009811d023e0bc40008e1d001600ea009c0551c32005c69f803b0986384c26080211c2e0fdc00f8d07028e00e40248bd30e3a3ce40228e03090208c411d823f1b9a377c6f68e1f03ea162c4cb801304f2397c151831a808b005c69f8049003e341c01c814700aa38640108e1707ee1c7479c87170e4600ec2618e130982018470e8fb7072e002411e8e1f00be47c201dc0171a7e007c6838de7002e34fc00f8d07028e03fc03085311c3a047403d811e8043387401d80171a7e007c6838021092a02948f7402180c214c40228e1307fe015470c80171a7e007c68380ff028e01245e980f706ba11fc301842300421304279900107ba4c1475b8e11074a189c2658ca9076a0c6c012876d02d21c84701811f04763e441368dec8043011470983ff00c214c407b847f084600ec6518055002e34fc00f8d0701fe051c0108ced023a06b438e8d770e0e4adc5958c4c8043018429880451c260d7407b83ff002e34fc00f8d0701fe051c0248069004201ac0dc93891c0608ec11f8ded0c8e387a022c03b00c214c402a8e19002e34fc00f8d0701fe051c02483ed09863874035806501ee0114708807100ea108c235807b85e2003a03ac0f708fe11f41808f2680e3015470c80171a7e130c1f6801f1a0e03fc3d04065803e341c00b8d3f092a0294676403b80763872022c40500e100ee030853100aa386400f8d07002e34fc5e9803b07ce0fdc2798e1700d20b84676403b80c2015401d8e13008a385c7db81bf00ca027456e818519fa001c7f3406581d2015470c80171a7e130c00f8d07028e00e46bb90b3189a01d403d84091c3e283c032810480f701d400f8d07002e34fc03880ff028e01240c891ea80e308ac08281690049011602a8e19002e34fc261853117a64bf46bb8071037e42cc0648c4d080a0112038c01f1a0e005c69f8da7014a022a01dc06100aa007c68380171a7e00ec038807b1b4e3edc97e8d7701170684676407b80c200ec2988bd301d24a8c0df8b5d26b63eb4626908d1aee027c03d83ff019101ee00b8d3f003e341c07f814700922f4c70b8e1b00ea0f3c18d843b0e6e15ac2b880a723d501d600b8d3f003e341c0a38e11084a0b8a038c03b0a62015470c80171a7e007c68380ff028e13048008e11023a1c74383877700ea385c7db92a3037e4d6c626808b24e900ee02a808f00763eda030c01f00c201c470e808d00f600ec2bb9261015100ee00f8d0725462d7401d408f803e029497e854707fe0082046c0551c32005c69f84c31c2613041f9808e80f7007c68380171a7e051c651806100aa3874046807b1c0612046e68e19007201240ff809906fa09dc004823b1ead023600f89a302de07fa03dc0551c32005c69f80710986384c70e8061003e341c0a3803902d207fc04c854706fa385c077847b1c1e0e5c70f80090c6e08f444a407180c201a402a8e19002e34fc00f8d07028e13dc6ad879e80d3015470c80171a7e007c68380ff028e0fdc1f983fb05da385c7088e1f014a086c09787250e3201a47c88fd680d3472c752843106f9018603080551c32005c69f801f1a0e03fc0a380490982130c709811d0e3a01a4900808e80d3005c69f801f1a0e03fc0a3811d0e421e5c02a8e1900d213ea032c23d072e37b202fc0171a7e100c5d98ca30366383a02ac0171a7e007c6838147007a14c402a8da7009a017c2aa803d00aa007c4d180991c39017e02a8da7002e01ec69f4055807a151470e403d9c3a017c01e805502d606e4a1d8e1b030a39ac28e84a10d2239e202ac0171a7e369c03d805f1c2e00f400f80550aee498465180650a52005c69f801f1a0e00041788452807b005c69f801f1a0e35dc01e80711b4d)) (q (ReplayFast.packedGroup 6 0x264c30b85f701be24c477f82c326be253c4fd898b06e601f435092d681bf264c74989910bee3bfc590894e818f031c03e8d67129e031c03e8381132223141b9837f0015031e46280c713260bc401f8978818f25e44628e93132217dc132807d06ea436c28f896f15b6259a05fc0cf000502ce98280b2817b0d0404540a9a4d20dea053cb511b7d010636286c70cb2196c2e4804106b1028e4d689c7014310641e682b722dd020e83c808320ed021e15f8b8d031e31ea03cc16d1355018604c90da80bb253405d8a1a80b71a4c0ff401f803e002c9f280011dfe3a047b0401f80f206fc0dc81e900ba0e4c00d801303ca079c0cf808704120e0c00480c100c20a4c02d80a109fe028c245851d06fe01f400f82d9063a464c2da84ea814738a46c88e091aa632f408180d70609028600d8393010e0824126806180c21e0a043c079037e01749a380a103ce0794009808703d207fc1b681d301822e1c328845708fe3ef405380a311ed029e49582c905dd028e49381a7121502860438079037e07a402e934707260db400d801303ca079c77e80a101822e1c051890911ea24940d38922814713040cf8b1d19da007c61940a183d202841c9801b03ca4d1c34a848b0f72007c11087db1db23e82050c1e9001a16dc9a3807903d20d5c26783930036004c0f281e70f72266c6508241043a0ee401d8651033646e203cc393003607a402e84c1002607940f3819f00124f9444487b9003e029c03e803b08022634120853b044208344658079053a028467680a31a7902866358d1d0e3e19448c940799a8633c4685405d872602a202dc2af00b6017200dc1bb0026006c0de80a100f202f40da80091bca32fc6c98dd501ae0da4389883a817b06ec009801b055e02840de8079119600041a080bd061e022a05ec01b0376004c15781bd014201e446583bf0001016e1d088188037016c8c58001017a0e4c05081bb036a06f4009819f001232fc00d82811a5e318a02dc1bd181602f41c981b5037a02840dd8013033e0bc40048cbf053a0ca47058cbf1b26035c60d870f0eaa3abc0ac81511caa016c68d40bd8646022a050c1bd1c55024e009800880f330b46478299192d01ce2f7826b04d2065a032c343068a0092031c3931dfe002c1a0922f1ec1017e1e2806280af146c75e403f807e4544000807d132240c43f78f290d1e019477f894e807f01f4000800f007e26441ba81a712cd00fe735818500ae364a015c16900560004220402b800200fc8598393002600ac02f92e520e9017e000801300be0abc03c8e9b00e6039a02fc02b007e03bc049847b068e086c03c83931d36004c3da867b01ce0004972904b02a6031c29a402b807e03bc049847b068e086c03c808907263a6c0008189002609c4015831d03ea21c419182830b563c6c15985e10142002c2d4854100bd00ae03c83931d36004c015800b055e0004039c153059e1f4a015c001007e06245588ee501de024c0c5802b068e01cc03c85b521b604442b6801d0969024e03c803f00560d1c1c980010312004c049839301de00040c48e9b017901e61a383931d4601e205ec00b119e02f48d88f6c817b233c619819316f5024e0778001019602fc05a8029024e16a2015c001007e06241c98013005619449cb80bd04961eb2015c001007e0624009825d01de0e4c74d8253043607340c5881f22d600ac2a080792166144c00594110a6a1f4c4568093273e254203cc001007e062407783930a3201e47ad80b4805703bc7a380df005608443d640798726004c35d803f0a3201e405a403f872600fc00540eb87263cdc9c8821b262100fe1c98e6701d60d1c00080131e6e00fc83a8153066503ae00980e281cf0e4c00540e384b60a342ec85a281c313747f4810906c90236046818481bf35b408940dda2fe3aca06dc0eb1cda1f22066c0cd096e036c793902702ce0df416b841e81b7000434e84bd091e1234000822506fe0df499585a881a706e472c40cd896e03262a28e58818f04cc65540b38236155a054c14122ae0002053c6b11de102960a88fe0809f1a7464586110d3a401c0278261045a048c10a404f8c22401c144828d041602c4059804f0231028619283111fd1027e58088c480430dfc01040178a7e005a01fce75007d024e00081ce8123026428e408f883a450a046c52303fd022e1cd8013073901ee17481fc80eb15847a6407180da043a034c6b7194d01961b98b0280a7014c2cb404d813a3cfa009c013009a3b941cb90db20b60b340de8f08809b004c02680f5072e07bc813815d1f29004e07a839700ca01c4009832d118a01a405682a7019901a61cb839500e2019410c80750309004e0328395072e266c741804d01ea01c41cb8065072a080c832902700ea004c161818500d101c60328395072e01c4000832d259e13d435782c316ad01c60328395072e08644cd80751d0601c203ad17f1cda0d22038c065072e0e5400982c31ec205ec2ba406580e201ec0da81bd072a0e5c03284f52316006a032c07100f6067c0da81bb037a0e54009806500ea09dc0a089031b2638ac6318cbf069e081c46f88dd1062235a03ac15d009a0e5407a81ef036a399a032c397072a39d47518075063a0194837407580f601c403a81b5037a0e5c00d407b82ba013482c401b9b26346c705801b1ba901d673a918a80e3) (ReplayFast.packedGroup 6 0x439407b816b01e6009201ec03d00ae214201ec0610726013c0b5805720b219441a386b1068200ac034819d011203a403e88c5119600f40608323063e02b48bc842101ba3dcc47983e51a020be402d8dd080d3015c7934061872605ac02b9059068206240714057803e05ac56a82b5131a439400983930ae6002c18a809b00ae399c0be917f02fe063202bc39302d6263404d8e67036e06e407a404f84a6103c03c848b009e16fc34c839300160d0401583d30219013e129816b081e050c04480ea80833b84020404d8042240a01dc057023500860108061125100863518021119600ec46d807d021a21ca01dc37f0179008608588db00420b0c02689fb00f9008612d82c300c2130446d8389118a01a4039862b040201fc03e837f0536149c2c6802120ce00ec027407f80fe01cc46d935f0d1e3bdc477868f1dee0dc4315825b0d463f0456988030b8e16bc483407f80e64e8c10982cb26be160c081407391b60b1478087ff0de219a403e810b258a1a3c77b890880d3236c1c488c508be01a41c488c5058a07a49af802100fa0b7408583710d1e01cc48d827f121101ce3518f348043096c161837f00423e0a034c8db0712231422f80ec80c345ac2db810b003207fc77288db0bee185447b891d08c2156c48580a115b60d44034405d89fa0962026c3530ffe0dc436e8f4f1ced010e0048013027a4bc43af403f81be16da00cd05b003100be1b988c480334f1c8b5802f003225dc00c802f1dca2ac401f806114fe26ec54d83cd0176010c846808700b9010e0218f2d0165010e6578db30f96033c7c6403f803200bc5324019805e3b9455880190d561b9404c803f00fe010c03988f4808702ec021804d123501fe465807382ea02fc7fa8d9124d201ca021c0bb00862404026c0bf1979010e05d86a5079a3f642b482130252181a01fc6ab0dca02640178ee5156224bc4c4896512da231405f8e29197a0a7c3e84019805e3b9455886bd0032010c497898912ca25b44a68625083200fc1e6893d11561e343e18455089e197422b8133075e1aac2b14043805e010c4d68a1b070a38ac04c8e2880872ac4772802f0832010c4cf89c7109226dc42581790c3a1e4c352848901460f347ec930307f208cc3d887af0f221e6422a84c5098e02dc06c814d02523fb40498b0080872ac4772802f0c4a02ec021838502f232ac0678d7c803303f4048809f009a2b0400c8419060e3f0c981405d945a25dc4dd8a65070a02ec6524043933e28ec02e8a1b155e289201fc3710d1e0b7403f402fa78e031c55880430a62067c01f90db005e017c580808d21b62ac474b86ab1dca020c2ff402f833e2ac40218061010e436c2a386ab007e3b9435e8185002602b428d855922d219cc01780a907260cbc9f58f6c815316a404582450181021e3558ee515624c3c17380a920e500fe01f908d023501ce06a805e806300c4014813f1851006e00d808102c607b4284401b8076152c2a78545003612a400981e904c601cc2218bf30012204c0318e0b1c7a393c6318d5507e2052c5c84073803600ec0f488c504c615145df90b3010d00ee101801b007612a40b185090802002c045809b02fa01cc74280e081370d04086403b80360e4c1018c47094a47e40df81b90026030401d8009197a38a472d8d911c123db411f864c8037006c04583410055006e04d81e9094a026c069809b003602d422581d0816b026c0db84a50005026e16f80c9288100162d48ebd083e09ec077925f00120a041428273016a0164016809b019a364468c8cbd1ba6040406b8235023200140b58f21094e101c0448565241a0814704873b02a24baa002cd19180a394c7df83e707ee0fb481183c71c9a390c33880051d8d046617882f70056382208ac41f180a146a07acaab01e9044e0158062802b3a4c00a41119d265042087ce9317d504367498f6082173a4c49341099d262642082ce931219040e749891e81ff3a4c49540fd9d26263a04fce93151d02467498a76809b3a4c4e540199d2628fa003ce93084206140488099261e33f480580fd013e027402680070946006207ece9304be402c8138f2727720de474a80130ce61a1c16d8f82809b3a4c0488611030a097c859809d0a1a01340fd8fd3160a0a2a04bce930a3900ee0b5803a80af141c2828066807f3f148468556803b3a4c00e852100ae108401f80d505ae03f404b849b06f903f606a92d11fe9035606a855d2692143458040d5a166400c580403f8a4225e4749852100ae06140b889910a3e148406a8f050de61fdc80680fd041e00fa07ec521130903564b584190a1e1bcc3fb9031201a250c107898680af3a4c07e8057003a354c07f8e93098203f400e80571aa636440818003197a14c46de80d5235e052494240ff9b22040c26085310a8e151472685531ca503f67498057003a0396001886680af3a4c290801d00ae151c009800909a2138426c84c10a6203f48c5802b1c9a03947298e090006346411d815900b200e42cc40fd980a158a02bcc0500ad03e689d87f50ef61e442fb846122ce0a5c33188a481eb238414a88f481e7007c81340f181e2224c51a40f1987e316c2998c5681db16dc14a88e880671944201858b048e441c0f980330b0d039e1ba88c481bf031c46280df0896003c749899100160dcc6b3894e81bf231486d8e931322))) (q (q (ReplayFast.packedGroup 5 0x3400f82dd06da05040e5817111964d8437387f91c560e1c81780fe803f00ec00f86b102820934061807b007a01c40278041033a328200bc0010052005c1cf402592ce2314017804512fa04240128eff12a5011606f86ee805f01146b3894f021200bc462853712f100be0178108808b04240228eff00b2016c4a485c126be24b202dc05b00b23bfc08480450d1e043c8ae405b92ea016602289670212039c0d3404580b2042477f804480b304244628eff126a14dc49d4057827616da02ac2750b6d014e319888c80a308042db404f8b2a16da024c0530b6d010e9d185b6808311942db403f8c663ab201ec62b0b6d00ee30285b6806f18cc2df401f803e36b2018c6b1006100b60aa8920804b10641b9817700824c2200bc025002e00ec0454017804a05f4042917f05a6005c00c803700a200f40168687202100f6012917f02fa00dc0288085077a4b4a01bc02502fa021400b82d3003211f402d86ab22fe076c03e80371fd20cda01bce151a220f0417a82f91a3e373a012c0170026013429286e90555005e73d80170586004c00580371c51005e161808b002600ec026800b006e005c0b68024802f0b4c009805d03fe067c03b82870846005a01bc8db006e232a00bc01300ee2f7c6d58e251c56005c0ab80af18a100ee1688085091a093c74a8e6717aa00ec04b808f077a01540b6898c8077004c01d4037870e417408840338d1e03e2016c3b10df900a600f804c802300441bf917d00524d6a008c00b21660db40168011005a0db4019809d020e06041cc8d6709b900ce04e810706da036c0c0402d861a42cc035401b85a600cc00d844b005a24a2019c5b70036112c08585f711ee3c44485402d803600b422588c520b600b40098e9105ae017a016d3470059006e1698033003600dc0ff8013007a48b483c8b9f0b6500f61318013027a2e1446240378026029c01f8033803600b61bc80490099006e16182d300360ae4021803e8037006c280802589fe019a00dc3911111001e00d801f007a004c012816b1f6607bc81380e9005a00dc04980330896231405680071fe900ce40c80331c5632fc6aa81b30f9900ce328878300661624915403780361344269816b003e00f47d981ef01d2009407780d1001a024c02c8c0b18c6382c7158e4f1c8a32fc28d803704760fac14e80a51a3500b601e80fb0037009400d804f009a0ddc01e801302d6439456a8851285226ac1bc8401080e01f4042817d22fe00b42468f9f1a0206342ed805b05e5013e012804f00020dfc045404f90a200f62a2854b1cb10096012854b03da07a41c9811300c60194281801b1dfe01ba012c03d0816) (ReplayFast.packedGroup 4 0x236c03e800d00120d7c494400980120036377810b00fa236c0268001004a0dc421582550fde232c7948ea106be2b3c9c1890e80130414000802511b6197c07f4001800201f402688db002e0db49a3801f0a4207fc010800d0012232a006c2dd058203fc47d8033121d002600b8001009a050400f852100fa00840068029003607fc9a380271dea13b40048223005a412c0e280c5018601b40ce87db07fe100c01182d516723382016c001009a1ac400b807d00524d1c00f8021004e4f142768141049a1484006801b033e0ab40e481f71d623be4029909d186647bc58e4027809a093435881410a42003414a8029003619cc340868705d20bac3ed8027005a020406183df03ee0722016c5d5009a093414986b1028214840068029007e00b406282ad030e1ee41eb819c805b013429081ff033e072425586d7012e03c2013c25b056202ac10988ed1e4a2392010c04d0a42006c46d8029268e0db4010819f00760504358802f04b600f402880430ff64bec10f8223018a01b40188027006a19cc340831f0082125c1d683ab012e497c3ed8ccf0b2201d43df8c23022e3aac6a58d371a76336c016403580a200f49e28055009100c695e803100aa00d2017c2dd11960b04494401f800201f402688db002e00a49a3814103964fa405c84fd0036)) (q (ReplayFast.packedGroup 3 0x40128e2b036232fa002c00121660004007800900221dfa001c0090006005400280070015001600e8019001e005c2a880090002045400280b11045007600080ad004900660008025231602b200bc019001e00240008025002e462c2cf40178972033434c8017175e2e3a00bcf27204e004c00b803b00ad00660078001004a19c433f8679082640842ac859e802f00dc7b6400f8012003c0008019002d003e00780088037005400540178a5a00742974015802e00040048015012a002200bc017001200046c98015804a05cc0ba801506ea275200bc00906da026400080250b52462c072400da316229a004c001004a) (q (ReplayFast.packedGroup 2 0x1404c8003000200940068ebc800b001400d4007800600240008025000e11248c58cc8800f006c0018009198a0264002c44b0011000e0028003001e00240158015000200940058d6f1ae631ec0238013000e35ec6b48d8903660a7411d80d71a4a0aec8c5815d0e9e334c06580390096360a005c005001e) (ReplayFast.packedGroup 1 0x1dfe000c05e800080070dfc1bc8001800206140018005000e00240008025216610fc8c58b84800b001c00090b30012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28004 : (runProg 6 (evenMask 217) (s28004,get4 s28004 0) p28004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h60 h64 h78 h86 h91 h95 h96 h103 h106 h109 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u22 22),(R (R Z5412 u60 60) u124 124),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1853 68),(R (R Z6690 u46 46) u47 47),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),Z7691,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4608,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1119 86),(R (R (R Z5793 u60 60) u109 109) u124 124),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z2079 u103 103),(R Z6937 u95 95),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z392 1),(R Z4872 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1319,Z6078,Z1319,Z1319⟩,⟨(R u106 Z2272 106),Z7131,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3359⟩,⟨⟨(R Z646 u78 78),Z5042,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1539 96),(R (R Z6348 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2634,(R Z7379 u46 46),Z2634,Z2634⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z952 91),(R Z5541 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6738,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u53 Z2820 53),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4696,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R Z5833 u109 109),Z1151,Z1151⟩,⟨(R u106 Z2173 106),Z6999,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4898 u60 60) u78 78) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u91 Z1370 91),Z6140,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2434,(R Z7179 u95 95),Z2434,Z2434⟩,Z3420⟩,⟨⟨Z706,Z5233,Z706,Z706⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6414 u95 95),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2673,(R Z7440 u46 46),Z2673,Z2673⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4212 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5583,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1971,(R (R Z6792 u64 64) u128 128),Z1971,Z1971⟩,⟨Z2895,(R (R Z7822 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨Z309,(R Z4746 u78 78),Z309,Z309⟩,⟨(R (R Z1208 u22 22) u32 32),Z5864,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2189,(R (R Z7036 u64 64) u128 128),Z2189,Z2189⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u91 Z538 91),Z4950,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z6220 u46 46),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2484,(R (R Z7262 u47 47) u95 95),Z2484,Z2484⟩,Z3500⟩,⟨⟨Z742,(R Z5291 u109 109),Z742,Z742⟩,⟨(R u106 Z1746 106),Z6510,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2721 53),(R (R Z7488 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4298,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5723 u103 103),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2038,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2038,Z2038⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4838 u78 78) u103 103),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5990,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z7076,Z2234,Z2234⟩,Z3254⟩,⟨⟨(R u68 Z581 68),(R (R Z5004 u103 103) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1490,(R (R Z6292 u64 64) u128 128),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7304 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3593⟩,⟨⟨(R Z783 u32 32),(R Z5364 u103 103),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1815,(R (R Z6626 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u117 Z2743 117),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z897 86),Z5417,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1860 68),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2785 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z174 68),(R (R (R Z4637 u60 60) u109 109) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1124 86),(R (R Z5808 u60 60) u124 124),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u57 Z2095 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4879 u78 78) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,Z6094,Z1326,Z1326⟩,⟨(R Z2293 u124 124),(R (R Z7141 u46 46) u95 95),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3380⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z5047,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1569,Z6362,Z1569,Z1569⟩,⟨Z2648,(R Z7389 u47 47),Z2648,Z2648⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4088,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z966,Z5557,Z966,Z966⟩,⟨(R Z1948 u46 46),(R (R Z6747 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2834 117),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z249 u22 22),Z4716,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1162,(R Z5837 u109 109),Z1162,Z1162⟩,⟨(R u106 Z2177 106),(R Z7007 u95 95),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z493,(R (R (R Z4902 u60 60) u78 78) u124 124),Z493,Z493⟩,⟨(R u91 Z1381 91),(R Z6156 u46 46),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2449 u103 103) u109 109),Z7189,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3427⟩,⟨⟨Z711,(R (R Z5260 u103 103) u109 109),Z711,Z711⟩,⟨(R u65 Z1689 65),Z6442,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2693,(R (R Z7458 u47 47) u95 95),Z2693,Z2693⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4237,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5654 u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1975,(R (R Z6828 u64 64) u128 128),Z1975,Z1975⟩,⟨(R Z2906 u128 128),Z7835,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4750 u78 78),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R u96 Z1216 96),(R (R Z5870 u60 60) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2216,(R (R Z7052 u64 64) u128 128),Z2216,Z2216⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z551 4),(R Z4971 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R (R Z6232 u64 64) u128 128),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2491,(R Z7274 u46 46),Z2491,Z2491⟩,Z3540⟩,⟨⟨(R Z752 u95 95),(R (R Z5307 u60 60) u124 124),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1765,(R (R Z6530 u64 64) u128 128),Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z7518 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4408,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R (R Z5730 u103 103) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,Z6899,Z2052,Z2052⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6010,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2238,(R (R Z7081 u64 64) u128 128),Z2238,Z2238⟩,(R Z3263 u95 95)⟩,⟨⟨(R u68 Z589 68),(R Z5010 u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1498,Z6306,Z1498,Z1498⟩,⟨Z2582,(R Z7340 u47 47),Z2582,Z2582⟩,Z3606⟩,⟨⟨(R u96 Z794 96),(R Z5372 u103 103),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u4 Z1822 4),(R Z6642 u47 47),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),(R Z7639 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3996 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z914,(R (R Z5529 u60 60) u124 124),Z914,Z914⟩,⟨Z1865,Z6716,Z1865,Z1865⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z7747 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4646 u109 109),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u86 Z1128 86),(R (R Z5814 u60 60) u124 124),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2123 121),Z6969,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z428 65),(R Z4885 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1334,Z6106,Z1334,Z1334⟩,⟨(R Z2320 u46 46),(R Z7159 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3386⟩,⟨⟨Z657,(R (R Z5054 u60 60) u124 124),Z657,Z657⟩,⟨(R u96 Z1643 96),Z6382,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2660,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2660,Z2660⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4110 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z978 4),(R Z5564 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1961,Z6769,Z1961,Z1961⟩,⟨(R u117 Z2847 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u86 Z264 86),Z4730,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R Z1177 u95 95),(R (R Z5850 u60 60) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u106 Z2181 106),(R Z7023 u46 46),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z518 u27 27),(R (R Z4934 u60 60) u124 124),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 Z1390 91) u95 95),Z6170,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2454,(R Z7199 u47 47),Z2454,Z2454⟩,Z3470⟩,⟨⟨Z719,(R Z5266 u103 103),Z719,Z719⟩,⟨Z1706,Z6474,Z1706,Z1706⟩,⟨Z2704,(R Z7470 u46 46),Z2704,Z2704⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4246,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5684 u60 60) u109 109) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2910 u128 128),(R (R Z7842 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z334,(R (R (R Z4796 u60 60) u78 78) u124 124),Z334,Z334⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5958,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2222,(R Z7064 u46 46),Z2222,Z2222⟩,(R Z3208 u128 128)⟩,⟨⟨(R u4 Z560 4),Z4977,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1455,Z6250,Z1455,Z1455⟩,⟨(R Z2501 u128 128),(R (R Z7287 u46 46) u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3566⟩,⟨⟨(R Z757 u95 95),(R Z5329 u103 103),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1788,(R (R Z6566 u64 64) u128 128),Z1788,Z1788⟩,⟨(R u53 Z2735 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4418,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1108 86),(R (R (R Z5744 u60 60) u103 103) u124 124),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2068,(R Z6908 u95 95),Z2068,Z2068⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z372 68),(R (R Z4852 u78 78) u103 103),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1288,(R (R Z6028 u64 64) u128 128),Z1288,Z1288⟩,⟨Z2242,(R Z7091 u46 46),Z2242,Z2242⟩,Z3331⟩,⟨⟨Z599,Z5028,Z599,Z599⟩,⟨Z1507,Z6322,Z1507,Z1507⟩,⟨Z2605,(R Z7358 u46 46),Z2605,Z2605⟩,Z3632⟩,⟨⟨Z811,Z5389,Z811,Z811⟩,⟨(R u4 Z1831 4),(R Z6662 u47 47),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),(R Z5535 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1885 53),(R (R Z6730 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2809 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4681 u60 60) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1134,(R (R (R Z5825 u60 60) u109 109) u124 124),Z1134,Z1134⟩,⟨(R u106 Z2166 106),Z6980,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z440,(R Z4893 u78 78),Z440,Z440⟩,⟨Z1338,Z6122,Z1338,Z1338⟩,⟨Z2388,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2388,Z2388⟩,Z3413⟩,⟨⟨Z664,(R (R Z5205 u60 60) u124 124),Z664,Z664⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z6398 u64 64) u128 128),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2666,(R (R Z7410 u64 64) u128 128),Z2666,Z2666⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4120,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5576,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1966,Z6781,Z1966,Z1966⟩,⟨(R Z2880 u64 64),Z7810,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z291,(R Z4742 u78 78),Z291,Z291⟩,⟨Z1182,(R (R Z5860 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u106 Z2185 106),(R (R Z7030 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u91 Z529 91),(R Z4941 u103 103),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1394,Z6190,Z1394,Z1394⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7237 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3489⟩,⟨⟨Z735,(R (R Z5282 u60 60) u124 124),Z735,Z735⟩,⟨(R Z1736 u42 42),(R (R Z6490 u64 64) u128 128),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2715,(R (R Z7478 u64 64) u128 128),Z2715,Z2715⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4270 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1043 53),(R (R Z5706 u60 60) u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2032,(R (R Z6873 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4822 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1228 96),Z5974,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2228,Z7069,Z2228,Z2228⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z566 4),Z4995,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1472,Z6274,Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7297,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3586⟩,⟨⟨Z773,(R (R Z5337 u60 60) u124 124),Z773,Z773⟩,⟨Z1799,(R Z6594 u95 95),Z1799,Z1799⟩,⟨(R u117 Z2739 117),(R Z7575 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4542 u60 60) u103 103) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u86 Z1115 86),(R (R (R Z5750 u60 60) u103 103) u124 124),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨Z2073,(R Z6928 u46 46),Z2073,Z2073⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4857 u78 78) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1305,Z6042,Z1305,Z1305⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z7117 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3352⟩,⟨⟨Z615,(R (R (R Z5033 u60 60) u109 109) u124 124),Z615,Z615⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z6338 u47 47),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2610,(R (R Z7366 u46 46) u95 95),Z2610,Z2610⟩,Z3639⟩,⟨⟨(R u65 Z845 65),(R Z5396 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R Z6674 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R (R Z7682 u46 46) u47 47),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u22 22),Z5413,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1854 68),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2782 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4609 u60 60) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1121 86),(R Z5794 u109 109),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R Z2080 u103 103),Z6940,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1320,Z6082,Z1320,Z1320⟩,⟨Z2273,(R Z7133 u46 46),Z2273,Z2273⟩,Z3373⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5043,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u96 (R u86 Z1541 86) 96),Z6350,(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2639,(R Z7385 u47 47),Z2639,Z2639⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z954 91),(R Z5551 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1924,Z6740,Z1924,Z1924⟩,⟨(R u53 Z2821 53),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4697 u60 60) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1156,(R Z5834 u109 109),Z1156,Z1156⟩,⟨(R u106 Z2174 106),(R (R Z7000 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u106 Z476 106),(R Z4899 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1375 91),Z6142,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2437,(R Z7184 u46 46),Z2437,Z2437⟩,Z3422⟩,⟨⟨Z707,(R Z5247 u103 103),Z707,Z707⟩,⟨(R (R u96 Z1658 96) u128 128),Z6422,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2678,(R Z7449 u46 46),Z2678,Z2678⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4220,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),(R (R Z5584 u60 60) u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1972,(R (R Z6805 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2897,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z315,(R Z4747 u78 78),Z315,Z315⟩,⟨(R u96 (R u86 Z1210 86) 96),(R (R Z5866 u60 60) u124 124),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨Z541,Z4951,Z541,Z541⟩,⟨(R u91 Z1422 91),(R Z6222 u47 47),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2485,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2485,Z2485⟩,Z3501⟩,⟨⟨Z744,Z5294,Z744,Z744⟩,⟨(R u106 Z1749 106),Z6514,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2722 53),(R Z7508 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4302 u60 60) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),(R Z5724 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2040,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2040,Z2040⟩,(R u57 Z2926 57)⟩,⟨⟨(R u4 Z352 4),(R Z4842 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),(R Z5994 u95 95),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z7077,Z2235,Z2235⟩,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z5005 u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1495 u95 95),Z6294,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7305,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3594⟩,⟨⟨(R Z784 u32 32),(R Z5369 u103 103),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1816 u103 103),(R (R Z6628 u64 64) u128 128),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2744 117),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3976 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u86 Z901 86),(R Z5521 u103 103),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1862 68),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨Z175,(R (R (R Z4638 u60 60) u109 109) u124 124),Z175,Z175⟩,⟨(R u86 Z1125 86),Z5809,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6957,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z2946⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4880 u60 60) u78 78) u109 109) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R (R Z6098 u64 64) u128 128),Z1328,Z1328⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3382⟩,⟨⟨Z653,(R (R Z5048 u60 60) u124 124),Z653,Z653⟩,⟨Z1573,(R Z6366 u95 95),Z1573,Z1573⟩,⟨Z2649,(R (R Z7391 u64 64) u128 128),Z2649,Z2649⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4092 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,Z5558,Z970,Z970⟩,⟨Z1952,Z6749,Z1952,Z1952⟩,⟨(R u117 Z2836 117),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z250,(R (R Z4722 u60 60) u124 124),Z250,Z250⟩,⟨Z1165,(R (R Z5840 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u106 Z2178 106),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z514 u27 27),(R Z4903 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1387 91),(R Z6158 u47 47),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2450 u109 109),Z7191,(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3428⟩,⟨⟨Z713,(R Z5261 u103 103),Z713,Z713⟩,⟨(R u65 Z1692 65),(R (R Z6446 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2695,(R (R (R Z7460 u64 64) u95 95) u128 128),Z2695,Z2695⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4239,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),(R (R (R Z5660 u60 60) u103 103) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1976,(R Z6835 u46 46),Z1976,Z1976⟩,⟨(R Z2907 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z330 u103 103),(R (R (R Z4781 u60 60) u78 78) u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u96 Z1217 96),Z5871,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2219,Z7053,Z2219,Z2219⟩,Z3203⟩,⟨⟨(R u4 Z554 4),Z4973,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1431 96),Z6234,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2493,(R Z7279 u46 46),Z2493,Z2493⟩,Z3545⟩,⟨⟨(R Z754 u95 95),Z5308,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1777,Z6546,Z1777,Z1777⟩,⟨(R u53 Z2728 53),Z7525,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4410 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R (R Z5731 u103 103) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2055,(R (R Z6900 u64 64) u128 128),Z2055,Z2055⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z366 68),(R Z4847 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6018 u47 47),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2239,Z7084,Z2239,Z2239⟩,Z3319⟩,⟨⟨(R u68 Z590 68),(R Z5011 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u95 95),Z6310,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2598,(R (R Z7342 u64 64) u128 128),Z2598,Z2598⟩,Z3611⟩,⟨⟨(R u96 Z803 96),(R Z5382 u109 109),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1825 4),Z6646,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4003 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,Z5530,Z917,Z917⟩,⟨Z1871,Z6719,Z1871,Z1871⟩,⟨Z2806,(R (R Z7753 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z187 1),Z4674,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1129,(R (R Z5815 u60 60) u124 124),Z1129,Z1129⟩,⟨(R u121 Z2125 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,Z6110,Z1335,Z1335⟩,⟨(R Z2321 u47 47),(R (R Z7162 u64 64) u128 128),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3388⟩,⟨⟨Z658,(R (R Z5055 u60 60) u124 124),Z658,Z658⟩,⟨(R u96 Z1644 96),(R Z6388 u46 46),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2661,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2661,Z2661⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4112 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z5565 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1963,Z6773,Z1963,Z1963⟩,⟨Z2859,Z7803,Z2859,Z2859⟩⟩,⟨⟨(R u86 Z270 86),(R Z4735 u78 78),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R Z1179 u95 95),(R (R Z5851 u60 60) u124 124),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u106 Z2182 106),(R Z7024 u47 47),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z519 u27 27),Z4935,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1391 91),Z6174,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2472,(R (R Z7201 u64 64) u128 128),Z2472,Z2472⟩,Z3471⟩,⟨⟨Z722,(R Z5267 u103 103),Z722,Z722⟩,⟨Z1712,(R Z6478 u46 46),Z1712,Z1712⟩,⟨Z2705,(R (R Z7473 u64 64) u128 128),Z2705,Z2705⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4248,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5686 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2002 u47 47),(R (R Z6862 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2911 u128 128),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4798 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u86 Z1223 86) 96),Z5962,(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2224,(R Z7065 u47 47),Z2224,Z2224⟩,Z3209⟩,⟨⟨(R u4 Z561 4),Z4978,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z6254,Z1469,Z1469⟩,⟨(R Z2503 u128 128),(R (R (R Z7289 u46 46) u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3581⟩,⟨⟨Z758,Z5331,Z758,Z758⟩,⟨Z1789,(R (R Z6568 u64 64) u128 128),Z1789,Z1789⟩,⟨(R u53 Z2736 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4502 u60 60) u124 124),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1110 86),(R Z5746 u103 103),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2070,(R Z6914 u47 47),Z2070,Z2070⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z4854 u78 78) u103 103),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1299,Z6030,Z1299,Z1299⟩,⟨Z2247,Z7093,Z2247,Z2247⟩,Z3337⟩,⟨⟨Z602,(R Z5030 u109 109),Z602,Z602⟩,⟨Z1510,Z6326,Z1510,Z1510⟩,⟨Z2607,(R Z7359 u47 47),Z2607,Z2607⟩,Z3633⟩,⟨⟨(R u1 Z814 1),(R Z5393 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z6666,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R (R Z7672 u64 64) u128 128),Z2753,Z2753⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),(R Z5538 u103 103),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1887 53),Z6732,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2817 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4682 u60 60) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1135,(R Z5828 u109 109),Z1135,Z1135⟩,⟨(R u106 Z2167 106),(R (R Z6981 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2981 121)⟩,⟨⟨Z461,(R Z4894 u78 78),Z461,Z461⟩,⟨Z1339,Z6126,Z1339,Z1339⟩,⟨(R u106 Z2391 106),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3415⟩,⟨⟨Z666,Z5206,Z666,Z666⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6402,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2667,Z7428,Z2667,Z2667⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4190,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5578 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1967,Z6783,Z1967,Z1967⟩,⟨(R Z2881 u64 64),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z301,(R (R Z4743 u78 78) u109 109),Z301,Z301⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5861 u60 60) u124 124),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u106 Z2186 106),(R (R Z7031 u46 46) u47 47),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u91 Z531 91),(R Z4944 u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6206,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7244 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3493⟩,⟨⟨Z736,(R Z5288 u109 109),Z736,Z736⟩,⟨(R Z1738 u42 42),(R (R Z6492 u64 64) u128 128),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2716 u124 124),(R Z7484 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4278,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R Z5717 u103 103) u109 109),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2033,(R Z6874 u46 46),Z2033,Z2033⟩,⟨(R u57 Z2918 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,Z5978,Z1235,Z1235⟩,⟨Z2230,Z7071,Z2230,Z2230⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u68 Z574 68),(R (R Z4999 u60 60) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R Z6282 u47 47),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7298 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3587⟩,⟨⟨(R Z779 u32 32),Z5338,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1805,(R (R (R Z6597 u64 64) u95 95) u128 128),Z1805,Z1805⟩,⟨(R u117 Z2740 117),(R (R Z7577 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4544 u60 60) u103 103) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u86 Z1116 86),(R (R (R Z5751 u60 60) u103 103) u124 124),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2076,(R Z6929 u47 47),Z2076,Z2076⟩,(R u121 Z2938 121)⟩,⟨⟨Z384,(R (R Z4858 u78 78) u103 103),Z384,Z384⟩,⟨Z1309,Z6046,Z1309,Z1309⟩,⟨(R (R Z2268 u42 42) u60 60),Z7122,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3353⟩,⟨⟨Z619,(R Z5034 u109 109),Z619,Z619⟩,⟨(R u96 Z1530 96),Z6342,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2611,(R (R Z7367 u47 47) u95 95),Z2611,Z2611⟩,Z3641⟩,⟨⟨(R u65 Z849 65),(R (R Z5400 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R Z6678 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2758 53),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z890 u22 22),(R (R Z5415 u60 60) u124 124),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u68 Z1857 68),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7719 u46 46),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4610 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1122 86),(R Z5795 u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R Z2081 u103 103),(R Z6942 u46 46),(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z415 65),(R Z4874 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z6086 u46 46),Z1322,Z1322⟩,⟨(R u106 Z2279 106),Z7135,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3375⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5044 u60 60) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1567,Z6354,Z1567,Z1567⟩,⟨Z2645,(R (R Z7387 u64 64) u128 128),Z2645,Z2645⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4068,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z5555,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,Z6742,Z1937,Z1937⟩,⟨(R u53 Z2822 53),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4698 u60 60) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1158,(R (R (R Z5835 u60 60) u109 109) u124 124),Z1158,Z1158⟩,⟨(R u106 Z2175 106),(R (R Z7005 u46 46) u95 95),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u106 Z482 106),(R Z4900 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u91 Z1376 91),Z6146,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2446,(R Z7185 u47 47),Z2446,Z2446⟩,Z3424⟩,⟨⟨Z708,Z5251,Z708,Z708⟩,⟨Z1659,Z6426,Z1659,Z1659⟩,⟨Z2679,Z7451,Z2679,Z2679⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4224 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5585 u60 60) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1973,Z6823,Z1973,Z1973⟩,⟨Z2901,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z321,(R (R (R Z4748 u60 60) u78 78) u124 124),Z321,Z321⟩,⟨(R u86 Z1212 86),Z5868,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2210 u47 47),Z7042,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z546,Z4967,Z546,Z546⟩,⟨(R u91 Z1423 91),Z6226,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2487,Z7265,Z2487,Z2487⟩,Z3503⟩,⟨⟨Z746,(R (R Z5295 u60 60) u124 124),Z746,Z746⟩,⟨(R u106 Z1755 106),(R Z6520 u46 46),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2723 53),(R (R Z7511 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4303 u60 60) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),(R (R Z5728 u103 103) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2044,(R (R Z6883 u64 64) u128 128),Z2044,Z2044⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z353 4),(R Z4844 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z6002,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,(R Z7078 u46 46),Z2236,Z2236⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u68 Z586 68),(R Z5008 u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1496 u95 95),Z6298,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2560,(R (R Z7306 u64 64) u128 128),Z2560,Z2560⟩,Z3595⟩,⟨⟨(R u96 Z790 96),(R (R (R Z5370 u60 60) u103 103) u124 124),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1817 u103 103),Z6630,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2745 117),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3984 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z903 86),Z5523,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1863 68),(R (R Z6710 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2787 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4639 u60 60) u109 109) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1126 86),(R (R Z5811 u60 60) u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6958 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4881 u78 78) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,(R (R Z6100 u64 64) u128 128),Z1329,Z1329⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7151 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3384⟩,⟨⟨Z654,(R (R Z5051 u60 60) u124 124),Z654,Z654⟩,⟨(R (R Z1574 u27 27) u32 32),Z6374,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2658,(R (R Z7392 u46 46) u47 47),Z2658,Z2658⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4104,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z973 4),(R Z5562 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,(R (R Z6763 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u117 Z2843 117),(R (R (R Z7796 u64 64) u95 95) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4726 u60 60) u124 124),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1174,(R (R Z5844 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u106 Z2179 106),(R (R Z7015 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z515,(R Z4929 u109 109),Z515,Z515⟩,⟨(R (R u91 Z1388 91) u95 95),Z6162,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R (R Z2451 u103 103) u109 109),(R Z7193 u95 95),(R (R Z2451 u103 103) u109 109),(R (R Z2451 u103 103) u109 109)⟩,Z3430⟩,⟨⟨Z716,(R Z5264 u103 103),Z716,Z716⟩,⟨(R u65 Z1698 65),Z6450,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2698,(R Z7464 u46 46),Z2698,Z2698⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4241 u60 60) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5662 u103 103),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,(R (R Z6847 u64 64) u128 128),Z1984,Z1984⟩,⟨Z2908,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R Z332 u103 103),(R Z4782 u78 78),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R (R Z5872 u60 60) u124 124),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2220,Z7058,Z2220,Z2220⟩,(R Z3205 u128 128)⟩,⟨⟨(R u4 Z555 4),Z4975,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1447,Z6238,Z1447,Z1447⟩,⟨Z2495,(R (R Z7282 u64 64) u128 128),Z2495,Z2495⟩,Z3547⟩,⟨⟨(R Z755 u95 95),(R (R Z5311 u60 60) u124 124),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1782,(R Z6558 u47 47),Z1782,Z1782⟩,⟨(R u53 Z2729 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4412 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1103 86),(R (R (R Z5735 u60 60) u103 103) u124 124),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2056,Z6901,Z2056,Z2056⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z367 68),(R Z4848 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z6022,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2240,Z7087,Z2240,Z2240⟩,Z3323⟩,⟨⟨(R u68 Z592 68),Z5025,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1500,(R Z6314 u95 95),Z1500,Z1500⟩,⟨Z2601,(R Z7349 u46 46),Z2601,Z2601⟩,Z3613⟩,⟨⟨(R u96 Z804 96),(R (R Z5387 u60 60) u124 124),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1827 4),(R (R Z6650 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4008 u78 78) u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z938 u27 27),Z5531,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1874 53),Z6725,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2807 53),(R Z7755 u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4676,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1130,(R (R (R Z5820 u60 60) u109 109) u124 124),Z1130,Z1130⟩,⟨(R u106 Z2163 106),Z6976,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z431 65),(R Z4890 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z6114,Z1336,Z1336⟩,⟨(R u106 Z2385 106),(R (R Z7166 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3390⟩,⟨⟨Z660,Z5056,Z660,Z660⟩,⟨(R u96 Z1646 96),(R Z6390 u47 47),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2663,(R (R Z7397 u64 64) u128 128),Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4116,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),(R (R Z5569 u60 60) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1964,(R Z6775 u46 46),Z1964,Z1964⟩,⟨Z2871,Z7806,Z2871,Z2871⟩⟩,⟨⟨(R Z276 u78 78),(R Z4739 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1180 u95 95),(R (R Z5854 u60 60) u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2183 106),(R (R Z7026 u64 64) u128 128),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 Z525 91),Z4938,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R (R u91 Z1392 91) u95 95),Z6178,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7214 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3472⟩,⟨⟨Z732,(R Z5277 u109 109),Z732,Z732⟩,⟨(R Z1734 u42 42),(R Z6482 u47 47),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2713 u124 124),(R Z7475 u46 46),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4250,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5699 u60 60) u124 124),Z1023,Z1023⟩,⟨(R Z2003 u47 47),(R (R Z6868 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4814 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u86 Z1224 86),Z5966,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2225,Z7066,Z2225,Z2225⟩,Z3211⟩,⟨⟨(R u4 Z563 4),(R Z4991 u103 103),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z6266,Z1470,Z1470⟩,⟨(R Z2505 u128 128),(R (R (R Z7291 u47 47) u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3583⟩,⟨⟨Z762,(R Z5332 u109 109),Z762,Z762⟩,⟨Z1790,(R Z6578 u95 95),Z1790,Z1790⟩,⟨(R u117 Z2737 117),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4520 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1113 86),(R (R (R Z5747 u60 60) u103 103) u124 124),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2071,(R (R Z6916 u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4855 u78 78) u103 103),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1300,Z6034,Z1300,Z1300⟩,⟨Z2249,(R (R Z7094 u64 64) u128 128),Z2249,Z2249⟩,Z3341⟩,⟨⟨Z603,(R Z5031 u109 109),Z603,Z603⟩,⟨Z1519,Z6330,Z1519,Z1519⟩,⟨Z2608,Z7360,Z2608,Z2608⟩,Z3635⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5394 u60 60) u109 109) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R (R Z6670 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z945 91),(R (R (R Z5539 u60 60) u103 103) u124 124),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1903 117),Z6733,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2818 53),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4683 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R (R Z5829 u60 60) u109 109) u124 124),Z1137,Z1137⟩,⟨(R u106 Z2169 106),Z6990,(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4895 u60 60) u78 78) u124 124),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1340,Z6130,Z1340,Z1340⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z7172 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3417⟩,⟨⟨Z669,(R Z5224 u103 103),Z669,Z669⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6406,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2670,(R Z7430 u46 46),Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4192,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5581 u60 60) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z6787,Z1968,Z1968⟩,⟨(R Z2883 u64 64),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z302,(R Z4744 u78 78),Z302,Z302⟩,⟨(R (R Z1206 u22 22) u32 32),Z5862,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u106 Z2187 106),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z532,Z4948,Z532,Z532⟩,⟨(R (R Z1418 u27 27) u60 60),Z6210,(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2481,(R (R Z7247 u64 64) u128 128),Z2481,Z2481⟩,Z3495⟩,⟨⟨Z738,(R (R (R Z5289 u60 60) u109 109) u124 124),Z738,Z738⟩,⟨(R u106 Z1743 106),Z6494,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2717 u124 124),(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3760⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4286,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5721 u103 103),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2035,(R (R Z6878 u46 46) u47 47),Z2035,Z2035⟩,⟨(R u57 Z2920 57),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4824 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),Z5982,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2232,Z7072,Z2232,Z2232⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u68 Z577 68),Z5000,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,Z6286,Z1479,Z1479⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7301,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3589⟩,⟨⟨Z780,Z5339,Z780,Z780⟩,⟨(R Z1813 u103 103),(R (R (R Z6598 u64 64) u95 95) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2741 117),(R (R Z7587 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3831⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4548 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1117 86),(R Z5752 u103 103),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z2077 u103 103),(R (R Z6931 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u121 Z2939 121)⟩,⟨⟨Z387,(R (R Z4868 u78 78) u109 109),Z387,Z387⟩,⟨Z1316,Z6054,Z1316,Z1316⟩,⟨(R u106 Z2269 106),(R Z7124 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3355⟩,⟨⟨Z637,(R Z5035 u109 109),Z637,Z637⟩,⟨(R u86 Z1531 86),(R (R Z6345 u64 64) u128 128),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2613,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2613,Z2613⟩,Z3642⟩,⟨⟨Z859,(R (R Z5405 u60 60) u124 124),Z859,Z859⟩,⟨(R u68 Z1848 68),Z6682,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z895 86),(R (R Z5416 u60 60) u124 124),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1859 68),(R Z6702 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2784 117),(R (R Z7727 u46 46) u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4612 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1123 86),(R (R Z5799 u60 60) u124 124),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2082,(R Z6943 u47 47),Z2082,Z2082⟩,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4878 u78 78) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z6090 u47 47),Z1325,Z1325⟩,⟨(R u106 Z2281 106),(R (R Z7136 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3376⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z5046,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1568,Z6358,Z1568,Z1568⟩,⟨Z2646,(R Z7388 u46 46),Z2646,Z2646⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4080 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z961 91),(R (R Z5556 u60 60) u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1945 u46 46),(R Z6744 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2833 117),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z225,(R (R Z4699 u60 60) u124 124),Z225,Z225⟩,⟨Z1161,(R (R (R Z5836 u60 60) u109 109) u124 124),Z1161,Z1161⟩,⟨(R u106 Z2176 106),(R (R Z7006 u47 47) u95 95),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4901 u60 60) u78 78) u124 124),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1377 91),Z6150,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2448 u103 103) u109 109),(R (R Z7187 u64 64) u128 128),(R (R Z2448 u103 103) u109 109),(R (R Z2448 u103 103) u109 109)⟩,Z3425⟩,⟨⟨Z710,(R Z5259 u103 103),Z710,Z710⟩,⟨(R u1 Z1663 1),Z6430,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R (R Z7452 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4228,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z5586,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1974,(R Z6825 u46 46),Z1974,Z1974⟩,⟨Z2904,(R (R Z7832 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨Z328,(R Z4749 u78 78),Z328,Z328⟩,⟨(R u96 Z1213 96),(R (R Z5869 u60 60) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2215 u47 47),Z7048,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4968 u103 103),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z6230 u64 64) u128 128),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2489,(R (R Z7271 u64 64) u128 128),Z2489,Z2489⟩,Z3505⟩,⟨⟨Z749,Z5303,Z749,Z749⟩,⟨Z1761,Z6526,Z1761,Z1761⟩,⟨(R u53 Z2724 53),Z7516,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4310,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),(R (R (R (R Z5729 u60 60) u103 103) u109 109) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2050,(R Z6897 u46 46),Z2050,Z2050⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z361 68),(R Z4845 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6006,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2237,Z7080,Z2237,Z2237⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5009 u60 60) u103 103) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1497 u95 95),Z6302,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2576,(R Z7339 u46 46),Z2576,Z2576⟩,Z3596⟩,⟨⟨(R u96 Z792 96),(R Z5371 u103 103),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1818,Z6634,Z1818,Z1818⟩,⟨(R u117 Z2747 117),(R (R Z7632 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3988 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z908 86),Z5525,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1864 68),(R (R Z6712 u64 64) u128 128),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4640 u60 60) u109 109) u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u86 Z1127 86),Z5812,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6968 u47 47),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4882 u78 78) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1331,Z6102,Z1331,Z1331⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7157 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3385⟩,⟨⟨Z655,Z5052,Z655,Z655⟩,⟨(R (R Z1576 u27 27) u32 32),Z6378,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨Z2659,(R Z7393 u46 46),Z2659,Z2659⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1959,Z6764,Z1959,Z1959⟩,⟨(R u117 Z2845 117),(R Z7799 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z254 u22 22),Z4729,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R Z1176 u95 95),(R (R Z5847 u60 60) u124 124),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u106 Z2180 106),(R (R Z7021 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z517 u27 27),Z4933,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z6166 u64 64) u128 128),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R Z2453 u103 103) u109 109),Z7197,(R (R Z2453 u103 103) u109 109),(R (R Z2453 u103 103) u109 109)⟩,Z3469⟩,⟨⟨Z717,(R (R (R Z5265 u60 60) u103 103) u124 124),Z717,Z717⟩,⟨(R u65 Z1700 65),Z6470,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R (R Z7467 u64 64) u128 128),Z2699,Z2699⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4242 u60 60) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z5679,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u47 47),(R (R Z6852 u46 46) u95 95),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2909 u128 128),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4795 u78 78),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u86 Z1221 86),Z5954,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2221,Z7062,Z2221,Z2221⟩,(R Z3206 u128 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z4976 u60 60) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1450,Z6242,Z1450,Z1450⟩,⟨Z2498,(R (R Z7286 u64 64) u128 128),Z2498,Z2498⟩,Z3550⟩,⟨⟨(R Z756 u95 95),Z5312,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1787,Z6562,Z1787,Z1787⟩,⟨(R u53 Z2732 53),(R Z7553 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4416,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1105 86),(R (R (R Z5740 u60 60) u103 103) u124 124),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2067,Z6902,Z2067,Z2067⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4851 u78 78) u103 103) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1280 121),(R (R Z6026 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2241,Z7089,Z2241,Z2241⟩,Z3327⟩,⟨⟨Z595,(R (R Z5026 u60 60) u124 124),Z595,Z595⟩,⟨Z1506,Z6318,Z1506,Z1506⟩,⟨Z2602,(R Z7350 u47 47),Z2602,Z2602⟩,Z3620⟩,⟨⟨(R Z806 u78 78),Z5388,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1828 4),Z6654,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z940,(R Z5533 u103 103),Z940,Z940⟩,⟨(R u53 Z1879 53),(R Z6727 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2808 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4680,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1132,(R Z5823 u109 109),Z1132,Z1132⟩,⟨(R u106 Z2164 106),(R Z6979 u47 47),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2979 121)⟩,⟨⟨Z436,(R (R (R Z4891 u60 60) u78 78) u124 124),Z436,Z436⟩,⟨Z1337,Z6118,Z1337,Z1337⟩,⟨(R u106 Z2386 106),(R (R Z7167 u46 46) u47 47),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3412⟩,⟨⟨Z663,Z5194,Z663,Z663⟩,⟨(R u96 Z1649 96),Z6394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2665,Z7399,Z2665,Z2665⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4118,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z5575,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1965,(R (R Z6778 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2878,(R (R Z7807 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z281,(R (R Z4740 u78 78) u103 103),Z281,Z281⟩,⟨(R Z1181 u95 95),(R (R Z5857 u60 60) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2184 106),(R Z7027 u46 46),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z526,Z4940,Z526,Z526⟩,⟨(R (R u91 Z1393 91) u95 95),Z6182,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z7234 u46 46),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3488⟩,⟨⟨Z733,Z5281,Z733,Z733⟩,⟨Z1735,Z6486,Z1735,Z1735⟩,⟨(R Z2714 u124 124),Z7477,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4252,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5702 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2030,(R Z6870 u46 46),Z2030,Z2030⟩,⟨(R u57 Z2916 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4818 u78 78) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1226 96),Z5970,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2226,(R (R Z7067 u64 64) u128 128),Z2226,Z2226⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u4 Z564 4),Z4993,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1471,Z6270,Z1471,Z1471⟩,⟨(R Z2506 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3585⟩,⟨⟨Z771,Z5336,Z771,Z771⟩,⟨Z1793,(R Z6582 u95 95),Z1793,Z1793⟩,⟨(R u117 Z2738 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4540 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u86 Z1114 86),(R Z5748 u103 103),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2072,(R Z6923 u95 95),Z2072,Z2072⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z378 68),(R (R (R (R Z4856 u60 60) u78 78) u103 103) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1302,Z6038,Z1302,Z1302⟩,⟨(R Z2264 u42 42),(R Z7114 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3351⟩,⟨⟨Z609,(R Z5032 u109 109),Z609,Z609⟩,⟨(R u96 Z1527 96),(R Z6334 u46 46),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2609,(R (R Z7361 u64 64) u128 128),Z2609,Z2609⟩,Z3637⟩,⟨⟨(R u65 Z843 65),(R Z5395 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R (R Z6672 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4046 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z948 91),(R Z5540 u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),Z6734,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2819 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4690,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R (R Z5832 u60 60) u109 109) u124 124),Z1146,Z1146⟩,⟨(R u106 Z2171 106),(R (R Z6991 u64 64) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2999⟩,⟨⟨(R Z464 u42 42),(R Z4896 u78 78),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1369 91),(R Z6134 u95 95),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2433,Z7173,Z2433,Z2433⟩,Z3418⟩,⟨⟨Z705,(R (R Z5232 u60 60) u124 124),Z705,Z705⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6410,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2672,(R (R Z7433 u64 64) u128 128),Z2672,Z2672⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4200,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z5582,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1970,(R Z6789 u46 46),Z1970,Z1970⟩,⟨Z2891,(R (R Z7817 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z303,(R Z4745 u78 78),Z303,Z303⟩,⟨(R Z1207 u32 32),(R (R Z5863 u60 60) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2188 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u91 Z535 91),(R (R Z4949 u60 60) u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),Z6214,(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2482,(R (R Z7256 u64 64) u128 128),Z2482,Z2482⟩,Z3498⟩,⟨⟨Z740,(R Z5290 u109 109),Z740,Z740⟩,⟨Z1744,Z6506,Z1744,Z1744⟩,⟨(R Z2718 u124 124),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4294,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5722 u60 60) u103 103) u124 124),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2036,(R Z6879 u46 46),Z2036,Z2036⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z347 4),(R Z4825 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5986,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2233,(R Z7073 u95 95),Z2233,Z2233⟩,(R Z3237 u47 47)⟩,⟨⟨(R u68 Z580 68),Z5001,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1481,(R (R Z6290 u64 64) u128 128),Z1481,Z1481⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7303 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3591⟩,⟨⟨(R Z781 u32 32),(R (R Z5360 u60 60) u124 124),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1814 u103 103),(R (R (R Z6600 u64 64) u95 95) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2742 117),(R (R Z7596 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4604,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1118 86),(R Z5792 u109 109),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z2078 u103 103),Z6934,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z389 1),(R Z4871 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1317,Z6074,Z1317,Z1317⟩,⟨(R u106 Z2270 106),Z7126,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3357⟩,⟨⟨Z639,(R (R Z5039 u60 60) u124 124),Z639,Z639⟩,⟨(R u96 (R u86 Z1537 86) 96),(R (R Z6346 u64 64) u128 128),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2623,(R (R Z7376 u64 64) u128 128),Z2623,Z2623⟩,Z3644⟩,⟨⟨Z864,(R (R Z5409 u60 60) u124 124),Z864,Z864⟩,⟨(R u68 Z1851 68),(R (R Z6686 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28004 ok28004)
