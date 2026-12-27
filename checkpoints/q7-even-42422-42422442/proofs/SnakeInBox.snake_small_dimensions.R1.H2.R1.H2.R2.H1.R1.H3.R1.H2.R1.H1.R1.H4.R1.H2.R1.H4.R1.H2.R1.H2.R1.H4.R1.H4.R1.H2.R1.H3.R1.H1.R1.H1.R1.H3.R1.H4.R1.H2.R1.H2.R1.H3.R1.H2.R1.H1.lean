import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s38613 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477755949) (lf 7379508369780556333096) (lf 59927477755949) (lf 59927477755949)) (node (lf 100949364644899552838074382) (lf 950356288330924052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399415980) (lf 7010528438015769264142) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 10403029131) (lf 954852741804097566) (lf 10403029131) (lf 10403029131)) (node (lf 105564995944616) (lf 9150512896649229615148) (lf 105564995944616) (lf 105564995944616)) (node (lf 974919) (lf 1826876) (lf 974919) (lf 974919)) (node (lf 66528306045013) (lf 792724804620124198) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 18791202836) (lf 954868679756480547) (lf 18791202836) (lf 18791202836)) (node (lf 137451705614506) (lf 9298086860234290741312) (lf 137451705614506) (lf 137451705614506)) (node (lf 778271) (lf 8560081958509419560968) (lf 778271) (lf 778271)) (node (lf 17114816747) (lf 8707655926492527198244) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412526040113556504708) (lf 9371702681051725103134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6912811079) (lf 9298276037806919712880) (lf 6912811079) (lf 6912811079)) (node (lf 16040911047) (lf 855775198061248550) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 104465416306736) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 7822320299542938452008) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 663631) (lf 130856850292846) (lf 663631) (lf 663631)) (node (lf 140203773452495) (lf 130851414065166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5301854223) (lf 878296496611885096) (lf 5301854223) (lf 5301854223)) (node (lf 29140480991253) (lf 9372062976718496792620) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 639588122027474952) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205941) (lf 1044931881311469616) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 19059408916) (lf 927851487487967304) (lf 19059408916) (lf 19059408916)) (node (lf 8523358271) (lf 9372081002112122585152) (lf 8523358271) (lf 8523358271)) (node (lf 1013431976714698912) (lf 129751499767816) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139105000128748) (lf 8781505953182282924068) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 57727112241161) (lf 8855247890182446678046) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 1044951121154342920) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 1044931879969292336) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 13154844740) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449436175) (lf 9150666016837537234984) (lf 7449436175) (lf 7449436175)) (node (lf 7584096337) (lf 1004407181648838694) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488510795824) (lf 792714902304587796) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 149536802717704) (lf 900827139401121836) (lf 149536802717704) (lf 149536802717704)) (node (lf 134702591025317) (lf 7822347327737772490804) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454554312) (lf 6051198663690790535176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130803) (lf 1044939577892864062) (lf 16712130803) (lf 16712130803))) (node (node (lf 8191210140077751713934) (lf 1117009266760155220) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 9372026963314640552008) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925283) (lf 101165003014164) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 12349390886) (lf 3162371) (lf 3162371))) (node (node (lf 128104447402121) (lf 9371846796239801221150) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 12349177939) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 134149814779964) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260741) (lf 114362363281476) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2751537157) (lf 3539327) (lf 2751537157) (lf 2751537157)) (node (lf 532529) (lf 7600923344060025405484) (lf 532529) (lf 532529)) (node (lf 64327135043605) (lf 1062972119417978928) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919390896) (lf 7674728321559367811092) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 696341) (lf 954862087988478004) (lf 696341) (lf 696341)) (node (lf 136902151184565) (lf 9298239976024551850036) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056415) (lf 8560027915313891016712) (lf 2056415) (lf 2056415)) (node (lf 136904835801273) (lf 828753601907441700) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88253503491431971867082756) (lf 1135039055815114819) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 8855446078252865290324) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 129753110642796) (lf 15906676933) (lf 15906676933)) (node (lf 3424537) (lf 11408998442) (lf 3424537) (lf 3424537))) (node (node (lf 8560118009301034107016) (lf 9298239963929923944478) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893197963) (lf 1004392886386851854) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 15838838892) (lf 1941613) (lf 1941613)) (lf 3440975)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 130304007577771) (lf 8855247895680004816936) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405666967695) (lf 1062972117538930708) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 8781442890692871716878) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476787339) (lf 1008893184392585246) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685160) (lf 8855392013067104190508) (lf 131954281685160) (lf 131954281685160)) (node (lf 1777863) (lf 1062972120760156228) (lf 1777863) (lf 1777863)) (node (lf 112434528969722038816768052) (lf 1071947981517602854) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269787) (lf 1008911876090232867) (lf 1269787) (lf 1269787)) (node (lf 1126004372394033306) (lf 9150539929242110165056) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826975) (lf 1062950676256882696) (lf 1826975) (lf 1826975)) (node (lf 2072701) (lf 8560090981101837107236) (lf 2072701) (lf 2072701))) (node (node (lf 843815) (lf 7600833264370896437278) (lf 843815) (lf 843815)) (node (lf 13490512007) (lf 76974941429768) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 101166479409194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424553) (lf 9003074054247129382960) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 7449485355) (lf 9371846801737359360040) (lf 7449485355) (lf 7449485355)) (node (lf 62128917192783) (lf 1004399484933111844) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374734) (lf 801728704534691860) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124955787) (lf 954870334661230632) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325524299813) (lf 7822284277342989189172) (lf 64325524299813) (lf 64325524299813)) (node (lf 6510288969) (lf 792710509358350344) (lf 6510288969) (lf 6510288969)) (node (lf 139104664330421) (lf 11812470832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1288081174635470862) (lf 1117002671837872200) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 516127) (lf 9150512912042392404040) (lf 516127) (lf 516127)) (node (lf 942187) (lf 738668413609869326) (lf 942187) (lf 942187)) (node (lf 139104597410012) (lf 765703200144965670) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 57727649128457) (lf 7379562407478526738462) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 9127485448) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803301) (lf 11812306992) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 16376070260) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 7449600015) (lf 9372062974519473537064) (lf 7449600015) (lf 7449600015)) (node (lf 132506252353737) (lf 14966636582) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 828760197903564820) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 149538950479880) (lf 1008913530458210348) (lf 149538950479880) (lf 149538950479880)) (node (lf 1098979476296319140) (lf 9298086853637220974644) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1007699) (lf 7231790284410349322248) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 12751994942) (lf 17114783975) (lf 17114783975))) (node (node (lf 123158188531870) (lf 1144030866671910996) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691389105) (lf 8265096221399022469198) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315726437) (lf 936830095749414932) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 8560172046994641551398) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 9298086841542593069086) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443769540) (lf 14966423612) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 1062953975060201534) (lf 7449976939) (lf 7449976939)) (node (lf 3408201) (lf 129756331606096) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899282953) (lf 878294296917508126) (lf 4899282953) (lf 4899282953)) (node (lf 3288703017) (lf 9150449846254446313516) (lf 3288703017) (lf 3288703017)) (node (lf 134704738771093) (lf 14966718512) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 134150351650836) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 1008905283517022260) (lf 117110136283269) (lf 117110136283269)) (node (lf 1116998273120764072) (lf 9372080995515052818484) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1728667) (lf 6567788562548890320904) (lf 1728667) (lf 1728667)) (node (lf 9187586568371679461560) (lf 91270471270436) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88255274414894044026257412) (lf 1144050657881211000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5704851525) (lf 9150666041026793046100) (lf 5704851525) (lf 5704851525)) (node (lf 15369543845) (lf 765702106002047012) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 134151828045866) (lf 3375389) (lf 3375389))) (node (node (lf 11611234443) (lf 9372080983420424912926) (lf 11611234443) (lf 11611234443)) (node (lf 7315529797) (lf 122607895691278) (lf 7315529797) (lf 7315529797)) (node (lf 8389500973) (lf 747685508603494414) (lf 8389500973) (lf 8389500973)) (lf 3375445)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 97318390243469) (lf 7379562412976084877352) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 122607358967856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 936826793187835918) (lf 8523735143) (lf 8523735143))) (node (node (lf 94567463469188) (lf 1080971123556745246) (lf 94567463469188) (lf 94567463469188)) (node (lf 12148170899) (lf 8855446056262632734764) (lf 12148170899) (lf 12148170899)) (node (lf 2023635) (lf 1071984269629177960) (lf 2023635) (lf 2023635)) (node (lf 136905641320629) (lf 855777398426681386) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671579275) (lf 1080969474624847936) (lf 10671579275) (lf 10671579275)) (node (lf 8389140541) (lf 9150593972437638709312) (lf 8389140541) (lf 8389140541)) (node (lf 193520556818520) (lf 1044909887320457224) (lf 193520556818520) (lf 193520556818520)) (node (lf 68727329366077) (lf 1044936279626416164) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1035920284480454790) (lf 9150359766565317345310) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 950349690455752712) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1044928581434409002) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162419) (lf 101167015624754) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3539313) (lf 11074084997) (lf 11074084997)) (node (lf 4228259855) (lf 8855392010868080934952) (lf 4228259855) (lf 4228259855)) (node (lf 7583965257) (lf 1044951123033391140) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 828752501322055700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113259295359110) (lf 1134999473396146216) (lf 113259295359110) (lf 113259295359110)) (node (lf 11363716799950764670996) (lf 9298023803242437673012) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 729161) (lf 936825697434468360) (lf 729161) (lf 729161)) (node (lf 9298276040563618382004) (lf 129754721419372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 88521357582479) (lf 954876383787122766) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575583) (lf 8855392028460266979400) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 855762003921715214) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 7010555472807673069606) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 101716168335525) (lf 8855301933377975222302) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 116008409989140) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 114361558466640) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375425) (lf 13153894460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 1450033) (lf 7600869300864496861228) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670280) (lf 14161362986) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507191877809) (lf 97866467393556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 1135014320024813612) (lf 10403094675) (lf 10403094675)) (node (lf 4228276263) (lf 9150539922645040398388) (lf 4228276263) (lf 4228276263)) (node (lf 1007643) (lf 855771899257929736) (lf 1007643) (lf 1007643)) (node (lf 1693419988264583256) (lf 1062963872007028816) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 319523) (lf 1117015863829921888) (lf 319523) (lf 319523)) (node (lf 869299194036617376) (lf 9371900865823608832078) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852564549) (lf 90170692042788) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 7674638261661448142890) (lf 3375377) (lf 3375377))) (node (node (lf 128105521225897) (lf 9150539910550412492830) (lf 128105521225897) (lf 128105521225897)) (node (lf 8560262142083443769480) (lf 122609506287696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 1062957273595084868) (lf 15906726091) (lf 15906726091)) (node (lf 3375437) (lf 130857453863016) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109960357789828) (lf 878296495940796446) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477609) (lf 8265042159511796252716) (lf 4362477609) (lf 4362477609)) (node (lf 8117540287063797563540) (lf 134154580066420) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 101166076919844) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087049461892) (lf 1135006070465789987) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1116998273120764072) (lf 8855337980866691924032) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 9224371956932425629850) (lf 91268592222216) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 7674611236765148987428) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517145063557) (lf 7084306415907579953182) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377182341) (lf 9372062998708729348180) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047274567) (lf 882795696313892900) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 1044936280431722544) (lf 3490077) (lf 3490077))) (node (node (lf 26941055131685) (lf 7600833269868454576168) (lf 26941055131685) (lf 26941055131685)) (node (lf 182526178574404) (lf 1044957718626762766) (lf 182526178574404) (lf 182526178574404)) (node (lf 139104127639725) (lf 855771899660582926) (lf 139104127639725) (lf 139104127639725)) (lf 3490133)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 792728653582860428) (lf 8855301938875533361192) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 122608298491966) (lf 1712209) (lf 1712209)) (node (lf 140203907735783) (lf 104463134605326) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 94567463469188) (lf 1134993975838007326) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 9150666019036560490540) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 1099008066416705644) (lf 1630359) (lf 1630359)) (node (lf 139104933028069) (lf 11409817642) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 4093861909) (lf 1135012670153392192) (lf 4093861909) (lf 4093861909)) (node (lf 11658900736126696718380) (lf 9298239982621621616704) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 123709622460577) (lf 107761266884616) (lf 123709622460577) (lf 123709622460577)) (node (lf 1711436585663037500) (lf 1044925280483246116) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 22542605918217) (lf 7379508364282998194206) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 1004399483054063624) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 96766418976816) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326259) (lf 134152364916786) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 2886000655) (lf 8855446054063609479208) (lf 2886000655) (lf 2886000655)) (node (lf 925777) (lf 1004396186532397094) (lf 925777) (lf 925777)) (node (lf 62129722695729) (lf 90169885884436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3288457225) (lf 1144006672785104936) (lf 3288457225) (lf 3288457225)) (node (lf 99517816152213) (lf 8855337974269622157364) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 6051171642093026263048) (lf 16711885013) (lf 16711885013)) (node (lf 2023543) (lf 129753110380604) (lf 2023543) (lf 2023543))) (node (node (lf 8191075032088930599054) (lf 1144027568137027662) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139650863194270) (lf 8855446071655795523656) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990887) (lf 9530605582) (lf 1990887) (lf 1990887)) (node (lf 1148555360443547838) (lf 101166210318374) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 97318121824393) (lf 7822320294045380313118) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 122606553497636) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 107761535320124) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506497) (lf 15838576700) (lf 3506497) (lf 3506497)))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 9150395803058917769260) (lf 7583703085) (lf 7583703085)) (node (lf 1728707) (lf 122607358148656) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 855765297222090772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 878307492533633076) (lf 1220629) (lf 1220629)) (node (lf 170432221560870) (lf 9150593965840568942644) (lf 170432221560870) (lf 170432221560870)) (node (lf 1810635) (lf 6125057697579801018376) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 15839002732) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 106115221553312) (lf 9372026966613175435342) (lf 106115221553312) (lf 106115221553312)) (node (lf 16443580645) (lf 12349341836) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 12349423658) (lf 3490065) (lf 3490065))) (node (node (lf 8560118009301034123428) (lf 9150593953745941037086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 876619) (lf 1728652) (lf 876619) (lf 876619)) (node (lf 16040943787) (lf 1071971069919608912) (lf 16040943787) (lf 16040943787)) (lf 3490125))) (node (node (node (lf 109962438189188) (lf 878307491057238046) (lf 109962438189188) (lf 109962438189188)) (node (lf 106114751766697) (lf 9371846803936382615596) (lf 106114751766697) (lf 106114751766697)) (node (lf 729159) (lf 129757338239036) (lf 729159) (lf 729159)) (node (lf 68727597867123) (lf 936838893184614436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671546503) (lf 1144021519816441908) (lf 10671546503) (lf 10671546503)) (node (lf 16845889707) (lf 7822347334334842257472) (lf 16845889707) (lf 16845889707)) (node (lf 138553499295956) (lf 828759097586614280) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599027) (lf 792723698397610020) (lf 16980599027) (lf 16980599027))) (node (node (lf 6641602578041397330052) (lf 8264898036627138740254) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 9372026976508780085344) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 1098968478428069924) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 936845484885508144) (lf 3440927) (lf 3440927))) (node (node (lf 59926403964965) (lf 9150359772062875484200) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 14161133582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 7010501416418004992014) (lf 139104127590573) (lf 139104127590573)) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3440987) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 7600869298665473605672) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967755) (lf 950357387842568212) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930598572) (lf 828759097989267470) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11476770955) (lf 954870333990141982) (lf 11476770955) (lf 11476770955)) (node (lf 1080969475564863656) (lf 9298086849239174463532) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12618104422856315781190) (lf 1071979319612260414) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 66528305913909) (lf 101166211137574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 153937533632520) (lf 954868685058244672) (lf 153937533632520) (lf 153937533632520)) (node (lf 137451705614490) (lf 9371873836529263165504) (lf 137451705614490) (lf 137451705614490)) (node (lf 1843423) (lf 96766150443016) (lf 1843423) (lf 1843423)) (node (lf 2089211) (lf 96768029491236) (lf 2089211) (lf 2089211))) (node (node (lf 1368103) (lf 6641602572536254922782) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9372063014101892137072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 1044926382411153446) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 107763951239216) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 3288686631) (lf 8265042157312772997160) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412361) (lf 1310803) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762366017742) (lf 134149948997646) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 647183) (lf 864783498371137576) (lf 647183) (lf 647183)) (node (lf 64324987412517) (lf 9372080991117006307372) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 87970326577160) (lf 5973385289) (lf 5973385289)) (node (lf 136905641074869) (lf 1062946279820984368) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 7822347338732888768584) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976446263456) (lf 130851011411976) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139105000128732) (lf 8560226089090658467876) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 26940786647049) (lf 9150395795362336374814) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 1044957718224109576) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835915977) (lf 1062946278478807088) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 13960151120) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 4228177935) (lf 9298239969427482083368) (lf 4228177935) (lf 4228177935)) (node (lf 123709085573321) (lf 950367284655325222) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577312605488242360368) (lf 7010555462912068419604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 149538950201352) (lf 954857689941966892) (lf 149538950201352) (lf 149538950201352)) (node (lf 134702591025301) (lf 8265069185507607035956) (lf 134702591025301) (lf 134702591025301)) (node (lf 778315) (lf 6124985639985762959368) (lf 778315) (lf 778315)) (node (lf 17114800375) (lf 1062953976402378814) (lf 17114800375) (lf 17114800375))) (node (node (lf 123708011454623) (lf 1117009268907638868) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047702576) (lf 9298276015816687157320) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 81373256187924) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1044926379994873894) (lf 3285391) (lf 3285391))) (node (node (lf 101716705222821) (lf 7822347315643144585246) (lf 101716705222821) (lf 101716705222821)) (node (lf 128107668971721) (lf 14161477772) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150634525732254580904) (lf 1146940) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 127556503011396) (lf 3342661) (lf 3342661)))) (node (node (node (lf 335881) (lf 756691601501478942) (lf 335881) (lf 335881)) (node (lf 7583834161) (lf 7822284272944942678060) (lf 7583834161) (lf 7583834161)) (node (lf 12544308436063486623812) (lf 1098994319367241776) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1085498367650955440) (lf 9002893894868871446548) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5704687637) (lf 954862082686738484) (lf 5704687637) (lf 5704687637)) (node (lf 136901614280873) (lf 9372026952319524274228) (lf 136901614280873) (lf 136901614280873)) (node (lf 1826971) (lf 90169080578056) (lf 1826971) (lf 1826971)) (node (lf 1121531563521933528) (lf 7010510435711887654948) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414894044227608610) (lf 1135039060579942512) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 130852622270574) (lf 15906676901) (lf 15906676901)) (node (lf 3473689) (lf 107763548586026) (lf 3473689) (lf 3473689))) (node (node (lf 1400875) (lf 9372026940224896368670) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 1004393985898496014) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 15973056622) (lf 8389533805) (lf 8389533805)) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 9150395800859894513704) (lf 95119232770189) (lf 95119232770189)) (node (lf 131405532717199) (lf 14161182740) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523751535) (lf 96766553096206) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624270987) (lf 1008913529518686238) (lf 13624270987) (lf 13624270987)) (node (lf 1080969475564863656) (lf 9150539918246993887276) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023641) (lf 14161576004) (lf 2023641) (lf 2023641)) (node (lf 112434676543674628493180980) (lf 11141382182) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 4362575925) (lf 9298113881832055013440) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 12349145096) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 9002812838871671652388) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 92370185240710) (lf 7822194193255813709854) (lf 92370185240710) (lf 92370185240710)) (node (lf 15503843527) (lf 122604942852104) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 93467884093482) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 129754184122416) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 4228259879) (lf 9298086847040151207976) (lf 4228259879) (lf 4228259879)) (node (lf 6510223439) (lf 950357388916310052) (lf 6510223439) (lf 6510223439)) (node (lf 1144046262788341966) (lf 87970862825492) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 113810124955783) (lf 1008913530189774888) (lf 113810124955783) (lf 113810124955783)) (node (lf 64325524299797) (lf 8265006135112823734324) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967257) (lf 101164466110472) (lf 8120967257) (lf 8120967257)) (node (lf 134705544077493) (lf 97867272781874) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10551960982613777399822) (lf 1135017068199903304) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1040447) (lf 9298086864632337252424) (lf 1040447) (lf 1040447)) (node (lf 106994141370981130044981282) (lf 792711609138413582) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 93469628776486) (lf 2089087) (lf 2089087))) (node (node (lf 10920940892388331929636) (lf 7600923336363444011038) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 99135754527527676485877768) (lf 14161084424) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789388489) (lf 12349177916) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244349) (lf 12751192124) (lf 3244349) (lf 3244349)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 11142112670088564097038) (lf 9372080988917983051816) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 123159329751240) (lf 122607895920682) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507192107185) (lf 801722101559345172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422724115) (lf 1080971124496269356) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 9371873829932193398836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679963) (lf 81372987424776) (lf 679963) (lf 679963)) (node (lf 1144050661371822310) (lf 936856485370658884) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 123158188531870) (lf 1080987063388209187) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691389089) (lf 8855392031758801862734) (lf 106115691389089) (lf 106115691389089)) (node (lf 7852597349) (lf 1062930885316018196) (lf 7852597349) (lf 7852597349)) (node (lf 3514795) (lf 8560226090190170095654) (lf 3514795) (lf 3514795))) (node (node (lf 128105521160357) (lf 9371873817837565493278) (lf 128105521160357) (lf 128105521160357)) (node (lf 7969930299079227113608) (lf 116011631214660) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960523) (lf 1071961174314958910) (lf 7449960523) (lf 7449960523)) (node (lf 3424585) (lf 130855843250256) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110512261111943) (lf 774706000279396382) (lf 110512261111943) (lf 110512261111943)) (node (lf 62125695672361) (lf 9298023798844391161900) (lf 62125695672361) (lf 62125695672361)) (node (lf 134705007206597) (lf 116010422599730) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577896691) (lf 765702107344224292) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966046916740) (lf 1008905279020490804) (lf 98966046916740) (lf 98966046916740)) (node (lf 136352328261812) (lf 7600959383852160712768) (lf 136352328261812) (lf 136352328261812)) (node (lf 2056395) (lf 828753600028393480) (lf 2056395) (lf 2056395)) (node (lf 1121531562716496056) (lf 6494019616045590200356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 99517413531813) (lf 1144052856904466556) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 9298239993616737894484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 792723703766319140) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391773) (lf 828760199782613040) (lf 3391773) (lf 3391773))) (node (node (lf 15772000427) (lf 6641602578033813061672) (lf 15772000427) (lf 15772000427)) (node (lf 1495254455284219972) (lf 116008006680590) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 110016824881924623630630956) (lf 765699907113009166) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3391829)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 130304007577765) (lf 7600923341861002149928) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 14966587452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 9529950222) (lf 8523735119) (lf 8523735119))) (node (node (lf 9463480452) (lf 1116999920575774750) (lf 9463480452) (lf 9463480452)) (node (lf 16308936883) (lf 9150593961442522431532) (lf 16308936883) (lf 16308936883)) (node (lf 1728663) (lf 15571083368) (lf 1728663) (lf 1728663)) (node (lf 139104664576213) (lf 936842191719497770) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1302683) (lf 1080971125838446656) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 9298167925027583557696) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 9127297032) (lf 123709890961617) (lf 123709890961617)) (node (lf 1711436586065756268) (lf 1098979475154960420) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 126455045701766) (lf 9297933719155262193694) (lf 126455045701766) (lf 126455045701766)) (node (lf 44535120453701) (lf 1004392885984198664) (lf 44535120453701) (lf 44535120453701)) (node (lf 66528037642313) (lf 1062942979943923754) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227955) (lf 1098979476094484530) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221568645) (lf 3178869) (lf 13221568645) (lf 13221568645)) (node (lf 7449600049) (lf 9150539916047970631720) (lf 7449600049) (lf 7449600049)) (node (lf 663625) (lf 1044957720103157796) (lf 663625) (lf 663625)) (node (lf 62129856946225) (lf 738671706776043540) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 113260302033034) (lf 1135014319756378152) (lf 113260302033034) (lf 113260302033034)) (node (lf 101716973740197) (lf 9371810779537410097204) (lf 101716973740197) (lf 101716973740197)) (node (lf 991321) (lf 1044912088491556872) (lf 991321) (lf 991321)) (node (lf 9150688575524852891828) (lf 1507488) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 105014166282391) (lf 1008919579315667022) (lf 105014166282391) (lf 105014166282391)) (node (lf 17114341567) (lf 9150539933640156676168) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 936826797214531598) (lf 1876163) (lf 1876163)) (node (lf 14093884494345342271550) (lf 8560081975002093977638) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 92919941079177) (lf 9150449838557864919070) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 14161281164) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 129754721255532) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408193) (lf 1044949469739221052) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 3288703017) (lf 7822230229749414133804) (lf 3288703017) (lf 3288703017)) (node (lf 131956429430984) (lf 14966669354) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856721) (lf 101165002358804) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 864790088797028387) (lf 12013707411) (lf 12013707411)) (node (lf 170428463464486) (lf 9298113875234985246772) (lf 170428463464486) (lf 170428463464486)) (node (lf 12765696389844098957338) (lf 1044923083607834632) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 13872496543863466164312) (lf 1098992669026058320) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 352291) (lf 1117015865977405536) (lf 352291) (lf 352291)) (node (lf 106115624272048) (lf 8855446074954330406990) (lf 106115624272048) (lf 106115624272048)) (node (lf 7852564517) (lf 91270203670566) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 8560081977201117233194) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289417) (lf 9298113863140357341214) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 129756533194860) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 13154484292) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 130857722298476) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812293645844612) (lf 810737553727979550) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446953) (lf 8855337969871575646252) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406036) (lf 1827000) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 90170691387428) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087049461892) (lf 1135006073083625524) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259563) (lf 9150485886046581620800) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 6494019600652427411464) (lf 15101305045) (lf 15101305045)) (node (lf 8523833459) (lf 8560054952304818077732) (lf 8523833459) (lf 8523833459))) (node (node (lf 125906229469349) (lf 7379454321087469649950) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276696404162) (lf 9372081013107238862932) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 936838891842437156) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 1062950678941237296) (lf 3522845) (lf 3522845))) (node (node (lf 33538393350187) (lf 7822194198753371848744) (lf 33538393350187) (lf 33538393350187)) (node (lf 182526178623556) (lf 1062972117136277518) (lf 182526178623556) (lf 182526178623556)) (node (lf 139104396091621) (lf 936836692953399310) (lf 139104396091621) (lf 139104396091621)) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3342691) (lf 1335443) (lf 1335443)) (node (lf 1062946280693907620) (lf 9150449844055423057960) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465225) (lf 116012436684880) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 7674728318260832927758) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11543879812) (lf 1135014319085289502) (lf 11543879812) (lf 11543879812)) (node (lf 33538661834789) (lf 9298239971626505338924) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023575) (lf 15839518828) (lf 2023575) (lf 2023575)) (node (lf 139104933028053) (lf 101166882226224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 19059130388) (lf 1135012667535679552) (lf 19059130388) (lf 19059130388)) (node (lf 1564735) (lf 9372026958916594040896) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 8560226073697495678984) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067245805) (lf 1062939679261163556) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112241189) (lf 7600869293167915466782) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 122607895642120) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 855780695619387440) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391797) (lf 134152767569980) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 7449436199) (lf 9150593959243499175976) (lf 7449436199) (lf 7449436199)) (node (lf 62128917192777) (lf 950356289538883622) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722499121) (lf 7010510426915794632724) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5435940873) (lf 1144021519011135528) (lf 5435940873) (lf 5435940873)) (node (lf 134702322573477) (lf 9150485879449511854132) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101272265) (lf 6493893499862860808200) (lf 15101272265) (lf 15101272265)) (node (lf 8523817079) (lf 134151156957244) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104918) (lf 1008922875703066708) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 9150593976835685220424) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 87970863480852) (lf 1892547) (lf 1892547)) (node (lf 1148555359906676926) (lf 855785095410728998) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 128104984289447) (lf 8265042151815214858270) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912455598217) (lf 122606687715366) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 114358605185084) (lf 136904835670185) (lf 136904835670185)) (node (lf 3522881) (lf 15972810812) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 4362477609) (lf 9297969755648862617644) (lf 4362477609) (lf 4362477609)) (node (lf 1990867) (lf 950367285326413872) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587536) (lf 1098959680723976212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 172051) (lf 900818886352986164) (lf 172051) (lf 172051)) (node (lf 170432221659174) (lf 9298167918430513791028) (lf 170432221659174) (lf 170432221659174)) (node (lf 2056413) (lf 6272631650169745866760) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 15973220462) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400995) (lf 1144037463741677664) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 9298276019115222040654) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 10738565180) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 936842186350624810) (lf 3522833) (lf 3522833))) (node (node (lf 8560081976655523119240) (lf 9298167906335885885470) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614411) (lf 1826956) (lf 614411) (lf 614411)) (node (lf 16846250155) (lf 13959790672) (lf 16846250155) (lf 16846250155)) (lf 3539277))) (node (node (node (lf 1138699) (lf 900827138461597726) (lf 1138699) (lf 1138699)) (node (lf 132503030833321) (lf 7822347323339725979692) (lf 132503030833321) (lf 132503030833321)) (node (lf 974937) (lf 130856849883196) (lf 974937) (lf 974937)) (node (lf 68727597867109) (lf 1062939682751217700) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86871553228934) (lf 900825489529700416) (lf 86871553228934) (lf 86871553228934)) (node (lf 12013887643) (lf 8265069192104676802624) (lf 12013887643) (lf 12013887643)) (node (lf 794719) (lf 792708305234821128) (lf 794719) (lf 794719)) (node (lf 16980599019) (lf 7010555471708161441828) (lf 16980599019) (lf 16980599019))) (node (node (lf 8412526040113757855906) (lf 8855193846986918133790) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026937276495052932) (lf 9298276029010826690656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 11007000612) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 1044931877553012784) (lf 3473695) (lf 3473695))) (node (node (lf 59927477723179) (lf 9297933724652820332584) (lf 59927477723179) (lf 59927477723179)) (node (lf 100948774286038799349235726) (lf 14966439950) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416036) (lf 828753600431046670) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490135))))) (node (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 97318390292645) (lf 7822230227550390878248) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967751) (lf 116008409333780) (lf 131405666967751) (lf 131405666967751)) (node (lf 1135039063399366828) (lf 792711603769704462) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 13624254603) (lf 1008893184392323102) (lf 13624254603) (lf 13624254603)) (node (lf 131953275011240) (lf 9371873825534146887724) (lf 131953275011240) (lf 131953275011240)) (node (lf 1777875) (lf 14966833214) (lf 1777875) (lf 1777875)) (node (lf 68727329169461) (lf 91270203015206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18791202824) (lf 954868679756505152) (lf 18791202824) (lf 18791202824)) (node (lf 137451705548954) (lf 8265096213702441074752) (lf 137451705548954) (lf 137451705548954)) (node (lf 1827023) (lf 8560090965708674318344) (lf 1827023) (lf 1827023)) (node (lf 2056435) (lf 828760198977306660) (lf 2056435) (lf 2056435))) (node (node (lf 335911) (lf 7084324430306089467934) (lf 335911) (lf 335911)) (node (lf 13893181639) (lf 9372081028500401651824) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 11141218342) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 114361021104176) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 4228259883) (lf 9150485872852442087464) (lf 4228259883) (lf 4228259883)) (node (lf 62127843434569) (lf 1826976) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788374758) (lf 738678309751390228) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080497675) (lf 878307491728326696) (lf 2080497675) (lf 2080497675)) (node (lf 64324987412501) (lf 7379562419573154644020) (lf 64324987412501) (lf 64324987412501)) (node (lf 8120901717) (lf 738667313829806088) (lf 8120901717) (lf 8120901717)) (node (lf 139104664461525) (lf 1071953479075741744) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1288081172555055118) (lf 1008916278633300040) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 8523358271) (lf 8265069196502723313736) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 134149546344456) (lf 876645) (lf 876645)) (node (lf 139105000063196) (lf 129753378816036) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 57727649128485) (lf 9297969747952281223198) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1062972116733624328) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915945) (lf 1071953477733564464) (lf 136904835915945) (lf 136904835915945)) (node (lf 3473719) (lf 15570763880) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 7449600039) (lf 9372026945722454507560) (lf 7449600039) (lf 7449600039)) (node (lf 132505178595529) (lf 1044957720237375526) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 7674638249566820237332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 149538950479886) (lf 954870334929666092) (lf 149538950479886) (lf 149538950479886)) (node (lf 134702322458773) (lf 8855364995867386429492) (lf 134702322458773) (lf 134702322458773)) (node (lf 778267) (lf 6493920521460625080328) (lf 778267) (lf 778267)) (node (lf 16712130791) (lf 1071961175657136190) (lf 16712130791) (lf 16712130791))) (node (node (lf 12886220958) (lf 1135023665269669972) (lf 12886220958) (lf 12886220958)) (node (lf 175926223028272) (lf 9372062992111659581512) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990819) (lf 855765302456598548) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 11140562982) (lf 3293443) (lf 3293443))) (node (node (lf 97318121808009) (lf 8855364983772758523934) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 14966784140) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579047833768) (lf 936853185493598270) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3293511) (lf 130855037943876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598025) (lf 756694358199435294) (lf 598025) (lf 598025)) (node (lf 925745) (lf 8265006130714777223212) (lf 925745) (lf 925745)) (node (lf 12544182333624451366932) (lf 1099000916437008432) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1085497268139327664) (lf 114359142055956) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5704687637) (lf 954870335466537012) (lf 5704687637) (lf 5704687637)) (node (lf 136902151184553) (lf 9298276004821570879540) (lf 136902151184553) (lf 136902151184553)) (node (lf 1728715) (lf 6272640657369000624136) (lf 1728715) (lf 1728715)) (node (lf 1121531563521933496) (lf 7674593222366639472676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274378863047984037892) (lf 1144046259834699888) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 134151157153908) (lf 16443547845) (lf 16443547845)) (node (lf 3490073) (lf 129753781469226) (lf 3490073) (lf 3490073))) (node (node (lf 7181000715) (lf 9298275992726942973982) (lf 7181000715) (lf 7181000715)) (node (lf 7315529803) (lf 1004396184921784334) (lf 7315529803) (lf 7315529803)) (node (lf 68727060930605) (lf 16375709812) (lf 68727060930605) (lf 68727060930605)) (lf 3490127)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 9297969753449839362088) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532684431) (lf 122606956314666) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 855785093800116238) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 1080950779503992862) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9298113870836938735660) (lf 1466419) (lf 1466419)) (node (lf 1777815) (lf 1071979320820219984) (lf 1777815) (lf 1777815)) (node (lf 139104933028083) (lf 101166479573034) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 221195) (lf 1008911876090257472) (lf 221195) (lf 221195)) (node (lf 68723839311925) (lf 9371900858127027437632) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401457315920) (lf 882780298319200264) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727732084797) (lf 97867541135396) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 126455112851618) (lf 8264916051025648255006) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893165191) (lf 1004380791356112904) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 855777397084504106) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 130853695766576) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 3288653839) (lf 9371873823335123632168) (lf 3288653839) (lf 3288653839)) (node (lf 7583965263) (lf 122607895871524) (lf 7583965263) (lf 7583965263)) (node (lf 1144045712696983758) (lf 10738630676) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 86871016292486) (lf 1134999473395925027) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987297813) (lf 8855301945472603127860) (lf 64324987297813) (lf 64324987297813)) (node (lf 794713) (lf 76974941241352) (lf 794713) (lf 794713)) (node (lf 9298276040563618513108) (lf 12349341756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 88521357615247) (lf 1135017070347386952) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341855) (lf 9371873840927309676616) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 101164600360974) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529118) (lf 828759099599880230) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10920940892388331929608) (lf 7822284265248361283614) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485861384) (lf 14966390792) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789388457) (lf 104465953816638) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277117) (lf 936856480001851452) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567661961254) (lf 7084360466799689891884) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131955422773448) (lf 1004407181917274154) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192074449) (lf 7010564470111323176980) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422773267) (lf 1135001672419213347) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 8265096207105371308084) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007691) (lf 792721504474628104) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 1098986071956291652) (lf 2039929) (lf 2039929))) (node (node (lf 15033958561) (lf 1080987063388209219) (lf 15033958561) (lf 15033958561)) (node (lf 106115691323553) (lf 9150539936938691559502) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258149) (lf 1071938084570775572) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 134151559610406) (lf 3547567) (lf 3547567))) (node (node (lf 128104447385737) (lf 8265096195010743402526) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 114358605209680) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 12751831102) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 134154378182736) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261111941) (lf 774708756708950046) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477613) (lf 9371810775139363586092) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 127558315606120) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 792723705108496420) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558232961156) (lf 1008913530995081268) (lf 116558232961156) (lf 116558232961156)) (node (lf 136351858458792) (lf 7822320312737077985344) (lf 136351858458792) (lf 136351858458792)) (node (lf 1663131) (lf 7010510420318724866056) (lf 1663131) (lf 1663131)) (node (lf 1121530463204868280) (lf 765702100633337892) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 95119098552453) (lf 6346436652957855711262) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377215173) (lf 9372026969911710318676) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 90169349210148) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 101166881407024) (lf 3440925) (lf 3440925))) (node (node (lf 1053936882281627786) (lf 7084324435803647606824) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 182524299526212) (lf 1004407180038225934) (lf 182524299526212) (lf 182524299526212)) (node (lf 139104396091627) (lf 792721504877281294) (lf 139104396091627) (lf 139104396091627)) (lf 3424597)))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 7822284270745919422504) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 104464342736958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735787) (lf 7674701296663068655630) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 94567463469188) (lf 1134993975837745182) (lf 94567463469188) (lf 94567463469188)) (node (lf 16308920467) (lf 9298167914032467279916) (lf 16308920467) (lf 16308920467)) (node (lf 2023647) (lf 1071986468652433516) (lf 2023647) (lf 2023647)) (node (lf 139104664576181) (lf 1062942981286101034) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269907) (lf 1116999922857476160) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 9371954901322555981888) (lf 8389107765) (lf 8389107765)) (node (lf 123709890961569) (lf 104462731952136) (lf 123709890961569) (lf 123709890961569)) (node (lf 1711436586065756220) (lf 12349374500) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1384489) (lf 9371720695450234617886) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 1004393985495842824) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 11409653802) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277107) (lf 1098976173398392882) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 10000375941) (lf 10000375941)) (node (lf 7449485327) (lf 9298113868637915480104) (lf 7449485327) (lf 7449485327)) (node (lf 7584096337) (lf 1071979317867429924) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913457) (lf 7010501419716539875348) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 113260302033030) (lf 1144006672784883747) (lf 113260302033030) (lf 113260302033030)) (node (lf 101716973740181) (lf 7822320306140008218676) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272277) (lf 9396355080) (lf 15101272277) (lf 15101272277)) (node (lf 9298262528114529304756) (lf 104464342564924) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 105014166282383) (lf 1117005970372755534) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117023) (lf 9298113886230101524552) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 1062927586781134862) (lf 1876131) (lf 1876131)) (node (lf 115457101795695841518534718) (lf 96768163708966) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128104447402149) (lf 9298023791147809767454) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 14966587532) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 1507468) (lf 136905372803273) (lf 136905372803273)) (node (lf 3440961) (lf 13959299132) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 8264952087519248678956) (lf 4362477613) (lf 4362477613)) (node (lf 696403) (lf 122607895969840) (lf 696403) (lf 696403)) (node (lf 132507057856689) (lf 1098979474081218580) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12013723795) (lf 864790095440904244) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759832051750) (lf 9371900851529957670964) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1827037) (lf 1098966279136378888) (lf 1827037) (lf 1827037)) (node (lf 1693419988264484952) (lf 13959954512) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 417827) (lf 1135030259721961507) (lf 417827) (lf 417827)) (node (lf 106115624272032) (lf 9150593980134220103758) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778560549) (lf 93469226926122) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 8707655929791062081578) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160329) (lf 9371900839435329765406) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 130856850129006) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1044949472155336784) (lf 16846282987) (lf 16846282987)) (node (lf 3440973) (lf 134156257230956) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900812293645844612) (lf 878300893987373086) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583703081) (lf 9150485875051465343020) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 116011630624828) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 855774099891798052) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 116560313360516) (lf 1135006070465912884) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819259547) (lf 9298059838636526469184) (lf 12819259547) (lf 12819259547)) (node (lf 16980386013) (lf 7010528434717234380808) (lf 16980386013) (lf 16980386013)) (node (lf 8523833451) (lf 8707628904894762926116) (lf 8523833451) (lf 8523833451))) (node (node (lf 99517413499013) (lf 7600815249972386922526) (lf 99517413499013) (lf 99517413499013)) (node (lf 954873085387358340) (lf 9150666047623862812768) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6912794663) (lf 1044925282899525668) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 1071957878195994672) (lf 3359007) (lf 3359007))) (node (node (lf 59926672416811) (lf 8264916056523206393896) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 1071979316391034894) (lf 1695823) (lf 1695823)) (node (lf 132507057823917) (lf 1071944681774759950) (lf 132507057823917) (lf 132507057823917)) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 9298023796645367906344) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6510223439) (lf 122609506451536) (lf 6510223439) (lf 6510223439)) (node (lf 140203907735759) (lf 8707800029585975410702) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 9372026947921477763116) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002143725928598) (lf 15973736558) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028021) (lf 855780696961564720) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 156134677889044) (lf 1135014321366990912) (lf 156134677889044) (lf 156134677889044)) (node (lf 532543) (lf 9298276011418640646208) (lf 532543) (lf 532543)) (node (lf 8302034753247350751392) (lf 114358336749576) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664527069) (lf 1098968476816998436) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26940786663433) (lf 7822230222052832739358) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 855758701561626632) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 882802293383659568) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 1507388) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 4228210703) (lf 9298167911833444024360) (lf 4228210703) (lf 4228210703)) (node (lf 6510223433) (lf 1004399485067329574) (lf 6510223433) (lf 6510223433)) (node (lf 13577312605488510992464) (lf 93468420816916) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219407) (lf 864785697394393132) (lf 5436219407) (lf 5436219407)) (node (lf 134702322573461) (lf 9298059832039456702516) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711950553) (lf 639585917903945736) (lf 16711950553) (lf 16711950553)) (node (lf 991351) (lf 1310780) (lf 991351) (lf 991351))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047702576) (lf 9371954905720602493000) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 738671712144752660) (lf 1990891) (lf 1990891)) (node (lf 1148553160883421374) (lf 1044936279760633894) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 101716168335497) (lf 9150485867354883948574) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 116010289037360) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 127552744915004) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3547567) (lf 16375513148) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3473791) (lf 73735) (lf 73735)) (node (lf 401449) (lf 9371756731943835041836) (lf 401449) (lf 401449)) (node (lf 1728659) (lf 1044957720908464176) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587504) (lf 9932603412) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 172037) (lf 927848737702264884) (lf 172037) (lf 172037)) (node (lf 1396180759832051750) (lf 9371954894725486215220) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1810587) (lf 6493992579054663139336) (lf 1810587) (lf 1810587)) (node (lf 136905641238713) (lf 16375873652) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1466531) (lf 1117024662070427760) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 9372062995410194464846) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 104464343203902) (lf 15638241445) (lf 15638241445)) (node (lf 3375385) (lf 1044928579018129450) (lf 3375385) (lf 3375385))) (node (node (lf 8560118005452542083208) (lf 9371954882630858309662) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5302214667) (lf 950340894765252622) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1062977064804384872) (lf 15772246187) (lf 15772246187)) (lf 3359055))) (node (node (node (lf 9814001136677396004875) (lf 927831144039825438) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 132504104607917) (lf 8265069181109560524844) (lf 132504104607917) (lf 132504104607917)) (node (lf 680007) (lf 134154579509308) (lf 680007) (lf 680007)) (node (lf 68727597867093) (lf 1098968479770247204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18790645768) (lf 900827140743299136) (lf 18790645768) (lf 18790645768)) (node (lf 16845791403) (lf 8855365002464456196160) (lf 16845791403) (lf 16845791403)) (node (lf 778319) (lf 7010555456314998652936) (lf 778319) (lf 778319)) (node (lf 2072827) (lf 7674638258362913259556) (lf 2072827) (lf 2072827))) (node (node (lf 8412490009117514285188) (lf 9150341752166807830558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9372063005305799114848) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 792724803277946918) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 1062946276330930224) (lf 3490079) (lf 3490079))) (node (node (lf 33538393350181) (lf 9371720700947792756776) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644900102929465358) (lf 950349691261059092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167084) (lf 747675607495917582) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539287))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 97318390292621) (lf 8264952085320225423400) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858267791) (lf 1062965520469164052) (lf 114912858267791) (lf 114912858267791)) (node (lf 1957999) (lf 7010555459613533536270) (lf 1957999) (lf 1957999))) (node (node (lf 10403045515) (lf 1008895937332641822) (lf 10403045515) (lf 10403045515)) (node (lf 131954281685164) (lf 8265096202707324796972) (lf 131954281685164) (lf 131954281685164)) (node (lf 1827033) (lf 1062965523690389572) (lf 1827033) (lf 1827033)) (node (lf 112434676557187077582389300) (lf 855775199403425830) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 153937533632520) (lf 954870336271843392) (lf 153937533632520) (lf 153937533632520)) (node (lf 137450900242586) (lf 8855392024062220468288) (lf 137450900242586) (lf 137450900242586)) (node (lf 2089183) (lf 1044936277747367944) (lf 2089183) (lf 2089183)) (node (lf 2056427) (lf 801730897652367396) (lf 2056427) (lf 2056427))) (node (node (lf 319495) (lf 7379472335485979164702) (lf 319495) (lf 319495)) (node (lf 15503794375) (lf 9372081032898448162936) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 792727002301202474) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 127555160834096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 3288686607) (lf 9298059825442386935848) (lf 3288686607) (lf 3288686607)) (node (lf 5436465225) (lf 1004393987374891044) (lf 5436465225) (lf 5436465225)) (node (lf 1080995317913796814) (lf 792721505279934484) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5301854223) (lf 900827139132686376) (lf 5301854223) (lf 5301854223)) (node (lf 33538661720085) (lf 7600923348458071916596) (lf 33538661720085) (lf 33538661720085)) (node (lf 729173) (lf 747674513084563464) (lf 729173) (lf 729173)) (node (lf 139104664461493) (lf 1098975076840013872) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1288081174635470874) (lf 1008916280780783688) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 69823350956063) (lf 8855365006862502707272) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 87970460827662) (lf 942181) (lf 942181)) (node (lf 1139548161054703836) (lf 134151425392676) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727112224777) (lf 9371756724247253647390) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 1071979315988381704) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108608430249) (lf 1098975075497836592) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506487) (lf 15973417070) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 7449403407) (lf 9298275998224501112872) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353743) (lf 1071979318001647654) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107241) (lf 96766955749396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1225023082331226120) (lf 1008900885470511148) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 828761849185206420) (lf 9150512901047276126260) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 680011) (lf 666607515668217864) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 1098982773421408318) (lf 17114783987) (lf 17114783987))) (node (node (lf 15033704606) (lf 1135023667417153620) (lf 15033704606) (lf 15033704606)) (node (lf 175926223011888) (lf 9372081006510169096264) (lf 175926223011888) (lf 175926223011888)) (node (lf 8929278100447367282850) (lf 882786900220870676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 104464745218086) (lf 3326211) (lf 3326211))) (node (node (lf 128104984289445) (lf 9150512888952648220702) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906121) (lf 14161117244) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052578913616040) (lf 1044939576550686782) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3342663) (lf 134153572876356) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899282953) (lf 756691603313459230) (lf 4899282953) (lf 4899282953)) (node (lf 35737416605737) (lf 8855301941074556616748) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623764) (lf 11811840048) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1990771) (lf 130851816718356) (lf 1990771) (lf 1990771))) (node (node (lf 117110136283283) (lf 1008905279020367907) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532881064) (lf 9372062981116543303732) (lf 105565532881064) (lf 105565532881064)) (node (lf 2056403) (lf 6494001586253917896712) (lf 2056403) (lf 2056403)) (node (lf 1121531563521802424) (lf 8560036937906308562980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88255274414891845003001860) (lf 1135043458626453624) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1310860) (lf 16443547813) (lf 16443547813)) (node (lf 3522841) (lf 130853293113386) (lf 3522841) (lf 3522841))) (node (node (lf 10994736873683535806474) (lf 9372062969021915398174) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7315480645) (lf 1004399483456716814) (lf 7315480645) (lf 7315480645)) (node (lf 7584194605) (lf 7674512145478718750734) (lf 7584194605) (lf 7584194605)) (lf 3539279)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 130303739125901) (lf 9371756729744811786280) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 116010289201200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735147) (lf 12349194254) (lf 8523735147) (lf 8523735147))) (node (node (lf 13624500363) (lf 1080950779504255006) (lf 13624500363) (lf 13624500363)) (node (lf 11289920812058490978322) (lf 9371900847131911159852) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728711) (lf 1062977070374420584) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 93469226270762) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671579283) (lf 1008913531800387648) (lf 10671579283) (lf 10671579283)) (node (lf 4362575917) (lf 8855446067257749012544) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401457315920) (lf 936823494652952584) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 68727732019261) (lf 101166076100644) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1035920284480454790) (lf 8855211861385427648542) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 950340894362599432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 936842190377320490) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 134152230699056) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 7449485351) (lf 8265096200508301541416) (lf 7449485351) (lf 7449485351)) (node (lf 6510223433) (lf 116009483075620) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 6567779561946705330196) (lf 1974385) (lf 1974385))) (node (node (lf 927828394254614662) (lf 1134999476013858856) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11363716799950764785684) (lf 9150449850652492824628) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 8120901705) (lf 882782501905924104) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513076) (lf 104465953980478) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 105014166282395) (lf 1144024269602144328) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 8265096218100487585864) (lf 8523341855) (lf 8523341855)) (node (lf 1925349) (lf 78074721304590) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 792724797909237798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 97318121824421) (lf 8265006123018195828766) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912455614661) (lf 122605077102606) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 107764488699972) (lf 136904835899593) (lf 136904835899593)) (node (lf 3350935) (lf 1044942872669356092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567661928462) (lf 7379508371979579588652) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 131956429430990) (lf 1071979318270083114) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074417) (lf 9002812830075578630164) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10134659219) (lf 1135001672419401772) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296204436) (lf 8855392017465150701620) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 614427) (lf 87970057519112) (lf 614427) (lf 614427)) (node (lf 13872496543863466164312) (lf 13154648132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 106115288670369) (lf 9298113889528636407886) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315693605) (lf 9933258772) (lf 7315693605) (lf 7315693605)) (node (lf 3391755) (lf 792726996932493354) (lf 3391755) (lf 3391755))) (node (node (lf 101716705222793) (lf 8855392005370522796062) (lf 101716705222793) (lf 101716705222793)) (node (lf 8560262138234951729288) (lf 116012436521040) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 936856484028481604) (lf 16846266603) (lf 16846266603)) (node (lf 3539273) (lf 129757942218856) (lf 3539273) (lf 3539273)))) (node (node (node (lf 92368171745412) (lf 774706001822973982) (lf 92368171745412) (lf 92368171745412)) (node (lf 7583703085) (lf 7822320301741961707564) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834406084) (lf 130856850489454) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 801730904363253796) (lf 16443662515) (lf 16443662515))) (node (node (lf 116560313360530) (lf 1116991674574110772) (lf 116560313360530) (lf 116560313360530)) (node (lf 136352328261800) (lf 8265042170506912530496) (lf 136352328261800) (lf 136352328261800)) (node (lf 2056347) (lf 8560036922513145774088) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 7010528450110397169700) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 6641584558137745408030) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111478853765) (lf 9298276022413756923988) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 855774098549620772) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 855785096081817648) (lf 3473693) (lf 3473693))) (node (node (lf 1417261) (lf 7379472340983537303592) (lf 1417261) (lf 1417261)) (node (lf 182526178623562) (lf 950367283044712462) (lf 182526178623562) (lf 182526178623562)) (node (lf 132507057873069) (lf 101165808336910) (lf 132507057873069) (lf 132507057873069)) (lf 3473749)))) (node (node (node (node (lf 1335435) (lf 3260771) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 8265006128515753967656) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 104464342835262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192090831) (lf 8781505941087655018510) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11543879818) (lf 1134996726899245086) (lf 11543879818) (lf 11543879818)) (node (lf 1089970077883973778) (lf 9371954890327439704108) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 2023623) (lf 1099008065611399276) (lf 2023623) (lf 2023623)) (node (lf 134706483601589) (lf 1071950180540858410) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1269899) (lf 1135012667535654947) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 9150666030031676768320) (lf 8389107757) (lf 8389107757)) (node (lf 123709890896033) (lf 7674728314962298044424) (lf 123709890896033) (lf 123709890896033)) (node (lf 1711436586065690684) (lf 936838887815741476) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 26940786663461) (lf 7084360459103108497438) (lf 26940786663461) (lf 26940786663461)) (node (lf 40136939708425) (lf 950356287525617672) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 101166882062384) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309875) (lf 11945869362) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11074117765) (lf 3342709) (lf 11074117765) (lf 11074117765)) (node (lf 4228210727) (lf 9371900844932887904296) (lf 4228210727) (lf 4228210727)) (node (lf 794705) (lf 14966620196) (lf 794705) (lf 794705)) (node (lf 62129722695761) (lf 9002749779680795328532) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927828394254614662) (lf 1144006675268616232) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025331) (lf 8265042163909842763828) (lf 134702591025331) (lf 134702591025331)) (node (lf 14564368585) (lf 720654014831771656) (lf 14564368585) (lf 14564368585)) (node (lf 9298276040562678857908) (lf 107762877497404) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014031999119) (lf 1135020368882270286) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325151) (lf 9371900862525073948744) (lf 17114325151) (lf 17114325151)) (node (lf 1925351) (lf 1071934786035892238) (lf 1925351) (lf 1925351)) (node (lf 1148555360443678942) (lf 8560090982201348735014) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 101716705222823) (lf 9371810767442782191646) (lf 101716705222823) (lf 101716705222823)) (node (lf 114912455614601) (lf 116009483730980) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 104463000387644) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473729) (lf 15570108476) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 401453) (lf 8855247897879028072492) (lf 401453) (lf 401453)) (node (lf 1745107) (lf 116010288382000) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 12349243412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170432221659186) (lf 8855446060660679245876) (lf 170432221659186) (lf 170432221659186)) (node (lf 1810643) (lf 10738532360) (lf 1810643) (lf 1810643)) (node (lf 1693419988130267224) (lf 15570567272) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1351843) (lf 1135030259721961539) (lf 1351843) (lf 1351843)) (node (lf 106115624206496) (lf 9371954909019137376334) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906709733) (lf 96767761809456) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 96768432144426) (lf 3457297) (lf 3457297))) (node (node (lf 6789194545579406164104) (lf 8855446048566051340318) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 647243) (lf 134154579705972) (lf 647243) (lf 647243)) (node (lf 16040943819) (lf 1062963870664851536) (lf 16040943819) (lf 16040943819)) (node (lf 3457357) (lf 134156391448686) (lf 3457357) (lf 3457357)))) (node (node (node (lf 109962438189190) (lf 864780749256523806) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583834161) (lf 9298059827641410191404) (lf 7583834161) (lf 7583834161)) (node (lf 9003002017000365523092) (lf 116012436029500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 882795697656070180) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 1135014320561684532) (lf 10671546515) (lf 10671546515)) (node (lf 12819194011) (lf 9371846814931498893376) (lf 12819194011) (lf 12819194011)) (node (lf 16980353237) (lf 93467615510536) (lf 16980353237) (lf 16980353237)) (node (lf 17114833147) (lf 93469494558756) (lf 17114833147) (lf 17114833147))) (node (node (lf 125906229502117) (lf 7822176178857304195102) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026930679425286276) (lf 9298240000213807661152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 1062939681409040420) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 12349472816) (lf 3408159) (lf 3408159))) (node (node (lf 33538124898341) (lf 8855211866882985787432) (lf 33538124898341) (lf 33538124898341)) (node (lf 61028331806735) (lf 1098994317085540366) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 10738581518) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 9371810772940340330536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7583965263) (lf 129757338665068) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 114358739402766) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 253967) (lf 774711505823563816) (lf 253967) (lf 253967)) (node (lf 64325524299827) (lf 9298276000423524368428) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777753) (lf 16376291444) (lf 1777753) (lf 1777753)) (node (lf 136905641205973) (lf 936845490254381104) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 19059408922) (lf 1144021520621748288) (lf 19059408922) (lf 19059408922)) (node (lf 4362592287) (lf 9372062987713613070400) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764448) (lf 127552476479496) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1139548161054703836) (lf 11006345252) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 57727649128487) (lf 8264952079822667284510) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 950367282642059272) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 936845488912203824) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359031) (lf 12752191550) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 7449600043) (lf 9371954888128416448552) (lf 7449600043) (lf 7449600043)) (node (lf 7583965257) (lf 122607895887910) (lf 7583965257) (lf 7583965257)) (node (lf 13577312605488510992432) (lf 828759098391920660) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5436219401) (lf 900814494413422636) (lf 5436219401) (lf 5436219401)) (node (lf 101716973625493) (lf 9371846808334429126708) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711885001) (lf 78074452492296) (lf 16711885001) (lf 16711885001)) (node (lf 1040503) (lf 936853186835775550) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843072142) (lf 1080980471888609364) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047702576) (lf 9298239987019668127816) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925315) (lf 792714907673296916) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 1062950678270148646) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 128105521160359) (lf 9298059819944828796958) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 122607358804016) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063144) (lf 129751768203324) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178821) (lf 134153170223166) (lf 3178821) (lf 3178821)))) (node (node (node (lf 73733) (lf 3506559) (lf 73733) (lf 73733)) (node (lf 7583703081) (lf 7379562415175108132908) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 1062965522348212272) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 104463537258516) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 434197) (lf 954862082686615587) (lf 434197) (lf 434197)) (node (lf 106115288703145) (lf 9150666023434607001652) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827019) (lf 828752500516749320) (lf 1827019) (lf 1827019)) (node (lf 136905641107641) (lf 6494001601647080685604) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1351717) (lf 1135039055815114787) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 9372081009808703979598) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 114359947853904) (lf 16443613413) (lf 16443613413)) (node (lf 3408153) (lf 1062942977796046890) (lf 3408153) (lf 3408153))) (node (node (lf 8560118009301034123400) (lf 9150666011339979096094) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15772278987) (lf 122606285078542) (lf 15772278987) (lf 15772278987)) (node (lf 9224444023324234301610) (lf 1099008060846669932) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408207))) (node (node (node (lf 9597722763) (lf 927848736225869854) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607913) (lf 8855364991469339918380) (lf 132504104607913) (lf 132504104607913)) (node (lf 974931) (lf 1728572) (lf 974931) (lf 974931)) (node (lf 68727597867061) (lf 11007164452) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 153937533632520) (lf 927848738507571264) (lf 153937533632520) (lf 153937533632520)) (node (lf 104465551409306) (lf 9150512907644345892928) (lf 104465551409306) (lf 104465551409306)) (node (lf 1040479) (lf 7674638242969750470664) (lf 1040479) (lf 1040479)) (node (lf 17114816755) (lf 8560081973902582349860) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412526037914533249156) (lf 9297915704756752678942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5302198343) (lf 9372081019704308629600) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 101166210973734) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 11811651632) (lf 3522847) (lf 3522847))) (node (node (lf 59926672416805) (lf 7084360464600666636328) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 950350790772703252) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1080994218402152620) (lf 765690006005432334) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p38613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce28a1c6910d42151a8a0c31b227f098c1a2513d89f6438c4fe86c30a0e1c0c39c8737063618744f8833712da029c09451358d86141c34686990dee44d289dc0e1219311548645139a1c643444fe5137a1a227b289ac7372267185430c8546a26313ec8958fe8a25b13fc896512f90ae201a896c5112257201c894c8570eea049a893c5032201449625390dd88aa4372891d0db08cd1ea63de87a8a2430d0488fc80f223b20443dc511b897e16d437550dfa1be1faa88cc80721df215c42a50e3a1c625b487789f30cee444a88bc5b50cc9445642b88552211444e085911188aa0384253901708cd43ee42090e78eda046a871d0ef13e6115433b90fb21ce27b40a189f50942038487150e7a1de27cc22a8677094e038423387f11022214488889fb0d3a27ac18590e6a2230c44854510f8de2443627f86bf06421cba87dc50921de27cc33b90fb13f61a7486589eb13ea442e07290e4a207044c2848fef060603dc14b50fb8cee43ec1958ec8a1f70cc44f6831121f543be34d89fb21de27d437886a313d613fc33b83152205442627f86bf065a1cba883c32f024d43be34d89fb0d4627ac33b831521de43ec4f650d9864e4362877c3150a061bc4880814312da042c06f90eea20b0b9c37550ef823a43bc3b851038e2a212442588091fc1440625c84f30a3d43fe39790fd90aa215c3d88340a1f71afc19090e0a1f3140c86550f7870a0f4287ac84b109143ce42687ed08cd43c63f890ef9022214438a50ed80ca328a875c5e31ac143a63f587c990961f223f6c8410fd9439e0728455094e119c3f688410eda0482872c4550942438e233901d1fd1438627f86f121521cbc42490df9096216286ec4670202436e3f5884b0ebd435e08e90d70ed5436627f90a91092435e4258777024d429e07090a6a1ab1dd4869c857100e1442868c7030d86433e28383330e7143363f5884b0eed432e25e90baa193119c3f688410eda0472863c5770e6d431636185070b3a151c38086150e6d430e33b8714a1831a3434c8546a17f20443be50bd90961daa85dc4f50a3d42e624d86e6a16f016c06350b5901e204442150b3863e3fcc858c341215f1dd4856c8570f6142ae28386c30e7142a63788714a14f042c7f9811d214b1dd442b87688c0b140c30250a389ee12e423950a18d46427e25c86e682cb00ac0b2509d8966041284dc3e1200d4266041904ea12f161c2c2849ca12b17643125093a0fa19bc00e8546832305642c38190a123210c847c8110ec942360418090a117155c2df50898ab216fa838c5570bfd026e2be9070812f025c002809aa0a7160c2ec90530325421e2e6821e837715f40dd9066a06302b4027849c9047122424590308f5b208c3d650858aee1892841c4f308e5420604481eca0ff000c056507d82ba0adc3378296a0f70e1c1e8507986920a222e4c6310b9141de1ad846106d5154e0a785530552058a83ac4b7093920de2ac85c087630ec42e047498c8e17020c8c05703211bb63a488368dcb1b9424586eca0e7045c08a801ea0e301440c9506f8a7a18923a0c741000141b602881ed0a6e064a410c115060504de09b80ac8f2312dc239474d908e1e422f5c74d0ecd17262e4856f0bd614ac410884710291c8639084db0e510dee1b0837aa0d7015c24e50698aee170241ac5770b7d1f063e088231069419e028818ea0cb055c01f856902fd206e29587491035418e1b18053081a16041c750618bf6417e2e785d109e141760ab85670cde06040038296a0ab06bc0ab905d02fa14b42979054a0bb000c002818f0a6e07b23cac5d303d91d0e3a18794a0b70d8401f856906ed41661b0803f0ad20de282bc5d30bfd41560c79053801a07b2828c157007e15a40be478390721e0a827c5d903d9181627984b50a391806300852f0c0941363a8904b90ae1dd2824c5610e3d02d6241877910821fda059c0b3001a02d2823c66f05761aca67ac433087210845934ced80ca2aea672cced19ca33cc1158cf499db411c676822519cd411e11b822319f941160ef81d70aba16f2821c08f09e1410633785590d5940fe2a3861b0bfd40f62e683650a8e18841f1503b8b0640e62e6862ca06f1aec36a9035868a40ce41f88410f6940c628185190e6e13ac207502f905a1f322e3c9991346164c4d045c58b8e14b42e2502d84ca095c533502b8a06115c25a849c99c3067c0cb8ce0a053140c25e851ea04f141480443bd8106081c04843b1877a0ec424e50258bb2189a2edc5db03d9408e18390218e0e1c142a3501f9ff20504088c111003d0f4e1c3838903250f361e98489079917562eb85d509e14076404901b90961faa80cc465202f046c80ac7ed10821db2809c11b0a1e40463b5884b1011403e185833ca01b0f5c1f6474b8e961f92805c4bb0a06110c80384d90a3540261c28414a00f0e14281844308214016381873aa00713cc27a89d28c571bf439346298c5614dc31450018a0212cc0948fff820a3ff63ba88570eb93fee39783018efa204442f42ff860213bc17f4ff981ee043c0a04ff78ab216f27fac43901893fce280810b1fd53fc62f885f90a8d3fbe089813a9fdb12cc3684feb863e049a7f4c4fb094214427f3c43707d93f9627d84410a193f8e27d8fe1886e1436256850c9fbf020404284f09fbb034c14b4fdb829e05927ecc0350125) (ReplayFast.packedGroup 6 0x1dc44088850a37b1bc435d8455094a19f48de51c781c244927fdcffb024d46d628391b4a38b136c26e8302a38711548e0c67d08cd42be09390af068946fe20480b2a37b119c3f587f11096204441e885910a21b3c39686310e2546ee80d883ca1c31aec87051b988aa0da423151a5805a02524fdc8570f3d27e6877883a8feb215c3fa848293eb1b1c364854693e71c8c39285cd0abe17fa4f6d11f068927ae268910892db1c8c33b86d0913f140c22484bb0a351eee3de87ba8fc721743b5c82d0fc511ce44f89f9234e27b4239896d234a27d43b589eb13f612d44f9908381c227f633e912493d7227c4fc91a513ea042c28086bd0ed627ec84188410ef246723b5c89f13f212cc35e84f50ed627f437b89eb02021d9440888431fda27be33b91648ed7227c4fc84b30216140419681270eea1df442b88110eba217c08091090dde27aa239c89f13f21af40a189f509f612ac2888809101e202c8ba884b1022210406c80e10ed61f4c421876113e61b4408284570cee01944f784b708e611d427b8367086e27ec8dbcfe707e6133c388811ea36b1bdc39c51b380ca04124f5c0df01c227ac4f991b18d52460627b872293db227c17789eca107227c4fc84b3107e1d8436881010cee19f4841845713e527b68c089eca35f019465551ad863a0d028d5c28d05ad46860858501234146a60708100a34f025c6b3515d8a020cb48ae51a58216140444f89f9234712ac8d0c511100e215c3ba919d8652049a8cdc33306ad46562558510a2331cbc88c8510a2ff215c42a9196a2b70bbc7595147a2b60d128a2c509066e3fba880c4af21c7164c36a4c2188b613c2450c6291841227e45089fd09fe4514880889f13ea050c4b6810b065a049c3be881110be438c4fd86f12211438e45089fd09fe44048719145113e27d40a1896d02160cb4093877510ae201c8a39164a1070364070908313e5452606f83150239227e45089fd09fe227c4b68fe1021622844fe84ff2335227e8719149228a22844fe84ff1fc2201c4058857108221543b091950dce1ae444f89fb0de245fa8cac4ad097212fc4f989ef01c2466244fd0e3113e126c284833102261bf40a08721060a174c8405101914227f427f919512da042c8ce89f50a0644044f980e1065a049c8cfc77510ae1da408d519da32a25b408588a113fa13fc7f0919b900e215c3ba9106a333019407f519789fe1afc8bf5195a28a462c8a490e30dce464e2469188a32317b437d871ea31f15740bd51898a1246228aec6f122ba049a8c6c4a9087a143a8c5c495093646261988feea147115c851518789ee11ca8c2c85710aa4432894d1290f61460e22b9082a25744ac7f0477f8f7a1dfa8c0c28104c23dda8bfc32b0e5d45f62778722a2a30aa47865149a28a452445089fd0d7e0b844f584ff21c645441a5917513ea050c4b6832d02163efc7d58127053e45ee3bc917985ae45de42087a2a2a345148a482e113d622844fe84ff21c63b74612917513ea4404865915113e545d62568fe122e704048b8c80b22df21043b0516d8bc63f528b5c685224945a636286c10a8d45761809108a16342c40935145a2ba45144f69169029145768ae89f513da45a645089fd21c645a487e86ef0de2452c4fd5169862227ec8b3c4f522cb1bf43914b89896201941bf8b89020a458e241875d10ae1fd28b0c30b22b30c948ac515d93da22844fe84ff0d7e0c848ac8fe10622201c40789fb10ae204408986fd0f3e21543dc82d722ba0a34181515f853e215c3cf82d6a28b27b445089fd22be25b4193810b09fe049c3ba88570f620d0418889fb100e30948659144a1fb0c8487e910ca15b42b442a515989fe45628afc50913da22844fe915f13ea432c4fd83111d79457e27f84ad0a22201c407885710221e7c42a87b922ba0c84764515d89fe0c6c1a286bf0e66456e11782daa2af1874207514f8a0e0cd409d84ef0e7144be89787748dff1c0437f8546a26f116c37f86749143228489b514985c2037c4f550a78a0e1c0c19b873ea0e3115c23947198bc61c624fbc45708dd27c6408880e9143228444f90e30d86453c371914912da41c485389f322ae0c6c08585010a0e1c0c39b86071fd61dd43bd8857105a1ec43f1833d04c627dc2da861d13de27c41bf80a707ae1002838c507062227ec38187210e6e17343239070a293438c361914f0dc6227c450914913e60cdc8ab5159895a4484288515788ae141c39c873d09b61c0437f857708de156c2a351498d86129c070914922ab1dac425875f0201454634289faa293141c8a889fb0dee45228a7c49f097212f425f914ea1af042c86b51539ffa04028a8c5070622038408e810b12da1c0c8a4514f93ea27cc4f784fb08aa0384217836908ca4074286514d81f201e61c4849c80ef01dc0018078a29713d43915149866e1ce2862c5a921891d262bb85570e91451e27a91459fc227d289cc501013e04a2882c0971b85438e89c89ed21c627f444f88a1220a27ec8a089f30d461a3c34f89eb061a45144fb828304c63dfa8a2c6c30a0e44cc86287370e02180c140865ca283038489ec6772249441687189fd227a27d425e91390d86141c44f88a10d3a1bdc27a87250e6e17348608577220944f625684fb0a22201c407885710221dd43dc913d21c627f489c89ed0e06141c36189f72282)) (q (ReplayFast.packedGroup 6 0x1bf444f9229091612d48e7825b20021c8c39286770d2a1a9c91792350e6e0bbc323864b1ee2166446088bf2265400619186fd2462403c52e8a4f0e6e01a430e9001014e2942807c10b0a0244a48075235a38e2a3a919c0df0d0644928e7c78d020e048c27a9229096a11cc1fb86fd239e4774917523194b20c2c916522fa38e2a2a916c50101be435a915d0bd0f651e8e3bc88410f4647ba7e1c5cd13e925b62ca8f868eeb0da47e143f78f1a140c08381230dfa11cc1fb898514d10fde0858501024612cc1fb875d0eca215c40887751086049c18d84b309ea140c914848b0e7225b453652298a06051428f50d58f2a1d427f0c473113e299c145809704ea36a23c6c1070dfa1e347f090d51fe61dd442b875d2452129c54391818d364602914d1a902022a1c06c91878972461a86ac4ad21a9489e18f912aa44b09cc1a250d5820e43547f0522182ae0b22864c0e52191435608590d4a403487437151fb8d861b9a86ac50121aa3faa7f0c78d020e042c28086fd14ca3f8440388570eea47ea08ec0e5023947ee2809107024e29b418d90aaa3e70b2490082ca8f1b041c239878d23f62a4c191810b0d7a48828e7c3270d76140425991f3239d48862808feb0eea1de442b88410f621d743d1834505b6067484e51fb820e1e3423991fb24422a6413992238646488a3a2c001100a1d12911c10b215f14048575221a3f6041c3c6810b0a021bf423992211542141c7f5831f0eea1de442b8841100e1e8c0c282db0d7211ec39b850f0c3a10745405221820e1e3490fc3272257042c280912aa09f056c82751fb820e1e34239832323f548763238720a437018c08251078a02441a90cc45501b2119a90bc097086e357a900c03b02f9468e35e86d4a33b042c28091a2a2af201c865c8570eea1f3e280919c84970e148ab41078496140c08387cf130b051486547538192048485e87528fe340bc3b147cf8496041c4c8898509ea140c23981450a3e1484138806309761f3c03b828b19991f7640887f08f9f106444f8447130e262403392010f9e03243adc7bd0eb51e7e07e916f0ea91e5642b87dc820f1e7c27a921305ce1e5408352138dfa1a743915123805e01ba3cac79508e51e7e239810705de1e5612d82811eed1d9e0ad8794820f1d9c534847300c613d437e87230cee1a7434d8a4d14c6037c22a84a72246041a3b3c11309ea140c37e847309661e7c9098a6d0e721cec245849b0922181c28d814109e21064204809d07aa0fdc530876709fa0ff43de87e6a427485c25986bb24261b5290bc4f50b2a1664533889f14bd485619591eea427210c408876507ed25b635d84f512d91e7e259831b066e29b435d818505b61e7c42b875d07ed48468778824a41f27ec3d8520d89a20472905c101241345bc3da518788ae461a903c47b05b5481622a84a501ca1a0c233520388420312900c599095e019c1bf8427075547fe40991fd8f760d1a8fdc25b13d920ae416882aa173123485c51f98d8a16743714f3b893a1b8c2da838e8f2313ec06f91748497092c3c8898d02921bf479d90ab22b547de2ca86d49e772614239887110da141c37e831b04b606144f689910d861cdc79d82831d513cee89a86190e4206343258e8093db13ec4f6480f86da11ba3c8c7910dfa0cdc85581130606057418282ef08e6141c18e81851e76414c80247918dfa0cdc855878d94ca29a427d847309560fdc3b0884110163f821fbc101020a036406f80e100d229345318a5f05ab115c27b86a90f21092e16a899514da11cc54b81130dfa203c1818305051a078c25684fb04b60c740c282d30f3e1e8c42b88410eba201c3c681050a1a092c12680690832027430383f714f2409c542480f94da203c23951f181be4492407c4fb1fc2447c8f842d5901e0b528c3c69b230d203e2398321101d428e3d88344917b129c8d4480f8d7e47b216ac2d514d211cc53286bf0656061425682db0f3e215c3ae810101b2037c0708a4d14c61a7485147e589fe1e9c3d1881110821f9442d83fd099a1cd216ac6fd08e622f45368a97132a13ec8ca8113101e20443dc91f105aa0c0a8fac25b068d0b5625584fb232a201c42b879f101e20443dc8843063a0a341a286bd05a947c618d91ea917b11cc45e91f123ea0c9427f898d232a203c40887b923d547d637e811306060a3419284730d7612cc16b879f23e7215c3d8883b0eba0d1436a81a902090b5636a819f05a947c618d84730d7647b68f688570f3e47be0c282da93db27b48ca51ed8f6247ae12d8344a3d321743c7c82d0f1d22f653288bd1309402616c81a1020922f608984ab09fe1bf4288880710ae1e7c45e8303051a1aec0c2832b05a922f640788111086201c42b88550f3e044c28488bd0d7613fc18d87330c0e184c305818514c2299c36a82d50b320a3452f8307088a40241c28089081e0f7c0f651e783c60c1a8e5c6d123962122858c5012161479687a87b2a2ab037c8aa91489ff713fc7fd51e381be19fc8e6c4b3239943ee87d8760a3c312cc22a80e10cfa119c8efd1bb0da143fe27f90fea3bb19dc39150d389f60cbc86991cea383115407091c0a3b703a4073801ea3b3164c1d551d789ee1c9a8eac6770e41474e3498546a3a30c2c1a0511989f61bc488c51cf8eea215409384d10e5d473608090910da1472e425883ca393) (q (ReplayFast.packedGroup 6 0x27dc83880e906ed48562dd86e4a353125c3755195807a0dda8adc6a30dc94536305832b0e65436686d878ca07f1fcc2f580fea05b4984532c80b22de03fa237c55b06e50a2e8ad846f051610645324fe1870a0f22145c46f08e6018c7f0828b205a01dc04b8ca2a05b018c22490d89fc311bc8ad8a658c0a485c532446fa2b611bc25c814d1fc210648164fe1a2b60534279847300c6041c535846f097246547f08a5f09620a2c2238a610f920d9c81f89f7229a11c28cad15b08de12e4816518d89e6147a8a6c75f0d46036485e8a4d062a048286cc50d14c940fe25c903f08e1435e01990938ac20dda836c02f006611c2829c04d093940fe06c80fca07b19dc06c8474a05b13cc28d501f8d7e1cb280cc4fd24a525b622b896ca027173481f4ce18a02435a042c0852079212e284901e908f115480c484189f6404a41fc6bf242920b618890d8903f05748494819855646a2125c4450495205e27d918c82cb15540b2481589f64652408c509229920160ad906c9007056c8294801833a3382147c2612059079e0aa828e82a7054c0f3436b86b60daa0b1c14f02c505a60a7816887f713f41fd446788aa119a231c45508c51cbe27f872e8257140409541258a020492094c50102511cc627f87308e5b13fc396473589fe1cd2200c4fd08010ffe27e83fe87f313f41fc43fd89fa0ff20b3c14f02cd05860a781608e9f20443a7475990221d623b8c8110ee11f5e41687d68eaf20b43ab47c590821f123c4c8410f111fde420883e8f3b21043ce47d390961fda03ec84b00f91ebe42587d28f37212c3cd47478f5e1d1a3fec7af103d1f0e3d787c2870720141c147fb908e1fea3a0c8470e8114ae40b852a8ff7205429547f9903214aa269c80309a51fde40084d289071fe424147c78ffa120a3e2c7f709051d3e3fd848287071f141c147478f8e0e0a03ec74f00f900063a38000a4c312b4287c4fb0a1d497e15b866f24bb035414b473389fe1cca92dc6bd1fd93fae2808fea901f13dc40750c78a0e431a04dc159013542060ad9080a0cf0564833509982b64262823c567208d417615d905c87a705641e945db82b6176a802c507200906060ab818082ff055c0bf437386c20dca1bcc36106f119d622d867481af117406b417b82ae05ea0bec15702f905e60ab8178832705640c945218a06148228fc5030a3d1476281851c8a37140c28d418f82b2063a0c6c1590319062e0ac818a88ef115c23b447188ae11c223ac45708e90f8e1b283e286eb0d841ba437786c20dda208c5050821148e2818522871f0d8c1c741ed82b607b2209c5050825103e282840e882b141420a44178a0a105a39fc5070e7d1cde28387368e77141c39d429782ba0a5a7eec15d1fb904fe284813e8273142409c4fef8a123fba09dc509027504f6284813c8e73141c39c473d8a0e1cf292cc6f7215544de3639136837705640dd5055840a41527fcc5091ff1495e019806e828314240a05255870e12727e4c4350bc63f22929c125099e0fea286c4ad09f604148b8850ca4a312fc927c5b50dc527e64fc86d0a49b00b4037524b8ab21ab4924c5390b7d203e22b86a5101d431e36490c6a48f1a943499132875316641d452458bda27d2394c5f30d4e1ca27f0d15b09e63f82920c505070a12728d4c2ad1e1d456e237915b2482119414547eb88c2318a3e6c6850f99119653185b50892038425384bf08aa44948d486770ebe1b8c42584970fd60f241b38464a487140c25f84490a4549065318a65247f03848bac4fb22e9456e5318a5f08e603848ad523d8ebe03fa8adc36900d2128c22a84650fd6212c3af80fca1931a14864485190a21f6640887d88f9b115418a87cc8fbb1f7442847c986fe40341d387c90fa514462518510a1e715742e0451189f61444404884b0fd646e23e6c71501ca43ca3b2c6e70dd61a44862446fa2b60a2e5338107051611ca1d4c45700d212cc8e58481020a1d8c3b2882d10221f3442183a90dae0d9c33b846ea2b7456c534810714d648f444f84f32106298a91ec2ef08e6297c0348077012e32aa8ddd1bb0da5470625991c0a47701a4082428b851609d45338a6b0c02025c2f18da2a473432c41d50c9862a432291bc4fb0a2148d608587cea4631af4368522f82360484267871107e148761978ffaa39712cc0348599020a424436a515b829a456a42bc10b22b9212635d86f1062a19fc8e587148fff1aec37884ff08aa129433e86d1107620f442b884b0ffe1fac424846708c61c54389811907ce134a905c32b2231049e2808126a31f055c8c751cf8d3a1b9a1dbc3b700ed44b68568344a2530364838511d8df61be42a34f2d830a3cb23e5c8410f9542ee90e86e4a01f151c86086c10dc51ef62f9900e8ec31d8442087b506811df63be911d06791dce3de8772a01f17b42a3500189ea227a42ac6d51076215c27f88550e5d20e628190ba8f2720e43c94f71a16a1b52539d12d08f63fea4c2c25d030a3a023c6c45508c90fde1eb83ee820f041c091878d0a0626141fb496d88de0db42ff48c18616037c2cbd20b068d0fde460847307ee041c3c684f50246400491484bb0b8a25b453a8a990b2e0bbc1418f7092db23043c68107024613d41fb9001245212ec14185c508e625b4539859905de3dc2800c25b08e5230623983f7020e1e3427a85030246) (ReplayFast.packedGroup 6 0x4ad41f95375a01a4ad42315373a376118a9b8c6b10d0a03949b7c3151cb54db6901863307dd4dae27a9212a6d30da46e753678ab23fdc9b2c5390d5d4d8e2b28372a6c316e422483d08cdb19b4357535f870a103a9aec809254742f487a92a2a6b713341f7535993e24982922c5f324894d5e01c8374a6ab0dfc93252b1894210bc1b492b0a5734ae4233535380a2064a9a8c599234540661bf9018a69f025c6da534d8d861baa3b2c6c30ec94d2e37b93498d861cda9a3c3690f194d1635f92a4a68716c42a353418ad20dea99fc2c720820b3a99ec76b10194cee20e9264a6734a441f75337899e049299ac385089d4cce2e685fea31b12d48c6533180960762997c4bb0892148a996c3670cee27da995d0bd023545c68b8926085170a2c8d3531d8b6e1b92989c36707d94bf62bb8626a3bf477c23352e380720dda96cc6731fb94a3697e885c94d7028407f8a69a2de4b8a531c07f0129298624d813a94bf111496c4a4d8b6e0b8c37243ab8f960eaa232c09f01850a2e232841905164c4c52f8065096229340a685170a32111c53087c906d2298c94680fd0ec61d5c1474a4d88ca053428b931314be019420c84b10516111c53087c906ce14641b48a6313ee025c2388a4d0d4629a433b92e0949b29ac52f8065149a0c5498e8caca6530d9c06c8470a64f12c4082531385161194224814ca61700cc03852e9896e1a7c1b689f6851f028c061428b88ca053428185170a324c4c1458a69051e298c22b928d264e4aae3b6916f090712cc080428f851629a4259931308ca053428b8503051e124407093270eda1fb43c6846706d219dc52f8465029a110c14786b92626145c241523d8dee1c8a536c3ef14cf1f5c3b7428f851629a425984650832038491e814d028a038404b8465051629a498986bd0966145c533844314c20a3c5368609090619dc23387e90fe643bc3b9872d09a2046a241ca6709062982147c6f70e7204d4143828f014634aa241c7230906499e97488bc85174c4c232814d0a32145c53384190516298c946869b13ee0d9c983875f0fbe040423c84b114be110c933428b829a4c4c23285190a2e140c070828b26161244955876d264f046c08486fd24314aae25392aa85170384253846508320a2c2dd923d94be01941b4930724794c960238070a647164c97a501981424062990c5e31bc14c7e19b9314a63b41b498dc0712633003c07553178d460b8c37353158e061ce2989ca6b14ce4c462f18601012e3782987c7390e6e0c6c303812907fa4c363b5877a80f3013c03c52cd8de24b32985c28b0dd61b8c171867723e22932941c6fd09e14866392872309e2157c2e885fe89071bbc37b848314d93e1633b9218890718243964465829a11947c2900124f2298c04b80e109053e1653392831f094c2627a851aa60f42f43d7811b260b133c1f65283829a4a0c2325303806a0242980c79521de0fe497fc4cd0e593e1652f843f1f094bb682590ef13d727ac8834fc18d06038c8e6448394c6297c032843306d232c46a48dcf005e0dd2232c14d14d64bb404b92ff14da120c2798a631bb610cc52f84650ffe29a2241ca6b029a4bb404b848314be01942198fc089074bfc53692cb14d21aec27f828b097616e43ff848314c548be2a38bcd87be185c20744838966120c02d92e1020a19dc3af907113ee42f43d780d906ce48ba241c3d1079a0df41c2836714c210845e6900d0fae120a97fc50325fe376c26c84330842297c1258a60909312cc42452ffa59629a4841851b096a298a97ec76b07f93f0652f851b1a3a12d4531836925a63f0297dc6f125f31aec39652f7813e0cbc09483010e5d4bd6082909123454bce0178070a5e31d7487792ef86561cba976ca670872299c53580970c02178c6eb52eb802a03aa974c5eb10c14b9e29c86aca5cb022482752e38ef21f8480c52e1820a4b7e848925aa59b0cb49669108a5bb1aec39752db8c261cca894c6772251102e2ea840b07c54b661c28410a5af47e488e8722a5ab0dfc1fd52d380660dd27c2c287051e3e12968c265018d4b3e24c8410a59b217c85f8128a59712f428d52c98912146a80bc0e1202e4702963c32f22554b160858124a587044c0a052c1a46e042c95fc807257b412c09252bb823642968528124a573406c4049236a56f1f8c1fc52b58fae1fba959c18303b54ac63c6901b1012143a957c74b105d4ab62569172a55745bc08051d986fe4762954c0f7003d4a9e35d92a58de21cba09cc11302714a8e9068714a543178c320529f897e16ec931d263079d4a764268714a5371aa423b46b78aca0dda358c6b70a621ac294cc4bd0a45035e07b80d6a1d343a41d352978b06064a94ac4772527416c16752918bc21c82947c6f70e754a3606c80df20e21aa452650d981c222f41b490d8a517049c85f885f2513182c399528787061fe2942d0cb11794a0e27a84bb0a35432e08590cb0eb94a061cd87f4a4ff156c1bb527d8b720f3293dc80b22de22f281fc4b301c240fc8e0526da4da1b3a93cc4f3096a146a90ec6bb0de2487231ec5e30c7949de1eb83faa4eb19dc92d52738cfa496a938c03f0ad20602937d0b50a1d49b624083a4a4d7412c403850ea4d31bdc39b5247a48e1cda933ca6107ae18341fc526587ae0fe2931c4970dd1494e25c86e513ee41c42d89194a42f)))) (q (q (ReplayFast.packedGroup 6 0xb8437285b70b6a11cc03b806319554ef603180fea61f501c9de84bd27ca4c3c17086772226265443688710ec94f9607090d127ca2a8aa03c0e1280d4ef655089910666401430e80b31c330ca404f8e18a61f129c25e82e10dca47ec2da90d914f1405e0a1898f222619dc80b91671535405e88986770216129c80b90c91532295c25e82e123f6457454e501da03a48123e6c3d7014e4c3a1c9c393270a1f34a0b93bc81eb038472b40ef81ea001c077541789fe038422a828b247e232446386bf282e2a4c45e91250eba1d7c33b868320961fd485e87af14aa4dec1be898d0e4217842f9811b0212133c1f7841908421bf48b28331060629f426c82932026103aa0bd41701c2449433b86e50b6a436453854178d7e03841a5834f05c20b9445e912514aa11cc3ae875f0cee27ec85e87210be6025c0bd916521b247140908a71051a0aa42da82d91ad6067c6ba541586620d4a9fdc47327ef018c21b850ca77b27cc9fb50bb8eba27ec41f47cd87264e144f987cd217603849fd88c9118e2a4c54b86bd117a1bdc892875d0cee27ec39085f3248a46d439b831b22660b5c1469136a3ef0cd41a950bb851627cc9c283930f9a47dc46488c721762a5a8fbd38527f51f369fd8a90872727cc14593bd270a4fdc3e68a9509fe1afc8fb80e1117a11543ae875f22de1fd480d880b06fa1e34287836708320e4c53b939f897e16d41e447cda70a4e7c9c287cca7bf019466547cda47e1bc43e693df14aa2634170941386620cac7cf53f7a47e2a429ded3bd05154fbe2be8192a7cb45ac52e53bda77a4fba8fbd1f7153d4ef691f93e4a743042c90e539fa3ee2a4c9058a9ea7034fdc4c851f781c227f48ba8a9493e70a2c9c093a113e647da945c32f2515230e27a88c3118a4e2637b8333273e45924f9c4f50286262c31793bd151627cc547937b0ef21fdc93a916493e727cc9c453bd89ea050c4c588c3118a4b2c9de8a8f26f61afc1968779217e45bc42f8733242618245298a7b01be110c07e806514dd47de0a1898b23ee2a3c085915d151947de5468143131643448fb8a8aa823001403851f78966042c35e915514a647dc9c4c333271147de25991f721224e529d0c28b27424e02a07c6091bc527be4f79112a743502c9d0540da6f642fc42f940ca52319dc948540d865a1afc944540b81c213d489e9164a77b13d49de54098dfa13d425380e10d7a47748ef50cd824e433423353bd897a4ef29d0c0e102864e84a03d28527ef27f44c950178216405a9d0c14327424fc44c9862f26214fc607093eb82164ebe08d93af0ed14e8631793a126222a7a9d0c62f21a24c44551538185164e049f59385150e4e84545923710161fdc317925b0d7a468c8ba86770b2a036406f847314a647dc167817327e2051a9d0ca87270a18bc91b8807209643bc86893a127ee50163c88a52a7ef1a7417093f70dc91f0e3e18000a7ff00dc04853eba7d64e049c293ff028d500e044801ea80301ac00f53ff8e120a2c070923f152622f435e8fc1211e295489288432346165423982df1cae3e7418c86fd02260cc418187ab05721e0c2a98f14900b022440253fda2e63fa29fdcfe901c245ca8fbc2df23ed4fe634e86e4a7ef4fc49fac5570e414fae1459381270a4fac070913d01c218bc37e811306624fc418187210a62155c04b86e51a9e0b847ee53f381c2119a9f8c6fd02260cc418290570e414fae91f898d01c2042c8a9910727cb434454b538185164f949f593ef13162a2c5438441270a2a3491b880b0fee4e0435e925b234611cc8f186770b16294c405916f272a040406c88130eb6201c4fd833127160b2c128828d1f3e0b6412180c4a7df48fc54a908315254fae14593eb150e2a349c290d127db482c54753eb851648fc54a80e121a22a5c9c292f18d7e1bc49788100a7d31fec3df53e5a7ca4fa408593e1150d4fa607093e7152a27f454953e781c2042c7f1932b10114f9614593e5150e44ac868832f151d4f9614590d127be03848ba8a96a7c7042c9f0c7cf2096201c7f153df82164574196912b15294f7632b851aa7b7136428d53d98d3a0d4c89ad3cf0e4142ee37b91350d86496439b834b21754f5e0c181dea7ab038c080539585be4e5408253d3810607b29e8d2ed100d4f3e32a86e4a79b192c1a953cb80660dea9e4c36509e14f1e33f86d0a78b09fc1a953c384ba340a9e0c61d081d0c061808732a77f18341fe49f38dee0d2c4f9873aa77b1bdc36192590e6e0d2c8fd86eb0e4a1a64346857727314eee2d886e4a4171afc90553b98b16190a9dbc5770dfd465e3789196a76b126c0a0532380ca4c8a8fbd1f708e54ece27883052763177404781eca4e73fa440587f724e54ebe8259106a75b1e9c8bb90bf13d7216c4f553ab86560b5a9d4c03703014e9e29781eca74b169c2d98546a7471d1c00053a1951e27ac4c5539f8e4a157c8da8fc30e754e762af86b2a737157c9ccc5cd0a8d4e5e85a925aa72b018c23953938e060c0a99bc0a1266e0ff29c8c5bb0dd54e3e05080c2a71b0284092538b901645bc40389fb0202041406c805b0596077c146818305b14e261948f9ea70f068c7bb5385894e12b454353838f861e1a9c0ca8726ff018c2864f839f061184723537d8c42187c2a3537b8216441a9bcc0e51cb94aee05092baa6ef028496a52b588c6) (ReplayFast.packedGroup 6 0x238636a858b11c2239437b833528a21c8439d848b092e49142e68acf13ea438c2b083cf15694ace16f8e45247e4f8c4ce4eab80b64aca737c571274538a6714943f05420a747394e299c523aac1538e6e821f043c07b813aa1cb1a14872544f853e0b5a06bc10f01ad4dbe198813ca5bf03dc8c4512589664b7c0804e45a24a5184722529186661bdc39d861504fe1ce436382e505be466c9ce946f22d713748e28305052e00540f651258f220b9472283f7250a2d8a722c2e51c8a037c1fb917516c622f48b591250ebe2dec33b90bd0f5e1c842f0812102360c4c2678a9307de17dc21c8b749083128421b850f1082202426787af20360fbc9488466a2bf0a349d54e459c8a0d2ca274e5f8e06462c39c4e45a87a0fdc72f915f289e0d3c9b780df28d20c543c889cd16ca46d437b946f200a044c182849b0d922d8481281410812099421c8e44a8e31024227546f869e0b9416f939d236a137436486c70dee17dc39086b30b5a159c90294370436076ca36c08328d700b4049546981be3972a31c3d707f94dbe06f833b07260c4c72e52058326003c8efc2970605457e72f943d05ca0b7c259868301ca477c73486b9236a1ac272fc3f7287a12cc80b875f2036481406f91751cbe0cac5b34e358e42001c83e43f7a87a0b9416f83f7069e0d2c0a18e3522be518c9b784f50d7a037ca34536f8d6212cc80b80df0ebe406c902936f13a551a68b294678cee4732a32c5f70e49518e71a9461821612cc06f832922a5517e1328f80a6c312ec9b0545b8dfa0c0a8afc2df05ca50f41fb834f069638d40a1915f133a1af491a87790efe45bc8bb886128962ad425d945b15aa0cb416b828d238a227c28d8acf08862b043048732a8b70b7c1fb834b0286457c4ce923505ca50f41a78e350ef245bca258ab50966041402d877b0eae516aa2ec4f52739516e16f83f70976050c4ce834b0e061ce424b9361159e10e4a2cc09f04ca0312a0cc115052d457e07082df05ca50f41fb834f069638d42598143020244943af86770cfa42f48af91671349457e085811a9c6b050c71a8ad1117a268c070875f02164caa71ac1430676037ca0c84f5273a38d2726d15f0eb938d637e87230e4a19dc2af86b30cde44945b889d1065a3964726831305360e4c17f820d1c694e768da86f70d8e1c8c9ce8724a833037ca0c8b6f13a20c54a2c8e40a83345aca0c54478ce60a5a954c0f925510fde16f82e5287a0fdca23944915a15166085811b0ed21db4825916f024a02e407e545781c2129ca2ac10b22a54dbe33f936ea8a718345a8514fa8a6147c245848d229d0fdea2783f6a8a7137426d833514c2514619a8738a89f50f4a24c0df1c590fde1fb9447a87a18f2a19cae30b262afa8ddc4a52376119a31ec0e11c590fde16f863d22de0fdc27a944887ef0b7ca198acf0c7a45bc3fb84b315a6468c1fb94490b261f4426d8ab521de12eca2385e30a462b5476c8443066640142e687390afe189aa19c63d22de0b7c997944b156918f616f87790faa18f41fb8acf04fe513c56a835706624dec4ce501986620d5a1fbc593156a4e1425d84f50a462b4c2f183f68c7b20a442d82df05ca4064567943315a6511c56a83330e06401439c86070916148c20c863ca88f1af4a2354338dfa13d4391938528663b5a80cc85b0fc21de416f827f265e2ad4a27945109ea0d5c290941d0662106456090191339514656a86bd288e2b4aa27c3330e061ce48c59235133951362fb872087ef106422183f71581512e25991b2a89312cc9c291b31569511e37892eea88b0da4767544381c645aaa20c3e309e14ad61b492b4a87f38ac14d8e24a87b0b7c0774a6b86fe29aa878d0f108cd50ee2f48716a873123428f54378bee08826b5cd6b287250dc6c3543983e207f46c5543783ee36626b5cd6b286e35a27afc1f103fe07f47af4f7d83ee07e47be543783e635b2a1ac0cf01f550ce8a885bd0a721acaa18c03b285f159c0c05153a2a6049aa16c03d06f550ae032850c94d7019453543b587860ed424e54298af615e424e5427a5660b6a9fac4ad16c545462ac93f49f3307dc0fe8f569e4f3c9c7cc91511f2d3e6614f82a31e3d3c9e7938f991f7950962b18217030145ce8b98fe2a1532e1c19689e48fbb1f7485449f98de227e43975423a4de1b424f9c4b313e5508618185db05fd507e00281eca6eb0da49ba541d888e1482a0dc20f0ecd50665b789e5094e505e8a99234a74f020c9d34f9985363e62a03c279044150160f58546a72f1ea443053858976147a9c0c385088a0f424f9c67f11874e5c91b4393851627cc1c98a892702230c9c244658ef610cc3ab84649187400453780650962050c4c588c3151e3ffc9bd53f1a2de04129c2d38515194f9603b8cb4a70b4e1424f84b1096629bc545809708924f9452980ef01be0c546a153e58b6a0b8488d86e5092e1a841e89395a7960f229c2c1431316042c8aa8a53270a4574547538593164e144c58333200a18740598329013e38329c2d0cb27294e069c28a87280a48dc405916f012e4e546da530f8e721cec3639245226644f63538720a02f037c0804d1f86d2374a4f7c5991a3d0e4e1458393028627cc80b913d200213d4253814313de43644c3513d85164c3c0709381227a4f929c0c0e127e24e029f2c0e1012e4fc44c9916b1306)) (q (ReplayFast.packedGroup 6 0x171c22184cb158e0d9c0508471024a03648cf45c793462aec67684b121960412265c10b0832110c56383d707da028495e87d0875b008c60a92790832050c27984b505be132c06c847120e20d9c33b88730966171c4d083ad1332110c4cd83d711c5171e20c889f088e26642e3899a90e7042c01184f3096a132c06c887320e121d60ae815b05fd21ce33b923924b5171e03287c8875b12cc2c98065020a1fc41d644cb804630540a182e505be132c0a1834b0d7a305c241875d0ebe17ac87790bd108a046c259887310ea18bc93c810909a2372c4d386d50e5a171c30484431335372e27993890e060c041814d81898e0fea265d27909e6132c60bc4b3282d132e35e89a1113e111c25989991336040427e837f0eba1d7c3fa90bd0996046a60ad18d00452b0e259932291d312cc474925a956f13341fc48e9a2520402471c3ed24b61fdc3ea4301896a13cc0df866f1fba0c023d4c4b509e606f64fb81bd20e11d2e7f887248e8f02e470943998226051a180c6af0aca11c20dfd07113ee034c0dec03d01d5059e26d84dd060901ee196830126f5011688e866c80030b7c1728ad90d7a12cc011800102ce2adc25b81bd04ca2b5c2dc807b0eba041402d804527022b0a022c0a3063610841eb81bf0f4e0b6c11794630fce1dfc02241bf814642fc3a5923507fa267c309833515b906f600083492745059e00082df05ca2b642598065020a1d7403dd04b008b48d49f4400185be0b9456c86bd0966238c3d48c15182e000455b8065020a33443ae81cf037a07543fa8e9d1d0e3b041bf822f045a0e645618ec51be2102475f40018f52238c16f82e515b21af425988ed11d2008c0008045022237c409f836f00da50fc66881d101723a72022c7a905be0b9456c84b30d7a238c000810f11da23a40228cd1039e06f4036806b1d3a3a1c00f822301123a42022c39111c61ea460b8c1505be0b9456c86bd0966065402f804505b63a1c3d381b1037e06dc3a78e751d823a742b8854d04ca059a022c2df0f52238c0c1805b1aba025c03f827901263a7401b8265017e08bc0ed8ad71d7e193476240018722305c60a88eb11ce267c04f92351be21de4059916f22ee1f141fa8101020a0b6c16b80450196017c0c48747000201ec0568d5d19fb000c04947a9828e0d3c47182df05ca2b6401184570a121ea40018cfd156e12dc1b7806d1b02095c1328a5515ae05b42dc81db287e371684b81929b03238c1a78f8099fb1af4032944b0eba1d8c4fd875705b6360467e802d1b3536061168d318866030a3d4cad90d7a371420c87a91a622adc032944b0eba1d8c4fd875705b6032411680c29a631114a2f8ad68f53106435e8ac301461ea469880b100a2014c023844f173a2adc25b85b9079e024c1b38d81201a366c11787d10f2a518a5cec4fd0d7a12cc1bf806528962e748b14d3180fe02242278d9b1b1a095c1148a551b96192410e47a9814623b44748ff91c0e34c4089814101f2007c0418e010452088ca3182db0f521f9a6e2c8ed11d23714a3c8ac30146108470a54799ff251dc0a0884b09da0e342085477893203e4208947387c2007aa1ec4ed02813716a1e8ac328e601fc2108dc4a8e72b0c21080931b8950f605480931b99238e16f83290656267c56e81130e06238c1a78303060a4014a28849b0d8e050414b8089001e001c05884090c3a2b5c1328093285710e46cf48e385be0ca4471899ea84b217c85f937aa7d30cc44cf53a386963aa296cc22d1d114ade01a803908e14ace309837f07ae4adc39a4eab8b163aaa923c6f7248a491a8b8c30525b20bfa722c55703b50446087813f027a03e408848e38656397c56e43f7806e5092011ce4507ee0b7c01182e515b22b34377908315b5237e03f80b08ff345c445e40239c8a0b7c01182e525651d0621e942a804748fc256923705be391435e86ef15a6238c46f8741095a202440587f722de438c92d91a30cf219ec2c681050202008c3d785e3086a2ad21ecc4c707ae0f643fa87f900860e0a55ac3ef07e60f649f4836a8e8312b47f1880b0fee496c8d182df1c8a48fc3778ad30cf64e8c72282df156a2b3c3778ad3095a48dc40487af0e8210dc6ed844515820f5c6e187bf8e220fba3a0c2df1c8a12b45679237101645bc0808105004620243d790bd0b16036c72282df00b62ad413f86ef15a6238c46f843700ba50f41e6844515820f5c80683ef06d61c443df811f021a1d02a1ec09700720dec04985610ad2020c10d53a38d7a12b4217850f100e20243d7842f095a13ec286839b07421fd426383eca19f1c0c867416782ce4a462cd8e438ffa1e1a470c5b90cc51bbe72282df07ee23845668e43133e499c3774e43a746391416f83f711c22b34a2b832d25222b72377c3f71c8a0b7c4708acd0dde1d7445e46ef85be0fdc4708e45274609fc56680e105ca2b6435e943d13f651dc56e832b05ae0b6c14683311c8608bc39a86ef28e551de94893a2a8eb0cc4a39c113060551be089813ca7474e8c16f88e107ee391456b8acd01c222f43af90bd0f5e10e408d84cf267150fe2468499079d4e8e16f88e107ee39148a08acc91c3391417282df11c24ace91f8ad091c323848afc677216b496c85a8fe291c30b7c722923f0d7a12b49598fe3100e202c4fd87f722de041402d88e115aa0cc48b2915f2389) (q (ReplayFast.packedGroup 6 0x36162b085650e4128265048593140133666c281a5033e06a466c4d859dbe069c0cd8ce685f71bdca2e852f24b21cec8da86c70d920bec1a98d850046371c1ab849b1ea61c8c39084dd09ea3fc492286271eba3d0a7bdcf7b1b513b7e76f8cdc9ef7370c0fe8d7a9ebb051ca408141015207b27a9c3530046496435382ec9e6f41fc0494dc78d921b1c79b87210b9a3fc46e34f378ace0b043594f19800e024a779cef31eba3c640f88f7a9de73cdc0f981fd1de53cde77f81f71ea5361637b84f723623f0a401c61d0896199217dc803236a1b24363848b0dee5174824920522d60bec7f882790e421a9c39086770dee1c9427a84dd236a1b1c35c925906063f7479b81851b093cde79b8a09141644a45034f379e6e442c0728d4ea21728cc8948a2e9e6f28e48858a309a0b07b40b34ce99a0a069c0cd8ce89a0b3cdc0cc8d0485f70beca2e948b02ce3f0aa45c6f729150beea2e916b0dee46d424590490a5e126c265908105f60a149c481410dde13d40a38354a2d71bdc8da852f0d8e1cec325827d22d54816a2e9493012e081c37b9204a92717e404b54919b2a523e6e181f71af535ce6dd81f71ae5523607682cea2d71c9439086a722d551768da86f70e7651744fa4d6d9b7e362c0fc8d6c9aef364c0fb8d7690071bdc39d880328bb17342ec920582ce1c92401d1b50d921b1c37b89f510063fc4392872109ba1a9c90248038dee46d424590490e763afc3648803031a1bbca2e948b8d4e059c391545d86aa46d424d92591f86517426e8141028d52262b18720a90f10d43fc5481812e0a146b5547d800a0054076545f8006003c0765129895610d4a114f818c8e422a043c12d010e02b27a4c019001602627a1c33b07260d5a3c2c28d0dee1e1477dd1c50e491e1637b873b0b9a0a343c284ca9b8f158c7c0817c8f5b158c0be4785a25246d436486c70dee4964a3e87250e4617dc33b86a928fe5214845945f02b608241078ff10f0a0b446e387ad238e22a23d6c19b033e3bea3c2d1b50d8e1b2437b947d0e4a44a4a42948724b217dc845872328fe17e4354873b0b9a3e041bd81ef05321c2419d87851e923d0c773802b0aaa520418c47858dee51f439191290e4a517c1048353058646d436486c7041e5214a43947f03de0a64384833b1dd252243c287ad06323d12a44c54d02d2058c01381a51a7d521e0ac818f00263fc2a42c2df290709e41a954818f561e0c0b4547f84260b041a9547d851a4712894c28d238a44a2a3dc27f0dde0d4aa3cc75b102544a637b873b24b24e7439285cd28be056c89491b4a8bf0a3417f543f8ace05ea8a8d1510b7d35566aa81f71aa1505e01b8178a7d3008c1764fc3a36a122c37b873b24b24e7439290491f854e8e00082eca253122c37b84f7209244a2981cfdf2605412627b86a5209227da9a9c75f236f42f40905129a36e0064894526fa4de1b52991c1851e8146de27b86f713ea1a948db871ea57b069c0d48edf83423b7a7b8c4ab0b2a3dc491b5247838a05e2894c48b1f0244a44fa80130b8d48e67ef92b7012146de24581bd13ee1584894c01b003a27d2871c6832375432e2b1817a9f03002400589f49d7f160c9a948c38af21b2a2e3c0eb003e0d84238446b89ee17cc352871e875b16e49c04001875a00047f1880b22de11ac25685c700460b9416f9175020a036446189a319da12dc75f8f80a17f02ac054801e9f0311d423884db09ba0cc496f88dba0fa0c0a461c3ad000245d406c846b0b8e008c16f90b50cee230c7c0919308e9230e85a84ad1fc6202c8b7810500ca45d406c88090f5e42f44cc84b7118613dc21b88db13493e061d6800108d612b47f1880b22de3afc0824ec580721f0a75fcd67012e00e413c80931d5201fc05c8df68f8701fc049466d80ca34c2235c5c7075a0004011845705ca0b7c3e189a30a1210dc0898fe322ea143440480d919da1ebc25b846b20e211c41b385651fce0f5427886fd0cd911ae16f87c305ca171c4d183ad000245d406c8023086e143467684b71fc620243d790bd00b60d2c1a784f7238a059c57288db08d611d483e866f002a001c7fc86af012616cc2b3855f03b6501c402446b88d60dbc6f28c678106024a46dc67708ea0d9c8db48c3896e23a44058fe28f870eb400090b5095a3f8c40587f72346152c8b78105100e1af41a784fb032a512c02e87c3088210ac05f8c670fea0d742b88383103b20742cd47c3875a00042568fe3101645bc082805d289642d43fb91a30a96162c35e880713f60554409875b10121ebc8ba867701ba036c1a5834f0046117c16f8ebf11b61f0c2f08721157a3b1446187478e8e3dfa762c09d018a099455c86651d82112a3e1c3ef07e60f6c3e1836a9d831994204865c9d7f202c3fb84ad2346162c92d86770d7a45bc082805b0202036440389fb096e23a423a91c502ce0dbc1b6828d05ae0b640c181db0302082c1158da89d3b05640ab81da9d2300ec01f84709d0f14ec29f86269c2b14bc3134e0783261b242c1873e9c0312ac6f8d3d1246d372e39292470e45305618d912a91d31fdc8b788e8887712ac21d926f21c505560a8815505b1230e25587111185238e18b811e90e712dc9c045c782160ca4093904b100e0eb47f1800089970bfc181811703d90eb601182e505be13cc25a8c15028649e41d689a30216) (ReplayFast.packedGroup 6 0x15745ddc03702f92ee633481e6975b2efc5e481fd17712e9637687868f031e040b44ba38aba0734018817c8383070461c4b9b985a2e6c0d38c6c973314dc2ff47818f021d340f34b9397262e8c0d18c32972706945c948a198522e640d38c5c82c7058c63982b30a0e142445084e309c20c0a450cba50671058e450825102c62f9c5d68bbb032e2fca5ddc163114231245d6c195031a062c2be804b175a30cc5c9c1a917252eb60ca81a503462eb2450cb8d0a0a141c5dd8bc518d209f41a788a097cb160c0c64bc5977631a4282850906920d3c0598bdf049230625ddcc690a0a141c13e862918de2fec5e285050a0e09f43148c8d17ca2eec6304c8d978a09241208c4d18cb0d346064bc5840e2f12630cbdf069a2fb262cc2930ce931562be818c988b01440c54c3d8096062a5d6cbad0096063c2be8c929873012c2be818e97cf30e410d8be718b2309a61cc5050a0e318481d8c27987230f461381a5188930f60cf8197186530e66148c5d033630f261bc4e109aa51925f9cc27045e30d25f8c32b065226025f4c0a3013e25d25ddc23f047a2fd25d3c2e1239d2e961a58c24972b140c2848146971b30945c5c5030a12052a539c6f114e5271619c83028adb012c228c583031d058e5d281630a0a142405c8c64844b1aec674416398aa2e94128822502c6086c5fd85050a0e114481d856d17ca088c5f1456d844e30e2228cc4f044e2fd20b1cc55174a058c1078bd508a22e2a236cc591775114628285070a1240ec5dd822d175e02249c7416398aa2e941288c37044a07bc14c85050a06088404181630f0e1ff42b68ba7192a11b45fa89c50c5e18e431d8c9108a232324e2c22d188e09442828509013e028c4ba81c10cba27122b6c0830a0a142462c856d172a08b40598b8c8adb176428285070c5a15b4314862f18b22f9c2368c49045a08ac5f98bed17e2153c2cd83910a0e142419c8be918f30b7c03b446d8a0a14249c7416382c611b42a78c7888a30f142284c898a0a141c3144c5598aa2e92236c14f02ca05840b18553004e15342a7846c98ab1414284823518c92fee2828509016515be2b7859a88db11b46474ba598d22e941038bda974b31a45d28c850a0a141c2848c0904fa0d3405988a118a609045fd4c098a0e142419c4ba5844a138c270831b060a2e94283850906560ca418e8981136e0b7c62a4ba58412081c283850906560ca418e8981280e26da236cba518123264644846d06f14e7628285070c9618a2632c0b317f5318628285070c8e18a261bc225186d316628285070bb24e725f3c5050a0e17642bb862c844b08941058bda844b2f6c10b8211044a318462c816b0a0a138428484d517ce51fc15d872718ca1c444bf80a1145551fe27184e1060d2f9e10882250a0a14240598be6a7ff0c6c182511985760c1a112d3ff18a6089488c547b8dd61b9c2ce9142a59b1284287422582d6141427184e10a0e140c26a8487044a28fc516842b060e0c1415c82bb063641c4a3d8a36844b085c0b584e309c2140c26a8225060e0aec39392cd1479089610b816b044a141427184e109aa121c18382b905761c9c83892cd145628d4215947b89425176287912f0251446610b816b09c6138428385030a121354243898112f20c1c18282b905760c6c393907122314ffe1138c52a23325dc4bf86bf094244629cec5830c5930e61168c38a71f011c05750678b06419a980c0251fb5015e02b805108214ad62e982092101498e82d837700660782902c3bb20b539269028e49054e3c12902c29d053638c28b5c49b252e1cda8a8c66f052d44a601687c2a21715642bb85d91fee1a3c2a34b27883a10bc59350dd8b9a17ea83fc4b909ee1a6c4fb4fc38c360e2c20743798782156c01983789f0312fc9314f3d88424e3a788c4a325693b7e2ab855f0dc53416254850e8b9315242e44ce989520dfc21186130a1e4c0440349f180a2381a1fcc85d10be1dac4f883f908f2143a40fc0330ab60f041bb47858ba6158c10685fe8997082c9ff42fb841a432a04cc6f7236a1b2443a82fb003214fc04c87250e42132c3c2835304fa34123c2c5330a7e207c8e244cba36a496404c872110ea0bec37b872509ee19dc27a86b9099633a47a98edf1eb91bbe4a78953115616540c28f3c899746d4363925901321c8443a82fb0a661bdc39284f70d6614fc00c94851a09026626584f710ea0bec005853f003214cc37b873b06761e1437785ff01320e4c325947b03da05f46b546ef899613dc43a82fb09ea004c8da86c90d721bdc39d92590bee171c1a986ef031e3e046748f11129e22ac2ca825f030a3cca788cedf247e24fa76fcf71247e22a2674c94312ba521c4a94785899621d417d853f0a661bdc39d83570c9617fc2e3c20902cd132e43a82fb0016007400c8013236a122c37b84cb2362171a265c6f70e46132c33b887505f61e147a944cb90ea0bec29f8533236a1b2437b873b0c9617dc265881f06a51e1692c939d0a0e21d417d8365236a124437b84f102261c8c33b800b0a7e14cc00987850d9218bc2ff947f290a063c8a88edf19d201bc7e185951e133c4468381991e7933a6009818f0cee14fc299881f05fe0824005801300de3f0c66c8ce91e113f0e454911310d13d768e3893c9ea7471c49f4f438966038486e4edfa38e250a6e3c4f706f5))))) (q (q (q (ReplayFast.packedGroup 6 0x327482d8c6ca9ef19c436554f58316063402a9096a9e712d48c186b717b553c61dd906d06ed53be41d94eda1de4152a75c3491d9153a61c48c8ea9cf055c0ad82189fef07849d28ff6a52b1aa494a4f6b9eda0a747b54ff783c2075c2be8ff6a9cb0bcc10d54e380c6165483a54e182d6501aa6fc62f0b2a282293fc3b924fd537606982b5052d470e25291c2a9b70bcc10c54d98ac605faa6bc5d30bf553562ab85bd29a714dc2fd54d1871201ac1e754cf8a5e14f435754cd808e01baa62c6f12989532e297853d0d5951760ec945d03c153262b2803906f5531ea5e94aa9f4f3ddc7d386351f49531663792a6a98708543004487890e13c2a60c66f28fd52fe2af856108ed52f6298853d0bf50fe61eb841d0c260fe439954bb8c2652e60519462a96f0e241e854b5896e0eb2a59c41d0a1d52c62b18180a22b0cb488a54af83d20c12a56c56702fd52ae2af86ac8a570b5c16d81e70aea14aa4f5c77913d552a635e87f722ee496c16b8677051a0b2aa53cf611eae07f477b54a5a2de43c2a51c34b1d79528637b8724a93f0dfc9ce481d869a3e7a1c1c383103952762768410a9370ccc802549984a63dfa998d33103c1525e1c38588a92b09f41a954938bde151aa45cc0902d64cc699880709007156c401865ca90f0ccc1aa5481813e095c062533586660d4a3a1c3cf266a0f321f3d0f52036129433e846307ce1d0aa3fc5670d5d51ce2098417070a114a821c5070e06410c1825295a52a41c21f3c3e70e254a5625b9294a8bb012c0c9543982ae0b1aa18c4b3020a1b5402d858b03bd25b625b896ca83705cc1675401865e2de29ffc325225a4a9a957c60d27a24abc32053f584c61aec305832517e54f6621c860d27a24abc5f053d18c1a518a8f2d1e506854f06001800501594e7e25d844321ed4e761eb80a1024a4c341fd520f868a483c16b410382d61af43fb91770206496c9adc2d701b219dc14682cca22b04048a9875d09a24452413c825104e43bc3d7935b0e5d4e3e9d284bb08860e141e483d1006650029a1d2dd09a2049a98bc4b30da93d567808f7d1ea94bd697a867f0cfa2aa297acab10d062c2a970c36308b21272968c5e70c814a866d384611a7d3e867d48e5708c23e82923c3d10796156c1bd51cf808e00b4039474388aa1f4a295c7430a5546f639987e38fc6518a8b5c8971136007a09fc13d027e1374a1c514f8d8e0a5a8a6c4bb0886147289dc4ff21de1fd426492dc82071af425986cd0fee45bc8bb8f3302060b6c2c5805b0306076c0ef816b05d53dc635e8f70a1e312cc90d50cd89664b8283ac4b325e9022e26c808a990b12cc6424c4f85ca313a606c5d31819302616f8c08a0ab1afc8a64b27886a2c9a72fc3371cbd3df60f88f7ca07712cc9fa4fe185c24f62799c4b323453c4625c931687070d741c1482d821620b277fc05522d53b9e02494348997020c2654d738062491a125c4bd23f50596283824a829f053c0b24d018ce214f429c86270ce61cfa677c4ff23792f6e25a8bda99d3050c8a74c9d858a50c264dc4f52595203e25b880e99331bf48d84c95852644da398c609156e1cc2649c41508260e34a394c918d921b1c37f91330e75323e22b9074881713c4045c08b0815323616782c70cde1ab2642c6bd0da5320e03292d098f71a7439048d1919623442f3896291cb31ec472867d11ed31ee341867f128d31ce34290f09197178c2f488ca98df216487a871298db12d427989f698d3189420b4c65801614cc630c1c502f913be2778724986b183430989649003336461a88011dce068c6774c539ae6363a627c27f0b6e077a626c27f06b1312e0af8d6d040635da17bc2f709e131262198f10988f1bf43924c41883a10bc4904c3f86ca0d8c9e04c3599b2340477f81991e6530961b08363273d307e0e38bbe982712e42384c1181ca042c8664c0d841217fa604c16b04f207825fdc0fb09392fd61b4890697db24bc1b4894897cf05ac1644be3a1ba17ec2e7873697c310e49504bdf888a3f825edc4f308e12f562d293429793129c89d4a73821629ca5e2d3d124c12ed625680a1085651725d7c77f10c24b6a450cc5511412e6e50f832d12e12e2e2b0837a88db2e2c0b18b8d051611b46088c13176a07cc1008c0d185a307a2b6c05b019111b627184e108da4ffc2b68b9b18120d34282850901662f7a5cdc5050a1202cc5f6456d8ada11b40b18baf173609046268c6518112ebe2b6846d273a2f9a5cdcc4f18f608e40fb81fb188e2f5461a8c95035e1eb22b6c46d171a058c1458baf069215b464e824118a515b628285070c5209fc32784730ada2f1411c8c4a8adb2f242b68b9a978b312428285070b062f125d7c46d175e31325e2c18f0c5a000c5e24baf82c62e3414585050a0e090411c8c83188218a413f8be488db11b40b185d303da020c5ed446d9902326c5fd8c25187e058c101846d17c22ebc82a909917c609145fa446d8492090c630909908d9318661a9055188d30966128c84987f058c1948c3e98bb0ae41814c3f8a0e1424195899498732c7c3098afe984b141c2848c25069a0ce2619c15d02b60c1a616c083283530a633a85469727177c2a34b8d86762e32450cb931141306629b81ec97e70d14856873297cf320462981fb19352f2661f8c6d033630b23d6c0370f592f16297817c977f) (ReplayFast.packedGroup 6 0x4cda935c77b24d61dac23c83fea7d3004400b80aca68f4fa4175408b89da022a261c4a3268d0f6626183d89e7747e479d46efaa361bba91cc4572471442e0ad910aa567106c95940f781ee51da86cc4a721b11f2620d87c8a20721d4881561d8b461b8ab0dc5bb079d586615d866f0d6946a624491a8ab230224ac8559b8142566c1fe55df88562ed4930831b100e1cfc82587950c0e577ab0bc5b70dd5585610e94d90431584e36286eaac23201c930512fa25e4982b07cbd503c128860328a20ac1b16dc0f0560ba58e2e1a512c0651449582622e845b052d581e3fd86868e631ccc2408730ac0b1b0c8fd86e30b6e0b9ab01c05b253d506e16f941aac0311049bf4ffb8d7e3feaaffc5e50e2d57f62da83cc90bf4d6442f55fb802600641b180ad082157e61708352aaa71074aa955f797160f329a1c4ab2686561aaadc09f2ab557c62d595f0abeb12ac08055f382d60b1aaf8c59f0a8d4f2622c93c8aa17542c40355ef887a1104578543982ba50e2af6c5b907915296a52880aabd709f40f655e984fa4cd2af3c0012789579603b85c51001578e06c9466abc309945f055df88564cdaa80c26f2a014b4613792d0abbb178c1f9835b1569320e04f8c82abb7019406348e184fe23828abc5051f86308280ec42b0a1e201c7a5d04b271930862a3902118413c8e08591570a1d346e68d8f2303323d2a7f4d01d1fd1576601e83caa67b1074a31933d0a1d575e89b9132abab1af48f755d38012006c07555d191d227aaae7c0d905a9573637b846b1921572e3e2880aab9341c423b84b720b5324664887389d1f07e474755c79cfe065c74555c59b0a4b8a87fd0ff2b720d02ae1c0d32b8300ec07955bf8912104299dc4710d6e41c2682c37f1a0a201c3ca933a90ab1aec42a55bd807605e2addccd71cfe066474555b98f6642f490655b785d63acaadac6a9230556ce33b9182ab63042c06f9152ab5f18d439955ad807256ae6c2837aa3af1aa48eb529589ee4a52ad4c10b2b09569e187811eab4b136c39c55a3865e04aa1d3c37f08360e9aad0c737192a44ca8f7c32923dd567e2b0855f13ed1e8e19487a30f9d567601a80ecab371f9c3bf8124a393472438b55998cee11d2989c3d72625565e2c985991431470e29b85fc8d9f216c3fb86cea1bf4a9c86f91c29fff3ffc0925531808e007a231c67d08c54d462579350a4570d0c915811e908f0da442341038206042ca98957d863e42baa98d57504aa0c8c128957d06761b348c68eb305de565c0859531024d565ea2b8a8caa5700bc07651ed8f321bb434547fb8ff620ca081d52b2aea0c7cabe810b21663fcc857830f0ef2094454a831f0676040c8f6553faa7e04aaacac43d0191564e19c91c48a4f079c2938168ab230144056558fa56e024aac6c36f20da4adc7488040ab17208c30e844709b2136c20784970e6d562620d935494cf0f5c53383ecab0f201c91b54238956508aac2c32304c642ba8fed1fd1089560e202849caafb55d4abe55819d52335c0d18e7eaaff0284852d0a5023d55f6a95957d2aee463456d46d78b2612bc3fb86d709024402a95c4ab246e201c409904b13f61eeca9544638862118aabed57d2af355d4abc4a6d94da047aabec0e1182d55ee87d8482aaf32b4cabbc30b216555d618890b2aa571af418f952a90631d6c41855738b2a164c50847f38eb61fca231c3690b26118aaabc3d72aad55061eb9540aae35584278556f84164232ab6c56106e5118e2578462aad71a9c34a8546aad3111c93c5567870a110c25d9395079215949968726a6e712949b955658bce3582ab1c4bb24db110c28d47db868a1eec3ed502f84aa0cfa231c4630fde406c817883d24d940d681a86d0aac31c0c82183050bbb17741f1555f84ee0d1aaaec4212019556e13080c4a7ff09849ff55598c0e1cf2a62c67d2989555e21083faa6ef10cc1eb9376aaab164c7995183896a460aaa9c48124c9554625d838508860f2aaa7c16b05dd553621980c8aa2b19fca8a554b8eb61f6a957c43904ca4abaaa4c5e107e5551e25a92b729e5548e88e9522a72b110c1c284bb272a4e7a996c5610aae0f2236bc7f70f961b5c99683a4aa8b09dc52155438f6a0d12aa0c4390bce0fbaa9fd04d018954f604e80c490471874223941d1046146a23ec50108f94e7689987368fa71834710447d87ae0284210939d024a11f43e98776aa77019465a5091896601942c9810521223212639c0e318e554e60f88f1eaa6f098c12a8a90aa6b096c1318a38a3db28f435e91ecaa670b3c2af8c8caa63040c3bc552f86720c12a96c6c90e7d54ae09482db045a0d12a94c2612445549e35285f90e4d4d0e82590ef268545ee8a98127053a45eaa92c6bd09661ec43da89fb0fee45bc16b925b054a04029e8c6f728c94c3620f80a702564c349e855238e4a1c8c3498ff0aa4300dca5653658a5a4d92a8fcf9b054e3c4a724ce491e1e3e441508e52aa3b14cc2a186aeaa3714cc29d85bea9a714b4a6955198a76150c36592e0aa2f075c04d81e0aa2b19f456a4c698a760d8c29f836518d1544e03f9511808e02b2a87c0232a1b09e41ac550ba1de1cca9a0c03f26811dd62c98774aa130dd41b9905b0066156c0f055079b0a0dcaa82c2bf2a0700ec0bf55018bce1912a7fc3c50b8953f603f80aca9f74cc403581e0a9f3)) (q (ReplayFast.packedGroup 6 0xd1a904d20901f95ace268811ead630c441a356af89e612d408f876d22de03fc06c8b932a8e32b279ed6510ea23cf2936c4f3096a49b2b56c3171b555aae0a68ebcad5300b403896a7801a024ab52c71107e55a8e070811aad4316ecb44569f828620e23edc7db07e1554e3789552ad3b13dc278569b81460ffab4cc10b064e5a5e188811f0ed2412c89c4ecb87220da42198d5f26ae3b2a9bac4af0cfa4dd25d3c49b174d5a5617f8305022a4542acac0d90235556e7f5904d2ab555fe085957e9c0f05ac70343f9864a0fe22ebc0652b290f8e2eb83e2aa8745bcaa156938eb21ee2b48c55b0dc55a3e29685770d6a1b8ab46c4bf24815a2e24b83caad1312fc1e85687881218a2a81c5672a055a1636195a520513b960898703066e0c1268dc1d10b81057e0af8ee50342346a0afc15f034e346ab08c3d72c220feab41c6bb0e6554b60c68be52a5959fe7dd8f6104763d12b3cd67f131a3264b3c567facfe4632b40c6a909ee56d463687210e4603a42b086fb2d0159fe37e967ead030ddc44f85feacff59a44ca86bf06760e4c27b91b10e46260c33b869b01be47344c8567d8d3a2932890d1211fc556be87795aeacf713dc8b256798f22260a040c08101253df697a8f7cacef05740ad830887d726641b4899c874b0fac31883a4aceb099458b567384d209bc50c5671a5ea268a7becf7d134959be3888644a5eb4bd44f2868513a14bd633f868313a5470e5fa88fc9efb19f44ce4f1b8a5a470a77cd2f5163a2c243428aae9ddb3bb47af8f7d1e9d3bb677c8f1b03ea3bb2a8fc4a7021603948a94f05897213dc7414e3180ee56ea40cce311032547a154c2a91e093e4614f8c1c85473c3c1518f90acdb071c8c7566ba56a1c82b34c3330131381e13c8c0903b2012c70354af803e41cca57513d8be644f29cec61726bd4dbe0a1936ea51b184c051928d0e5949162f591b28e531bdc27a962d0e4a1ca434a9245273949963ca90ef24ca120439656678bd2178c54455d5a75a5752affc3172bfd59960778e5cacc70c5cb30c5e91b7d597e922864b24d159768d58302acab3f8ca768806a97f0cdc92c52b38bee31ea746c4ad1d1a48da081c14b02051406053814b1bed04ae280837f014e04ac95952d988161cfa83bc6f1062243f27cac0df1e3b0c2c785c6bf1e0f0c8487f4ea58d864c7a74dc6c32c4d3a3640987bb227d3a0e39186e50dce15e488e4e819f723c7c0fc8f609ce327d49344e4f89ea392e2fb8c469bdf048c0a2477d8efa049a5c9c4f320da53ca510c6a10f03155c37243bd9d5a0ef474d81f304021e021dec3bd1ce2080c0fb87819d623a346168d58877b356401b878102fa06bc7418a63077a37bc11c8e8c8f0314bc2b18eb103f63a349e98d588a531b0c39e45258a4a14a43c047c1a97e11dc83884b725c51e4e22c845b09ca139c5c9478b80c62882344c46120ee1f0434445278f161e0c3c985269c6f06440c78055093938ce08587a29c5f0f04b2a4d779aee3a9496c8df49aef35dc11a82471d0135de6f6822f1bd1354e006800500e535466a88d57032e354a156ce2f055a35dc154829b1c9d38be7178e331e3a0a947834e33853a0aac7854e2f9c5e38cc14f8e369aef0ab472582a31cb50ab615682a705423e526b6c00d000a01ba6b4cd6d1aee07ec6b4565b8cd619c41665659878e01da1e1c6e107861712b2bcec522520f2a670c32719c159562ad85c2a36712c48d95653866a0262b28d04b2c9f042c9c64a67a30631b406c836714ce0482b26c19903463cd2786d6491ca31d0c2294e39ac9a394471c829d1e193946153829b1ca1593678f8e5d05423e5ab25cd1307423ec2b24c4bf097a114ab23c00f002a02c231ac6350c723f4ab20c0052c815916110908ba9a6422ab21c60728c559060449614ac7f25fc2f1897aac7b1af43d1526f895649ba450c8a129e958ee832817f0aba0f3a960c4ab258158e67f19637a8f20312861d0c3230558d619b8113262a401424d92e5028158ce01894df8aba05fa079c45d08ae03ca504d4df1412166455c425384a63cba8e9c4f708d6474c38f5503858a540a31bc5490ae60e8c31b859aab1b073c0375571808e01c400280b09cef39dc6bd53b5866e044c38185072ae13e6e20593b49f27019c2198d1c93e3381c4f880f902813c4e25b958c983b3e4c7cd829b1e25306e60d8c1d09e10ffe3ca90ef07fd56ce06c95b2ac630614127562f8c3a4d2aaa9d0ef0f2a184caa9872c8b9f174c2e783049827103c209838d01591abe35a8c130d5d39f616094ac9cef39dc73e81fd1b7d39f66d18e77840607fc6cc4e259cfa38942308e76ac5b1bdc8a5562b8d7e0b6ab14c3d70842028c1fe9611a1aa480a068c0d101d5576e22b845b0d694e8e1929288887b10f4aed513f863a44fa97fd3a305d50ffe1ff83fd09024bfaacdc6c320524a6426d86510e6d04ae26884c9016a04aa5f9c613064a09845f95337900e43bc40987bb13f61aec19082db0e6608bc1a2526b88564cdcb084129a4d604a29b6c3d70842028408581252b361ddc3bd87af0eae4db2b13c7030e6d57be10694b090bf217c82a4c4d85ca3132729d5ef15de10fc5874e319ca639541548e30ac4b03941898d42ac4713dc34d9164a3ff09dc8ff8fe4ac43174c840561f812e3582a3bc5af0b461bfa99bc7952096) (q (ReplayFast.packedGroup 6 0x2a3687793a295070c2cb5a442586fe10943048ab725f129de8808843211e46ca52dd6812e4d264e52b936d14a1233e29092792e4d23360518d388ff70cec0a247c7a7e61e342a8960687b75a1c76d405d87b601744c943db80ba456c8698a9e80bb017452d83db152a456c3e3828b05d65c1a3e3c3db152a456c54f86bd00ba296c7e08a8d098f050c8c643db80ba1e4452d439585c60b2a1c0c6bd1e664a0484e405d80ba2a7c1c08a95095a3f8c404880b203645bcb80847305c60e5454680e10f1a4fcc8cc80ff06ce19dcb018a76872b017454f8381152a3f8c405916f2e0211cc17184b90d460e5453b919901b24a4c23a439587022a547f1805d153e1a8c405916f2e0211cc171921480bb0e0454a84ad09f6233c46686bd0e8229dc1ca8a8d096e3f8c21b9173100e2024937850d284603643d7805f00ba19dc23a83672aba036c1f684c707b639bc3fa4395870248fc54a4381ae820a2c3fd87b5070244fc54d4381ae820a2c8ad8a9f0ff6216c25986bd07020e5454190750f8e491453b4a8389fe13f4551958b15050e56264910d072941d63fd87d522b62a7c25986bd0976112483a875d0fea1154b748a8ca0eb12cc878810508e6016c1d685b92e7a0f323fdd15b153e45bc8d988bd14ee2a3425d859189e623a21c0d15b153e12cc1be838110b645bc8d990f1020a29dc239805b26c10e061be82992e820a2c1c08a770b22016c031936108e5164614c974105160e0453b844909760df48ad8a9f0966233c466909d20ea43343af858b0a9615c480d83c906ce1fec1cad6ed15450e068ad8a9f0966233c46691b300ca0dfc1c0875f20ea4334541901b0b220e543fd958b15451fee88686f30dea1e343fd868aae83050c8d3571bae363f8a808cfe320220482b9eca832e6f0d9caae572f84c20322b83c30b1f394d5635f83f89327264c9f18a94a1a74d5455186bb0966264cb8390d315295c1e9aa8aa313265c1c9f3c4b509e657429aad73d0516264c9f391a7219e526c1c99737091613cc93c8a7711d2106456187e126aa2a6a9f3c993152a051cb9793e715195cf6a948992ae5f264c8c6919d15295c1e4c991a72a520e4aa85c321228f1afc7f1950b100e204c4fd87bb228d456eb83915aac2f12f4b0b5707a34e050c4c9972724f25cf4ba08a772e0e5cbaba0c10b2e7343ec8cc515b85164d3cba082e308e6456c8b787b52e7247aaba0ca5b06165cf49a9915bae7a03f4032806314ee11cc2dd97392e820c2c52d82e3117a456c546574186825cfe8db87b2ae7b036406f80e114b62a34b9dc6a323051cc687787950c1210b4398573986365aec5519739065e264ab9cc31b2d762a8c8d38143064a0a2ab9bc28b07265c1cb979278ae6b1f441f75733800211cab98c60b25f55c1e19d9706ae5f110c54d936d15055cb60778e2cae57111c2915193a32620e2b3cc1432cf2264a874c4b121d21e32b94d0f9230e5c9a95dc10b25755c9e0a2833b07254f2e25e889f089216d488d84f30dca125c9e5519989624662534c0a1084e0dfc53491b29ffb3ff48d957259d2250bab91c98f1322164c4c3572182b2055c0ec571f826a02ca9e5c3c92d1215949e5522f892e1b04917527f8dca03a493f47f381c2019426187f3019154fe085809f2a7d5c7600e800b01d653cab8dd011023d5c6626d85de8b3b1b142ce86eaae2b1b143609714ae2f1d6c69857158cca4e6c3314cf999f233ac0cb8cdeae231a74b88531b805e4c6ab89c07f1fb15c4689a8358a6ab181c30e9355150554fe132953e990b162c33b8c84a5c3004c00e80fb25c14ede25c86ea8a531b0c29493b70e713d3e194922c9e5f3cbc70282391e9d5c3e2838be529ea139c9a4570d8dc22002b85d2410b8103c601780f0ae13115c83f869b230e0dbc39080d120be25b2b83d32f113e13cc1c957058b6a4e02b81c4ad202d5c06256921aa5af41fc34d84f71b0a4b5a916c31524595bfe0c68be50b0a1cf2b7ec18d188a062c29d800302215bee35f8e32a6bf11149af50c982164322b7cc5590d5a5bde29c85c2a1c7039487156f381be5bcab3cc33b0726050cb3c56f5949e436452956f381c2294ab78d35323655bbe0859154addb58d477256eb828a46326e5c4f70dee372ab74c44924f15846051837f2c215b9e34791329047208c30e84db26915b9613096e38c2658a2b70c02306964632b6fc5cd0c9617fab6ecc1301653ae63fe859a9cf707bc8d34e73809201ba5dcc0cb177139ae7358e7b03f639ca74ac4611d9d3a3e74a82031d1d3a5674a81f71d7131860188c60adb71b8cb6cc6c1052d5b5e29e8602adab07bc04b4f4b8142042c13680c51e961d429c1c32322a50dae25d844327b64d7a0a7c55506d64e0c0a756d3896e01dab68c05101610f961f280c4ad7f5afc26156cf863e515ab66c065084e030ab65d2a909395b260098019016127e633e86bb13f15b1e62b871118c55b16906872ea8770c5ca1d56c384ae0322b60c31d04c227b2817c30f205d1e36070878c8e3f13dc8c3869b20fe1c7c01e9092aa17542c7f156bf8fd21e54ac456bd86365aee3619314a42f13cc25a86a318da5a4490b52d9a28a0cdc381849b25b204f2428c8510e2d5ae61158f44ad6f044c278529d8dc61b9c5ea82e68fdb1fb4268929cad6b037c090876d217a45bc3d980fd017e) (ReplayFast.packedGroup 6 0x5bcc9fe937712515bce9b6895cad6b027405088932d3f044c9b74e1790fe028c00c801301625a7c449887f1c2e254cb3cc87f0856498440387952c85385e0899679029a0cc40a0849b0e7a25a4309832b1c2d59e6a378df5066e59e2b4fc95310fe4afe21580a102164afc93056798c2625a2b19c67d127938860538e20ac37002c00980710896249cb0cc065196137ae25b842989ee0d84005801d085211c26f4cde91bd608ec6fa53ef80ca4fba876c00b002601c400e918d01da581c8768922ac0f038469d560394d2248aaf6c9490cfa25aaacac93f0cfa258a7a8c67d12593bc67ad8f5103fa3bc2a44c60d1be94ff61b0800b06c6004c25d93fd08925222682c16b03b510a6aca89f6874b10a4966880b0f9620243d784a906fe0f5c1b483a51a0957461b0800b003a2f6c63695958d5203aa743ce871071527e0508e22a9273d847bf81f51f71522603783caa84719f44834e8789163a1c934542197b6327463653fd86c20d8c25d84492bd94fbe0518ca0a79301949e484bf11f94f261b0836300b60194b0d88fc914f019403188a6a71312fc1729390a6bb12fc1b0800b06c6446c2da82e51ce60f3a949c065125948e643f853f0a7618bc3048623089e3f2a8fdc36101b2038490a8948a3e73a1c9a54d698c2621fa625cc4b1ad10aa660e82a905453a3e1b0800b003a0064009888320fe45aa670d0bd2b4d24e62248c24926f13d449ac4bd245124ce0318d1292630b34464816b115524861b0894920fe25aa47fc36112b241fc49e48dd86c2002c00e8bdb18da1a8c075487f9266140c46e893910fe24d425e86c31fd121fe47f887f11ba24e449987031d1e13d427991fb126d23fe259892111fe24cc18f91f328a9237649992930eba237449a91f3090523769ae887f126648e449b84f5124223fc1b0907f1262484c46e830b01ca33829aec933247224dc97cc4f525354a4e4999239126e13d4949887f25371bf47475293a096248447f8327227148e6490907711fd0c36253830d18e524ce49992391266248447f893725030c44922c31d224148e61b0923f0f2245d449888dd01b213dc94d521589721a8c23a4fe9a63e4b82747c50902264f22490ce8f126a248449b921511ba48e427a84f712663fa449852399d1e248449b9215247224cc3c888dca4731bf41b0800b0a860074299872301d62f6c3595215a42a24c491c9141248948e690a8931124248e449b52459242459449b5215924224dc1b084f70d5211dc63680d922ea24ca490d293101645bc3fb92151266491449892810cee4be425b874112414be61b08e8f126a11d496bc0d909054a4e7478935242a205449952819d1e24d490a8933095648c2922ce8f126a48549398932a42b47cc747893506c21af490a946718d94856747893523f7420c4985173839a58ca747d1fb12623a3c49984bd242a2374a2189372d3e21fc86891732a3d3a3e8fd921511ba24c425080e327f939ae7478e6aa47313d4499884181c2210290ac2e123f624c4005801d01da03d28fdc36120fe12e449b921505c21a8c63691fb126624e490cc4ad2415485690c893306c241fc49b84b9242948661b0800b003a03ac5ed521591ba0d84005801d01d656648244a73865e29ca8f9c36101b203845ed8930a33f042c8cf9138a2e70cb449c44d589aa135ca14515bac6e143a277c4dd09dd3bee37e8efa887b51e421e50e789665bba869c4f713ed428e2fa9492a0eb12f43715049862a3f8c06f935ca08b159cb0c4f0786a60d6409a95109cdf072473e4d018666324267ec2bf1fb20862551ce7d0dc52a6e03f8cfd11bd2a663eb83ec952b29ec1b0907e951317dc8ea4a8185c25c4253fc6091db529ee25c92d694eb0b04a44817c94df48848f94a5b85c20d6252bd42103da14f414b49939a020a5a467c1d727de0782460c19320891c7e45f805d234e1c7c0a1828b13262304a058a8a91831bf427a850308ae12d48248c99119e29644608aa10616037c783499382261bf427a85031326459c33b91c7219a01945379001012e2f6490c49938dfa1c7c0a184f50a0612d464c923905d636d2467c11327920cdc98f873b2cee17544fa48cd8f6a44fa460c6bf0d7a2a8238fcc9b0e3e110c27a90f9028640041458097119e230454e8a7f24b204d446648cf8642233c1a291d104ee484c52b48cf8f621ecc3da90ef217a1ebc8b7910d117a1344467873115125cdc83f48cf94f656548c348c184ee2a6a38fc8c10dfa1c7a460d0f90286230408388cf1eee0b8cb7980ef1c8d233e87c814304c20a2a460d0f90286041c128828b09ea025c46784b11182484cb7a48cf94de129c4608db505c6293a45fc05d234e2a54551833b072612d427a88bf119e264c54c95d12cd22a72467c4f5119e296c08584192002111c53a8a4f293e294253ac4f520020cec1c984b502162a047378a7495030cecb118392917f0cec1c98a5b09ea233c31788bf1327296c27a833b0726140cb94907f0d3600f4b8490930e4122fe08584b509ea264c54084432e3a29d456195d1117d29d653a80df2e712a0683a936d150141d625a84f51cdd22fe45f938914f139be08580df11d2439a4c9c62f14b22b0c527844313252ade21c953e95470a2c3fd91a6953f0194258954302091cc613b83210e62428a54dc2871b512a568d396790289)))) (q (q (ReplayFast.packedGroup 6 0xd8423a8477091612dc26d887b2b12181c112873711390e96445841d111612ac27e8891113a59a41d2814910f61af440a8c2306fe572a448c00b003a224443d8deb110603b407081471c592246112888a874b37ac3fc8882851f0a3c44d95d12816220a147c28f10f20d84005801d074a2f6c63680eb06220b0c7ce43a5851e21e44418129062219f425287090a861b3429986ad003214ec0099231108a1eec05b81931c460c747a6822d067d0a3e147888309e621fc005801900260e9444f887b015e024c03893ee874b21fc29f853b112223e444e86230c120e9247cc53f0a76189ca4d428f88be04a4366887f001614fc2a180190a660a3c47c887b27fa22440498921113617ec6b486ad0cfa377a490c87f051e23e443d93fd00160064049845f0a7e007429d966901da188c49748f981c25afa1d2c00b0032024c6f1428f8c0e526c147412990fe259c47c812912ca0e94868889d124224e4210887b11ba220c30995890fbe1ebc1eb836907d924864b288f90252259c1d290d1113a21fc29f853b1122188c30488910a7e14cc6ec870909ea249c8b28e8f021219dc88843a591f225944b3812910fe14fc29d8d3b1242188c44e8d3b112218241d24dd98bf635a47e943a58016007446e83a5110534ee49c800b0032024c0a290ec97db14fc00c83532bd60c125d3c29723892e260538df492cb23e443f8019002602bc050800b0032024c69c49278a060d9422c84f5250524864b3853f0a761b0c3139626825323e40948967111624844ad90d1121e249c18d89650e125b3c47f4965a1a2243c4ac888b02165a5a493c12912ce2484b5d895a924304a449088f910ae222a490c12911f2259c47f888b28ae0cbc44548f9825223e4490833b12ce053449390771d4a256a493c00b003a006447f845f01c203b40498d3a91f324844b3887f0016007446e80ed124e2e2447c8ea512c923e600580191272024c752836117da23e46a34b8991ba2e2449f88bd0eba43bc88792f912c52e2635f88dd09fa002c00c80131272024c0388ba71712248a5d3c6bf09fa115425388bd0eba43bc3fa910f06fe4be4496492792ce248443f8ea50e6223744a4827711f2129c080916f0f6a5ac497c896a9243259c49089270016007400c88dd01da241c07080931a9d249e00c801301625a7a490c12912ce002c00e8013121e0cc44938ba7124209f4afc835312b223b407582e5062a037c455806f00c6331a5d3c12912ce43444ad887f0a7e14ec4a786230c122e9c6a6c00b0032024a5d3c12910fe253c216844f1bb124be0708d4c924f04a44b390d112b60cc443f800b0a7e006429d80912d924b0c493894f0c46503a493c49b0252259c43f935d124e109cb0d43a581da0384733428f8c262272094c96710fe0a3c1d280a32cf210ac497889b1d3604a44b5492faaa64afc74d889c91770c8c5da43a5874a004c00c80af0a1621fc1b083631176112c25f85b5079e016c051870908563cf474784a10a1e204c3ad80c291770d842158c251176028470d8df306c241fc285814b21a204a45f648bb8e120d8400580191d1e21ec1b480931b9d0e9643f842b0a160d841b1844f125e2e9c38488bb0142224443c8e8f23e609dc1d292cd113a21ec4068609097e0f2441593b89177142c2278013003202bc45d887e974f142c2278013003202bc43f842b0a7e14cc2fd8ba70d861c0c0518e1d1c3e577c4484e1f9ad22ed4935831b2ab135a62f1889a974f14cc29f85fb0a16113c0098019015e21fc21596f51f92387c0508890925f142c2278013003202bc43f842b21a222ec05088912472227245dc42b1c3d0a3e4b3887f0a86007400c80131176044c752828f066224bc6b486fd060602c40a08297091a2e9a6b4c42b12d6258c93086092b4524be45d8921066221fc2159261101645bc9fb88b304fe57e4b8188f692430cc40899618851f259c75288bb10fe10ac285836100160d8c00c8921123a41fc48380930942143c40488130f5e1d6caae8bf511fa12fc49785b5079e016c147492f923e21fc29f853b089e188c48986091bb124864b38ea510fe142c005853f003214ec0498921089e188c6b4842b125d35a60058019012610ac4b2860d1bb124864b3935506c241fc75288bb10fe10ac1b18d6912424b3440488130f5e1d6caae8bed097e16d41e7805b2e5d35a643f842b24c2201c6b4969aa6ab259c75288bb10fe4d544b556f592d648e44b156f384c258a2497c6131bb122ee45d850b089e21fc215800b0032024c6ed48bb90fe10ac7529261101645bc1b08363095a554c9fb91b3020a22ec497805b0b6e12fc1e7555388564984aa98806ad6b09f4afc56198a86007437e8fe123bd04a60538613065e04a2ad1d69b100d4b6e19092daa03f182480f470d8e1a4832a44c0a72b4547ee0708e6491f3037c8fd88f89c2f189ca44496786c2002c1b180191c2e5ad448a96f312ba09dc4b380932c3212ec6ab8d5905de073c0e883ce92cf5ad40a2891510fe385cb79895d04ee10b4005853f003214cc049961909765bd428b929b12ce17ec99056f586c2002c1b180131b3e0f2c1e481d300dd58660058019012621fc70b96f312ba10b4009892900e21134b0c56f38016006400993fd012624a4038953aad6b004c00c80b110fe385cb5a969f1126042c092877b0ed6) (q (ReplayFast.packedGroup 6 0x1ae44b38299051e253caf387a311551406280828f0e6358cc4ac45019e861402311c16b267d140685a893c816f18bc47c853f0c5e14ec3118225024621fc00c8013016e30d471040af8a86028429981290d9a02bc1b086ad17b6036411292bb10fd02be050822510fe140405793fd26da258a057c87f0252089428087310026048c00c80af0cfa527a398c36118da4ff49b6893e8a030894050812910fe0d84636850112ca444c491450186c231b4280960300160d84636801d01da0da40708e628a03580c33e8730884b109c53540a1844a042c2128501025221fc4938225021604a443f88e50016006404996690026089409180af084a21fc29f853b12b6028431686131a6d249e48788e58956407245fcd431a7e07f469e4425844a048c212887f0032004c0578e4f1e92028469c4501884a1c24112812310fe0cec28088bb0832393c7a588be917713d4454c1450a41140600c82250246004c05b887f0676048c2804425844a21fc45488e52cd210944a788bb122510961128123084a14fc0098019015e21fc29d80a11c2d2396212853f0a76188c112812310fe006400980b7186a2e22454c4250a7e14ec454862311ca04a443f95d109ea459433b8a7f1e862522472c4f522ca463433b8f529153109474346ef891649a2212c4251bde0892212c129044a1094255887f246e594440344258a7e14ecb3486230dfa0894377842512b613d439195d10cee444c4a446ef929e13d439195d10cee444c49f442590fe182411281230032004c0578e20851f029c9604225844a109414781290dde22a44878dd9127a0384005801d01da12cc7ae86bd020219dc341875d22de23b44fd87b5063a0b6c16b902f030a0a3449848a982520894212828f0dde376449e80e102261bf41988303051a594c4ad86bb096604043ae89fb27551bbe2128225051e04a447286ef11520a3a377c225084a04a435e89590dde478c47646ef85320894212828f025223944ac800b0026249c18b88c90dde0d3c00088ab00de018c9e146ef82520a3c112842511ca1b3429d8013125a09e413e81930ddd24b61128425051e04a4472833110fe006429d8013032602c40518dfb1c1a08ac701492790fe006400980b10146384a472c6bd12b2044c487831120ee256c19b8703063a46b43d889fb2cb91cc64a3892d2526143e210837f06d243a2212c28f022600640098731084a21fc094828f0a1e23940898927123a1af48f0918d120d1cc6058936e884b21fc094828f0a1e23944b58b9d0226249c8c6932f1a7612cc398831b20ee10925cec129051e25ac43f850f11ca14fc29d8623186a3b6a161cbdb058631b24fcc6570a4525ae147850f1243126c98f48e58936044c493813311ca4c54398c3610e6241dc69d8bdb18da1af4af147318016004c4b587310642258c9fe8071173a24b2472c1430226249c1b0891d10f71af4841890717b6578c636450f851e0064009850f066e02c4961450f851e044c493850902521b34a8c849f097612d4287887b23123fbc48e8907123e0c6c4fc487b8286247448388fd00ca40fa287c1290d9a0a3c2849519096a12ec28785190016004c038828f0226249c0948d3b0a861b3429986ad10fe0d8429f853b0c5a184c6918fd71f963f141cf89648a1f04a4366828f0a12546425a84bb093e044c493887f1fde0c6c2128113124e41dc69d442589fa251c35e892d12d61154309837f0f8a216cb4143a58fc2216c2124225851e08941d2441d8d7a1fd2112c41d025212ac28585090d9a21fc00c801306622394260842b0a1e202c8b780b12586248443d849b0cee08945f681291fd257b25f6c53b0a7e006400980b12586126c98f862d10fe10ac089850b0dfa112c1828fcb03da513461a48e58662006400980b12586123445488e5069e0cc4089841d0a1604a443f83610a7e006429d801301624b0c24d931f0c5a457c4fb84db17da31042258c351f9523966ec83310226107409486cd06c2006400980b1258612344b388e51c36457c4fb4e1b8016004c038850b06c200748e28c410896347470d907d056a11d270dc013001601c446788a691cb231426d91c518ba0aec23a48c593ee0b1423848a98662006400980b128dd10764908331022604a43668543003a107445488e50dfa477a454cdd9096e259a20ec9210cee04a4255887f06c222a425b847501b21074956850e915321fc20e89211fc6202c8b787f710121ebc33b81290016006470d88bd128e4dfc799909d1152162c02d80231812231404896ac9c3721fc1eb93389ad311846a7496786c2002c00e80eb2a3a11d2490d0b502510fe607092b8874b0a3c094887f074a0fe4490891f1bb23f8c40390ef0c26259a490c3a502520fe443f8d69102a37644b583d7083a24826ecc4f7253535a609486bb10fe205440390ef25b50fe61d28129095621fc1fc8d6912910fe6094887f1bb21aec1fc4dd98956241c6b4d27b296534ee4a4908312d5259e35d92fb0e660c9448e49659ea2248a497c14d28dd248640987bb100e1e5418891212d6208cc11883fc913b496c81e81009123016c061487b917a248a1d2c703066e044c09484ab10fe4c7c39d849b0c0e050404e933c851f04a4147888b10fe0e9444d84ab083a143c40587f724b619dc8ba80d90956107428788092036470444188070f2a) (ReplayFast.packedGroup 6 0x329c0cf819d1965329e65381a91b05364e6548d7d034236826c5cf6b1c7d361e0f98dc283eb361c0fa8da31b2607d610081f51b153ca61168f289d8315742b18ec0a7b3115cb4e53c7ab8e3aa29e1c26919994ee6077863ca76f00c45d1942f0dc94e7627b8476a7375c944fb50858b9a191c8425399a852170a9c9c015000e0242075c02f01d54e0e06884f0a6ff00c40bc5379800207829b7c0bf017234ca973c52d25cd4da693c84f3096a115c281906d00e2558c1dd8bdb26bb46e40689440a6ab0b04a1f45bfa1a20ccc2df88350d921cf2764c3331d911bbe3778838a67f01944b9410f821e3aca74bc4412c6e3f92744c4410c8937d60238d6d016137a66fa82471bd137d674b8e89047237d299ec113060941be3148edb27291836306962899df26044bd897f19de25da78cc0151e3122de30588b690d314e483745c185fe511c18243db948a178c525413f92f20cbc51f410f84fa09e41a4886929d60f6c99e968520522fc426e813b01f204fc08784db097a4a640b391c522064a448a896db0a6214e422185c0a67b0f6c8c68869268d4ce61978a4887b753ac434827907b62fc472fd0d105d90f6ea75834904fa09e443a8e5f28de5bf41958a45147e11047458ed5048a0f6a908c32912f122de9088be090d30d2413c8869116e2fc476448b7869221a413c8ec9065622dcb7e8e8b046e3a64982c2071acd21a61a48ec904f209f498282e10652397c432897d10d22b0ca4d90cf12e62f9424584970d923a2c11b82431d3237dc2ec8089204a46fc4fa95111f9243da982cec906520cac4bd8e5f148943ee38190c699231c0c64847d981c243ec45e47718ee21f64982811ea41f098418e920ea63345bc96b94a890a310e42f18851023d4c062c9843f0c854bae0778e0305914b3e0f693b1022e13c27cdc4911f35493e25f86c3249d4b3624885d522d14afe98e827f2e2a1baa95cc33106a94abe636919523054a862239298a53704048b788cca02b40542614dfb866e37ea949c04708124a4604480b09bdb32dc68e8df301723a7a65bcded017a02fc65b4ded999a02ec6f643d18c9e19441e84fdb8a9a069c7ed528380060dea5ccc52d173149ee76d96dea4d71a3433a4c2982b60bcc614524989ea453291cc4b9093904de24e804f026d214626784d110a20fba918cac3137147ce3559070a077129c81d42af8cfe0aba7e4cfc90b8947967bf8e13045a3d128e4c003263140f6a81903ca3730014975519380ca0322888c4b9222144ee1b180a11d1e187420b5111a21e1a7c3714c7389b6147a341c4a718e5038e07186831ca9443e2ad855913ed43b68259586a1d34b3c0a0443d887a205a843c00700e541d68f28716a087574c71c503f9d7e3d1281ed0650ace1aba722c5631c89325e2b1855f103130c60779378980f0eec9694ba1980e325c2308c8697232e440d281a317412e465c881a91861149e22b93408a4b07640f0804b80964a5a22cc45b08b24e6a0a9c5250a4e054a80ec22717b93fde27484e7060d3fa660f86eb0d653f5e0e594de9fa7115c22e95c09f9700cc5c54f8f8aee3e3a7e4c55b07953f1626b848527b93e460708ace8d0b1a1433f8a8a94a7296433e8a529f1f116c22c855727313e0e2e686269ebb00d40794f5388ae1174a954f51805a116422e807f2a61121e24284869b4707cc6df4d879b46361c0fd8d989e97416ca8189f69e8709eca7c81dc9e7710cc59a4edb8a5a14bc3124e8f802600640564e879fae3da411d8f4c9cdf128c8dc4e6388664da2711c4d9081d38866e98de107d2376a70fc0890159345e2198d169b5f562c19c4c1d9b6236bc6d942a995ea0da458542a385520a8c60e4daf87d236ba280c50115be54fc4d14e1d801e005405642a99f220aa270dc625212a421a70bc34d026a0512706c4f521b90bde17c82f69c07034c0764d9da54236726fdc11327250dce1b993632d2137be9be934a9a7f098413289129a7b01fc20496d09a771944a38494f80fe5902212c265129d0fe625083f8829f12c4212402b8056053a3c6c4a70f192e4e25a8b929a6f050c8c94bb98d8641d2152c2a51771348e25393f298d30f7c9ce4c4183aa596261fc4f52839248e1b28922986b31a4050408b89ca022a60fc0311cdd2fb61088c1e8f5b085c3d645dd811e17725cecc3f01410f66130825705150d7e1af83d89713583c7fb4a7f81423cea536c7032b4129ae13c948a92d71364ab0496589ea559a4b1c00329f5253e05193d892931aec89d493f88724b4249ec4392a0124c625993c6925b028c9574927822e410a491d5fb014123e627a946491cb13ccaa3487f8a5a14e436285a5276e1ad2427c4372c71133642784cf099a472408f484f87de29b43eb84d1109e1c5a43dd0bd21ea047c09084d101b2430a0b0c10b11c5009e2a6802725220582344c03b057e05e2280c43915bd0a3e7c18f8e844b1544344411182b6001400c8089022104a62a79300820726d44d6867d136502de2989248815f451424d90a6814321fc0948225051e04a411280a1015e042c05b8103123a1404b6789468a0312cc1b08bdb01b24e0a081c129044a028405780b706c221ecaba8224816f048c081890e815f21fc0948225014202bc08580b7051e25648ae895a816f21fc0948225014202bc05b83330a02042c36690cf0916))) (q (ReplayFast.packedGroup 6 0x2d4459b8447086601946ed96a91a39335e0328d672d52335a824c601012e559438f4be38d863b7c5f14fe1812e4bd41c94e358676180404b83932cce0c5c6df4a218c02025cb338de090bf008c9e2410982121bf4b34904902260cc4181830510be38d47f08a212a613f867f1880713f60cc437e811306060a34b348fe122f21afc9d551799fc6202c3fb84ad16e24fdc35e90b51e6628dc33b858b2b4538d6084885f20920cc437e8113060a0c0cb348b6714430cac6e680970106083c0498e352929217e084904906621bf40898303051a0c14b3491791fc6201c4fd90ef10be2db435f832b0e660b741178247109d217e7f1880b22de217ca9897032be9217e42f82e118f657e45108c0c90bf10dc7f1880713f6217c5b882650d7a3a5c16b824305b1113ea39844ea2f3042482483310dfa044c181828d2cd22d845b386bf065641548bc885aa0930424b349049028e359c04b96412a1e0c6c94584ad1fc644ac405897722de486a945c9cd16ce5bec5175049a5163f8c40390ef20960424b34935320aa41229a9d5e316d94a2e5b089cd02160424b348b6722bb1afc9455009a1de465a084d00902122d943c88ad2821313e408494eb201203bc8ae921926a5457656680df062a39728aac5e308721332804d155021212b47f18807101627ec877915d22de1fdc19895a1201145768aa8fe3101212b40848331077a457486894f92d6a4fb2a7cd15d21a245547f18809077a202c8b784ad27da53e490595c0a9f312b413c920b16da0994ae352bd86761804b3383932c3d45768aa8fe310120ef4256810909f253ac9f693f722ba482c5b8515d9fc6202c8b787f7095a3ccc84e858b00b6482c6048a36a2ab04241988b6522aa43445b3832b0de21afc952885910ba43d4415943b150e5ad45b0860b2bc145565b18b6522aa2d9c19586f125ba216c8bb9319107e59e28aad4f9021304248aa8fe3100e412c8ae9219209348d44ea498b89d613b418143bda1ea42f447184d1287504268aa8fe3100e412c8688109246a57ea084c4f922aa434482487030666141c7f1880b22de1fdc40490bd100e412c43a915d077a579c867949b2a5a124430e892701420f8c64884f10212238c91a89d112ee262c799909d04fa05dc95e515d9fc6201c8259586877b45543958fe3100e412c1de5155939a2d94085915d16ce43445b186bd22aa008cb4e515596ca042c8ae8b6721a240ec8aa8acd2d362d8ab6dc4d909d61c8a85dd0bb2435092611882490c815b4637286c10d695b2659b885716695afe42b8b6cad235a445b556b7a1ce2b3ab56c5770dd55a763d18a2ead370ca4b2c9234ad2f4f04992569196de2b0c59a5231a4622742b42cf7f069a3eaab3cc023145d596698c8778ac8309f41ab56398c16273a9acd3590f7158de2ae85670dd158ceabb8aceac370c2c1888ad2ac332c1cb2a8b0cac1f3decb01cc2d1de957ee4e989d113e62672afad655159d57b637892a50e5a09141198f34abd7097472352f5862e370a824cfe32092037c405916f101242f408595f522922dba824c9d325ea4122af1d2c7139d298638181130a161ce40a68a60abbf274c7f98b0aabaf370c8d2cd6d234950c635e9430ab97238c26895feab8f008c7f1880b22de12b408287411eda016c59b83170b76302454755c1a1a25c0451b500996e643447728dfb16de0a3435e8f33213a40242c5805b146a3024b1a55a3804609fc9c555a1907e41541958a3516d6008c13f93192bf22dba1ded2352b423f8c40587f70a16273c4ea90d10e0627447b88f3312ee162c0118e071316051c1de55a186360ccc89589d4ab0f48d44e9556786563eaaab0c2d7051a37eaaacc31d05ad554e24992c2aa8f3f8c403904b246a26b2a9fd055160d2a3654687b0aa730c747cf55318f222b52a8ed01713394d4e5b98ad5062a037c9a99702aa3345a424e5501a4262da2a7dc60b00f53b261948ec8a9f313e4a75492192424512a75c7031f354afe2db92bea9af19dc8664f9b8226142419b931f1f364012896c6770b162ee2826d12d22193d2e4ea8c83887e027c6418e91a09a4b126decf4b1d2135d66ee8d75040636f2a59c2210432567ca6b54a98c5235daa53c5dd05ed3d2e82d88c49d233a447a594ad2b911e7e032879f0191527e28482972c1219ccb5b4f55a2a2392279ccab3155648645584a53806e537a342c68514a53c5e0cd8f389dfb344c78f81a71f6d3bc686087209b4f1bf47aa4d799af2369c0fe8dc09ce3575c738442f940e10bc50041f19de23bf40fb81f09dfb3bf478b52518a625bda0e0c1c108e517ce2f9907f22d200f49289092a70f52c4a17872099e733ec0fb8cf29f33122424585889ebf08a471e4f5b8dfa0c1a6c3cd871b513d563918f0189ba0c1a6c3cd871b29070678a8f0103823ddc0cb8f409e034e1c6854efd9de207cc77e41f19eb607c47bc4ef5a94e3bd4a9c8f7e9deb3e640f98f029ddb0d8c1b2840f01413bae7768f551dd607cc1008ef49dd73c040fd8eea9eab3bb47af82031ea9522e6d58d97040236caa23c293268d484690893eea8830a444105439881e507697293b108214fe617093f8a81f507c0be53f39b6e366c0fe8d6ea7df28bca2b8978a7bb12ccad84f6b8cc215dc3324da389ee1be434987229b4313dc6234d838012006c0769438994f) (q (ReplayFast.packedGroup 6 0x215458547e38c2610843f148558de21aec259832b268a42ec42a885b0fee45bc8bb86d12896120cb1582d70cf60a940c48b2f9d721e62545ce4f2b4e2a2a519c321153d259603183472d2603023f1c7e325f520965b189d1243e2dc240dc337125d01f640d8a3316d212cc03e8825165e2db435d86fd064209845f99037153e2d2c2c5896516612cbe597807d16462092597c81b14662da403e8825165e273a5c4c14527092cbe08587090d7a3fac18f95772afa1de412a87a3159e09443fb916f22ee1c7c5189317213a0b6c0b58eaa9467209440d807d14662cbc89f87b121de41545918b70965f28cc40d95a913a128ce40d807d0e1212cc35e8a3296471bf427a8f9a946744fc131831d0f621ed4a92903513f61fdc8b782d7262e120c15286690b1e47b246fc21903d62e22412c81b104a2da45b08fe3100e412c4fd86bd1fe6273c99b8b6d10a337ec1469558904b206c4128e8d16c5209640d8109029a09dc561843924464fd4b608b2f139a2d9c08980af228a0cdc09e848d093251c4b2b8d5e9037206c0848b07161201f45618aed021213d4ab18af90c1b0994306481b82122c2435e8b07160a10d421d850d24de2bb402d858b029a206cb0c83371dca02bc8a2892f091a03e4a3890f72521206e08495468f974154586407d80fa1f2c5b783dd16d11f2e03e87cb16d60c4435e957520ee273c5b6831d104a46b23e5c07d0f96206c35e93f5227e0c745b988258f6227ecab0481bab52274a3e5c07d07bb0c44aaf87b3217a214203ec10912022c245838b0b0d7a01f45828fe3216a10d48ba843b101219ec33c926f01ba1ebc2c695dc80fb04245858b0700fa2c340f2c60b104901f60848b090d7a2c2c5838907120601f453b94e323c62bb450a8aa90bc6109421c84cd15f20c5c6fd8ee505160a4c14881eb03d24e3a03ec10916121af42598b0b160e241448089ad02160ca491a91530eee1de406e80db0fee45bc8bb910124b63ccc84e82db05ae2bb433d86790b16163402d8187054a4e7c3cb879915f21d1440d80a707ba079403e43a5887e0e943e584b300ca47622efc3df0bbd0eae24083aa9063005404941a98352468a3c5c9cf2caa2752387c5b702d6517223eced9042a359a1e9cc67043508c62f3805c82130424418823102260cc40a1969f02764cbc24680f90a46111c1ab88df2ae209fc3c58ca28463042441882312002393c04b83d304fe48c21e9ce4f0e121c7c80083d300463f821e9c78b00ee095c654423190620424118932f07a609fc13e8e3487a720c40848231265e466c66b935284630424418823106960d341e9844708fa12ec44f836b070a136420893c11d7e491ca6685b917be4d040ec447d821220c41e9844704620d34199847d0e1e5aa4b4b92bc940b3344467470f9a3a10cc9a9447d80ca4d4a1e9c231069a0d2c1998109106234047a5847d09764f2c224870f11c216e41e986651f9617bc4dcc3c9070e18b2387c977140a5a6c51943d38b724d841e981de88fb08c41a6833302121c3c059930508fa019428189b92d524af46d48bd91a72145c11394a71b2926e62818d031756347465f82270a2e529c67b447d96462cd44dc86f1021611f2680c70f04ba5b8cb7d89c2940b2fc44bb8a35245a2812118cf3b021220c411884471a0212ec44f838509b2059c20881e9278254449234d019062042442f878b00ee111cac583f522f2345468e8433065e26e2118c87504fa028497a8231113e112426d8167251630b40f58d010cc23dac31642318166217c13e878b00ee32fc68182311a294c16210843316454bd6059885f04fa48c422492bd9b5234e405e8ddaa51717d42d58664a4631e2c9f24f3b821220c419d809707263cec7a54fe184ae365a79dc44710be3f843c58077195a32c418b8f3a9fc3111c44f836b070a50740b34f4b8166025c19d8d391fc2027c4e94e35812e1e2c9454d638566086a668c0032d4d1c3e5b989d516a2042c210847d2afe1c3c7684831821220c4674833102865a7c7f780f91c6a2db46b1832b1aba44a47628cd12aa201945984827904e190271ac8310212050c1988fef091a34dc9188f4a9ac738d431488df1ac548c628f914986ae412698281669e97180404b90492cce3582768c3d72ca25cd2418c109106213d437e87230cee59a476889cf16da4bb4197883b233e037c567925b2a013b4608488310dfa13d439285e12cd210e451089d52c7209944968641138620bcab18759232626e271ad2f50c26182c5a5483190622dac4e7810b013e4b143bb8779217a0ef48b791491e964af255bc4430a4520c621c88311d22274a418c439156e20c408485e3144226e421282651386110c6af8ed129863a7a55bcab716d628844e94ab7956e273c71a810b013e4b143bb8779217a45bc8a48f4b959e5afc868833316d252148788a30956f10e42f184cd062a38d455b8a2113aa58e4412c26517c253b44124e91813e3a44a2c4ab7a1a20ccc51089d1133a5214a71897694430ca455b483180ca10cc5108f4b1062320c4e948318866019451088311e97273c5b692ed013e1d44061483180ca10cc7a58c832c7209945f08831019128861c890d10666433cb4886b9144248c44e78b692d6e472ca428a30a4630e446419230a6a75b244dc52f5a8a62db272fc0231cbd4a2e03b8ca2a2f3) (ReplayFast.packedGroup 6 0x4447388eb128741dc68a857589fe129c22a91c7117a1afc1908b630eba1d7c8b787f506b615444fd90ef203658ac0aa857505ad23ae5f98d5291cf038425e84490b6a1b8c24b96890792016c1b38b4d01f91c362da84bf17bd0c3609090bd0f6640ba066d23f061a00440f389430e1a1c24385830b11d6239c066470b894e1c2a386c70d03cd250e3868bab06160c3c52e8a89238d1c3619d92b30d3a2934083830f175513e60708e5c861b2554008830d1a2a13e447a88f11d7113e683b830d861a2dfc3c88ae8861b0c4418689430e190c3656e84f906192556008829912aa2fcc5454955a0ee48fc4ab895501992536187831100b9079e0f3894d04c24dac72347fb8ff643e2723c0e108be03bc27a833b1c8e0a1c62382151a9d253691f87190022079c4a68eba819b0c9435f88bd238e1d743af916f16c627ec877901b0aa258ac16b8189019925364a5894d0e123ae275dd23f16f101ee30586bf20aa01ec43089790f763212680c6bf00f520c6ace80351061338682a90ad2abd15d62ba80cc97cf0c8419e483386160c3c52a47c799c21dda3a6c6fd0d820a4c935468789ce13a48f345cba9da1d42269c16b17ce3e1416341e7802211545f98719170a25844af84ff1a01033633484a709fe11543e386870dea20cc39a874d0b96079c06684d29d7313fc22a8d01894e1afc45e875d0fea0c844fd962b0aea471c16b86690ebe406c8778d151a02443275bc7b109a24612755d54311792f2665f81208fdb2f243f68d229c6b018c90496b0906f1b9c41b86ea9b0305640ab81d68fbb1f7423340b58d7e13fc05a937a9aa743645a34d1581ca3c72680c6f50f8d2a2e91f8b7e8e1b2a2c91f832115b91c2e190870c89f313e438591c699ef0dfc20d879524ed335e39c831b2619211e2518846997f0c3c188871e990b0c748f546958d2a3252633c52d0b5a51725b4cd9b1b4a09146be401180222da422f80ef06760bac07a4b6f8c0e20925b4cb6916de038425380112d9e471c080867722de0c748b387b513ca0c44130833c96df319c0088b692b1629fc303833701421c0c089967716de2fccb798b5a98cf2da45918c6696974c7c5a58a7e98cf0384253801117e64a6c5c04bf386222eae07084a716e30c743b04a6184f629825b7c703261d2da65988011063a117c81d80e128aa48fc4ec4b63917a2d3686d878c96971b248124b339c563adc2308eba96630cec4804825904a429a597d2690be227d2568c9f5214d29fe19b900494074c7c412c33709364b0a184c33702260c22411c96f140618f62108ed089df00b46a98092884713bc61943b58436294c10e401b8436548410e4011876a108c008833b097a4504b0240119046028425e86c306763a6c381931f0c2a186491484d709ba0044619914280231b0c98f8823014212f42838bb9192a4314008801b01f629fa211c42308be03bc361833b263e052431e442388461b0c98a831b28ad108e21183b48ff30d9489d44238d863a6c98f861d0c2a18640508a9f104a0c444ed89c9112e450c3fc924f084626fa54fce9b0c3a028438186c30d3a484c89e84dd186629b2545c4a70e1b03843b0463f8a721c3219fc2630c7e0cfa4e8c6ff2691250e07290e4876b250c19d8ea5028a40a426e84db09ae4a64070845f1c5a4d2425e86c30a0e03bca2f9435093a1604202838f204a0ed418382b50dd5250e75289428e1b14f431343d9863a0c44aaf95b907b113e618880e1094e04048e3875f217a43d43868716881713e42054943ad9e1c6491f89d692830c2c18889a491c70c2c1888ada8e33129c070929a8c7f178c3d987b721ea20ac38c912d0c7d209625380e12d760c6c3b0c76102010f6613185e320e9029e03e80a707b2238c4e888250646250c4a0912b16c642ccabb831115a21ca45b7482591c6029c1ec89d11fe61ddc85e810b00fa2dc4412969915162dba530c5f50b5a1992481c7091c9e1c7a1ecc903066e1c0c471810900fa029c1ec8b63128625047f1880b22de5c0c9228ad106224c3c5b7490391c6042403e80a707b22d8ca858b7087b30f645b883372b1640144818b4c87b341dc5b78e4f20020f645198b329207181cb7948e380fa029c42ac62f02570984259831d0d7a2a7c1a2920f206a1ec43da89fb0fee45bc16d93170202486c0c4854b165e0a92053c07d02122c2442a89ad0256029caa38b04814f042408584b3120e240cac58af92c9e029c19486bd0eee1de43d191531ffe42f43fb9177142a036406f805b05b60b5c5548183051a298414588e30e522c2a530c27b02d6076c64282cc825704244d684b3120e240c58686bb065e4d0c89c8b050ef21dfc281916f10c24a9c58586fd1c9e13d4800922915da12145308aa922ce1c9409585ed15f24b3ca9784ed0d2a1ef42238fc294c3037c2414901829a248242ac855021224045828905866e2982480c85502122c24483890300fa562c57c8337124240146488607014653ac27e96290a2e2bb4128928b07b113f627e84b32896109c1bf875d0f2a360420e485582122c244828901161a215458289499fc6202c8b787f7100e43bc4fd86bb09660cac85a97031e66120c96e82d7129219a42a580db0dea14aa42ac109161201f442a90011c9e2bb40328b310eaa45bca254b31851610ccb61485582122c34584807d0c5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47e403b8e3710ca29b259ac6a31506221c44586c3165629b2596d24513992cae25c869f0b521b8a56ac41b25a9209e913831f104e48b44aa4acfa2b22b063c889a68f6f0c443db4a8d877a2022541cd5313b928de30e8e9a90cb055cadd88648fe71fcc9304a2f85fe5064182495590ae2b72413d57715b51df6131877c87b3275c4ed83d9133d1edea8589e88f3f0b8c759426d827209b491392811d1a2782136c26d021655d4ac28b7684db09b409c833b0292276c1888b8d0972115c3cf82e312f253d40c28e848f3f276c1888eac8e6b1e444ce43dd939a55dc566426d802204e41364395a2862932136c33b02923af4188826c861b10d48978ff284db274c9138b648273004409c83952c46326c20c84f50e123a949b583dd1c9e227c223871f04da1cd43cf83250e3e32fc06f830c8f3f5b8c56043dd8dfa106427a83dd064a1e7c1858725159e09842f086bf0c16209a3cfcf8519c22b3a1eec0ef09ea1c245b68ad507ba09dc18580df188e390410a8d428e6b2b5459b80df0f3d0f7638f826d08322db456a80df0f3e2f2459b876f2ac61f5caa08b50872b004409c87b709e60e541ee8955145e4b2c44f8447146e0c2c19086bf01be09845f387b50e6a45bc30991b3165528deb728ac8945f255413086bf06423e541a28a8d15c1259621c930692ab0984351918301b20c84826834509a24cac3d9492fac8e3fe23dbc3950f6e41dc190892f2c362b4c06f81210ed21db485e879522de1ecc80b919901fa0cf423c8b3500b602e4aab85b5273e2d3a497c3950f6e41dc75284bd125e2cd49e58449113e16d417184d912aa1a849ca96e5169d24be219806523661d8c3ab972e8f6f3fac1ca43dda0ee0e52158c67700560ac21cac3950f6e13cc75283dd113e24bc5748b470616037cb78492f89e64b2c223889f125e036406f8bdb157e2b2c1b38964925f13cc96584470832227c188892f157e2cb42668a67024217a433b876d0ede42f43ce87d70f660ac4aae91f5005524be18896f087bb3a941ee8b8515d209dc18580df2e7e0d1a1eecea5062228bc06f892f07ba04843b4876d217a1e548b787b301fa0404b5891f500b602e423c8a452aae16ec9cf8b58945f4554571492f86220f74b788b408f6f13cc75286a3230631b406c83670f6e4b2c44f8a4d088e09844978b4716be259603284b10f9124be1888e350b2e12c451447b79d4a1a8c6368367230603643db8b8508724c1c3d9913e8f6f1a8c8c180d906220f7409090bd0f6647d452282e31f390e567528b73072a2b5407780df15060f745b68e650892353c59b96a927bd0e5675283111f3a0b8c51b806304e247d44b287b50f6e02748b787572366032459b842120162d4209cc13900220e54b11833b029a542c497830b061e3c74566492f84c20c8435f833d0f6227ec877883f274628bc5b0967d01de2b3406f8e2a872b004409c950b1da20e544718f4a872b0c8435f86a3125e0c44130920f068a413414687b10f6613444fd90bd023620fc06c8395147924be1908811a1fa0984268922a8e2b3f8c808971b0a1a202406c84d106ce43d4acc87148a1b3f8cb8d8809099e1ebc7f3413980222044b118011102224bc18583111d4a2ba43518b7f067605343a08b47086e4fdc2868a4b00b63e6c2dd82e31f0204e47628d5896af014c2069290925f00448179245125d2cf625c8fe32022202406c90bd0f5e43d408f84cf09a23f9c1b384750cee1a8c38a80df15d124be752881116fe3a9425c892f013a098418e83430f6e1d5c90180c501822d5c219805b2e0a2cf2497c33b125e0c6c130922b068613443d987b9217a1ebc87a81210e2a036433b847520e20d9c26c955d0ee22d5c2198a5f167940be008881109723a948178fe32022202406c90bd0f5e43d408f84cf09a23f9c1b384750cee1c548ff8b84a05f2de48aa8b7e8fa718a405187d2a02b0dbc23a4811a02a52fc4088b66a02b40541888ea516e54056752924516cd3fae83b8b6b1fc34154856913e811f37640474f9b89363c4239ac7b10f6643bc85e920d0e693e1606f8f0a9e971afc190907721fe036406f918715b53cee1b383f09e3b0c8435f8a8725662d8489f90ad25113b461909077228e2d92755c4572b3e4182547d18701b245d2047c6fd022630cc04748119fc6202c8b7970315aa3a349228b6d061e4acc547408f8a1213dc08984570dfa13c48c3907f007a1a6c25c874d0c56039c849905f2b3e45a42a388110b46007c374808f056a3d6a475c5b705c623ac37443d981be0f6268ac41101412eae1b6847492871bec8c3869b0972115c0de95d3019e44748b494290dc51fce88f91d08e330c2c1888ae88023250c008457581b20482066c4330fe500462ba80cd00222eac1888cbf170e393c38c8b828e170c7475545759a2a03342ba80110e160c2c75dd50b15cd3456066857515b2004468a8b7c9d7313748be45759d721c2c18882990ae91c2e3858eb98022033491f8b7c8f8f042c3e38ff29d6f45a4a3d4e478d8a1b048514d53a0ee276a5f9c32124563adc1a148eb8d8a1c3e13d870e83cf061451f40cd83ce0334475845f26d603bc7278097169b03846a74a8b8b6a2f7a544d015024125562da91f912a9255e2238d1c92ab1b8c24b9689079200cc7e5837b299a196c2978a5f0c5923ae8a081e7019a) (ReplayFast.packedGroup 6 0x440958011096a13cc1a1c8e91199029693894208023004403080a5014d0cfe355836d18d9032e04f80a3138d029620080cb0ee20294800956924f2106419f8574814b1dc420086fd019613cc22b850304c20c741a1830b07ba1aa48eb8c6d0bc20d9c052811309e20f543ed43dd80c22b7c7f08ae686870c74130840101960d0c3d990bd02420364ada83dd0ee2032c27984b500c2177c5c14401814a032c279840106221d4c0308b8701960984b728a3316b6558c5a14401814a032c2798061080209845f994eb170d100618e80cb068209842004771814a032c3a9c4f329d51d3608992d88e6b443c2de45f3a1aa5b322efc4392abe1ecc3dc90bd0ee24ca4090457584c201845ae96111689100691587b309a242f487a85752185029605280ca87bb01847858ce101be2b7a19fc0cb00c255a419f80d92b6a5b9406f8ac6867f0f7419f80ca87bb032c25a84f50a361064ab4900100c20984b728b2900ca1d4a19fce4f197d0cf63099588864f185c0f585de863f044c38183372cee3764ae642d387ae2b52127c2271ec1054e64c80a68197054c030824f01960b4c90f916113450b4e065824f02a6018456c89d90616042c19390b084e71bf48eb40cb849e542c12781530022018405380cb13b2042c19391390eee42f4b4c8b7b09ee1aa431585f72b4e2a4a127c153049e01844f3922716f9054e0a98509049e032c08982731fc6202c8b782d32e06018475d42d38dfa004403080a709ee115c354862b0bda17dc967830506364484187950b154109ce0088061014e13dc12780cb16fa3e541908ad90d5218ac2fb8a93061e20420a9c24f02a601845be907716f509b6b2f86571739093e12780cb16621fe418e912100220184053830b062209b464c88ef1b9509b689589e4849f018412789d90022029c859806112a2254c06583111b962dea127c06112a2254c00880a701960cdcae68b7b06220cdc18e8faa8197093c0658fe310261eec403904b00c23fcc89f89de849f032c0308b752b522762065c06106760534adb8b3101960184008807d1932054a0d5c3372a71054e030950b25022e1a09ccff123ad041e38183370226142422b84f70d5218ac2788ee5276208241078d9a81970044030807d16fa41dc7ca8b7b19322b6203dc6c316561a3c0d54061802204e403d8061020e1cac19d84bd2452137426d96eb126e0c94065833902a619dc41695870d7e1de40d6d1772cb9054e08590b30622586c52686bf0f4628d2083c33b097a48a426e84db126e5bac08381530622586c6198b73128e1a8434881aba2663a6a083c153097a0cec91484dd09b624dcb75831118662dcc4a3810682a742cc19d84bd2452136cb758937110622044e989d506221b0cac593490e72270c30386150c320c6c1eb81072286267406f91b70f661d7c3ef87a1067a54749038479045a1002083c6c30dc616a45369604819741dc4e9406180c201ec09c80a586765baa030c13900f61fec03d81390022041c05280612af1029685983111fd62dca030c10b097a140c19d86c325c25af4859830f06222dacaef89452c4e1de43bd86070f1245bc8bb878f04c6018434886a126fa4db45a7406185322ee4125858b05c628d43d1818508f6093412782d3035a06ac08080a5019601840a942678d8612f476f8e0c820f01ec09c8011139e274c188907713aa1b0cb5d96270636181c19f407b84da01ec083907f06c212e434d91f909ee46448c38c992ba617cc37e91d2820f09b403d81390022041c13392270e69099e1ee810786764accb3e8107153e1f1c187897704ce2fcc4ea407b827209b4008807b04e60c348c3907f007a1a6c25c84f7037e034437e833b13890c3634d84f7247909ce03d827307ba0c344ea8321063d09ce03d9259063609cc18f830d861a58ca18fc9cf133a10d43f9427380f6496418d8acd16c22734185810b0ef901ee03d8a8f00f609cc913878a84e71bdc8d8833b0292496418d807b0f3e44ac4e78977086a4d64912407b8e1223fc13987b700f60c7c3a6810b2a6a42ba3a6c07b05c60c7c19d814906723aba03dd18701d2036483f84f709721a744eb888713ba3c2c187898d0e9a18ac7f890930d8a168c37482e300f51ede1398b61139a50345b342738dee46c437b934b0d861c2447f869d16c2273449d810b1fe6412c3d88273061e1c8454385f90e9a4df466b8b4884e70cec0a4925906360cf413993ef05c63ab21ecc6c31d362194927426d802204e413683d90f6e209c60a96ba8f6f238c85943d98f6e0f6419d814b124a250419d8acf0972141c3618e9b2c0a4b84595861d0d1e02cc8998df7014621f2492c4b906762a0c443888b0d863a6cb02886596565b9a3dbd61b216626743c889cc87b30f6418583111282238c1868ae087b342cc1ec917523fe037c4d0426d827200441368b2d10ca1cac3db8ed109721a8c0858327024e1de48bb872b06761afc16b828d233e0364ac990708f6f1edc5414865965a0c4419d814b10ca2cd4492922716fd249635184b906222e343618925249e4b845958a6d0e8224aa59ac10b06222d9421b955a90cb27a443289d2965b42cc596872b22b22a0a596d0b31659249635184b9171a1b0c92792e1165629b44928ffd1fe52cb619d814b165a2cd459e88658d4612e422b8b8d0d86493c9708b2b1e22)) (q (ReplayFast.packedGroup 6 0x50c263831fa772042218ec6bb1f810ac61a082b100222c540088aab1626037c09090090ed10c3e06781bc85630ac40088ab122aa2ab41878aa901c21fb4544867711ce2a92187c01109e6227c4728aa485630ac4077946885630c3c22f80df002204843b6876f0f3a45bc3eb919901fa2bd402d8063143a16ec9cf8b01084255741588a66861f0c3c43d8859232d0c3e0088b21061e510c586430f80222c8400880df061e455458d430f89e6004444f887b15ee1d7c8cc430b9cba4c6c68942a58cfe037c951875f0905098e0708e5484bf2ab4474885b20a90956378832b25ba06ae474885a830f1db442d96c48293037c33f91248257097cb18410d8c26108405191bc820f178c58740f5a2e6344a06ecc31021101862f18b16802354a409580f5020e052400887fb100e202c40989fb22de1eec06e810d061e0c7489f8061131d0436922801081bb06ac008c12b020e0044259836d131a2214444830f04aa1af418e91ad0ec224943d887b313f642f40c382d701ba036c18782a50f2e1d14086811e829304ac0838149063a4484187950b13290526095833b06720db40a48107131a098c1878eb480c31bdc00884b300c21af445e810105ae029c06c828d09ee11ac35482d5273a46441b08377001239c2095c12b02261fec5c681ab101645bc40389fb00221af418541ab820e2534922412b81ea04ac08396ec8257044c095830f04aa0d1c0958255053206aa185c6fd020e018445e831d014e0b5c9ec828d27620c1a0d5c0110d7a0044259830f0b2e1ed48b788bd0fee3fb498b854b0f6227ec3d9831d05ae0a9433487990dda0ef4345412b80220db435e8b8d020e018454b832520ee4fd449b805d014e1bf49ec93b11eb60a3416b89fb22ee1ec41c140f580c203d409581ab06da0cec2a641ab8ff6201c4fd80111bf60a34190412b81ea1e44008806106760bac35e885081eb04ac185836d002203d40d5899f235a0c74a9240f580c20cec17580a701de03d20d5c1ab0616041c008836d063e54dc6fd8347051a1ec44fd83218d7a5562095c12b0617041c1b6883284c70c8c19289dc84b705ac13d81da820f0c2c190825b06161c6418e80110d7a21f41b68061020e029cb6788bd0e161d7413189fb2ac2275a083c87d04c213dc18e801106da041c911834513ae1ed41a187f7096e55544dd487d8dee0184a2691b110ab19dc8e380a68e330c2c190825b0616004435e831d00220db403087191932029c45e870b0eba098c4e78b788e332154008430b86160db4030833b120215360a48950861700442a6830b0d7a018419d82eb04b61c64428c0110ff6202c3fb93170b16204c3dd916f100e27eca85831d213a321443e82db00b6283c12893d68e33004418586bd09660db40308add064a4fd449b8ad7014e13dc4e1867724b624ec4e7883a8a9b018419d834185d63e72095c01106da46b418e87b12a4a43bc56e905502550c460b78c6684b7096c1888321863a1fec405916f0022427402d84b30fee468c2c586bd100e27ec030833b10fa0b6c98c825103063414177425b8622096c3fd880713f6412c00886bd1fe6491442889408623096c008836d06760c84188885516ee2404131922313b50c8612d81ab00220184190816b0d7a12cc8d6831d0f620d043b089fb26b50c8619d82ef235a0c7498c87b483570db447180110966018485981ab01be2dc20d5c33b05d606ac4cf425b8022096c4ce87190d7a05ac19080110ff6202c3fb8fed0cee201c4fd917501b20c748d582cc8643004418886bd061606541b681ef16fe0c949fa8b77126e09ec2a689cf0f6220ec3ae8321262e427442d858b00b645dca1349cf93f643bc16d822f2d051536259904d127640dc78186f30a9a154c5d2868a939b3eec81f8e12933b0db419d96aa84b7018419d836d00220bbc4e683110e32096c3fd880b00220c7498c425b96fe28f412d899c8e330db438c950b11c5273619d8061138f0bbc7ce49c588c201f24e1c5f70c55267619283450f6243bc95389fb107e28f24bbd09304411b5e21f86d692d71bc4aff4187830e0b6a4a8c33b2b6d251e22388ba928b311c43a8ff0918702dc461493b8d7a40d23eec4a50cfa1f7249bc011117a1d748b790ef0f6a0c821b6c36d04c21c2a492c6bd124924ae224927c924b47f4368436d86da018405348ffa6262f6a477d4050609239644e88cd2a75164625a859086830d048198fec919b4c6c5c9489d896a13cc95b809323722392441ca7502f108961309674805300a411247718ee259c23c4c4ed0f1122067768c9288471bf42114637834218da43ec9ed00210c263818308804b00947ed48658e0a3162416c6c124d5209e15d94c090231114634408b89be022a3fdc8150021018636680608fe7186430a861d0142151a3edd34b0c2a1864b1780a1218114ae240852a870312cc1c047c7896622723dcc2df1c0d1ede22f8eca8f4f1a6c78247a185be29aa3cfc0891e0d1e2e362922e8f1313944b5441d896610720afc05b02bd1df620d93748ee31b347be474f8006062a2efcd271aae02e4651457589e612d4110821b0106563a1cdcfdf2b1d0e0e42d8321a21a132435d83210e660d1427f84b323d64b6c308822f2c561e9c4fd908f0e9e20ec84e8043262e3fb41cd854b0705100606c95f287bb384c1168f7e86db) (q (ReplayFast.packedGroup 6 0x1ff4709859b1d8a592a592cf7f164a2cd46898b370c9a3ed47dc857716512cde7dc8f7f165611cc33083c500e708b47098073239e00c41104b35845e3eec3268b31817e3ed2596c20b11c52cae0f781ff1b862efc78f4b259efe3ee40cb819d1e3e344c7ce80310aba2c947b58fb5165338bc3ee4b25990231fc1e285c3188239cca14422384463cba56ac03129592b3e0338af48ff71fec6e14acd869e0a22563d25f09392ade83286a9268129d69d88629212a4b9453a4a8982f605e4297941e8ff72a243fd820705092a8e0088a189277004458747fb95123d147b087fb12752a265448a9f840e025a547c34905c2477a544d67f0ca23ee47a28f611f6a0fa411c8fb11d8a384a543c55d20d12a0e49b949a94eb160420849a7934e40c2536d1a92d410e7e1cf8a6c8fe71a443f94a6d9f5e0e8c686439f873a0e7c6884a6b89165a2a533c18b031a003460c4a3588ae48e2519c5d925f927b625a8dbc93ab532c973862c93a702ec70249cf82ae45a475b9143056619d24e6c68f213d272629c968e9387141c0eb88cf1dfe41aa4decaa30dd520d62ae8834937721fc37249a78a125b2a4ced2a90281266630e80a10c3218544fa8c291921088e4cc8dff044637f24ccc2271e5125462bb855d0b8525064a08d0f017a32f238cc71903c11cde24884e70e6d0ee69a083b924f1253665680b91a5d250e63e8c7508c230124a0c0bf0172384249dc2371f5524de2ec8924848f091c70992b52cfd24ce6228e12924b081c9e948ef84164262039c04700e506ee1e281ba91cf04d4a8948e5a526153a402c8051c25238e1118f60910b22147b04889842e025a43ed341236249c2428c215012d15be1dc905a8a9f08b470941bb8c9a21420cac0970422081c7b082510a16344c21b8fb5032a06ec709823d1d7a5a140a641bb812e07bc1088f1f02521e1c3fe854f040e3d847628d3b1f623eec43e823b08a63d141c881bb0ade3eda443c38320ce1d863b08f7e910b088c7a243c38c924cca04acf7f005a55bc7b083831efe00dc03f809504163d841118f451a7a1d820cacf1f1a2631fc64081951dfa066432c8f451f3a0f0ca7a456f8c6215ba43ec62f0cb219447db8fbb074215ba43dc56304263182429c20525c921462bb81cd21e521262b092e290671d847b047fba0f23e723f6cfb50fbb0fa47d847d784ca26c23ddc40920491ece1238fba8f6313d4a50479d89762ada3ccc41f08622c923cbc063267d1dce04f80a3135503d60cf8197033a3edc07a8f1e8ee3385c709476f8446089c11489cc820f041c58947458bc626d2118c74504622dda3b0c2291f751d162f485e315211cb690d80ff2332287c02d929f15ed0a1e0f7828681bb165c06e4719805a4cc238bc19d1dd113e60f784f88e1714c4b6b46ed865e3732349d6851d791a2e37e833125be4624881848d0d2606f2341c32f175e522233fc6011ced179e2f385e91631165e0f791048a9b0da455244f99cee35acacf905688d71dbc3ab948081bb0374085809f214911a68c38aa88737099412e8a38868f3e74a518faa86870cb47fd42d188ae0e6a12fc85700b9061e07284c281bb061c12f834701ba267c28488ed068613dc7ce92ff20fe1a6c6c289430e4503760c3825f068e11ac4c689dd1116221c06f86bf0dfa320406e8c7f1cba368c7ce84f72c464724a1a8fdd05da5194623916513b23e5c13c89d71fe219dc2348f7f212e496ca148f4510763edc16895ae88d7061c12f80df0dfa0cc4089830301ba39746d18fdc8707089c70943778dfa51d21a3c50309ea0d0c25a8c7f0dfa0e6c6e1425f830e0044145834715560044559825f01de13e4554425fac46004455784b509ea0044727825e868f061c06f8f9d05d6588cb32432180ca018c50842b180c6287a152c6291cce182c3098afc830f0ac40c382a515b6267c56e83210002281cab3831b268a4e5c41f4345a04223ba190d41315b90a961588187054a276c1a28b7e854b0a9415881870642037c0a3834705ca25e40318e2b199e47248914347828e3ab2190c321068b0cc4ab343419f3a0c961a78ebc86432a5c06f832122aa2de2190c331292a397417291c9224624cc51f42a58562061c152430b93b6277442489d8854b037c1858321054a45545ba430b81be0c2c190cb7b25560482185c0df054a2a4c5be827d0de20c2c09087690eda1dcc877916f10a61c5c2f0832116aa111433086650c0e16e43968a3b08f64ef2190c0df02421da4210831f8c264992185c2a51676019406f830a830f061c18f8321134a0d04192889f09e60d0e08480ef09f10c964cc8065064a04240708a888643061c18f832113d2037c25e834513c20d0c21c81210ed20d1c4e4836d88860e1480596571bb50d1e3ca84390c1252e21a1c0df06850d1606f8343113e13cc06e4343937e2a24032832502110c860c3831f06421bc4341810909e6037c25e8e5d2372563c6e1432181ba0c848aa89e2864313cc44f88e513810c7e0a19127063d061e1908187134626944d38343021203843ee434389e60d0c44f8340868723944cc4341a2aa26820c3c321068227a44f2831d021212d480186bb01be23a419581868683037c190834101de1ac43b88e6886830c8427982a50686227c1a0434391ca26f21a0d15513bd0c96466889d19690c8e877901e8643) (ReplayFast.packedGroup 6 0x12dc80a48e7896e2eaa472c06522de4c9a471cfe5101242f487a95ca910f348c08444a389464322442cea50289038e22f86b101de4d1c07147bb8f762bd2428d29703bd20d60518421213a1d743b189fb0f2a1d5c1e39463045e031a419ccf70fa120a61328d028fdf1fbc2678a98901f4d8c23786e4900b552c1f947fd9c5a3a5476e47b580ca55321d3cc6d23060d9c06c87b5074d1fee0088b1c8fe3004458047ed80222c623eec01113690eae03284b107551eee5808a691369097e12f8a788f6b1fc407e47b38916433a1d5c43f2abe29dc2c983ab0f691e7e25a906d009b01c4024804d20551e6625390ba8f0f129c07080fe8f0300444d64771802226a20d3cccd1d42069c7364747a5ca51ba1e3c6bd05b50f16414864487833b4c75380bf19a9091e05e8ca0847310cc579423780ca28a2114c0252d5503d605d8e12804b03d401288511b8503d67bf8025045208dc75f80f4846f1d1c68942299f7608a47b08c2d1b8503d60128f45046e03d4325824681eb3d147bf80f51a2608dc7bf80250c922cc211bcf45004a0f1c11c8fb7046e091e1238fba846f094401283c1256a08dc7b043c19c26344c0d08251004a090c7d59685021e0ccc93d4239878e0f040128239256a0f14b3f43dd84260a1211cce13078e3d140128557047230347b043c79e8a3dfc07a8f4507ba344c7bf8b3104561dc4b4343c5804a155c2df908487830f041e28025256a0f1c7b043c59a263dfc1e28b308ee30ccc7d5476f83de4cca1e2c0251c8a3dfc1e08f45078a3a7407a80250b9a1024050968713ea1c0c39c831b068d0f167bf802501ea173420492fc87833d1470991e504f20f041e2824304723eac7b0833314e90f163d98e128783384c7a287b31e8a479413c83c1004a09e4b6f8601078a158c01181dc8783384c01287b30aae5b7a1cfc39f078118ee296863a8ec3158c10b86028cd704a48b4911a8c7714dc30146378ba608342b1940e8b37004458b441b964e2ce420d8b528ae7004458845498a0e0bda1e2d333101e114a1e0cfb31a1e0e847d64383a23a19d47f84281886a1e62127c077299a12fc01983c8847f00c40bf4235809a0f22119c011121508b61b183651a29088e1118d2e8373174c0dc42239b3202f46dd41ff801a50420dcc6fd259d06c66a18db908c237020cac589218104a62af8780809717e459740258096009411681b11f39012e01281b9009607fc11681b91efe06540128fbb0446501c11982351f56384c179805102520d64a8782e505be00046d0819326ca3c9a111c1b9004a06547bf8fbb046a20120ffc1b9004a07fc025cf7f1d7e384c025822283ff06e40088f1f1f723dfc0ff828b044200947dd8233046a3eac70981291d7908b60dc8f7f004a2f947dd82351265088e05c8d1283f309ec88241b9832a2a7c6e141b383de0a020cac1951f7200940d98f7f0c723edc127809b1c2506ce11183c12d5506560d981951ec200941e08f7f04523eec1278ebf1c2506ce0d98f61004a221c7bf41b3868206567b08011004a08b40ca81af03663dfca498d130516093c10e8e130ec234f45984195845a3ee47b08011004a3c7c0fc828b043e086c0dc827b032a2c3a116cf61004a088c7bf822d20ce0e0a116c22310663dfa111c02517ca3d847dd8ebd047e09043b88faa837719aca3f412980a204d4a7e4095928204a467d4025804a5aac1e285491b863dfc7a281bb045a384c1118f7f1e8a02540ed454f83de07b20ddcf7f045a384c0dd8d1303aa1e7a2a4c3c5110a3dfa1e3cf4504a208de11b8692878b5aac01283c184f24412127c24f1efd088e10592e501e906ee1178fbb017e3ed4014c64d0051067e4a68d988253274c7bc40738252390c31b40298aee1eea012c7fb1e8a00a41118dc31efe3edc0cf847300e600447dc86391432009459681ba84471fec7a2807300523edc0128f7f033e00447dc8639143206ec01881ef292605f49d38dc283773dfc0cf8fb91e3e07fc2398221012b08ac1168fab1c260cc4a8940259efe067c2b98025012a370c0cf8548812b07bca498dc3274e2eea012cfb91efe18e401240298ff63d140398f7f1f720044595802908e60f1c04a8d13078245cc0dd8a1905c2088c10e879f0a9d088e0088a1905c20d4c1ac84730416239c11141bb8c7618cc7da81bb1f750f0604a8d131f723dfc5958073005211cc11083c11f6a0f1427743c18b360f043ee409580e63dfc7dc80951b862cac0148549965a11ca04acfb91efe2cac014809508e50f1e7dc85c5078e344ca7f83c10fd90f1e7dc8f7f165600a42398095106a03d61178fba812b3dfc10d822f01723eec05f8e130aee1eec7da4029832e067407a8f1f1a263e7414c855d183e54141598fbd1cba3e5c33480950d9a15241c883c100523ec204ace5d1f7a17141e083c71f6211d44e240739efe18bc04a80731f6e199432e822d1c261dbc94988e28edf3dfc0cf8573004a1dbc7b088ef1b8501ce7bf8fb90b6a2cac2a48473166a01cc689459ba39e153a2a4cc8118fe065c0ce8f1f1a263e7401886e10db601d40249052812b2c947db86650cba15242cd80951b85166e7bf819f1f723c7c0ff847311ca086a2a4c62f164a3edc2b98f7f033e00946e180371efe08b47098b2d14c500966898fb90a923dfc78f81ff004a11cc3c382210172)))) (q (q (ReplayFast.packedGroup 6 0x5052088c05f022206a4a2686770d520af68e3810883530af402f811104fa06a4284850b02260cc49fb8a4b0e0616348678a03200a0f6e248840a857b044402f82bd0bee51341988efb056e525215ec05f022206a419896b5057905465f28c550cb904469fd83db02a206a402f850b02260cc4b76842b227a1bf464c809706060c1408483e7056e0ad415987210ece0014088837b07cb0d3c6ce88bf07ca35e2215d3f714950f6e0a881a900220f6c02e811306621bf464c8303060a0e4c15b946f2cd60d5a1edc15107b6044c19886fd012e0c0c18282b705661c843b38111069e3dea1f2c1fd08c235c21edc15105c206a415ec4ad0cce1aec40a8807101627ec8b781552e0210aa0a8c1a902260cc4b768a6d02a20f6c37e8c99012e0c0c182810901c2350415e8e030e4200143b343db949606140318d7f234a33aa0a8c33114da044c0d4805f07ca054489e86fd07b6326453783050e420a443b38637000a52320a8c58f1e82018c0a8842b916225221f2c24900be06a41989415095a094443a866707ca2c744598a27223616d424d86c50dca4b0c8a1809d1022456c2158a2a8ccf42ec523458f9b6a469468543e7abae00921f2c81728f2175a0d4c33100be06a416f93c48353017c0d4827d1fc6202400893f7077a22d2129c317024106a61988a6d095a017c2858253102a202440587af20361fdc8b791c102120f941f3858d1e6642740d4858b00b608dc25b87c7270210dc1b3900d1459163619888750e0637ec7729335219e401415b82b50916266423a85f511ce200a1f3c80b22de1fdc1988a6d035211cc18b8257064a3db20d4d09d1e6606a40d08f3487cb094c1988a6d102a201c87786bb2bd9094e02f83312bf221d490c825307ce1c0c6fd8ee5266a280c80282b3056e0f921f3d3f71491094e1988a6d2dda29245508185062e094a1f2c61d13324a442fa8cd10441046608c83e6835306a484e435f886e0322080cee504f258d202fc10100be0a641f280011bf60a348688fe3100e202c4fd916f2e02290435e835f05ad0f96080805f1bf60a3486883e5095a1c0c19a887521a202647f1880b22de5bb413c87b9110e257c02d895d01fe036435543e59fc6201c40589fb22de5c0452086bd26320d7e16c82430456213a080c05f066a026422089cd12c220940808dfb051a0d7c13c816b1fca204c406875b105629d21afc44124c2201c40589fb22de5c0452382650d7a4c6416c81058486213a080c4410532142c00084ad24c2201c404880b10261ebc3fb916f0eb65c040828101117a1d0452388b3115a22bc06c807d144e3ccc35e90b5096e163c2c6867711d21f1c47384d906ce0fb41f9900d06be18e41f28a2b0cce02749be9472956b4bcc4674a7584ca15b2355cee503d637ec14993a502d60b3c31186ab22162b424f6c6ab01d20b3a412c05f04ca1104930880d10563a5c04e88250c0e2f822b6c56d164a2dba192c3251efd257e7f184ad0d7a42d433b895e939b5bb402f496192c2017a4ddc67701b20b3a3a3c0af0e8e3b924b0c3352d75257e40587f71e66162c9c5405f8a16017a46fc5a51375106ea788c0681ef08b407b42818502106a383c4f313d90ee61dc905a864f1c1c193478182121e0245cc6c1139920b637c882c916b11cc13f828a8a57539c46f435d86ba14aa079c0f326b921fe7a181de9083176461447e385c61c3a3a6c2e5257d125624a92cc8cf714243a6467981461f8a322cca71b25190e43f936487b719dc3548b28868321945ea86e880bf017c124cc9910820422114c2651d11031e7f1880b22de22f408440c1a7624f64084405f80be094406080c7170a257c4b08949066257e45c040c784520306132805f8182017c1248b8500ba3f8c40389fb107e031c521424980be08a606084ad1fc6202c8b79219153a486c52280c78662521202fc0c100be01747f1880b102620343ad882b08822c3c16f948504f205ac18d856d164a5954705824126323d5c5c382f316560b2202fcfe31016203441580c72432017c16f84410662521453a8341216a4c6438882491d2d017e7f1880b22de1fdc40487af08825c0452488b5117249cc85a87410cf619e484e8f3300be16341ed8ab4818f3f8c406882b10261d6c1708b2b0dca42e42c583312586027404d8441018e190c322805b04522c9c38882451f7d2c9e3728f4d0b1659ba443c33102d609e44679517110d2c9604e90b72a2d15b6321858b0ada0782095d1e9025529b6622818b110f03e496140c184ae030221ec3171d790306060843d06820c5c5c08b8512c2257c4a4434186823dfa21ec1ef087a2c3c16f934e887b07bc18b8f7f050a0b7c7ce40c185c22c941988b271f3a0c5c7f188091026406c3ad80c1013a4b0c24d90b9214219dc44340c1895a456c21e80c108322cfc02d85bb14d92c9e256833105c22cac85c92c3013a2c9a595c6770d462ca61fc8108964f11048ad4b2585c207bc1428f6d062e2c3c5c28a43163b12b485d4b0f9fc6201c87790552c02292a54fc2e125710e5e22a80e10f1a1fd41cb80fe9533201c40490ef217a5acc397490f8022243a4dbc011136d2a3600889ae94f300445904a779be226c253ac8e31541274e17186a1277527160ae815b0611212e0ad9403109525367f183f9101225061de8b0a926712b4546923691df) (q (ReplayFast.packedGroup 6 0x21d4a5745c1896e0b8416f85bf0a5a443c2c782b52389163e2df908911cd15c610c822103d617ea2b6c4ad14ca3f8a2a8c2b920b611d2286c697192911f63d780d908ea0d9c1f94469801e421a1eec69d27f231ec17082cf14b6071c1ee442b81661f4c4e54401806200bc16743f9828e2a0216ed0a3064e0b721f3c53b0a7e1894776412b825641521e9c3150e290e5eab9959715e104e60ae922082230f4c110410187ee548439040c18d8a4952021c7910182142c48080c10022010c46988d7156604e402180c10022142c0a68fe3100e2acca768aad11aa236479c811114f65cb2060c791008603043818101020b0cd4a28873b0c3a24bc8a78dfa8203010c06083352d763f8c97f880b22de1fdc08996530e065c040828ae5141a27c408041059fc6202c8b787f71012406c3d780430a160e5c8e08109020a1d04799925b213a10dc55c858b00b612dc3a183672d4a1432082c39701823f8c35e880713f637ec14682d705b209940824101820250c21cbc0431fc6202c8b780c1066a5aecb8092ff101a20ac409875b15be282c22088e314b209e477282650ada082c6cb42b1806e024a060c4ad1fc6202c8b7901700860cc415881130dfa0c0cb0483050a1203041cb809707ce13dc0dc872487cf04240778b4c81833f8c405916f0fee201c877833102260ac437e8305008603041fc92ff07ce22f4799925b090604242c5867701b213dc474939d0c5612dc2b0820924c628221fcd623018d0306198811305621bf41828509247e03021f3cadf20aa2b9a1ded43103060f1a1cbd44d1c9619dc27b8b2886b74c742db827f28ba159c0c093b70006064c62742dd82de151a158cfe3101645bc256804305ba0ac480b8ae885630b747f1880b22de12b41ad9017008623c447a82b112922b92158c3311fc6202c8b79701056228321adc2dd1fc6202c8b784ad0086405c7f1880721de415457042dd9fc6202c8b784ad202e48647f1880b22de1fdc404901b0f5e010c16e835b15ce470408487412e02427455f8a0f00b612dc1d687c72e6e2b2a1adc3311fc6202c8b797010562283a16ec04324320cc47f1880b22de2b8c4718a5d05ba2b9c8788a0f0002520a16ec04306623f8c405916f2e02283c1729482859707a42e042b185ca4f12135c313024109664978992845327cc02e413992922aba088c01101b20384234408f94ae1702021c0431fc6202c8b78111011e52fc09c8153917a029a09cc695066e044c37e8c330a1237649ec81390f121b2431090a6811f010c088808f2566054a047c11100be09ac7f1880721de0044047923f2a7e2c32088c11100be2412088c2290c5e142c02f814d1fc6202c8b787f7100e010c0f7829909f6004412c8c2302222c7c20e8f33090642741c097010ae20ac4013816b1cfd0966114805f1fc6202c8b7804300220964b808a1f05c60e5c58686a3097223aa12cc22900be3f8c405916f100e27ec256804300221afc19582cb0b6e0b8c0b5827b03b2258c467818300b60b7407f828d080108a6285805f029a3af402180110452044458f8b21163642d4132871104b108a6285805f029a3af47f1880d105600441ad8b211636580450f82e3072e2c343518edd0dca1c442c58228872f3f8c405916f1012406c256801107f203843c6867706ce1cb21adc05f00224864b2a8b18859712b441f920b14390a0e166954f0595096623e8ea88353416c4bb415585c60b3a021d6ed0086004402f828b02aa054e91f815282ab3f8c404801104b20446256811124323f8c40389fb0d7e0554008891b1291044690587fa8087044402f8011008659f404781a9247e2c320d4cfe3100e27ec008923f107e2852021c1110022017c1458fe31012010c0d48259877a2c820d4c4b90d463f8c40490bd100e43bc4fd801124320cac41f86bf0e66287439786070c260b8c2688b010236036423a9071059e13649af905a80873f8c404801100be0a2c4a0801100be0a2c02189331641010e008805f051625347f1880920361e342a8835b01c21154405916f100e43bc25684fb03520c5c48b832b0d7e1ccc1cb80ff0fea1cbc308860f0c26010c3799286835303847f18809217a48348bf8806822306a4088826a83535bb40d4411184b252fc047869d02220b8c02f84fb002212b47f188071012202c80d916f05062c6c58386bf01c21e3407f839706ce016c94f8af085073f8c405916f1012406c256869d05c60044b2a8b0d01c21e3407f836700b64a7c9588af684b33a940d4c4ad00be00440d48b1b24162c620d4c05f00220a2c0d4831704b106a628596aa822304440d4826b9fc6202c8b78c99117a01f20d4c111297e017c0088fe3100e27ec0d48fe3101645bc40390ef022252fc047805f002222f43e541a9963620fc50c41118352004402f811116320cdc12cd6551641044602f8283095a06a4008828b062e48dc40490f502220cdc13541a98022017c1458283035210ac58c8a1d04b20bbc53681851e620cac59087031bf63b9436183e70e7d10ae0d4805f050612b4008828b062e48dc40490f5022209ac17786c3214e37ec77283e7a1320acc33f41a980be0a0c008828b03522c6450e825914da3cb20d4c05f00220a2c14181a884d72c6c50f826b1efd06a618b80112ce63dfa088c317002225aca4c8a1880bf017c088827f05be) (ReplayFast.packedGroup 6 0x35da2dfd24b211611fea7282cc832302d48c683490666140c0758c791ada4cbc9c284bb28d6135c291821904420edc17994bd29a6531c16686cb1dce1272087c0b501d618741ab810f0b7e11fc15a8191238a4e1471845bf8566081417f447f816a463408480eb08fe062c001918d031a4b9c296837b0ff911fe23f83572b76043a23fc0b5231a042430e8c79270a12ec26d91c50a46510483e8c070ff911f64fa9314832306340c581910b0a517c02a902a8597045c165447b929e02b221dcacb15d2109457142d989d20c0a165c01505950936298829683cf06340c58539001e0a5a0d3c1a71002309c739905300dd078e03180c2816f37843888de4816b10ec05a8331022602dc07581e705b20b8406e8a6d08f628f456d883f0656061406f87a51c761e3c8b881e304ba3cc4126827d0c162dda23dc3150902281a16cc1e7087603ac16c8a3d0b822dea16cc0eb016a10ec0f383310d7e0b642df91e106560424953885b22ee0b5c14691c522de512c47484b714450b6624081e7887602d405b833101d6079c53682d901d628fc12e806319ce35b4a358d7c8877010c05a42d9869e3a2a05ac0b701d60b6423e843b05c202d216cc0b701d60b645f8912b130248644bf42d985b20b8405b847f08f61e444d2447fa43211ec56042d9816e03ac23f80b705b2184431b89e5112a22644a446379c02582a308c47b13d10b6605b93e324320b644f34481907e0cac9cb934488f7042c3d1923508f643b221dc48113ba276421d89da8903120442b95d516f51206085963d16f911fe9f1897d1302218c4338948887720fc195917710b64a9a08ac96f062a25fa05ac0dd08760374719811508f6120423f80b516fd170625990ba8b1f0c5406e458d865e4f7223eca3f12f2215c51e41a7987a228208ac31512a902de07583330e0643440d383db016e044c6fd858f0b7e27c417682b7056a0acc2e0858d022a11f22e0c333262a02dc08987031406124439d8507081508ae15f82c10566471483840b7866602dc13e8610816f03ac0d3814704560ccc1ab85c1016e1c0ca968ed71d16066c73f82111acd170607583330e06170230ec0eb05d91706a9681a721a206ea2dfc043147506ee06381ba87b700640068005002a183a115d0d11d9225f205bd0d10b8a12dc05b41bb947618dc4ec41a786661c0c28381bb0456044c39d931507b6280a0d2ce250347069c0d281a319a508ae0dd810921a21c0c19980eb0b82510430e81472a5a1a5c98a83570d72094435585950456492c2df855d0ab656eca9587fc8da71294369883b13f6438c8f7899e8d57031c71989d68d2f031c90845c19cbe06ee19990d101d606ec6fd82ed056e0ad4159858f262a122c23a858d1dca07a41b8458f869e248223ec80118f212dc1b884748877267c18a89da8617281c0a48a3c84573b5c1a78f86816f434419980b70b1e16fca6e91c5221d06ee30e80eb045606ec4eb897b05b352947f141bb8376538c4bc422b828e3b220ddc6bd087645d485a88151ee219dc4048973096e58fc0d6c43508f9045686883330b821712075c02308ae09e400082df037613dc37e81150a0612d4ae88d372dc203aa08ac023037613dc37e94652cd20454396800105be0b940d6833113b208ac06e41ad804606ec27b86fd28ca59a408a872d05ca0b645ba8b7d13b2415435f832b022606b442d42d98376000435e80df28ce1aaa115c6bd13ba275c195905510b61fdc8bb944f24b506ee08a872d00020b940dd833106665b8418541bb822a1cb413c800105be008c172822b06020bfc0f581bb01ba0c541ab814313ca037c35e82d902864b7ca3387a885b31af416c89e8837712d44b384f310ea09e43818697262a06ec3c489f484571cb400082df05ca08ac06e831516fe2dec192c6bd01be0b6619584831c9a4732115c2df00461c0c11581050e7d08ae08a872d0e060004172822b13b22dec08989f1062a0c94b5c83468457037c0a489db16ee37ec35e8483051a1d743b189fb0eae0b5c16c822b04863fd208ac72d0002008c172872f09ee59a437e9465022a0c6cb7091650cee037cad8912508f62dd4a7d8b7c822b1cbc37e802309ee048c22b827900020b7c3a18503096a5744075c6971b46311c4a28a2f0be208343c683031c7204548e480eb286a3714a1481da8f1b12d4281845720fa497c007909728524da40ed474380461cbc27b86fd28ca59a4085872d00020b9406f86ab0cee44945ba915d16f91cbe396800105be0b9439783332dc21d0c06e472f8046048c397873f0e5a000416f82e501ba1d0c279889f24f2111c44e809f016634e23a1c31502161d0a39fc87504f21fe4648873f0bea05bc2ba478989e6567c2ba472f82161cb400082df05ca1cbc06e831501be305c5c3915d17011d0e5bf8b7b065a1afc259917a8e5f1cb4000802305ca1cbc27994610f111cbe396802308ae09e400082df05ca249c39786770e8612d498a81bb0d291d0e3a187899e9e2dea3a1c0df22491cbe38182df0e5e008a39fc2790c211cbe3d986968e5b1e4400046abacf6008a34bc1bf104206f234ad58f296519fe8329503295a11c4003915123890dc633f8371007215c233fc093022215842b846679d1e30d2040c0811d5518de0c283291e8d163e2e285bf0a5a163a30ec27d066618460a383568c1f))) (q (ReplayFast.packedGroup 6 0x2b54a1b417fa0fa411c0038110809f02d437e80eb009e0b644a7861d032a044c1988d37060a30cc0f5817f06c6014c05884070716069c1078ef082ff0b640ca80b50c3a0cc41ab81310dfa044c18196090a12013c07583710dbe1b640bf437186621bf4089830503d630cc69b85090e4217e41078043034e22acb24951885b3013c05a86fd2cd203ac0ca811306625a7c9618ff9060a0c0c92f82972db61c84434844f041e069e0218a39073650aa0cac0b5009e03ac1769623032a0d2c87c8696832b02d4b11810906ae502c0a3417fac122b1a07cc38707161132027c0b50dfa03ac07c8c45009e1424089833105da0c1418196232c120d5c0778131032a05fc003829720fa14c429c86710e4208341078801076201020bfc0eb01f2013c19882ed016a1bf4089830306ae04c40ca960918660c144a78c45012605fc0d385f9041a200436e86e10db6459426a970a834f1c8473e822082ff58242848c45014224bc948829700a614c4338817f2e1a269a0cad60900ee53346fa84bf2482001cb6c404f81d603e44a78c45016a59a49e0847b0cce4fa4059951100a6013c049961503d60bb416c814706ae069c179882d032a59a433391652db61c84609820d1fe2592426a880085b34fa427a8c9b22ca46fc0cac6dd0db20652161c8c3100103e605a86fd2cd203ac07c8113066229b47fc830506060a5c83e88690e42083c12e8b6881f303ac07c834b0586063461e818b0a5a000c0bf95808587187405a80f9069643e4b348c3501d635dc31488691db6069c115815720ca04040bf821d000e00c48428ff1052e3c342c0949d1eb508ae10c821b19a242149268800834f3b6c64486fd02b607a40f5909522d215dc2c081a7041a05fc39087250006001c36f84d717f5069e400946b1aa1043e6d3820d278d03e605a9669186a1bf407588750c3a588c1ab81470a0613d464d84bd22ca311c34c86dd0d1a1b642f8900f145e0834087880101f241bc03b410f83ce0b64a7a40f990020edc2c440b5821e02d40a1918901f21234b4f92df23160cc40758113034e09f48c6851f0a46042426d91c502ce497c1039291088608ac17682b52c0d08ae3718a8f0a6214e468d41a7821e02d40a19018833712ec923419182160644505921d141d064687393392459045608480ef26e1043e05a80eb021e0d2c1a7819121a20b8425e82cb03362fc411584f324f20b0c0d384472b1e01dc1b880b3022a067a161c4bd05850dc689c877922de46cc5138f4f140108ae08480ef01c2515c08a8e58833703ac05a8503021e064417084bd03360d3c1a58371034e01dc115810901de03840318cca845703ac115437181d602d4087819105c212f41a5834f0586042407780e12bd50b0e16584f30d2a419433f89f6845713cc93c8dbd06e215d20d3c4bd21a221d444f8939089216d42798167222e4a2c33181eb1c8e4e544e4862c8337063462a94f50a5a1b14aed86e2832302d4087834f069603ac17681910336069c5f8847f021212d427982c30456227c2ba88491b9911fe070945712fa27f44bf41a7833602d408780eb05da0d3c1a58503034e042422b84b509e649e411594f5113e15d403b83718ca620020d3c19b016a043c07582ed0696117c0d382bf05820acc9a091c5113e01dc0318d251a32118466541a7816a043c1a781910336117c07582ed06e2018c0cb818d17ca31540c585850cc611fc0018519034d065e3088ce3032e33c21b8c34f069603ac63c8d6d2a2251ac22484bb06e2402c10c82210cc607ac7e589b88c23340cb268f0286e321d444f93fd0b3e16ac26e91c505260d120cdc191021e03ac17683710212066c5f880e128ae33bc4be419b821e03ac176837102120d3c12e86110336062c6688da88c230afc1609341051d066e79a8f032c9a066c6818f871ada51acb22447f97222e5a1b8c34f069602d428184b509e60b0c11583710aea045c7554191816a043c07582ed069621d41a78703262a54b41ed94410d921b1c0c887f91922428c0bb82210aea5674a35810908fe4a144be908312fd11fe0708063198233140cb8cc28323043c1a593150d921ae4245870307b61cec05a80eb05da0d3c23f81910c220424279869524da1c1a308d28512fa47844bf4191a62a122c17687030e761b2423f86c7092e0f6ca968191088601dc2e2880102ea024c322447fa04a189c17f85cd1ac5064643a851b1246136426e91c502ce0d141599025082254447e48800821f02d4075810f224e40a4170810901de452418d834901c2515c713825d12de510c4bf410f816a03ac0878349231a042430e8191057e0b0423f932f0c2111fe8c6810908fe184682c87fc88ff0ccc281879d270a12ec059862909ae53d46bb41918c3a02d4087918d069203ac0c8847f28be51f42dfc0ad1fb2177a289c0b3295111fe8c6850308fe4cbc2df848509121844ac0863705e60b34b7c86ab0a26111ca5346ab8cca083c6ab8d5f017e328a31bc21904363344a7e8d770c92148426c8411196e2fa46f94611831a062c9738cd129b60b322dfc47f231a0ccc28185230a3e5cac26b80b329ea35dc324821b03d60bcc31692e7059911fe8c68109066616fc23f8611031a062c2968cd10ae118468c686111aee4f040888375298e1ff223fc8691db61ab486e847e8c2346343ce906f0166) (q (ReplayFast.packedGroup 6 0x227c25d844909e6238433293950a4a17349a089b8809f040408a81a9004204fc13c85030b72013c115845709e649e42238653113a529c10e422ba0b203bc3588fa10211013e0808115027e09e4115804f24f108ae08a813f0b4216e42c58101035209e402f81a70286008499a81090d6203bc40c819704420864323865305f20bcc77690a30cea1ae4a8482c31ba61bc497b83ea832f5aa450241958e32086208ac1950202069c0a18021027e09e40cb822b02da04540679365046e4724a79411582121ac4077811504c60b62115c1a7052a0c6c0cb81950202050c010813f04f24cd40ec945d03c2258c38c85850b0e190c9798221041e20642f0810906160b64a629432832f065408081a70286008409f8279266a162c9b38295063608ac0b785bd0af215ec1078109022a065a115c19504550c2e18d810901de20640cbc2c3032e0b6656f8abb1906268a115c13f04f20084a6a822b280e000cb5488ce85970d8c1b083c885872b9c07095150d7a46ea0cac101034e050c010813f04f24cd428582c309e60a5418d956301ba0c5421d81950a010b0e08081a70286008408486b101de0a5418d81150a02098e33e8262857b01aca5b4295827e0084a4142818596090e8109073003e0c0c14a8344846f01c446040cf896a115c28187a92306003c067931b1b8a077a115d4d50221083e3d49183019e40aa0d3c13f004254320cbc4a501d506569a2885b0fee45bc8bb83bc82ff0d640bf8146831b0b3c06982c88203040409f827902ff0084a0a4101827e09e40a38100827f069c0b4813f02fe065451e8143035225fc18d810b22721dec3ab818d14961afc6808607013e1a0c515836b0cda289a0cac043031a25fc9638a4a832300840cb417f827e069c0b48191028606a40c6831b004205fc9e58077032a26044b987970d7e0434219895712e9065642b9139145208dc2324191827e00840cb81a483170cac96e931910b504fe0d3813f148605a40c88a4b0d7e065451e8143031506560218441178a25fa0c8d0d1034e04fc5218169148e06440a18a2112fd06460d3813f148628f4021844109563c8c4bf413f832a05a40d3820f028604fc4bd81e5130104fe42b813e82ff2fc40c8897d130205240bf4191a272215c0c8877926322922107c169032a069c01090d102860ccca4d96ff041e25f45108a40841f420c7cf8f410212090c93c91bf1c1d06560d38169028e06540218a3f0042504a0cad0d102d2051c0d38043147222ac0108a3b0616178c772819507363dcc1078d96837712f42ce88dd1172428a0d4c0212929069e01080631a1630f49914195832a0cd4284802107323b9438190cf10ea510453f8a0303d62d2c102849113ea42fc4f6840a834b051c0b441a3903a3dda0cbc33129290656010827d23ed063601095e8831753ec4bf417fa68a215c42d897d263225ba095c32b0c1604aa0b4c0211d65058e45b9054827f2884522410f8e0641cc182410180420d62075c6bb0cfa1b3c95340b58be23fc48b4961c80f305d400284b509e61a5202fc0170012024ca73404f8ca615d2010c0b50dfa013c010834904fa5104060907d0d4e0bfc6068efa8043013c05a86fd004246c427a91650cee0af2010c04f016a1bf4b3480eb0042017c35482b728ea040202fc021009e02d437e966901d6017c19891b10201017e05a944d016a1bf4010804f2cd203ac0f7807902260c14390820f00be0e6c6d4407985321c2419d814717e23b1c75a8101063213dc3d587830aa639d402ac2bf2b91008602780eb00420b0402a834b278e30f4ac04055809e008415b80b50dfa0c0c1cc83568043013c1708163016a1bf4075944d22ca5b6c39091b109ae00845f28c3d18aa062c62294f50006113cafb84c08043013c05a80210e420d2c08782b3278d008605a86fd009e46c402780b50dfa0084089830305660ad40758a6d02121c8412e813e804302d437e83db10ea013c17081632cd203ac0a396410042475c333816913160bfc106820f059a476c03c818d17ca30f462a8c4500aa1614a39844f034653a41408e7880f3115caf284b70712434c0bf9511058601e20bfd5e5028e177c1dd8411295105a627b82b505660b5423b87c12bca1d3c0d440218212013c0a380b505c20a6438480eb03de0cec0bf862b238a0ad415982210222334401c802103162ccc71281bb06321eac3c181690d021554766417f816a013c0a396412cd21bf41ed80eb0bf2065417f830519fa0acc276817f19a2062c056822b28e6144a0cac0b50bf2013c0a386fd28820f6c075820d041e05fc076945f005e16fa0bfc109028e05fc61e8c5503164a0c0d2417f828e35420a8c1970c22593438b413f8c223f2c14741018212031c4bc813f28ad013e05a804f0692030437e969504120d3c37e90490e4903068b285c70e41013e05a86fd01d6013c2fb9465289a0544003907d238a0cc407580b5009e17dca2681510016001c001801b03d61bf4a3284d7084630dc72781011de21b7436f86d901f63dac060865d093a1014225410181d602d402785f7289a05449e086fd28ca13dc0848e4f02fe471418d8101018e25e4a8f8a0682a339f40884101816a1bf402794650bee513427b817f238a0d2c075801b03d20654084867702a2393c06385df02023f6466c8e2915b21af43694195a8d6) (ReplayFast.packedGroup 6 0xeac13b90910dae1c441e2428f80ca0a04257825f0ea6263cac5898929ae0e9a140c25f0502265426382368503097c140828f131e097c25a84f30e3e146c223867913110a3e38f84c727fe0a2a140c25f0e3e0a04472885b2e6226540a1823685031c7c04b862f0e121804875425f82160a0425a84f30e3e215c4748779271a2a1412f8a9d088e146a12fc4f3096a23a43bc82810e3e215c085938d150a1c24561926d04bd0a06a94827d85160ccca4d84b509e6146c09191bf1c3109e6084823780220a2a115d49303e608047b2420f9d02083c79281fb1ded083e0fb82031ec9078627b952683b3010c48541bb802224420dac01111a906a6216842715e1069e00888a2834b056ca0241a39a5a02f46d8415f82be34720cbc04301b9064669482031a6905fe04493b10bb613c20b6ce77211a3baa0b4c2bb0aa104fe82888c4822b49c49cd41019aaa356a07dc4b1247503ce19496590f9d038e36296ac81a3334478c80fa818313dca91404580862b72010c0450042588c084940b008a1bf40b4839918660084b11814702fe0644198947507b6030418286990d3a07ac1038209188e135c2849151001e001c00e892f1ff20a041bd91690716269cb248e2080f344743a5402180f203440b48045004203cc27a81431c96038c4f3811513bd038e0228169028613d4725802102020cac7cf834d22ca19dc0714115865609940d1410193c610ac5619563138103ce03c8169028e03cc021819116fa00845ba905504ca216c8bb883f147609e41988b7d06563dba079c169028e01e4022802101e604040b481470042504c0108b7904ca538c7bb8279147d040613e85f7292a3ddc39081350cee383c05c90cc81e705a4021814681c743347bb80b91b6a383c66894fc81a3011401086fd01a2140c27a91650cee444c08484b505a236d2068c123034902061988eae80f359a4022404f886e10e42198b38809b0cac0864045809a04fc022816b04f2008408084bd02290136080813f008a05ac13c8021009a4cd4188804f00f212d42798081000641b446740458202011409f827900424cd40d380e3097a034457488f311ee26949bd877b0ed6288457093cb0e9a111c55e93771591034608080e3027e09e4010835306b212f40d393350a060114068889b112e037c079931d2796585c2db874d0622111caed8e470a2e065a079c9e911be03cc4f0816d0c1609947ba8e3f212a18942e691b901260872068c13f04f2040401080e306a60c6c281951f0212115c279927901a24f2c02f85b70376111c0cbd4a703b103460718101004204fc13c83530636547c08488dd117213cc22b80df22721de48bb916f11be12f428180f302ae05bc0b685472042405c0f582d1240e03f410e818300b641840ef80d107722f6a071c021027e09e408081a7266a01140d480e315ca26941969457032d038e0228101004204fc13c9335034e06a407189e52152037c8cf40e3836a038c06f81092006120c3ae90ef20aa278444f889d119a46bc4df41b586a60c6c9ee41a9970e2ba4a3089e8834f050c1988350832f4f9c084417f804205fa0cac0c715b5020693c84f302d609e444f85750ca61e82022c101027e09e40108045097a02040b58115819e1c3c079c4bd019e51742dd81970229033e2d29612810304040228021027e09e425e88df010203cc2db831124c6033c5ed88cd2392064c43f40f381020404022813f0042237c13c8359028612f499a85030cce03cc22b84f324f222e4466889d24a611346c0852b0d3e40842a3816d07be4e0c99d40f3827e008413c8101008a237c25e835901024cd40a1866701e604540b780cf036a203c0778109032a087484294bd0d6a374c6f1828f1d0e11847af4195804204fc13c8101266a01141ac814306a6020408484bd0cce03cc46f811502de033c0da819529ce40840f58bd522d2450433a4195897a033ca73880f01de199c2819609208a0bcc17a86e7043a1b048b4908520c2174414b8e870a2e38746e98461082633d47324115a8ba16c42b840f391be5aa40cb8cd11b0205bc0b6820b20e640840498307002a411414b86c10dcd033eb6886ea81030404022813f0042237c13c835306360d640a184bd266a140c9e585bb2712199cb90945d0dca1ae4360816f02da19dc35a8547204213cc0f582d12ac60874b8f85e11d560bd4068808108761bc463792a48103362c70782271eb101160108101027e09e499a8503008a05ac02681a90622013c03c845709e649e42238197294e086203cc0811919013e2dc8236809b04fc0b582790042013c06784b509e601e43d087350af215f402681d6819f04fc0b582790042033c60489630e324bcca9994e0819f05ac3118081a8be2ad2027c13f02d609e425d804f00f213cc2818575010252ca027c13f02d609e4010804f02d6188c2d9947d1fb215c2027cc0900da517429692e725d63232022c021020204fc13c93350a06045402f8311009e08dc0ca816d034e12d427980cf12ce49e49b294cf008a111c079933a834f0654010813f04f2040499a81150622013c11b81a683b3197410e96a919a221420d3c02104550656010813f04f2040499a81150622013c11b81a9034e140c0ec945d0a4a07844b181950b0a161c321866325e64c2c1078517088e0424a538263993e322c2308c0a846f))))) (q (q (q (ReplayFast.packedGroup 6 0x1c425f85bb05961064221890f095a40b211bc22900224f24115c22b0ada243a115c22901420d84005801d11ba554407688fd17ea3322114c361001614fc00c853300420244868822903da0f9c11b88dd20fe17ec22981ad050a16ec7868c65045508de86882290cce30d4010800b003a14cc0768237030205f4170824907ba4fe409a81c706a509262998021001608dc0c082e121a208a4333853f0bfa09240a188d11d61092611b8533004214fc00c81ed001602440d68c6102fa071c868822907ce0d847864237845214fc01085330bfe08ae010800b003202440e042298042002c00c809101420d9429f836303da08a410fc9231d1e087c20b42298a7e008400c81ed001602442998331045206b413f817d038108a611486570c963bb2114c53f004200640f6853b2bf208a4172835a84530284005853b002601bc0c78ce5045211144534229984a229a10fc6490ca206b210ec603038107d606380dc838314fc00c81ed016d06b60fa821d004903ce11594931eae07ec7c540b7843e312c012408185d6077a02ec3672a9100ae5268e9b13a61fca012c011051602040d6802b046e231c0798249016e037401281c100b900969fc825f06f200920e0c237035a03cc54b81c1090211ca0e0c081046e03cc05b80dd035a08a43518a4d22aa2a4205bc1ad00220a2c040802b046e231c12482bb04be017413c81130662070452a86a306c2428445c86e50d8a156c2a385cf012e02da13cc1ad046e020415d802b118e03cc124825f05b2017212fc3611b0a1e9a114c011072609240d6823701e62a5c008828b257208a20e0c23701e6020414c81c0849308dc079808100220a2c17081c18382588c12f423780220a2c04080c72c460174868823680570204008828b21a200ac124825f835a004414580c704f22954072972d00220e4a124c01100560e4c01580110516031c0d68a9704522a7c0404229835a0204008828b131a215c35f832d26f601743bf83f910c24a24548402b835a020483f802b04922a5c02e81ad045206b402e808100220a2c195848108e63134118860106623b0a124c08120fe017411bc04327c648644ca422990ae2632015c1ad0452051c0218097152e010c0d680810d46004414584b913ee137426d847501b241fc02e845f232e216442d90bd0f5e45bc8bb811b2332133c538833118ba08dc1f6883f065600ac6b74237835a020421c842115222a2c53e4229810241fc02e84b903820f4c0218228838301740d6858f14a906b6040801105160aec93c912709e6115c25e81ad049249c411b87030d8642ac888834b069a106c37589c30381092693c82e12e761a8c93f423780220a2c15d8081224e050c38f850b0b1e08a64c1885714b906b6008828b01020aec893814309e61c7c2858c6d17b61a8c06c80f30b1e260c95d810b023629443b6956322de466452740f380220a2c8688080815f4d5c6b34081810203cc05781ad00ba08a42c78a5927422972114c1ad015e0204008822904fa004402e83930d621a1476e422981e602bc0d6808100ba2a4c8738a54835b0044145966901e60204384871f14aa2a4c057858d152d02be079808100220a2c0d68229015e0b0c54940af835a0174008828b010203cc11482370d7a48cc13c825f131a0a04008828b066a0c54a3780af25ca037c4988309107a0a343cd82ae846f29546748982845301742c78a55052a29620d6c0f30102004414587090e3e2a4c52a898d246609e414084f70d1503ce04080110516010c06380f3035a260c11484f70dfa477485a41ada33a03ca040c23701022a4c079c04327c62642040c23700220a2c0d680f3049208dc0d680110516594c54b82f507260c2c011832b01010c2e008828b2ca62a5c259830a85eb00441459653152e12cc17a830ba17611ca17ac28100220bd41454249846e1af402e91e104f2092414091a685eb0b7c7594249846e06b4008828b01e7263408586bd053203cc3d19732835b0a64008828b0086031c40a880910161fdc35e824900ba4f8c438886d24b645d4799867701b20bd44ca8333035a579c2398c912396239c4c341ad80220a2c0638043131e5c8c25b85e303590bd602193e310d621bc4a442498022092414542d9931a215c54b4237846e0a56008825f08be0a5211bc23705750b0e67489908577004414ac393234d08de008823700221c7c42b827d154108de8c6828b02860e4c11b8990851f0b8c1a042818a12115c008804305160a0452a814900ba13dc19883990dfa4eca140c2810086025c14796ed152d0a3e021828f00ba004414586f1052a136c26c86bd118e232419891c528820aec02681e514fa2a4485f8a5e857703a41b788ef0cee4174866805b00810a5602e86bd096e23a43b687d5109a0a5406c907108e219dc1b390cd0e26557402d8063046229f443985b908e50a568e6811b024219dc26787111e7627da147c4b705aa13dc35480d911d2434c3b687d506ce046c31584cf0bc20fc2140c097008600441458a7100ca0a6446388c906620e6435e944b219a472c3b1867708e61d5c0008d31195602740ff84011339097e13c8237846e0a048d3825f09e6050c4c3889f131e1c7c38493108503097c25a84f30e3e0a041478ce902920ea44c1847305be0ccc9e28ac3131d0a3e14584b509e61c7c1478593087e) (ReplayFast.packedGroup 6 0x2eec01287671b0d10ae01090510e42158c0be803b273a1eb414a81088503018c512423d850234e411e8dcc88530424213c1b11b3a08046e88ddf08c2352a1aec02126aa0d74865872086bb0084441802126aa00143908767056600849aa8da684f31bf413c4343951204a206dc5d90615030608584b30d7613fc196834325da27ac9d6945509921bd4379883b01b61f1436886d50a960d72005c00b018101e60058078834b002c0d240b5801602d2121c00b04850b7600582dc8847002c85f441b801611f220bc00b0c1d102e005884a851f002c147438380160e0a203c00b0cd5101600589a68803002c80743f98016273a1f6c00b13390fae00589d0872b002c1ca43d980160f6203dc00b00f50fa60058e468097002c02543e7801645a21eec00b09290f4e0058840878b002c6f743bd8016428a1dbc00b0f790ec6005878a8757002c29443a98016372a1d3c00b2ad50e6e00587288727002caf8438b801651da1c4c00b18410de6005915686e3002c9c7436580162f521b1c00b20e50d86005937c86b7002c88e435980161d921a8c00b22850d1600591da8683002c4fa433b80161bfa19ac00b20250c6600590228623002c7f8430b8016151a00fc00b003d0bd69539397078d0b9618b80dc8333080c68481991e7d0b6678b8f0e821f002c08742cb83e6336a0fac021004a0c5c0fa42c380423dec012401d8532007215dd04f016d08c629e85310042368c3014107846200840088106855f316c3f58c00852b37946b48dd285033da471e84611ec508de0108237004909f60058f1b0bfa15042e689d0849335ec6e182031bc108de75e8e7f03ee3a62116c4531abd08a621c8421086e2d4a017c02f2bb1087e0058091253906d62fb8024812302440da815702ba410a10ec657016d086e04980b683a7056c0ab94e71ad600920e0c21b1dd60092048c87502b6055c0e0834901210706010802502b6055c77a4125838204944d081d315ae050c8c68d3703a62b5c09289a1028600840128ae101de3e4418b8e2a824b0704010802503a62b5c10e84f3096a04540928ab92ac62b1404b957f0c7a080c6bd4125843a074c56b812501b2460c5ed856506ce49e420c84b509e6008408a802502160e442588065012e106cb5784f9194a0944101880501910496085811b03a62b5c3b4876d209645bc092938d23320274562900b1571087610e8ae31f224faa10ec011155a0084012821d25fe025c6d583172cd22b8210ec01121a22ab2026c6bf009907b62968e1483a7010c9f189a08383004455641658016056ca014129a19605e401b81ac812300840128f151f3a07dc7ac401980161c8409484f5097a3a0a009c5e90c02025c6df400b8026002c048816506c2006406c915f273902863fb9554803345d4009c1650016004cb3481d306c2256c00c888b01421aa4214939d093e036488a40a18016004cb3481d300420094476801d8626037200cc1651bb2002a009c01102ca002c6f595d111fa1d04487400b80160284299853f0bf6004c0b283610032002c5ed8fd90022247499089128017004c0058019012605346b3401380260084012853f0a66180c7a4801d2cc6256200ec16506c250840e04013812212ac005801d0032004c0f68043234245aa0f6c0211e92008401283170a7e14cc3019660812308a4048821f12a50246140802103da05941b0800b0a7e006429994210122087210fc22900864f8c44941ed845207b40e9895283db08a414080432cd2224c4b48bc51a0210643038eec83a757440b240a182ca55a40504165802207b40e9891d004200940b280a100160d9429f83630a66087c22394390c063d240d68c4b04fe05f210fc1d303da2474010853f0a6617f4468823683a7074c116821f0042009412485e50a7e14cc0f685fd004208de7a48de0845b074c11494231229087e0e9816504524ff4053867d122a24a4010802504ae03320e9c53303da14fc10f85fb02ca150c11486ad01420d8411b8913045a178caa893951a7e546c0e98f88846f14cc0f6853f0bf6150c11486ad0042232c7ea422d8452245448388fd08c6244a10fc21f014205942238543045214cc0f686ad06c214fc7e38fcd07d23f5430180212385087e0508165088e3bb411683610a6655449ca91290c8e38820b2c1ed045202841b2821f04fa004448e8915120e19f428888fd052a059411b429583da087c008891d04522454483867d0a8614cc356853f0bf645b448942818452004448a427d843e243a124c1ed045256544ae421f804200940f680c712b20c5c11489530e62150c29986ad1f7907b61148249002207b44a980c7122907b6008824904fa087c0f6890f10f2380448f41ed84fa087c010800b0a7e006404881ed0ccd092610f824904fa199a124c24904fb0a0401080190a7e1bf413e428180864be4487421facd20044483821f122608a448a84a501420a04145890f086a00440218f2310f10a2e27a95628503244c114891506c214ec29985bd0eea23f210fc01101420d841b281651a9a347c47e41ed83da087a13ec1ed04f30cc499e42498142111c491421f81420d941b1821e846f247c48e804314e621e2115d2b3004908a6114822b01b20d8400880e101be241c90a88d88457004c005823700de08a400888a500c608aa11bc2290142002c009823700b6)) (q (ReplayFast.packedGroup 6 0x14603f8051003d17561b18306848f091c9b78d1c8ba3010c5884247a6de091a06dc57701b515b60e4856c8b7b0cdc2de41558d3a05521f1c40307c516fe0f4801e8a23141c2ea934889f702f4654432d81760cb205fcd33017e34aa250c5052b05100621b843901810fc60088a1687cf00c4b1b8180870317b4200432da6de367a192c5111dc90b160218b04854b0f9c51a4255839a199208ec01100862c4a06bc2c5208a035a073c5bf2071031eacf8444803b1b04362835b06221c9a009c01d00260084063804301ce0c5c08e888d111e278c4f096231292277a08ec01d00264b1c00e80130042039c1898125062e031c27d8b851fc613dcb1186a90c56201c4058b830fee45bc4748483096e03645a087c126a20e0452280011781039e00e801327c600740098fe30086278c35f832b15310076008803d155a039c58c831501ba00440738b19003a010c53989b081cf004401e8aad003a1bf435f80e7008626c40859107065a38043bb8779162e42f48bb9181160e1284608944f0239039e008803d155a00740738b17064a0372073c1bb0ba100f6008801d007a2c5c0738043095629da073c011007a2c5c236801d01820a9425a84f301ce26c412a86a921a60d9c08986fd0c564f642f083d511d21f541f84255963213cc25a8255162d039e0608011054a00f458b801d0216039c90e8b1881cf048c27984b52b6a1aa406c81450c56567c95792bb24922bf201ec011003a06ec01e89b101ce4b1c2e8c0c1016a0a92073c011007a26c400e9425003a004458c86f1002200f44d89109003900f6008801d0376010c06082a52e7602d406c8b19007a2bc48cc90090eb900f60dd80b51632044c3518c6d06ce5cec073803d01b213cc974919710b21ebc983955d08322bf41c28423082a03dc1ee902a83df07bc9aa434383de0d0a15dc1ef0575171e0f7870a84fb07bc13e412983de04a20f0c1ef282d05fe0f7817e804b0784012413f83de04fa005c00b004906960d28024822b07bc08a416d83de05b2121c2430049017e02f802485bb0b740124111822200921edc3db0049105e20b8024804300840124283850600922dfc1ef0c75023e0f7808e8b7b07bc3a345b383de2a221c1c383004906e60f781b88b3b07bc533458d83de21f22c4c1ef2b790f0e0f783c2864f0c9c01240a583de029212dc25b004915d62ba80248b0f1f8c01243e987d20092025c04b004915f60f787668af307bca0743b5876a009200dc01b004915c653080248adb07bc9bf455b83de4e1a2aac1ef2839154e0f794388aa307bc5cc454b83de4c0a2a3c1ef2841150e0f792ce8a8307bc9c9453f9c36009229dc623004914ce0f78688877b0ef4012452b83de463a294c1ef2c4114960f792708a3f07bcb36451983de50fa289c1ef275114460f796348a0307bc9d844f983de50ba26ac8f90049134e9e88024899f07bca5844c9a89a0092263c1ef174513060f792e4894b07bc827449f83de298a24ac1ef1ae511fe0f790ca88fb07bc64e447b83de29ba23bc1ef210111ce0f79050866b07bc19a447183de176a188c311004911962f88024842f085c0124213842600920bac175004906060f781808417082c01242118422009210ac215004908361068024840b0814012420984120092103c207004907ae0f5802482d705ac012417b83de05ea0bec1ef02f905e60f78178850b07bc142445f8bde009213dc27b0049112e0f78600888b07bc3014221844200921a3c5f9004905be0b78024865f17d4012417782ee009210cc219004907a60f48024863b134c01242a58026030400e832f0fda0a9404b936b0b361aec45e875d0fb243bc26892ee854b004c060832f0fda004427a8097003a049407286fd063a2c5c64d87230e4a19dc2f08c4915e2110c07782a4863b0c74092432f8026025c009801d01c2129c97842798f7e348a09ec4ff0d7e458c8cc40b589e612d48c3869b20fe368c08f914b0e4200f437d9093016a25b203cc0790049047e6c286a518d9025e0088b06803b004458d401380420094060801d002600840128125023e2e1409e89e10312180404b8de11b8608046d4834d0dd9062601091a6827b0084ba0411f80424dacb40885522cd004e0108025062e1c2400940c192760084012809916ee0c5c06089d706520d1a060c93b0042009404c8b77062e03045bc832b04ae1a4a060c93b00425bb204cc93b0042009404c89d7021606245bc937b0eee42f408d80d9023e0c4c4a596a301822d848c38b7481330264198893a813324ec0108097065e026414c893b004200942228db704f2044c22f84651ade080c6e492b5027a112c6d6446586ba070c6d6445f9b6e366c9f982010f0a3722222c18906562de2197c18916f2275c197844501b2275c0858189275e2de2222c0991276111414c8d451aba112c94a80e116c1112e010802500020d3c1ae93f2888b275c04c8445233e03640708b610d524e7416a95c4888b50040c4d6691275026649d8021004a0494189809901b9009e0c48026888300840128475085110ee1f386e88857365c0f98d8886bb00842158567177610b4a1f835d0d521a748238d67069a0bfa216c021085650fc354869d208e159c1ae817d000a2eec3b38efb069a359a1aec0210856159c2168bbb06ba522c012442d804210ac2b3817d000a) (q (ReplayFast.packedGroup 6 0x4060808045028d0406047819505fe0a5c062802104fe05e42a0810082f305e40bd800704990656062827f00420d340ca81e11acd0656062834d011e08da094c08f018a0084079c0f31de904167778f21048208ec6fc8c451dc5031e2be80052bdd023e0228147018a00846b38c2d0106153c2978513018a080c01040458086023c0628021008a10f456d4045818a00840479653008a0cac19896d51ab9023e062808f04fe0004a0a408f818a0084063834f011e147c28c817b0b6605e43728531000e04a414b83090089023e062808f0252041402241298086281c2e08ad8811f0314063834d069e008404896bb011e097c02182e4811f0314063834d2d7601141a780212daa04240ca81f50b3a04a40968089256a11dc0478007125e533440884a70462376c02186590332281a118d0bb085d07d60628021012202dc32b85ed18a6101c3cc842e825344d47fc915106ee0312063c0c50042095cb6a8343025208842e9857d02260cc40028015237202240a08353091a126c1768edf018e11141bd810928b6497c6ce40c7818a00840488231174e031a094c129076d065606281f50329031e25c8a95018d09a606280212daa1ac408480ef06e609fc30e8d9c80c70314010826900c632a21e0c6590ca60882062c3c100222aac0628043132e19d400883c115564b1c55943c1802203142558aa7049e2a94219844724f22aa42ed80e107824d5c6a4424f888e49e425e900b0b6a0e1487b93cb0e1a595c12781cf26823f2c11044ab80220fd421080a30956112493c8aa901de03846f38a9b1a9112ae05180110d0503160088681132e19fc55380a309562aac210965125763cf43a887d101b2016c062955d04ba0d9c4ff8bdb155224ac2a64681802219fc55380a309562aac34090010d072a94169c2d300ca5c5c3f34681802219fc5538aaf156219e45598a03002219fc5538aaf156219e455996471bf6453c98f467f802212ac555958b156619fc5578ab1232e216c3fb8591155e3be492d467f8022111c80095692a0e0f02255c011155e12ac02191a1132d19d60088a372d762a9c18d8bb481e703cc1fb8d8685cb0b9456d46718a6e19c2101cebd1db2080c73f46718a7a0d6a335d04b100e3f92333c4f30f3d15b60c18de88a231c0428843e78ada0f9a21dc1390875097e12f907e820b1c0c0824645894e4f5209fc13f022901460ac805081b7056c06d432788be0c9a321cd83012118f62a78020827304e4048463b82ba19bc18546378dee1f6c9a486c324010fe629883f887070d1c1c146238afe272230ed56d26824d5c110461188420da428780b9106640321dbcd87043108ae25e93090d3a08ac1db87212daa195c0e943b7897a452c39091f90df20eda1adc3b706b61c92307c6570491088673b82208c07136c7804601867245c22fecaf715ea2bcc86f8aec8bf7004457544c7898e29e22fcccf319b90b6616c8cba8bdf0044190458f85220baa2b8c011062e0c4c55844fb80222bca14cc2990b1d131e008858f156511a60088af486e701dc234831701c2331c1b98e5a88d34a144d243b1862a28721b9c67d19d90cb66898d250e22348212dc43315ed07fe029832d03fe55a400884472b16096c25e80ef0762125c1c283730782037c1c28e6507d20c540cb43e988662bd21e0c0ef15522a942a680e1086639821d8d56900a60cb412d92a101de111c96584d909ae12f40ff80112b16140c0ad8bcd0aa61044098849d07620fa42d485710cca0b9c49283c115522acc3cc89fe8783037c6a0432d888e0cb212dc05303fe55a4008825a83ff111c01081430a0207fcb95425b81de029c3588ef901c239a2123c40f082a04d44c541a38346365a0ffc4890aa5014e123801103fe051495084470c0a251c029958b04b60f04454852309b256fa1e0c1450c0a02249e08f372a224e7c1ba82dd08d2357a12dc27b098e0224ac8951104b61ac477c83c0898f37b4a368d5f1a4e02f46ab4247888e07fc0a285010aa6122429141ff80a6111c01085012daa49e42a98489071a0e149848e1f08261764252800506ea07fc3258e2083ff5b5433284450ac63dea029c44700a6008428096d50aa60e341c28e1f0826129432781ff0159014e22380530c9e1794454808909b25b72029c947088e562c0298247098e02249e08111210a17ea263c447098e17e420844c7888e12240a2852288d308e4219877127422bda16ecaf5055228745678d16848f17bc2f84053888e132c0298501098e154c1c68e1f0159014e02984cb088e056c12384fb00620b74234900b12a111a68138469110113ee265844701590b760a292a0848f0734056c0bf1a3a091c27d40538996251c00884472b16056c04485fd0b4216dc0b582dd0c02116c05680532782140c2028671067247140a2851c8c0312d43588ef9028a35922fec447011202b40298bcd27825444106855d02b6537c2fe860101b61982300c55d0a721c1492884bd07f117f625d85fd248d17fe219815e8bfb051430245fbadba17e626c88a889f713ec65d45f7888e1792196d309187e1214244832d082213ac28084d4865b13d4281812d02fe240a16cc1fd197102fe19680be83333c2416c85f70332068477045f78332337a2fac433142117c6b6a8e768bdf174c2ab84448bcb1054209848927b5176e223927901dd) (ReplayFast.packedGroup 6 0xc40cf84f9099e0f9c022419f830245cc22d8457092212140cf85671fd1078660f86ea833f05bc7e9818122e600c422b8491090a067ca6c81c90dd2029c0708bb0833f139c26b8727033205bc0d68021090a06048b9803102ae117424886e3033e53442df419f88ae067c1788c708303060401081e08303121424783cf0aba3f4c0cc816f08b6115c29581810b7216ec62886b30f0a01120f0c485091e0f3c2ae815708b6115c26b81e12bb61acc2d1807883c305bc24281e109ce115c24884d70022079c3938bd70dce3be20f0c1e103cf083427484e708b6117414b830683c3121424783cf033205bc0d6845b0aba072c0d285a305d106c6326859f0f250666247848503320f3c1e586590a3e071c0108288833305bc247848522e612540e283c900422ecc0a68449051105be24784851eba05bc5f68211092a0f3a0b7c0e7006e123c242816f079e58ec2ae85bb08ae116c359845704c6029a0b7c3f702ae139c26b91731ea2132c62896d503c205bc0e481990e4a576a0ccc4e708ae124426b84850e4e0664374819f036107868b984cb18a2055c7a883f72a4206641fb952109ce135c39381b1006e115c2488485137a067a0ccc4e709ae1c9c22b8c0118ae317cb6382af033106c61138bf6833f004477c419998c60aac5694181978e07cc5de417d838e1baa0a3c199178d013e01080e7009e361c07381430311013e0c480e70042174c02784450302050e1a78db4809f051c198804f06a6039c0108143004610b47bd414382fa59ea027c18902fa5b6c75c9669028e0cc40a1850901ce00841a792b50282124c02781b1033d013e95a8551009d067e010827f085a15f4a3e817a82fb051c19885090ba600842af84450e3a05f495a9553037105f62e980210abe111438d8147066206240a18353033e05f4003839911b506c627b81b8828f051c0d884f50042140c0738bd9037106c60a385d30312039c010844b088a158c2af856118da04240f0817b07ca06c20f0c1470ba60084222855f0ac231b4a3e857c833f039c1614199977a07f45db4147828e0622027d095089e013c6ed41818ac60b0a069c17b031a034c151800082fb00840c082df02f906462fc81fd0321065616682ad000106461658cdc82f314dc296817882f70b3c40c800082f312e421d404f883208a4813804e827f12242468058825308a460d41179b2207ec6ee41058a46148424595a482031cf439d848b18e5039eb6a8020818b401439c84a50922249a006c00d0311023e1078020807708741db400d80425b54006803b011e02347bd408f8d9a0084b6a800d0076023c7bd8021014a029c9a0802306ba14cc21380bf8ba6158c22240a5804212d427980a505be04fa047c3b7035a158c046808f09e6227c957408f876e00840539341004614cc14a408d80420b040f780a5004500ee366800d00760d4c0a18021011e02fc02985dd0ba615f4046933505f2031422280e70aae198a062c4f5090e4c2205fc0212daa00346c3408f801a0d4c01096d50a2e111c6c396d50a0617745ec82f680770084b6a8143035a0884029803b0cba19942ec8517089218f482d8005002a4cd4623854701da2754022c427014d00ee01096d504420ee42a380a70aba050c0d680530bba0d4c0e98503008a145c04786712996109ca2f947d0076007c22e82f6811f1574010863d0af202342d08388808b19847b585d9266a18b2006c34f069a09fc01086cd001a01140ad808f08e616cc2a380a7017e517ca3e82b900760d8c2388302817f11cc2a386cd017e15e4a658fa0817f11cc2b38fa0811f0114006834f00425b54366808f0492174c2be844528fa325ca998000811f0084b6a860f24f101160108597001a0d3c1a6827f00425b540a186cd008a11cc2a380a700c6171c23f8563295611ec0be82b9278208f2031cd9503f63782022c0212daa5242006c27f00425b541ae949109ea00842818c471f8a06e2000c0c500425b546b38001008a03140108143069a0d2cb6a808f04420edc2f08053001a02fc1e0937900c500360808005001a174c010806f00e2319c8008444817f0314000834d008a0084b6a808f076e050c029971f044602fc08282d8811f011406280210002050c04784cf278203140008045011e00842678005020200c4b6a834b069a10ac0cf41018ba618f2047c021014a03bc08485252daa0d340a18091035a109c029856709f25c7c0028031015a18f428b853d0ce21aba000c0c5008a0084047810106a6000417696d5097a088429285190b121102080c08f018a0114010827f0202050c08b81790b660bfa08bc045018a0084b6a80b700a602cc08281911a5d041604f80a3133504060c480c4811f03140228021022e5b54094817b04fe192c082847f03ce023ca478f2b020209147b3417b818a0084b6a80f306a63dec00082fa82530314af387032d761cec17693cc822f46341ab835513f212f49a3406380c6208a082c0c5008a050c01096d505fe014c2be8257238a001404691b9113e53cca2d885f01ce16741348b690cae4b2a080c02104fe192c23f81051b6e07dc6c6408fac12140c2e982fd0afa150c00a84f50b8e0a5a022c129011e0114062802104fe065417f81e702f20404339830509da045c0bd8e6b0cae192cb6e856d1d1505ee047819505fe040433983990609)))) (q (q (ReplayFast.packedGroup 6 0x1e0048029097a1c0c9a4861f002e18841a886c300f6001cb04866f24ba1282003c07b000e017c1448009005212f438193490c3e005c310835101de1b0c03c804509420214714407b910a4a6203cc1c302f900a6014888521f1011603d804518060a9c6154045853a0a6c5fe40298d86017c00b800705121c0c9a481ed0c7e221425e918d0a461ad422682e32721001e00b800900be12f402287b10052135c26d84dd09e64d2403c86910d420d8407186c30a0e08840e0808319a2409475280930b02001c5fd40e38d86411416086eb14660c1a03cc4bd0d86005c03c8137005213cc02287b109b64d2431190ab09ae017c28380e3035a409407c812e826f45cc0f0412f815a145c2ef41098fda28843ee40f9881a022409b40e3805213cc02287b1002e01e482284db09ba042203cc0450f6200a426d934909e612f431190ab21a2005c02f82210382020ca64946b1fb2334417990251d4a55440c980790ab21b740eb906880f320040ed80791c72283203cc011142227fc50a84a312e100a602284bd0a3601e401482210382020c74d83e3033900a674d84bd0d8601e428d902921a200a404284a0805312f436180290dd6005c160804500be1ec403c80e3035a159c283863f0d6a03c638182d081c717740ce4085ad7604cc0a24029802e159c03c84bd0a360114004805f0a0e0eac01485a507d60cec04281ad006e3f7c04940859466100c2a44029810a005c2b380090dba12f428d80450f62017c361903d0a320ed429c83eb106e28cc014900a810b005c00485670d2243448148079010a43ec185408587561444097814480f3434427390ab066e24d2022c0e3008a12f402f80f10a3611345f186f7029e002400b868d0d863b7c03c90c701f202d4a6483cf2052141c9a5808502de3d4c22e869d042e434433b8145293e06620b7cfdf28d5038e25e86c31dbe005c004805f17c61a341e24045897a03c402f8045029e038c0b78218833b1524b5d416f8a0e2f8ca53925881c71c0c07880e3097a1b0c375805f2692431c7c140f180be136c133934881c712f402f80e3061a2f8a071c4bd0a36005c0a7800900be2f8c60f86dd26961a341889341089a16041e74045897a1b0c76f800900be135c22d87370a360d8407180450899038e39b84bd002e002422c80e309ce42ac2c18f8f08ae11740a790d10cee017c10c82f317c61a740b781db01e2066671c81818022471c554416f802e1a7486882e6829f12f43618edf00be09f43b7934a812f26c4a2b8096802f092c5dc800902de053c0e585a50b620fac00b85d90b9a070200bc0091772053c2d883ab0496072c0b7962d00be12f41b2913705e6005a0a7c16f029e2ee402f86c3097a1c0c855934920d21d2454390d10a5e14c411081c1043e020c1798fd9059905be1258bb900be07440b784db159a40a20b7d0792155053e1258bb90012017c2d785bb075641e4361805f177216bc2d1800907160eac1f583d30b76092c25e962d17c607040d6814f02de0acc301902882df2ee4004824b0b5e06041d5400980be12f404880090d3a58b200bcbe3038100260ad81570012005c5f1821a81a3004448c407b98d630bc1508c0480bf0044752807b0e1203448688e9b0c32185402f816f0c9a06620b7c4bd177205bc9a6405f8c2a186436184bd0c8e192c76f84451772017c34883bc81a33a6c86880d10c9206660a2929881a3562c8688773016603440cc84cb1a71066606880012d760664110808305e63f6471c4199a1a20514acd40d1a1a20514068414faa42294c5dc40d19d3618640cc958b0d8612f428390292b36135c0d68cd1071e034424e407b8332562c36184bd1d4a01ec04887030c6e43443ee83e90f9a2c0203dcea5033201ecac584bd0456053c170864306b1053e3ee8b0b160211a4070814e83331b0c44f911b2486136c8558181869622120b7c2c106a2005c004815b043501ee36184f32222485c957809100f50146130826516310116293804500a20afc15c816f0d0e31441058bc282df011402896d5057e2f0a084c4cb060d01460228051058204242658bc28213139c2748045223201460b780510212132c0228ff7056631c20b7c1092daa0842028c10900a20abcb6a802118ae139c22b84d7042e1c9c62f871102dd014608484cb18a200dc022815709ce123c26b8485030231d40f98021042e05ac0bb8727190e1c441138bef1ea20f2c22e848f090a3d4402883cf173e310c0d8819c830304240cc894302ae123c2428181079631dc7a880bd17d50606265825718a201140ab8457091e1214010821702d605dc0c0822703622fac7a883ce833304242658c51006e01140ab84e709ae07cc010821702d605dc0cc872717421184388819f1ea240720cfc45d091e12141e783cb171e06c405c8bdd00a22ffc0cec19d2a8a28720ccc109008a055c10b820b02d605dc0cc8f5118a2089c5fc41998042115c2478485079e0f2c0d88181830209c413a8b068303285413b8a3082df00445854109808a042402784e909ce2f5c0c0819902de083418382b31785066626b84e70e450426273845709ae1c9c084802100222f5c5e9819903022c2a0cccbc70e222f5a084c4e709ae1c9c22b8bd7030204240b74181976211845e5416f88ae00445858317178d011622b8491090a05bc0cc8fd30302) (q (ReplayFast.packedGroup 6 0x287c004800d12e2042c1f881a71736215c5e29131143a285454a8435154502960108009001a25c41f88a1f1c02286a004c021014a004409e8a13088e0024127832100ee07b468e4009804200440c58a15001203c4062418b8042004400480f1143a1bc4052872b0a160a644ff813d1426111c27992cb0042286c177818a827b00840088009027a07d4508413d80420044052800901e22874224813d142a13cc9658679143504f6010801108420f5c00480f1143a1bc418f812181c21da43e887e904f20482052c021027a12ec07880091546004450e8439014a0db4509413d8042004409e8a1303de07c209ec021002228440fa800881e300840088009034e03c4508832100ee12c40f98a1306fe07dc55183a5143602d45d48a1501c204f20fbc021002207cc50980f1142212c403b8321034e143c3e48a1506ce12d454a90d30d5222741788caa83eb0cf405185f283e7008400880f103da28440f781f12ad22854076c0e101d907c6010801103da01dc1908aa30512099467f41ef804201dc0088321088e2a8c144882883db00842fa40f1851600848008aa3004200240088a130c1218bc395828904ca18a40518da515363822062ca1d0ffe286a052c5e30de20f5c20f83232e6900260108009154600440628a11143e001c50d80a5142a118c50e962d0f6219dc2f08c48814b008425a84f30022287c00380c50012171450d83970a0617bc03b80f1196500260108011018a284450f80071436069cac58a1300120e6c50e877d142a115c27980a503dd00260108011143e1c0c0d380090f620ea426a826d01be2852004c0210022287c4ff81ed001107be9da8970818b00840088a1f018a287427a87b12002558c2f08aa3125a284a062c02103de5ba455185e30e1200840088a1f0e065ba427984bb000e286c28182ef11d21de491a897102260b4406241ef8042004450f80071436420c50a402d805a00c4110411d804204720f0c02103c106460f88ef3074606441cf41ed804200441d8401b80360ed437141e78042004418a82a9161603946a3419da49e186430a8350831300842b8414394fe0cdc0ce8ee4820b008405d404fac1e17c2010c1890042013cb6a81430209018e0318dc283c3010c577415d8022010c57d414f82ba053a0e8c01100862aaa08ac33707d902f61a090a68173334494b4009ab16002454d8dc28013001c0048e13138e02e40fc8f7e817302e405e8d131b863ed422496a881ff00e424f40f98ab218ea073c4570a0e52840dc811481bf13d4a5086f722960744b6a81d32c4a0e6c00040bb8e0602ec06f8123028a039c27a914b11761bbca50855f0785039e06f8123028a02ec00896d501ce356cac5932f062e1eea073c0e72daa112c6b040df81be0c940a240df81be16f40f340df81761c0c8a583250cee05148c691c70f0102ee0a681e10b7a02ec5468437002221dc06f80e10f020ea418680f881bf4ab493040bb83c20534008870327c608cc07f80bb01b2038406f8b05155613dc1d491d70d5207b207fc4a709662c141868b10817702ec23593e30466042c0f080112d462c141d48e91013102ee085811b0ed21db4825916f258a02ec07f41ed85aa1f04729822c81f300444d98fe31012202c40990bd22de1d6c4d8826f0bae1dc407c88bd0906573c05340f98022265c06f80f883c305342de81e103cf10f43ee41e18022053421e93e31625074623e8f7b08fa580a069c58f01a50726b6a8248802f0a8c00b41b18afe53da0d4c1c9047d066632e801303323f447e786331f0d067e0ea8074833b176420d41998c6a3e2c31886391f19064e0779448830b051c0dc4181897a033a08ac4b509ea1bdc8d88091022a5b541d48287076d04160828da882fb3ea41558e5682df36ec6eb81fb1b1d053e166809082730ae4ae14137830a0032097c435151904960088b08821f000409241059bc208046e14101800e1fec0808b0b0d9a2ac41808dfb28c21f72080d2331561029621080a481f30044135811b0216265a076c84709860da43f740e78022179a071c1a915fa10fc57540cb8b9a0d02062ceab1b65029695d965101b21f4447f408f86260002046c037093d021672482c7000101ee2108aea80f31084581406f806201dc0378449097608d202fcf550001016625f86e3292e0d42022c4492bf900a618b87fa80471364b8c401785920002006c043142d00260048017014a00840118029069e0d24080800d001200a41a78349020900a60048021002e029401185332682023402780e70851005e027801701ce088200bc00900420d241a78101231a008c867848b0a46003632882848013013c0048021000e1c0c199966906a6003454180c5238a209c124400d866621d400b808e8013433c36384910042141c00487030666526c00680b702ce28bc2a582ce801b1c0c06284a509e6471400a947d059e0a5a004c139219e122c36486c7092e33a401080072daa1c0c199949b290e005c2ec854f08ee14040628341000a00542798517238a15a42ae80ed08220f2414b941b0c4e01dc00680cb0011005e199835329361c0c86786c7092e126c2458ce9004228bc0b3851b0ca246fc14281af038a05c402c810e80130a046504007a1a2005c33b800900521c0c9a4861f0c420d4402280070301011600b80090d8613cc888868f06c1) (ReplayFast.packedGroup 6 0x146c4548489025a103c275830480df148c29084891c45015e03784470cc601c426c80b901e2015c94b40b980e213d426e84d700de047c22386630c3617349cf801924f255b41cf8563022a1d84185844724f20c641498139023101c601080c32b160ce403884470a42030c0378135111202b2038c44700de4e7c93c956d0cc6173400c80f1017230b40388be4817302e41db411f82b2055c07840c3888e198c30d85cd00de4e7c93c956d024a047c28d848910ea0ef418585550ac6030a08fc4f509ba136c09284470cc6186c6198167077a02fc08f412580de4e7c2238663024a049c0298166824f137426d845b088e562c281812720c6051c09d8515093a1b040d88302828f12340988522824f137426c90e8824b111c33185cd0a42146c244848d02460494a1e8410824b15142988447011604b41bc41238042111c45441218c363e62078c80103b60022074c2930ba901be03780e92daa0cba037c44701e2117c19792791f964e5400c806f00ee09ec038c3b7088e198c30d81d324f207fc1ca8e63014d01be078832f088e49e49ca8fcb036a21ec018927900de01c4992816b28be088c08cc1e7000103c6223812101e2055c43d80310cc6173430d833502321112078c1210246192c2e683b7028e03c2091c4470245048622385630242048e2f28663256a5242090c563023d00562e9854f0a52001400a8880823f192cb07411982ae06d42ad86f909ea0e9c3914115841a03c622280ed8a0606d427a81b881d3111c93c93952d5100d622392790cca00d42b59395039209ec03b4035888e49e49698033201644a402380b702ca56340c681fe802f14b4297862d088e49e400b856b00720dd41c284bb201644a492340178a5a14bc316844724f2193c2d485ab0b5a00240748017032a00d4a2f818f033e0542074c44724f203a401a8e0281d30084177817a80d301a400c403b8076314a073c5b5097e1a7463d913d23f20e02071c02103b1037e01080431629033e01081b30409030e0c883cd003102d629a81570a8a1ab40a7406189b213ac3924029802200a202ec329019d00be0178f128053008401485d11366042c9f080e280530084014859b00ba1834073405d804200a42cd805d144226ca02ec0210052166c0308b1f044a017400c85cb0f69017602e844301bd018602e8029014a402c0108225014a0e1422184bb2cae367c14380b51dca01841048dd680bb008401484390b3500a601080e9028a0084078802901ce028c1eb805d014a5ba480081250ff604843ca964314fd017601480c301cd00a607680212b162c7c078850b097640043fd8299232e12040148aaf10b2002413d87af0b720eb40b5806d022201745ef40f1804203a4210823901ce562c25d889f06d6402c26b8135026249040d891c481db008400c823901da049493c844701ce028c16940c38042108405183f5163e30e4b7183ff04ba1d443e880090cda030caae801900b60d9c49540e981e203a407340f1804203c42238605024a1edc997801881e300842cd843901e212ec8a68443070a13646af9657082103c60108019231a359c0929357288903a6010918d024a18342cd932f003202bc30896e3163d039e010801115fd038e010857281bf008493c8ddb161220c48fd402980421fec01485e90999033e085866b024d02be01080a52dd6008405281450042562c00380a5003202bc43b89b3135626b406f877d136902be010958b0032033c57c8369015e3b3a067ca69003102ee010815c816b00840038b230ff5029698f833709364b0c04e80190962019433693f10ea9020606680a680f7019c004404da63e008419b849b029a3fba00cc0110031012e19383508033008400c80f10a16012c57a8299154a01ec25e804d15da2bdc25380e12176465c508885905c6033c85e901b04a6119c18e816b0b0e19dc1488af1059e182cace853f1bc50066010804d15da03c409189a9094e01ec0258af711f61afc19590bb1422006455281970c8a39348f840198d3a0b8c00c407b8042013457680f109f65024010804d15da13ec57a867d00962bdc37884ff0656465c2fe90e102322162026c02100f603c493c8af500962bdc02680a5088e0794578407b8042012c57b832b0d7e03c427988fb016a2a54ab484fb014a01ec08f8da301465b8c41a86130fca4abc1ad825100b60c841e386a90b42060c04040b5804203c425a84f315ee23ec57880b520aa06ac27d404b804203c447d818b01762bd427a962d294219dc2af91c715da039c93c800b0096188422640bb804203c400384fb0176420c57640bb8042062c57880f1000e13ec09189a902922a9428188fb08ae13cc25a8113017637ec7728703066e27c40f581e909e2538c47483d514221f840b480e9068a045404e80ab01c505a625a816909e6460c8f982b70c7602f41a085770cce07720c5c02101e223ec0c58aed034e037e27a94a109a609b406f41a78042062c57680f1000e13ec8418af483170084078958b024626a422b84f32769038e05280e3277d048e010928515da03c409196ea81e300840f0877127c603c209ec0212dd503c6010801115dd03160108286814b00842fd400d80420532004c01100420294004800d12e2042c1f881a70f9e0ca4898904b142a201c91b88150952286c50883d91fca2a8a052c021014a))) (q (ReplayFast.packedGroup 6 0x8cac584470062186c2aa81e91fb2014c0ff86170a06146c291866509ae13642088147026a12748e2965b01f2005c06d405780c200c422380230aaa186c48180410c2e55a4008815b002a09ec0ff81d903620cb41a8805680c300c422380230aaa240c02095690022005430e936304f6076468e832d03ad010601895690036005422383850976554492383d100720882018d5690046056c00d844703fe014c01892cb0082018400c8811070a12ecaa890f7229a16ac1c9942d191a511c1234061806255a422392cb009743640534041802a311a018c4d926be00642238fc309ea008c0ff95690022056c00a865b0cc2162c2378031008216dc0ec814500960cb2018c03103ae376a020c0a7005219f405380290d7a00de1b493728047111c93c801b002a02dc223802326ae00e41c2819a8047006c00a81c1016e111c011803700c213d49848489081e5b5432780688047006c00a80b72daa0104aa88019003600540e080b7088e09ec668800900ce015c96584d91f86063c2ff864f0ab21b742fb80230c765c4c042405780121c2400c80292df227ba020d5510032006c00a81c10e4200dc196804104f601ea020c01b002a072201bd5510036005405b81c1088e0044018d6d504f606c200dc015088e010427993410036018c00c8031006e01bc038827b00ad01c60a281c7022d01be01b825100c6006402084f309b2111c10280cf0aa6071c0e18489092e1bac04040378062018c00d8447008213647e184f309ea136c26b8157002a140c05681ad0cca1984760808903fe014c30b84c102ea02ac0a38423048600dc06b848b07a500c602084d9088e01bc208838d006101be02380318062018c00a844700ea07340e2866480c70104279934109b2111c1c284bb14be55441e48031039a533200dc04109e64d0426c801b14be44a4aa8401b888e006c00a96d509de084412a403782ae1574031830a8037132c01b96d50126084403f801a80c70fe40b593988037111c02084d90822125c24c84890826185c04a8fc309e613d426d84d702ae0054a3e86650aba0c2c03185b707f2006a031c55d0a064e640e5816b00021ac40be4041813601040388015088e196c031809b002a048c055808b035a09ecab1806e8117026c045861b0c2e018c281808d03fd01a622392cb005209ec004956300d201dc4f78018811b055c0bb817506c60e22031c447002a01c404d808d00c6196a08bc39f02de045c1ce83a3195d018e0e8885300c5074632f84c10359008601081d0825f008409741018042040209bc021026d04260108108812f008404b4079804201e2028c02100a1034601080d083b300842f741d780420fa20ddc02104b506ce0108a788363008416e41af804218020d5c021098d069e01082c4834b0084546403d804200f20cfc0210375065e0108282832300844db418d80421fb20c5c0210fe1062601087dc82ff00843eb417b80421d120b9c0210ee5040e010810282e300845c441698042206a0b3c02108d905960109228829700840a5415d8042285a0acc021121905460108908829f008443b414d8042242a0a2c021036504fe0108288827700840a2413980420baa096c0211605049e01089aa824b0084586412180422c1208fc021162504660108b0a822b008455540ef804226ba076c021136103a6010899681a7008417740c380420ce205fc021156502e60108b06816b008458a409b80e20054223866500e2111c965889f0032026c13d802900121664033802100ee0bbc683409b8042111c038889f20b600640d981c5073e06bc00a809b0e4a055c0c4817302e2111c28d85e50912048409f86170aaa03a4185409b89d6026a038c4472596227c03880b507c202e40e681c7056202b205cc55d0b8625442bd8414816b111c04dd2c9082101c622380710a42186c30b855d0a0600840458157028a04b41c44071888e1484038889f088e4b2c281805303fe04b40558135013613ac28081752882105a04dc55d1f86103c2e1848f02fe05aa038c041113e00540d681c700df01dc00c844700af3e4c0044041806e1f0a00ac021002a111c02b864700de179409a8dae802b005404880c300e2026c02b8647088e1364207838d1f8613d426e84d706d649e4ab685e50aae173c0b38445185a04540204015818601c404d80570c8e111c26c840f071a3f0c27a84dd09b60dac93c956d0bca155c05c85b7016a02fc0e58305185a0054020c0890082090a05fc057017216dc061807109ea137426d844724f2155c646853b017e0c1205cc07100ae191c22384d91f860dac2ab85c300e2136443a816700ae191c223840f092e3f0c2ab85d306a202e2061c0570caa111c32385e52e26074c03884d9081e125c7e184dd09b649e42ab80ef060a174c05c863b238902e600a88650349026e02b8647088e1364207838d09ea0dac93c80b925e607340ea809b02f502e602b864706d601da04dc5b703aa0734820808480e3111c02b864706d617942ab851b09122f34038804700ee310497985a1039a05ec31d808480e3008402b8647088e146c244840f09da13ac43a8305060622a401080570aae111c28d848509122f3408a92cb24f203b482080d3185a191c1b5956d0bca195421181ff00820ad404d81d7001217bc67c40578042111c02b864b0bca4ad40378e1702ce) (q (ReplayFast.packedGroup 6 0x44a06805d016900169a0803f0ad2371c01c800500761a6c8c3830d003e18ac106800f0a12138c0d7400f803e00fc2b48dc7268200ec34d862b007200147eb8157003a461c82d84b7001e01241d7804f191d00ee01c801f00cd00e69a0803b20b600e455b856902ae007c01e403b807215a482d934102ae007c01d9065007b169c005403b803e00e42b7803f0ad2371c39184c90dee00f421c8fa2807300e49a0905b096e00fc2b48dc702ae003c00f803b001601443908723036a138437b806902d600f401480090b2a3e92034d34120b612dc293906503be013c84b40518ad24d040ab801f001600e40078ab703be16142c1926900a206d47d3801280a349a40cc4049803e12dc0ab907b07060ae40df403b803e1a6c00e86e8807300fc2b48dc7003e084c62340338a0e1b2424e400f806656ac02884f700de012401d8033003e0444b699257001e47240de9187007204fa028c4f7009200ec019801f022209ec0e7807307760efc03486fd05a236c40288401164610e40094073809200cc35b862a80df00ccad5827300933f2c64c804880a304ec28e84008093435c1d983bb0066007c1a38dc71f9600ec1b3804924f201440068eb280a31a6c09c4049809212dc8388091003e06d41a38465027201a418782a4809312dc02d907101b206fc151810f01fa25943af403b8066007c2b49341240a371c01d804903520142034c50309be13842718505172a04a2028c01f036a49e42008fa2809f0c3cae44049842e084c002816b299a068a01dc03b038a2adc390403ba40a4d0440f92790cca10040068ed4803f014401d801f00925b54034403b803e00ec06380f280775b540b3801f00922f640dc8d86803f5b5406280490dfa007c32b8724803f013c0a2803b038a1bf40e3858d003d00ee062804f009200ec37e96d50e4a195c037403badaa00ea037c049179e2f440dc404f809e10cc00c40518092311a027d6d5009e00346b3404fa0020312024c4f5001a39ea023c431003100be27b95ac803f373c6588dd5079a01ba00bc01100e601d40c6804f00ee0dac03b844300ea014425e801701a23b6c017909b200e136427284eb09da0f7c1ee86252d1a168c83d804920de41b407b801f01860354181402f802e01d476d807708860e140c68051097a140c0d980d100fe41bc9cf845709e618140178047010e50341ee81890152101203fc09d00ea01dc0c68051002e06cc2dd812b001101de03b8017036601d4a76818c80ef01d40c68265003210fc3a8919280eb014400b81b3002a062c21080a3297601163ef87e70f5e1d6caae8367008a5b3400c404591220112028c01100ea047c00b8051002600540c58421036601dc1b3807f2ab901de00b81b3002201d408f8051002600540c58083010210845ed80d9023601dc3b44081802201d408f801700a2004c00a818b07ae10840d980290d760202041c01100ea047c00b8051002600540c5842107ae06cc01486bb02320384abd808189a24a3203fc7d100ef1e54a5d4051802e06cc008862f00a201d408f80292dc6062c21c8077003201ee25d836c80ef182c980882f0eb21ed203ac017036600a40218e010311005e00b801100e704740c493e3023d005e008801700e602bc0844073802e042400b813b265d005e00880070052029425d810101a201cc08c8455117a1f648e38b630eba131433b8367083a0df4082892114064c7c0a194eb0a2e595c5358177265a15ac00b8c1c80e7029427996e92ac60634027c60d0315000e001869d00021a6c006819280071c840da96d50e4206d40278145279e195c32a967d039e06dc0478002809f1c840da804f1b0e074c063967d01ce01dc0a28009001a07649e1405f8b6e198a02ac0fb003100e609c805e800b0b0402a400380063edc68981a11e89000e00181451f6e344c7a28fb51b86084403d8f1f00e63ee2001c07504f6000c00280391b85001682d90930391000e03a827b00fe03fc6ad8e17000652d425b836f0166591c15e813108160014325967e800b02dc0e18db4800702040018005016200540064081a6822e2c0e4407f9a2603d47da407b828a085203ac3cd073e0062038c13b014a003408287031bf60cdc77289c505220a4c1ed81eb06e22d2a037c3a1003101a61db8bad0309019e069816b0271018e96b819680c30b8cb0640598022049a02bc5b5249e1b0c25f970f033a1a8402c853707d5014e3d8962d0abe46d4065928e809700d404b93dd0d52043a020c591018100d600880ec80631b0c30f862106a20a3a011c16d0221006e008812c802f075406940158046006400b801b002a00c46b6946b044200d4327836a806b005400d80172ad2008c00c84bb070a111c1e493950aca00d2018c0230032005c00d801500da07240184023802e111c011403184f60442011c3912d5210cc6ed401780820064ab48017097a012a00bc041003200c430d86172ad2008c008815b00360054ac58447002e12641c6840d00ae24dc327851b26121374030806304f6014c0ec800908a205040af831b03ae06ec03383510659019e01484af0b3203ac053406380320aec6ba8ddb000a0e8c1ce8375195d01860ff802280af008c01880150036088430b8083002e103424c80410032186cab4815b03fe014c7ec92c305e606541a8804a802f005400d80570442) (ReplayFast.packedGroup 6 0x2800f000600340008013014a001c00b800b0061001e0098007005202940cf80110292420c08780b908ae13cc19f8ee5276a14340f583610179000600780030002029400390012dd2009400b4001800600540078001001a010c00880790036028c1eb801f001209ec010802909fa00648008017003a06aa010c3d7008a0ff496a86070032112402f401f83c61d443aa879522de0fec23c921a803b004400a801b07ae01e400e85e107de1f443ea87950fee45bc96a802b00320b8c9e5401d82d609ec00880230aea00b409280610079003600f801d002d000e000800f0022013406f4001801e0084021800d00060074195934510b645bc2408009000a1cac0098299000200440b5827b004e16dc171858700c2016c3c381210d4605e2013c72b00260004240800902d60cac9a2885b22de1fdc01482f52896120c79980271cfd000e010800d0022003c19586bf008605640a880050e56004c00b801f000606d4014802f09661d742f590bb13f643bc4228009078e0b5c39986d11e6609ec334822f0b923a8a010c0050e56004c0198021002d00ce002872b00260cac007804305321bc49a284810002216442d800921ea1fdc8b7943b00560b8c0c08586805700a40a9925b2b66120a012c0292106029a010c01f1205003e002800f004a001c25e8013002a04f40b284f5002e00ac0c8805900421afc086402b80220ca442b8038804b003c0028025002e001400880330182053407788571e9e48d405a80010ef200ac8b7815d00ae0152019c0171fc6202c8b784ad000a00449f180ed029e482cb819701032200040158008804b000c01a93e30131003e0078025006600a404f923525821de48b7802f805e512c00c4033804a003c00f8029000a004407681a5036a475485a4025801e007c0028011004a240c0764025801e007c0028329120600a40088013009658b2007c029000a004400b800f006a48d4841809f25821de402080b8801f04ec008800f002a02cc0b98df6801f003c04f810b002e00a435e8329246a58f43bb8779001242f43fb917709665bbc7ff81611e660b6c000805b04f605ac2c5818301e1003e00b8029002206947f190b522ea1d0440486770206036400c87af096e11d438a843706ce5a92002c62f000a003c012803b005201f40199083002d00ce317807d00521af401f80190b2600ccb168677006d00ce0198028807f13d40b8403da10600a201dc005000e0094007803b0f02064493390548077003c0028007004a008400891390efe218482a8039a8ae0492019c033246a0644a779554806702843bc4025800a003c09e402186560ca40c8400b8f6258b42af84bb1072007c22b86a90122014c0058133070e00ca007c005001e005c0109623005212d427a8ac311d2006442d9055164600e2010c005001e005c27a826500424154305885b10ba45bc41581531936106401240218062008401cc60d0516006a018d62d000e2152012c6410bc2311a010c019014a0994018400f84ca003c0108025003200c6032843f0062415442e8757019100c600880cd024900960078025000900860078005004200961328163084a10e403d801a8043142c14c8019158610fc01480210d465cec63680d906ce4664983875e804300440f280be801f1c24002862f000e00a484194e300fa00242798457000e37ec33d80710601001600780210c5e0014417875908020994a9e8168800b003c002860714fe0082002c00f004202940028029008618bc0128843211e10041328641020e00be00884b3090622f480b80d902420b5408a40258c5e100400780050052010c017802524ea1c82012c62f020e0092017c5e1004b099432040218022003c06f905510ba20ac42d917722de1fdc002832b0c1600a435e804324b60b5c33b828d004a008414f80dc804b00a449f8062800b003c0218011005e037c82a885b22ee001441f815c800b003c008802f01be415442e882b0eae216c8b7885921ea406c3058005008e00c49688011003200941718039034e130c4dd8e6e80730b8c00c86a3059e03648cc402580220064021802101ba0c5400b86fd030e048483f9187004a4652018c0110032037c021905b0062007c83f816b034e061c01040318022005c4b5829902d60452002c5bb097e004406f860b0c5e0994200860d17c2032405d801700b643dc7868367000a4c1c06c918702aa069c0728020805f003c317802f014a16ec25f86c30022038c28481690226041419b8dfb1dca429c381808913e22d5c01882592c12102487b806d080900c62dd84bf05c600c40b5929100d60772017c265001e029425f86c300861424317801102ba04dc09f81691dca429c6228b57187612740988984801f2884007401d862e165a007c1a5001e141c31780111fca204c3ad814b02fe0d7c427805b013a0074004813f1ee237b44c28c0f00525924a7a401d834a0044317817f1fca204c3ad835f00b6052c40487af025e003c00e80291daa114cb2485bb1ca20d9c1f985e102f652840178d66803b0694008862f02fe213c0a58fe5101a20ac097801d0032114c98085931d3e357c120893d040e3a4a00ec1a500223f94405916f003a5c0c074401d834a3f94405916f0fee20243d7812f0022120c45e80d90f0212dc3e382d506ce05ec1f9400f801e0694b2a8190801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38613 : (runProg 6 (evenMask 217) (s38613,get4 s38613 0) p38613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h16 h23 h27 h28 h38 h64 h72 h76 h78 h87 h93 h94 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u38 (R u14 (R u8 Z262 8) 14) 38)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s38613 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1110,Z5343,Z1110,Z1110⟩,⟨Z2022,Z6186,Z2022,Z2022⟩,⟨(R Z2784 u102 102),Z7099,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z4230,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5491,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u43 Z2222 43),(R (R (R Z6600 u64 64) u94 94) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2960,(R Z7308 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4565,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5772,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6824,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3145 109),Z7430,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z934,Z5207,Z934,Z934⟩,⟨(R u43 Z1792 43),Z5869,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2613 113),(R Z6951 u6 6),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R (R Z7666 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R Z1147 u94 94),Z5384,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u38 (R u8 Z2053 8) 38),(R Z6284 u16 16),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨Z2830,(R (R Z7171 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z309 8),Z4256,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1315,Z5507,Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R Z6713 u6 6),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2987,(R Z7338 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46),Z4596,(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z697 u6 6) 14) u16 16) u46 46)⟩,⟨(R u27 Z1579 27),Z5788,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R Z2485 u128 128),(R (R Z6880 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7465,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z999,Z5243,Z999,Z999⟩,⟨Z1853,Z6010,Z1853,Z1853⟩,⟨Z2661,(R Z6977 u6 6),Z2661,Z2661⟩,⟨Z3574,(R (R (R Z7753 u28 28) u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R u23 Z1164 23),Z5412,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u8 Z2069 8),Z6372,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2864 u64 64),(R Z7229 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4336,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1348,Z5632,Z1348,Z1348⟩,⟨(R Z2294 u76 76),Z6749,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3028 107),(R Z7372 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z776,Z4682,Z776,Z776⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5813,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z6907 u6 6) u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3317,(R (R (R Z7530 u28 28) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1025,Z5284,Z1025,Z1025⟩,⟨Z1879,(R (R Z6061 u6 6) u28 28),Z1879,Z1879⟩,⟨Z2677,(R (R Z7007 u6 6) u94 94),Z2677,Z2677⟩,⟨Z3637,(R (R Z7822 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3886,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u23 (R u8 Z1209 8) 23),Z5466,(R u23 (R u8 Z1209 8) 23),(R u23 (R u8 Z1209 8) 23)⟩,⟨Z2175,Z6480,Z2175,Z2175⟩,⟨(R Z2890 u128 128),Z7272,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4446,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1452,Z5648,Z1452,Z1452⟩,⟨(R u109 Z2320 109),Z6788,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3098,(R Z7401 u28 28),Z3098,Z3098⟩⟩,⟨⟨Z904,Z4715,Z904,Z904⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5853,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z6928 u6 6) u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3434,(R (R (R Z7604 u64 64) u94 94) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z1041,Z5308,Z1041,Z1041⟩,⟨(R u109 Z1931 109),Z6112,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2734,(R (R (R Z7033 u6 6) u64 64) u128 128),Z2734,Z2734⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,Z5348,Z1125,Z1125⟩,⟨Z2032,Z6220,Z2032,Z2032⟩,⟨Z2795,Z7115,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z232 65),Z4235,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u87 87),Z5495,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2228 107),Z6640,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2970,(R Z7317 u16 16),Z2970,Z2970⟩⟩,⟨⟨Z618,Z4569,Z618,Z618⟩,⟨(R u93 Z1518 93),Z5776,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6844 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3158,Z7439,Z3158,Z3158⟩⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z5215,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u107 Z1819 107),(R Z5953 u6 6),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R (R Z6961 u6 6) u28 28),Z2626,Z2626⟩,⟨Z3510,Z7683,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1152 23),Z5389,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2057,Z6304,Z2057,Z2057⟩,⟨(R Z2837 u87 87),(R Z7177 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z341,Z4292,Z341,Z341⟩,⟨Z1325,Z5611,Z1325,Z1325⟩,⟨(R u43 Z2247 43),(R Z6719 u6 6),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2991,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4612,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5799,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2499 49),(R Z6886 u6 6),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7492 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z1008,Z5268,Z1008,Z1008⟩,⟨Z1861,(R (R Z6025 u64 64) u128 128),Z1861,Z1861⟩,⟨Z2665,(R (R (R Z6981 u6 6) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3579,(R (R (R Z7768 u28 28) u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1168 23),Z5416,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2092,(R (R Z6400 u64 64) u128 128),Z2092,Z2092⟩,⟨Z2869,(R Z7238 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4352,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨(R Z1355 u94 94),Z5636,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2307 45),Z6757,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4692,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1656,Z5838,Z1656,Z1656⟩,⟨(R u49 Z2523 49),(R Z6911 u6 6),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7547,Z3328,Z3328⟩⟩,⟨⟨Z1029,Z5296,Z1029,Z1029⟩,⟨Z1884,(R (R Z6068 u6 6) u94 94),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z7012 u6 6),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3653,(R (R Z7839 u64 64) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4192,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u8 Z1213 8),Z5470,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2197,(R (R Z6492 u64 64) u128 128),Z2197,Z2197⟩,⟨(R u49 Z2902 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z505,Z4450,Z505,Z505⟩,⟨(R Z1461 u91 91),Z5652,(R Z1461 u91 91),(R Z1461 u91 91)⟩,⟨(R u109 Z2324 109),Z6795,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3102,(R (R Z7410 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z908,Z4728,Z908,Z908⟩,⟨(R u38 Z1742 38),Z5857,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2558 113),(R Z6933 u6 6),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,(R (R Z7632 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1076 93),Z5312,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1955 38),(R Z6132 u28 28),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u38 Z2754 38),(R Z7054 u16 16),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1133,Z5373,Z1133,Z1133⟩,⟨Z2044,(R Z6248 u16 16),Z2044,Z2044⟩,⟨(R u23 Z2805 23),(R Z7139 u94 94),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4240,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1286 93),Z5499,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u107 Z2233 107),Z6680,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2976,(R Z7324 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u109 Z659 109),Z4574,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u14 Z1535 14),Z5780,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6851 u94 94),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3176,(R Z7448 u28 28),Z3176,Z3176⟩⟩,⟨⟨(R Z986 u91 91),Z5219,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1837,Z5970,Z1837,Z1837⟩,⟨Z2642,(R Z6966 u6 6),Z2642,Z2642⟩,⟨Z3553,(R (R Z7688 u28 28) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3832,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1156 23),Z5404,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u38 Z2061 38),Z6330,(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2841,(R Z7192 u28 28),Z2841,Z2841⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4307,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1333 u28 28),Z5615,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6725 u6 6),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2995,(R (R Z7358 u16 16) u28 28),Z2995,Z2995⟩⟩,⟨⟨Z755,Z4652,Z755,Z755⟩,⟨(R u93 Z1601 93),Z5803,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2508 113),(R Z6893 u6 6),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),Z7504,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1017,Z5273,Z1017,Z1017⟩,⟨Z1866,(R Z6034 u6 6),Z1866,Z1866⟩,⟨Z2669,(R (R Z6995 u6 6) u28 28),Z2669,Z2669⟩,⟨Z3614,(R (R (R Z7781 u64 64) u94 94) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1201,Z5436,Z1201,Z1201⟩,⟨(R Z2100 u72 72),(R (R Z6446 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2876,(R (R Z7247 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1371 27),Z5640,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2311 45),(R Z6771 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7384 u16 16),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4698,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1672 u94 94),Z5842,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2530 49),(R (R Z6917 u6 6) u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,Z7572,Z3392,Z3392⟩⟩,⟨⟨Z1033,Z5300,Z1033,Z1033⟩,⟨Z1888,(R Z6080 u6 6),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z7018 u6 6),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3671,(R (R Z7847 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4196,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u8 Z1218 8),Z5476,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2203,(R Z6562 u28 28),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R Z7297 u16 16) u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z509 u76 76),Z4461,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1465 u76 76),Z5757,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2328 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),Z7417,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z923,Z5198,Z923,Z923⟩,⟨Z1777,Z5861,Z1777,Z1777⟩,⟨(R u49 Z2578 49),(R Z6939 u6 6),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3456,(R Z7647 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z1096,Z5320,Z1096,Z1096⟩,⟨(R (R u38 (R Z1968 u6 6) 38) u46 46),Z6152,(R (R u38 (R Z1968 u6 6) 38) u46 46),(R (R u38 (R Z1968 u6 6) 38) u46 46)⟩,⟨Z2769,(R Z7060 u16 16),Z2769,Z2769⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1142 u94 94),Z5378,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2049,(R Z6264 u16 16),Z2049,Z2049⟩,⟨Z2818,(R (R Z7151 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4247,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1307,Z5503,Z1307,Z1307⟩,⟨(R u107 Z2239 107),Z6696,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2983,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u14 Z677 14),Z4582,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1541 u29 29),Z5784,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨Z2479,(R (R Z6868 u64 64) u128 128),Z2479,Z2479⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7456 u94 94),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z992,Z5238,Z992,Z992⟩,⟨Z1843,Z5984,Z1843,Z1843⟩,⟨Z2648,(R (R Z6973 u6 6) u94 94),Z2648,Z2648⟩,⟨Z3561,(R (R Z7732 u64 64) u128 128),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1160 23),Z5408,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 (R u8 Z2065 8) 38),Z6352,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,⟨Z2853,(R (R Z7201 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u8 Z359 8),Z4311,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1341,Z5621,Z1341,Z1341⟩,⟨(R u107 Z2271 107),Z6733,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2999,(R (R Z7366 u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z772,Z4672,Z772,Z772⟩,⟨(R (R Z1623 u87 87) u91 91),Z5807,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2512 113),(R (R (R Z6900 u6 6) u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3260 u128 128),(R (R Z7522 u28 28) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1021,Z5279,Z1021,Z1021⟩,⟨Z1875,(R Z6044 u6 6),Z1875,Z1875⟩,⟨Z2673,(R (R Z7002 u6 6) u94 94),Z2673,Z2673⟩,⟨Z3618,(R (R (R Z7793 u64 64) u94 94) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨(R u23 Z1205 23),Z5440,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6460 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2885,(R Z7257 u94 94),Z2885,Z2885⟩⟩,⟨⟨Z459,Z4432,Z459,Z459⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),Z5644,(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u109 Z2315 109),Z6779,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4704,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5849,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2550 113),(R (R (R Z6922 u6 6) u16 16) u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,(R (R (R Z7596 u28 28) u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨Z1037,Z5304,Z1037,Z1037⟩,⟨(R u45 (R u38 Z1898 38) 45),(R (R (R Z6098 u6 6) u64 64) u128 128),(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨(R u113 Z2720 113),(R Z7024 u6 6),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3677⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),Z4216,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1238,Z5480,Z1238,Z1238⟩,⟨(R u43 Z2212 43),(R Z6588 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2947,(R Z7301 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z556 107),Z4468,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1507 93),Z5768,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6819 u28 28),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3137 109),(R Z7425 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z930,Z5203,Z930,Z930⟩,⟨Z1781,Z5865,Z1781,Z1781⟩,⟨(R u113 Z2603 113),(R Z6944 u6 6),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7654 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1102,Z5324,Z1102,Z1102⟩,⟨Z2017,(R (R Z6166 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2778,Z7074,Z2778,Z2778⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z5345,Z1113,Z1113⟩,⟨Z2025,Z6190,Z2025,Z2025⟩,⟨(R Z2785 u102 102),(R Z7108 u28 28),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u65 Z226 65),Z4232,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1249 u87 87),Z5492,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 (R Z2225 u11 11) 43),Z6620,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2962,(R (R Z7310 u16 16) u28 28),Z2962,Z2962⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),Z4566,(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨(R (R u93 Z1515 93) u94 94),Z5773,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6828 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7433 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z936,Z5209,Z936,Z936⟩,⟨Z1807,Z5870,Z1807,Z1807⟩,⟨(R u113 Z2614 113),(R Z6954 u6 6),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R (R Z7672 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1149 23),Z5385,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2054,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2054,Z2054⟩,⟨Z2834,(R (R Z7172 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨(R u23 (R u8 Z310 8) 23),Z4274,(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨Z1316,Z5508,Z1316,Z1316⟩,⟨(R u43 Z2244 43),(R (R Z6715 u6 6) u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2988,(R Z7339 u16 16),Z2988,Z2988⟩⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R u23 Z1580 23),Z5796,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R Z2486 u128 128),(R (R Z6882 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7474,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z1001,Z5244,Z1001,Z1001⟩,⟨Z1856,Z6012,Z1856,Z1856⟩,⟨Z2662,(R Z6978 u6 6),Z2662,Z2662⟩,⟨Z3575,(R (R (R Z7758 u28 28) u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u23 Z1165 23),Z5413,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2080,Z6374,Z2080,Z2080⟩,⟨(R Z2865 u64 64),Z7230,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4346,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1349,Z5633,Z1349,Z1349⟩,⟨(R u45 Z2303 45),Z6750,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3031 107),(R Z7373 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨(R (R Z1649 u16 16) u64 64),Z5814,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z6908 u6 6) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3324,(R Z7534 u94 94),Z3324,Z3324⟩⟩,⟨⟨Z1026,Z5292,Z1026,Z1026⟩,⟨Z1880,(R (R Z6062 u6 6) u28 28),Z1880,Z1880⟩,⟨Z2678,(R (R (R (R Z7008 u6 6) u64 64) u94 94) u128 128),Z2678,Z2678⟩,⟨Z3641,(R (R Z7826 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z4189,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u23 Z1210 23),Z5467,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨(R Z2176 u46 46),Z6486,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z2891 u128 128),Z7276,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u12 Z475 12),Z4447,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1454,Z5649,Z1454,Z1454⟩,⟨(R u109 Z2321 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3099 u128 128),Z7403,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z905,Z4716,Z905,Z905⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5854,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z6929 u6 6) u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3436,(R (R Z7617 u64 64) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z1042,Z5309,Z1042,Z1042⟩,⟨(R Z1939 u102 102),Z6116,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u38 Z2748 38),(R (R (R Z7035 u6 6) u64 64) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,Z5349,Z1127,Z1127⟩,⟨Z2038,(R (R Z6230 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u23 Z2796 23),(R (R Z7117 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u65 Z233 65),Z4236,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1253 u72 72),Z5496,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u107 Z2229 107),(R (R Z6650 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2971,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2971,Z2971⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4570,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u14 Z1531 14),Z5777,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨Z2435,(R (R (R Z6847 u28 28) u64 64) u128 128),Z2435,Z2435⟩,⟨Z3163,Z7442,Z3163,Z3163⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5216,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u107 Z1827 107),(R Z5956 u6 6),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R (R Z6962 u6 6) u94 94),Z2628,Z2628⟩,⟨Z3521,(R (R Z7684 u64 64) u128 128),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1153 23),Z5401,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u8 Z2058 8),Z6306,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2838 u87 87),(R (R Z7179 u16 16) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z344,Z4296,Z344,Z344⟩,⟨Z1326,Z5612,Z1326,Z1326⟩,⟨(R u43 Z2248 43),(R (R Z6721 u6 6) u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2992,(R (R Z7344 u16 16) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R Z750 u11 11),Z4614,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5800,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u49 Z2505 49),(R Z6889 u6 6),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,(R (R Z7500 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R Z1011 u28 28),Z5270,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1862,(R (R Z6026 u64 64) u128 128),Z1862,Z1862⟩,⟨Z2666,(R (R (R Z6992 u6 6) u28 28) u94 94),Z2666,Z2666⟩,⟨Z3601,(R (R (R Z7775 u64 64) u94 94) u128 128),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1169 23),Z5417,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6412 u28 28),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2870,(R Z7239 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),Z4356,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1356 u94 94),Z5637,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2308 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3047 u91 91),(R Z7377 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4693,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1657,Z5839,Z1657,Z1657⟩,⟨(R u49 Z2524 49),(R Z6913 u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨Z1030,Z5297,Z1030,Z1030⟩,⟨Z1885,(R Z6074 u6 6),Z1885,Z1885⟩,⟨(R u49 Z2693 49),(R Z7013 u6 6),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3654,(R (R Z7841 u64 64) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z177,Z4193,Z177,Z177⟩,⟨Z1214,Z5471,Z1214,Z1214⟩,⟨Z2198,(R Z6498 u94 94),Z2198,Z2198⟩,⟨(R u113 Z2921 113),(R Z7294 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4451,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1462 u76 76) u91 91),Z5754,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u109 Z2325 109),(R Z6796 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3103 u128 128),Z7411,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z920,Z4732,Z920,Z920⟩,⟨Z1755,Z5858,Z1755,Z1755⟩,⟨Z2574,(R Z6934 u6 6),Z2574,Z2574⟩,⟨Z3452,(R Z7633 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u93 Z1077 93),Z5314,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u38 Z1964 38) u46 46),(R Z6134 u94 94),(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,⟨Z2756,(R Z7055 u16 16),Z2756,Z2756⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1134,Z5375,Z1134,Z1134⟩,⟨Z2046,(R (R Z6260 u16 16) u94 94),Z2046,Z2046⟩,⟨(R u23 Z2807 23),(R (R (R Z7144 u64 64) u94 94) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4244,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u93 Z1287 93),Z5500,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u107 Z2234 107),(R (R Z6688 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2978,(R Z7326 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4576,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u14 Z1536 14),Z5781,(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨Z2472,(R (R (R Z6855 u64 64) u94 94) u128 128),Z2472,Z2472⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7451 u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5220,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1838,Z5972,Z1838,Z1838⟩,⟨Z2645,(R Z6967 u6 6),Z2645,Z2645⟩,⟨Z3557,(R Z7695 u28 28),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1157 23),Z5405,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u38 (R u8 Z2062 8) 38),Z6332,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨Z2844,(R Z7193 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4308,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1335,Z5616,Z1335,Z1335⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6726 u6 6),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2996,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z756,Z4656,Z756,Z756⟩,⟨(R u93 Z1602 93),Z5804,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2509 113),(R Z6895 u6 6),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3236 u64 64),Z7507,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1018,Z5274,Z1018,Z1018⟩,⟨Z1867,(R (R Z6038 u6 6) u16 16),Z1867,Z1867⟩,⟨Z2670,(R (R Z6997 u6 6) u28 28),Z2670,Z2670⟩,⟨Z3615,(R Z7782 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1202 23),Z5437,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z6448 u64 64) u128 128),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2878,(R (R Z7248 u28 28) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4429,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u28 28),Z5641,(R (R u27 (R Z1381 u11 11) 27) u28 28),(R (R u27 (R Z1381 u11 11) 27) u28 28)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6774 u16 16),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R Z3076 u28 28),(R Z7386 u16 16),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4700,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5843,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z6918 u6 6) u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,Z7573,Z3393,Z3393⟩⟩,⟨⟨Z1034,Z5301,Z1034,Z1034⟩,⟨Z1889,(R Z6086 u6 6),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R (R (R Z7021 u6 6) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,(R (R Z7850 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4202,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1219,Z5477,Z1219,Z1219⟩,⟨Z2204,(R (R (R Z6568 u28 28) u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4462,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1503 93),Z5758,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2356 109),Z6806,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3117 45),Z7418,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z924,Z5199,Z924,Z924⟩,⟨(R Z1778 u102 102),Z5862,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6940 u6 6),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3458,(R Z7648 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z1097,Z5321,Z1097,Z1097⟩,⟨(R (R u38 (R Z1969 u6 6) 38) u46 46),Z6156,(R (R u38 (R Z1969 u6 6) 38) u46 46),(R (R u38 (R Z1969 u6 6) 38) u46 46)⟩,⟨Z2771,(R Z7062 u16 16),Z2771,Z2771⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3774,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1143 u94 94),Z5379,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u38 Z2050 38),(R Z6270 u16 16),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2819,Z7152,Z2819,Z2819⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4248,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1312,Z5504,Z1312,Z1312⟩,⟨(R u107 Z2240 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2984,(R (R Z7333 u16 16) u28 28),Z2984,Z2984⟩⟩,⟨⟨(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),Z4583,(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u6 6) 14) u16 16) u46 46)⟩,⟨Z1572,Z5785,Z1572,Z1572⟩,⟨(R Z2482 u128 128),Z6869,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3189,(R Z7457 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z993,Z5240,Z993,Z993⟩,⟨Z1847,(R Z5992 u28 28),Z1847,Z1847⟩,⟨Z2651,(R Z6974 u6 6),Z2651,Z2651⟩,⟨Z3564,(R (R Z7739 u28 28) u94 94),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1161 23),Z5409,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2066,Z6354,Z2066,Z2066⟩,⟨Z2856,Z7207,Z2856,Z2856⟩⟩,⟨⟨(R u8 Z360 8),Z4312,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1342,Z5622,Z1342,Z1342⟩,⟨(R u107 Z2273 107),Z6736,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3005 43),(R (R Z7368 u16 16) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z773,Z4674,Z773,Z773⟩,⟨Z1625,Z5808,Z1625,Z1625⟩,⟨(R u113 Z2513 113),(R (R Z6901 u6 6) u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3261 u128 128),(R Z7523 u28 28),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1022,Z5280,Z1022,Z1022⟩,⟨Z1876,(R Z6048 u6 6),Z1876,Z1876⟩,⟨Z2674,(R (R Z7003 u6 6) u94 94),Z2674,Z2674⟩,⟨Z3619,(R (R (R Z7795 u64 64) u94 94) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u23 Z1206 23),Z5441,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6466,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2887 u128 128),(R Z7263 u94 94),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4435,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),Z5645,(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u109 Z2316 109),Z6780,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4708,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5850,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R (R (R Z6923 u6 6) u16 16) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3399,(R Z7599 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z1038,Z5305,Z1038,Z1038⟩,⟨(R u45 (R u38 Z1899 38) 45),(R (R (R Z6100 u6 6) u64 64) u128 128),(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨(R u113 Z2725 113),(R (R (R Z7026 u6 6) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3679⟩⟩,⟨⟨⟨Z194,Z4220,Z194,Z194⟩,⟨Z1240,Z5488,Z1240,Z1240⟩,⟨(R u43 Z2213 43),(R Z6592 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2957,(R Z7303 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4554,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u93 Z1509 93),Z5769,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6820 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3139 109),Z7426,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z931,Z5204,Z931,Z931⟩,⟨(R Z1782 u102 102),Z5866,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2604 113),(R (R (R Z6945 u6 6) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R Z7655 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1104,Z5325,Z1104,Z1104⟩,⟨Z2018,(R (R Z6168 u64 64) u128 128),Z2018,Z2018⟩,⟨(R Z2781 u102 102),(R Z7085 u28 28),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1122,Z5346,Z1122,Z1122⟩,⟨Z2028,(R Z6198 u94 94),Z2028,Z2028⟩,⟨(R Z2786 u102 102),(R Z7109 u94 94),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z4233,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5493,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2226 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2965,(R (R Z7311 u16 16) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),Z4567,(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5774,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6834,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7434 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5212,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨(R u107 Z1815 107),Z5871,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z6958 u6 6) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,(R (R Z7677 u64 64) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1150 23),Z5387,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2055,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2055,Z2055⟩,⟨(R Z2835 u87 87),(R Z7173 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u23 Z314 23),Z4276,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1317,Z5608,Z1317,Z1317⟩,⟨(R u43 Z2245 43),(R Z6716 u6 6),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2989,(R Z7340 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z4602,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u23 Z1581 23),Z5797,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2491 49),(R (R Z6883 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R Z7485 u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z1002,Z5245,Z1002,Z1002⟩,⟨Z1858,Z6016,Z1858,Z1858⟩,⟨Z2663,(R Z6979 u6 6),Z2663,Z2663⟩,⟨Z3577,(R (R (R Z7762 u28 28) u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z1166 23),Z5414,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2081,Z6384,Z2081,Z2081⟩,⟨(R Z2866 u64 64),Z7232,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4348,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1353,Z5634,Z1353,Z1353⟩,⟨(R u45 Z2305 45),Z6752,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u107 Z3033 107),(R Z7374 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u76 76) u78 78),Z4686,(R (R (R Z824 u72 72) u76 76) u78 78),(R (R (R Z824 u72 72) u76 76) u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5815,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6909 u6 6),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3325,(R (R (R Z7538 u64 64) u94 94) u128 128),Z3325,Z3325⟩⟩,⟨⟨Z1027,Z5294,Z1027,Z1027⟩,⟨Z1882,(R (R Z6064 u6 6) u28 28),Z1882,Z1882⟩,⟨Z2679,(R Z7010 u6 6),Z2679,Z2679⟩,⟨Z3649,(R (R Z7831 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z4190,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u23 (R u8 Z1211 8) 23),Z5468,(R u23 (R u8 Z1211 8) 23),(R u23 (R u8 Z1211 8) 23)⟩,⟨(R Z2177 u46 46),Z6488,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R Z2892 u128 128),(R (R Z7282 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u14 Z478 14),Z4448,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1457,Z5650,Z1457,Z1457⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u128 128),Z7405,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z906,Z4720,Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5855,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z6930 u6 6) u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3437,(R (R Z7629 u64 64) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u23 Z1058 23),Z5310,(R u23 Z1058 23),(R u23 Z1058 23)⟩,⟨(R u38 Z1946 38),Z6120,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨Z2749,(R (R (R Z7036 u6 6) u64 64) u128 128),Z2749,Z2749⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,Z5350,Z1128,Z1128⟩,⟨Z2041,(R Z6244 u16 16),Z2041,Z2041⟩,⟨(R u23 Z2797 23),(R Z7129 u28 28),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u65 Z237 65),Z4237,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1254,Z5497,Z1254,Z1254⟩,⟨(R u107 Z2230 107),Z6664,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2973,(R (R Z7322 u16 16) u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4571,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1532,Z5778,Z1532,Z1532⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6849 u94 94),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3165,(R (R Z7443 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5217,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u107 Z1828 107),Z5960,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,(R Z6963 u6 6),Z2633,Z2633⟩,⟨Z3539,(R (R Z7686 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1154 23),Z5402,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u8 Z2059 8),(R Z6312 u28 28),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R Z2839 u87 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4305,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1327,Z5613,Z1327,Z1327⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z6722 u6 6) u94 94),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2993,(R (R (R Z7353 u16 16) u28 28) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z752,Z4616,Z752,Z752⟩,⟨(R u27 Z1591 27),Z5801,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2506 113),(R (R Z6891 u6 6) u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u64 64),(R Z7502 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1014 u28 28),Z5271,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1863,(R (R Z6028 u64 64) u128 128),Z1863,Z1863⟩,⟨Z2667,(R (R Z6993 u6 6) u28 28),Z2667,Z2667⟩,⟨Z3602,(R Z7776 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1170 23),Z5433,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R (R Z2098 u72 72) u102 102),Z6420,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2872,Z7240,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z423 1),Z4361,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1358 u94 94),Z5638,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2309 45),(R Z6767 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R Z7381 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z829 u72 72) u76 76) u78 78),Z4695,(R (R (R Z829 u72 72) u76 76) u78 78),(R (R (R Z829 u72 72) u76 76) u78 78)⟩,⟨Z1659,Z5840,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z6914 u6 6),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,(R (R Z7566 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z1031,Z5298,Z1031,Z1031⟩,⟨Z1886,(R Z6077 u6 6),Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R (R (R Z7015 u6 6) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3656,(R (R Z7842 u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z183,Z4194,Z183,Z183⟩,⟨(R u8 Z1215 8),Z5472,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2201,(R Z6552 u28 28),Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R Z7295 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4452,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5755,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u109 Z2326 109),Z6798,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u128 128),(R Z7414 u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z921,Z5193,Z921,Z921⟩,⟨Z1771,Z5859,Z1771,Z1771⟩,⟨Z2575,(R (R Z6937 u6 6) u94 94),Z2575,Z2575⟩,⟨Z3454,(R (R Z7643 u28 28) u94 94),Z3454,Z3454⟩⟩,⟨⟨(R Z1091 u87 87),Z5317,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R u38 (R Z1965 u6 6) 38) u46 46),Z6140,(R (R u38 (R Z1965 u6 6) 38) u46 46),(R (R u38 (R Z1965 u6 6) 38) u46 46)⟩,⟨Z2762,(R Z7056 u16 16),Z2762,Z2762⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z5376,Z1137,Z1137⟩,⟨Z2047,(R Z6261 u16 16),Z2047,Z2047⟩,⟨Z2815,Z7146,Z2815,Z2815⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4245,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u93 Z1299 93),Z5501,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u107 Z2236 107),Z6692,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2979,(R Z7328 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4580,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u14 Z1538 14),Z5782,(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨Z2474,(R (R Z6862 u64 64) u128 128),Z2474,Z2474⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R (R Z7452 u28 28) u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z989,Z5221,Z989,Z989⟩,⟨Z1840,Z5976,Z1840,Z1840⟩,⟨Z2646,(R (R (R Z6970 u6 6) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3559,(R Z7703 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1158 23),Z5406,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u38 Z2063 38),Z6340,(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2847,Z7194,Z2847,Z2847⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4309,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1336,Z5619,Z1336,Z1336⟩,⟨(R u107 Z2269 107),(R (R (R Z6730 u6 6) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2997,(R (R Z7362 u16 16) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z758,Z4664,Z758,Z758⟩,⟨Z1608,Z5805,Z1608,Z1608⟩,⟨(R u113 Z2510 113),(R Z6897 u6 6),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3237,(R (R Z7511 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1019,Z5275,Z1019,Z1019⟩,⟨Z1869,(R (R Z6040 u6 6) u16 16),Z1869,Z1869⟩,⟨Z2671,(R (R (R (R Z7000 u6 6) u28 28) u64 64) u128 128),Z2671,Z2671⟩,⟨Z3616,(R (R (R Z7786 u64 64) u94 94) u128 128),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1203 23),Z5438,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6456 u28 28),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2879,(R Z7255 u28 28),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z446 65),Z4430,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u27 Z1382 27) u28 28),Z5642,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R u109 Z2313 109),(R Z6777 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4701,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5844,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z6919 u6 6) u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3394,Z7574,Z3394,Z3394⟩⟩,⟨⟨Z1035,Z5302,Z1035,Z1035⟩,⟨Z1890,(R Z6092 u6 6),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z7022 u6 6),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3674,(R (R Z7851 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4204,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u8 Z1220 8),Z5478,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2205,(R Z6574 u94 94),Z2205,Z2205⟩,⟨Z2942,(R Z7299 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4463,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1504 93),Z5759,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2358 109),Z6810,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3119 45),Z7419,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z926,Z5201,Z926,Z926⟩,⟨(R Z1779 u102 102),Z5863,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2591 49),(R Z6941 u6 6),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R Z7649 u28 28),Z3460,Z3460⟩⟩,⟨⟨Z1099,Z5322,Z1099,Z1099⟩,⟨Z1996,Z6160,Z1996,Z1996⟩,⟨Z2773,(R Z7065 u16 16),Z2773,Z2773⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1145 u94 94),Z5380,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u38 Z2051 38),(R Z6272 u16 16),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2821,Z7159,Z2821,Z2821⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨Z1313,Z5505,Z1313,Z1313⟩,⟨(R u107 Z2241 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2985,(R Z7335 u16 16),Z2985,Z2985⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u46 46),Z4584,(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5786,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨Z2483,(R (R Z6873 u64 64) u128 128),Z2483,Z2483⟩,⟨Z3201,(R Z7459 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z995,Z5241,Z995,Z995⟩,⟨Z1849,Z5997,Z1849,Z1849⟩,⟨Z2659,(R Z6975 u6 6),Z2659,Z2659⟩,⟨Z3566,(R (R (R (R Z7740 u28 28) u64 64) u94 94) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1162 23),Z5410,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u8 Z2067 8),Z6356,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2861 u64 64),(R (R Z7226 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z363 8),Z4330,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1343,Z5623,Z1343,Z1343⟩,⟨(R u107 Z2274 107),(R Z6739 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R (R (R (R Z7369 u16 16) u64 64) u94 94) u128 128),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨(R (R Z1646 u16 16) u28 28),Z5810,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u113 Z2515 113),(R Z6902 u6 6),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3262 u128 128),(R Z7526 u28 28),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1023,Z5282,Z1023,Z1023⟩,⟨Z1877,(R Z6054 u6 6),Z1877,Z1877⟩,⟨Z2675,(R (R Z7004 u6 6) u94 94),Z2675,Z2675⟩,⟨Z3620,(R (R (R Z7796 u64 64) u94 94) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3884,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u23 (R u8 Z1207 8) 23),Z5442,(R u23 (R u8 Z1207 8) 23),(R u23 (R u8 Z1207 8) 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6476,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2888 u128 128),(R (R (R Z7264 u64 64) u94 94) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4444,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u27 (R Z1386 u11 11) 27),Z5646,(R u27 (R Z1386 u11 11) 27),(R u27 (R Z1386 u11 11) 27)⟩,⟨(R u109 Z2317 109),Z6781,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3093,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4712,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5851,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),(R (R Z6924 u6 6) u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3432,(R Z7600 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z1039,Z5306,Z1039,Z1039⟩,⟨(R u45 Z1905 45),Z6102,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2726 113),(R Z7027 u6 6),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩⟩,⟨⟨⟨(R Z218 u6 6),Z4226,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1242,Z5489,Z1242,Z1242⟩,⟨(R u43 Z2216 43),(R Z6594 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2958,(R Z7305 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4556,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨(R u93 Z1510 93),Z5770,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6821,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7428,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z932,Z5205,Z932,Z932⟩,⟨Z1784,Z5867,Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z6947 u6 6),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,(R Z7656 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1106,Z5326,Z1106,Z1106⟩,⟨Z2020,Z6174,Z2020,Z2020⟩,⟨Z2782,(R Z7086 u94 94),Z2782,Z2782⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,Z5347,Z1124,Z1124⟩,⟨Z2029,Z6218,Z2029,Z2029⟩,⟨Z2787,Z7110,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z231 65),Z4234,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1251 u72 72) u87 87),Z5494,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2227 107),Z6638,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2968,(R Z7312 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4568,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R u93 Z1517 93) u94 94),Z5775,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6843 u28 28),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7435 u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5213,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u107 Z1818 107),Z5872,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R Z6959 u6 6),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,(R (R Z7681 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1151 23),Z5388,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u8 Z2056 8),Z6296,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2836 u87 87),(R Z7176 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u23 Z320 23),Z4280,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1324,Z5610,Z1324,Z1324⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6717 u6 6),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2990,(R Z7341 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4604,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1582,Z5798,Z1582,Z1582⟩,⟨(R u49 Z2492 49),(R (R Z6885 u6 6) u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3209 u94 94),(R (R Z7488 u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z1005,Z5246,Z1005,Z1005⟩,⟨Z1859,Z6020,Z1859,Z1859⟩,⟨Z2664,(R Z6980 u6 6),Z2664,Z2664⟩,⟨Z3578,(R (R (R Z7767 u28 28) u64 64) u128 128),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1167 23),Z5415,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨Z2867,(R (R Z7237 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4350,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R Z1354 u94 94),Z5635,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 Z2306 45),(R Z6755 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),(R Z7375 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R (R Z825 u72 72) u76 76) u78 78),Z4688,(R (R (R Z825 u72 72) u76 76) u78 78),(R (R (R Z825 u72 72) u76 76) u78 78)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5816,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6910 u6 6),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,(R (R Z7545 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨Z1028,Z5295,Z1028,Z1028⟩,⟨Z1883,(R (R Z6066 u6 6) u94 94),Z1883,Z1883⟩,⟨Z2680,(R Z7011 u6 6),Z2680,Z2680⟩,⟨Z3651,(R (R Z7832 u64 64) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4191,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1212,Z5469,Z1212,Z1212⟩,⟨(R Z2178 u46 46),(R (R Z6489 u64 64) u128 128),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨Z2893,(R (R Z7291 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨Z495,Z4449,Z495,Z495⟩,⟨(R (R Z1460 u76 76) u91 91),Z5651,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u109 Z2323 109),Z6794,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u128 128),Z7406,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z907,Z4724,Z907,Z907⟩,⟨Z1731,Z5856,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R (R (R Z6931 u6 6) u16 16) u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3439,(R (R Z7631 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨(R Z1067 u29 29),Z5311,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u38 Z1949 38),Z6124,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u38 Z2750 38),Z7047,(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1131,Z5351,Z1131,Z1131⟩,⟨Z2043,(R Z6246 u16 16),Z2043,Z2043⟩,⟨(R u23 Z2802 23),(R (R (R Z7136 u28 28) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u65 Z239 65),Z4239,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1279 u29 29),Z5498,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u107 Z2232 107),Z6676,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,(R (R Z7323 u16 16) u94 94),Z2975,Z2975⟩⟩,⟨⟨(R u109 Z657 109),Z4572,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u14 Z1533 14),Z5779,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6850 u94 94),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3167,(R (R Z7444 u28 28) u94 94),Z3167,Z3167⟩⟩,⟨⟨(R Z985 u87 87),Z5218,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1833,Z5962,Z1833,Z1833⟩,⟨Z2639,(R Z6965 u6 6),Z2639,Z2639⟩,⟨Z3540,(R (R Z7687 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1155 23),Z5403,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u38 Z2060 38),(R Z6314 u94 94),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2840,Z7191,Z2840,Z2840⟩⟩,⟨⟨(R Z348 u72 72),Z4306,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1330 u28 28),Z5614,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2250 43),(R Z6724 u6 6),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2994,(R (R Z7354 u16 16) u28 28),Z2994,Z2994⟩⟩,⟨⟨Z753,Z4620,Z753,Z753⟩,⟨(R u23 Z1592 23),Z5802,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2507 113),(R (R Z6892 u6 6) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z7503 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1016,Z5272,Z1016,Z1016⟩,⟨Z1864,(R Z6032 u6 6),Z1864,Z1864⟩,⟨Z2668,(R (R Z6994 u6 6) u28 28),Z2668,Z2668⟩,⟨Z3613,(R Z7777 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1173 23),Z5434,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R (R Z2099 u72 72) u102 102),Z6440,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2873,Z7246,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z434 65),Z4363,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1359 u94 94),Z5639,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3073 u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4696,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1668,Z5841,Z1668,Z1668⟩,⟨(R u49 Z2529 49),(R (R (R Z6916 u6 6) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3363,(R Z7569 u94 94),Z3363,Z3363⟩⟩,⟨⟨Z1032,Z5299,Z1032,Z1032⟩,⟨Z1887,(R Z6078 u6 6),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z7016 u6 6),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3660,(R (R Z7845 u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4195,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u8 Z1217 8),Z5475,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2202,(R Z6560 u28 28),Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R Z7296 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4458,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5756,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u109 Z2327 109),Z6801,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,Z7415,Z3105,Z3105⟩⟩,⟨⟨Z922,Z5195,Z922,Z922⟩,⟨Z1772,Z5860,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z6938 u6 6),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,(R Z7644 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z1095,Z5318,Z1095,Z1095⟩,⟨(R (R u38 (R Z1967 u6 6) 38) u46 46),Z6142,(R (R u38 (R Z1967 u6 6) 38) u46 46),(R (R u38 (R Z1967 u6 6) 38) u46 46)⟩,⟨Z2764,(R (R Z7058 u16 16) u28 28),Z2764,Z2764⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3771,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5377,Z1140,Z1140⟩,⟨Z2048,(R Z6263 u16 16),Z2048,Z2048⟩,⟨Z2816,Z7149,Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z4246,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1304 u91 91),Z5502,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2238 107),Z6694,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2982,(R Z7329 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4581,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u14 Z1539 14),Z5783,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨Z2476,Z6863,Z2476,Z2476⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7455 u94 94),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z990,Z5237,Z990,Z990⟩,⟨Z1841,Z5982,Z1841,Z1841⟩,⟨Z2647,(R (R Z6972 u6 6) u28 28),Z2647,Z2647⟩,⟨Z3560,(R (R (R Z7704 u64 64) u94 94) u128 128),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3849,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1159 23),Z5407,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 (R u8 Z2064 8) 38),(R (R Z6348 u64 64) u128 128),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2852,Z7200,Z2852,Z2852⟩⟩,⟨⟨(R Z352 u87 87),Z4310,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1337,Z5620,Z1337,Z1337⟩,⟨(R u107 Z2270 107),(R Z6732 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2998,(R (R Z7363 u16 16) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z767,Z4668,Z767,Z767⟩,⟨(R u93 Z1614 93),Z5806,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2511 113),(R Z6898 u6 6),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3258 u128 128),Z7517,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1020,Z5276,Z1020,Z1020⟩,⟨Z1870,(R Z6042 u6 6),Z1870,Z1870⟩,⟨Z2672,(R (R Z7001 u6 6) u94 94),Z2672,Z2672⟩,⟨Z3617,(R (R (R Z7790 u64 64) u94 94) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 (R u8 Z1204 8) 23),Z5439,(R u23 (R u8 Z1204 8) 23),(R u23 (R u8 Z1204 8) 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6458 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2882,(R (R (R Z7256 u28 28) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨Z455,Z4431,Z455,Z455⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5643,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u109 Z2314 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4703,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5846,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z6920 u6 6) u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,(R (R Z7577 u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨Z1036,Z5303,Z1036,Z1036⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z6094 u6 6),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u113 Z2719 113),(R Z7023 u6 6),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3675,(R (R Z7852 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z4214,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u8 Z1221 8),Z5479,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2206,(R Z6578 u94 94),Z2206,Z2206⟩,⟨Z2946,(R Z7300 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z551 107),Z4464,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1506 93),Z5760,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2361 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3134 109),(R (R Z7422 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z927,Z5202,Z927,Z927⟩,⟨(R Z1780 u102 102),Z5864,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2602 113),(R Z6942 u6 6),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,(R (R (R Z7651 u28 28) u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z1100,Z5323,Z1100,Z1100⟩,⟨Z2006,Z6162,Z2006,Z2006⟩,⟨Z2775,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2775,Z2775⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1146 u94 94),Z5381,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u38 Z2052 38),(R Z6280 u16 16),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2827,(R (R Z7162 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4254,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨Z1314,Z5506,Z1314,Z1314⟩,⟨Z2242,(R (R Z6710 u64 64) u128 128),Z2242,Z2242⟩,⟨Z2986,(R Z7337 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46),Z4588,(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u6 6) 14) u16 16) u46 46)⟩,⟨(R u27 Z1578 27),Z5787,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2484 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3205 u128 128),(R (R (R Z7460 u64 64) u94 94) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z996,Z5242,Z996,Z996⟩,⟨Z1850,Z6002,Z1850,Z1850⟩,⟨Z2660,(R Z6976 u6 6),Z2660,Z2660⟩,⟨Z3572,(R (R (R Z7747 u28 28) u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1163 23),Z5411,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u8 Z2068 8),(R Z6364 u28 28),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2862 u64 64),(R Z7228 u28 28),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u8 Z372 8),Z4334,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1347,Z5624,Z1347,Z1347⟩,⟨(R u107 Z2276 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7371 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z775,Z4680,Z775,Z775⟩,⟨(R (R Z1647 u28 28) u64 64),Z5812,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2516 113),(R Z6905 u6 6),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R Z7527 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z1024,Z5283,Z1024,Z1024⟩,⟨Z1878,(R Z6056 u6 6),Z1878,Z1878⟩,⟨Z2676,(R (R Z7005 u6 6) u94 94),Z2676,Z2676⟩,⟨Z3632,(R (R Z7817 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3885,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u23 Z1208 23),Z5464,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2155,Z6478,Z2155,Z2155⟩,⟨Z2889,(R (R Z7271 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4445,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1450,Z5647,Z1450,Z1450⟩,⟨(R u109 Z2319 109),(R Z6783 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3094,Z7399,Z3094,Z3094⟩⟩,⟨⟨Z883,Z4713,Z883,Z883⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5852,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R (R Z6926 u6 6) u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3433,(R Z7601 u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1040,Z5307,Z1040,Z1040⟩,⟨(R u109 Z1930 109),(R Z6108 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2731,(R Z7032 u6 6),Z2731,Z2731⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4228,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1245,Z5490,Z1245,Z1245⟩,⟨(R u43 Z2217 43),(R (R (R Z6598 u64 64) u94 94) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2959,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4564,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5771,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6823,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3143 109),Z7429,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z933,Z5206,Z933,Z933⟩,⟨(R u43 Z1789 43),Z5868,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R (R Z6949 u6 6) u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R (R (R Z7659 u64 64) u94 94) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1108,Z5342,Z1108,Z1108⟩,⟨Z2021,Z6178,Z2021,Z2021⟩,⟨(R Z2783 u102 102),(R Z7098 u94 94),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38613 ok38613)
