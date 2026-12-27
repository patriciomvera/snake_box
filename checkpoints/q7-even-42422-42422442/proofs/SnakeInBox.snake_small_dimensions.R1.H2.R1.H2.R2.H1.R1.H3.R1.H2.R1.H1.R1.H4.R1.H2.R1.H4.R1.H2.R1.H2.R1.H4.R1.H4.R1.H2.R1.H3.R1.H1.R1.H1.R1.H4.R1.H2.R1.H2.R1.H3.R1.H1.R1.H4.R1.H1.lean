import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s39058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162411) (lf 1098959680723877908) (lf 90117)) (node (lf 125905692598437) (lf 9371657641756916432920) (lf 125905692598437) (lf 125905692598437)) (node (lf 1144019871287689374) (lf 9297978760649094119464) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 2089183) (lf 122605479100436) (lf 2089183) (lf 2089183))) (node (node (lf 13490004103) (lf 107214463729692) (lf 8560226090190170095654) (lf 13490004103)) (node (lf 59927477723179) (lf 927825092565123096) (lf 59927477723179) (lf 59927477723179)) (node (lf 119311039013061) (lf 1135001672419639340) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 116010422599730) (lf 1925227) (lf 1925227))) (node (node (lf 1171593) (lf 954870334929666092) (lf 1062963868517138480) (lf 1171593)) (node (lf 133602945179827) (lf 927843783054671900) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297862) (lf 927841585239539766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 60480119504944) (lf 91268592222216) (lf 60480119504944) (lf 60480119504944))) (node (node (lf 13745439023113) (lf 927847087293972544) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610987) (lf 6863008537417445982238) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023647) (lf 9298113888429124780108) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 1098955282677366796) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597579) (lf 3318163) (lf 7674593222366639472676) (lf 1597579)) (node (lf 127004935774343) (lf 7084324427007554584600) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 7822338313941447966760) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1044951123033391140) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 116561319460892) (lf 129753781469226) (lf 5033271307)) (node (lf 130303739076749) (lf 927828389891653660) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996939) (lf 837768493180338228) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 15973736558) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 954870335466537012) (lf 15570108476) (lf 12013723795)) (node (lf 64324987412517) (lf 1135017065582231580) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858317001) (lf 7822320309438543102010) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566517) (lf 1062924286098276360) (lf 8389566517) (lf 8389566517))) (node (node (lf 2080595979) (lf 954873085252239432) (lf 2080595979) (lf 2080595979)) (node (lf 33539064438813) (lf 9371783745845017919518) (lf 33539064438813) (lf 33539064438813)) (node (lf 14564368585) (lf 122604673794056) (lf 14564368585) (lf 14564368585)) (node (lf 16980549853) (lf 8707908114877520871436) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11074084997) (lf 878294296514854936) (lf 1098968476816900132) (lf 11074084997)) (node (lf 57727649128457) (lf 9371756720948718764056) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747289221) (lf 9297969755648862617644) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1062965521677123622) (lf 15906676901) (lf 15906676901))) (node (node (lf 24740957888517) (lf 819744752982736926) (lf 8781587021274110623786) (lf 24740957888517)) (node (lf 7449485327) (lf 1144006672784883740) (lf 7449485327) (lf 7449485327)) (node (lf 3984911095072614334476) (lf 9298077846437966217268) (lf 3984911095072614334476) (lf 3984911095072614334476)) (node (lf 1135037413930401964) (lf 1044951124778221630) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516071190675) (lf 100066497658934) (lf 134156257230956) (lf 99516071190675)) (node (lf 134152566636692) (lf 6346436652957855711262) (lf 134152566636692) (lf 134152566636692)) (node (lf 4280059004650550607892) (lf 1135009369001033786) (lf 4280059004650550607892) (lf 4280059004650550607892)) (node (lf 9298262528114529304756) (lf 666609714691473420) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 423355409148067854) (lf 116559172075604) (lf 423355409148067854) (lf 423355409148067854)) (node (lf 1564735) (lf 9371864810638310735902) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 122604942229516) (lf 2056413) (lf 2056413)) (node (lf 2081020) (lf 78069352497166) (lf 2081020) (lf 2081020)))) (node (node (node (lf 13355786375) (lf 918841536568459288) (lf 8560226089090658467876) (lf 13355786375)) (node (lf 129205167038635) (lf 9297996766251510611992) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893165191) (lf 9297996777246626889772) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 104459175182384) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 878304193193394216) (lf 104457765879856) (lf 1171471)) (node (lf 401449) (lf 954862082686615580) (lf 401449) (lf 401449)) (node (lf 8707854109071898132620) (lf 9371783759039157452854) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139654017663182) (lf 6272523563778688778248) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 3691192343) (lf 954865381221621818) (lf 1071984262045827132) (lf 3691192343)) (node (lf 1531963) (lf 7379472335485979164702) (lf 1531963) (lf 1531963)) (node (lf 974931) (lf 9298086860234290741312) (lf 974931) (lf 974931)) (node (lf 7919796312) (lf 7010528436916257636364) (lf 7919796312) (lf 7919796312))) (node (node (lf 12886196376) (lf 954846689523630104) (lf 12886196376) (lf 12886196376)) (node (lf 69823216705567) (lf 9371720700947792756776) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 950357387439915022) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 8707800029585975410702) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277107) (lf 9932603412) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 6862945483724127797272) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260913) (lf 7600896320263237877800) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892581) (lf 1044951121959649300) (lf 1892581) (lf 1892581))) (node (node (lf 11342520453) (lf 102265520603164) (lf 93462515286058) (lf 11342520453)) (node (lf 59926672416805) (lf 9298113859841822457880) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 7084369478396991160372) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726091) (lf 1062965522482430002) (lf 15906726091) (lf 15906726091))) (node (node (lf 14026907785) (lf 1144021519279570988) (lf 1071984262045827120) (lf 14026907785)) (node (lf 133603213631667) (lf 1144016568389681180) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092016033906830) (lf 9371900852629469298742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 765686706665242632) (lf 16577896691) (lf 16577896691))) (node (node (lf 48380189523976) (lf 954868685058244672) (lf 48380189523976) (lf 48380189523976)) (node (lf 1126004372998078634) (lf 7600878300367170224158) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023575) (lf 954876377143345230) (lf 2023575) (lf 2023575)) (node (lf 9372081034555501134010) (lf 134149814779916) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 872488965) (lf 3260771) (lf 765702100633337892) (lf 872488965)) (node (lf 8486322021408760414342) (lf 7822194189957278826520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 46734143692805) (lf 954855486422417448) (lf 46734143692805) (lf 46734143692805)) (node (lf 7047258149) (lf 1004396186532397094) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 138551552344092) (lf 1044928579018129450) (lf 11476770955)) (node (lf 129753983303820) (lf 1144001175226662940) (lf 129753983303820) (lf 129753983303820)) (node (lf 15772278987) (lf 7527136372163099492404) (lf 15772278987) (lf 15772278987)) (node (lf 68726792233005) (lf 116011630624828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944596496403) (lf 1144021519816441908) (lf 129755123646526) (lf 15944596496403)) (node (lf 64325524299797) (lf 112156629106716) (lf 64325524299797) (lf 64325524299797)) (node (lf 114912791199944) (lf 7600977394952135344186) (lf 114912791199944) (lf 114912791199944)) (node (lf 112434676543674628493180980) (lf 127552476479496) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579275) (lf 927853686511222860) (lf 10671579275) (lf 10671579275)) (node (lf 35738221977629) (lf 7822284265248361283614) (lf 35738221977629) (lf 35738221977629)) (node (lf 761931) (lf 1004380791624548364) (lf 761931) (lf 761931)) (node (lf 572024230805094494) (lf 666610813397794830) (lf 572024230805094494) (lf 572024230805094494)))) (node (node (node (lf 13221601413) (lf 819738698689306648) (lf 11006345252) (lf 13221601413)) (node (lf 128104447385737) (lf 7527091320773662916632) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 7379517379178834346028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 14161362986) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474035109892) (lf 878304192522305566) (lf 9003083058147849257002) (lf 9887797112474035109892)) (node (lf 4228210703) (lf 864785690750451740) (lf 4228210703) (lf 4228210703)) (node (lf 112713566560397) (lf 9298086853637220974644) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735147) (lf 1062965523690389572) (lf 8523735147) (lf 8523735147))) (node (node (lf 117108257235077) (lf 1135014320695902262) (lf 1044939574134423612) (lf 117108257235077)) (node (lf 531454995955236886) (lf 7084306415907579953182) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 134704738771093) (lf 7600959383852160712768) (lf 134704738771093) (lf 134704738771093)) (node (lf 974951) (lf 90169349013516) (lf 974951) (lf 974951))) (node (node (lf 3468267126078467915790) (lf 138551552344160) (lf 3468267126078467915790) (lf 3468267126078467915790)) (node (lf 69823350956091) (lf 9371900839435329765406) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 950373879980359692) (lf 1826971) (lf 1826971)) (node (lf 2064576) (lf 1062927584633159694) (lf 2064576) (lf 2064576)))) (node (node (node (lf 11208417415) (lf 107212585041944) (lf 765703199339659302) (lf 11208417415)) (node (lf 1053936882281627786) (lf 7600923333064909127704) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 57729796874309) (lf 7600923344060025405484) (lf 57729796874309) (lf 57729796874309)) (node (lf 860261) (lf 116012436029488) (lf 860261) (lf 860261))) (node (node (lf 2080497671) (lf 927848736896958504) (lf 129749620326448) (lf 2080497671)) (node (lf 4362477613) (lf 837769590141796380) (lf 4362477613) (lf 4362477613)) (node (lf 61028197556295) (lf 7822284278442500816950) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976913) (lf 8707493781512778776584) (lf 7449976913) (lf 7449976913))) (node (node (lf 3691175943) (lf 1135009371618508858) (lf 8560226103384309628990) (lf 3691175943)) (node (lf 33539064487979) (lf 774706003769131038) (lf 33539064487979) (lf 33539064487979)) (node (lf 581655) (lf 1135012667535917120) (lf 581655) (lf 581655)) (node (lf 8523849851) (lf 8707628891700623392780) (lf 8523849851) (lf 8523849851))) (node (node (lf 417827) (lf 6198817661073102192664) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 7379508369780556333096) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 1004407180038225934) (lf 8389369933) (lf 8389369933)) (node (lf 3195149) (lf 738671705970737172) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 129752305074196) (lf 1335429)) (node (lf 8412526037914533249156) (lf 7600815246673852039192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362584112) (lf 9371783751342576058408) (lf 4362584112) (lf 4362584112)) (node (lf 1876131) (lf 1004396186398179364) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 105557613084700) (lf 1044928579018031146) (lf 110512261111941)) (node (lf 33538124849165) (lf 756691601501437980) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262142083443769540) (lf 819754094670823476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 14161526846) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 837768490630152227) (lf 1099009158747635760) (lf 1204243)) (node (lf 8929043885775664726162) (lf 954868679756480540) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 7527136375461634375738) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 7674611221371986198536) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876937) (lf 107215269396544) (lf 10268876937) (lf 10268876937)) (node (lf 9224227823600260169882) (lf 9371765731446508404766) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385289) (lf 1144030862041153620) (lf 5973385289) (lf 5973385289)) (node (lf 563017031416119356) (lf 1044912086343712780) (lf 563017031416119356) (lf 563017031416119356)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 9002776810074652622884) (lf 1409392645)) (node (lf 22542605918217) (lf 6715425574329711493144) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 6715425585324827770924) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 14161330214) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 756691603313459230) (lf 7674701312056231444522) (lf 13624270987)) (node (lf 4228259883) (lf 837761893560287260) (lf 4228259883) (lf 4228259883)) (node (lf 1679437) (lf 9298023803242437673012) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 127557509644348) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 878307492667850806) (lf 134153572876356) (lf 29139004497941)) (node (lf 134702322573477) (lf 1135020364117164060) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 9371864826031473524794) (lf 1745107) (lf 1745107)) (node (lf 139104664461525) (lf 1062924286098374664) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 837756402512576650) (lf 1135019269370642508) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33538661785629) (lf 7600959365160463040542) (lf 33538661785629) (lf 33538661785629)) (node (lf 679963) (lf 1004392886252634124) (lf 679963) (lf 679963)) (node (lf 17114816759) (lf 747675607495917582) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 7231862348606289805445) (lf 878304192119652376) (lf 134151425392676) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 9297978751853001097240) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6912811079) (lf 819749696624312364) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 1004417077522071594) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 927848736225869854) (lf 491568) (lf 11610988683)) (node (lf 7449600039) (lf 954857684640038940) (lf 7449600039) (lf 7449600039)) (node (lf 130306960662733) (lf 1135006070466150452) (lf 130306960662733) (lf 130306960662733)) (node (lf 909391) (lf 1062972121565462608) (lf 909391) (lf 909391))) (node (node (lf 954846693886673028) (lf 864793393975787578) (lf 936856480001851452) (lf 954846693886673028)) (node (lf 100617327796375) (lf 7822176178857304195102) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 9371846814931498893376) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 8560027917512914272268) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546511) (lf 774702701744455704) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 6641602578033813061672) (lf 4362592287) (lf 4362592287)) (node (lf 2056395) (lf 1098994316951322636) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 882783596854083598) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666164743) (lf 107212987154460) (lf 855775192826642470) (lf 22541666164743)) (node (lf 26941055131685) (lf 9371810764144247308312) (lf 26941055131685) (lf 26941055131685)) (node (lf 3837319128084159971396) (lf 9371810775139363586092) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 7047028777) (lf 129757338239024) (lf 7047028777) (lf 7047028777))) (node (node (lf 10671480971) (lf 837764099630121004) (lf 1044939574134423600) (lf 10671480971)) (node (lf 32439284424723) (lf 927841584031383580) (lf 32439284424723) (lf 32439284424723)) (node (lf 4058707078566841466894) (lf 7822320307239519846454) (lf 4058707078566841466894) (lf 4058707078566841466894)) (node (lf 7449747505) (lf 6125057697579801018376) (lf 7449747505) (lf 7449747505))) (node (node (lf 12282175639) (lf 1144016568389754938) (lf 8781695118660283990078) (lf 12282175639)) (node (lf 4501284810151336230954) (lf 6862999530218191224862) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 1827033) (lf 918844281589432392) (lf 1827033) (lf 1827033)) (node (lf 8523833403) (lf 9395634188) (lf 8523833403) (lf 8523833403))) (node (node (lf 1466531) (lf 6862900447727854010392) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 9371756729744811786280) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 1071979316391034894) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 9002749779680795328532) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3227973) (lf 747687701318516772) (lf 1335431)) (node (lf 3691307015) (lf 9371702677753190219800) (lf 3691307015) (lf 3691307015)) (node (lf 565315) (lf 7822284270745919422504) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 14966620196) (lf 1892515) (lf 1892515))) (node (node (lf 110512261243017) (lf 112163272884252) (lf 11408998442) (lf 110512261243017)) (node (lf 3984766962290204688396) (lf 837756396002066460) (lf 3984766962290204688396) (lf 3984766962290204688396)) (node (lf 8560262142083443769480) (lf 7379535397975390371892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 15570985064) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 878307492533633076) (lf 134152364916786) (lf 10134659219)) (node (lf 33538661834789) (lf 918844280247222300) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395977) (lf 9298023806540972556346) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679253) (lf 855758700152225800) (lf 7852679253) (lf 7852679253))) (node (node (lf 2080612379) (lf 918844288233209928) (lf 2080612379) (lf 2080612379)) (node (lf 68723839311931) (lf 7600896314765679738910) (lf 68723839311931) (lf 68723839311931)) (node (lf 794713) (lf 950350789967396872) (lf 794713) (lf 794713)) (node (lf 16980599029) (lf 8707718963693170966540) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 882795691481890852) (lf 4630683653)) (node (lf 57727112241161) (lf 7527082313574408159256) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377215173) (lf 7527082324569524437036) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 1004407181648838694) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 810737553727979550) (lf 7674728333653995716650) (lf 1155085)) (node (lf 3288653839) (lf 927833887449874460) (lf 3288653839) (lf 3288653839)) (node (lf 59928551661581) (lf 9298059832039456702516) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 130856044576828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46731190509573) (lf 954863182198259747) (lf 129757942218856) (lf 46731190509573)) (node (lf 134152566751396) (lf 1144030862041055260) (lf 134152566751396) (lf 134152566751396)) (node (lf 1744981) (lf 9371873833230728282170) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 639588116121894924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 414364153013288980) (lf 954876383787122766) (lf 414364153013288980) (lf 414364153013288980)) (node (lf 95507501207548606221221916) (lf 9371846796239801221150) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 4501428942933141831706) (lf 122604942131212) (lf 4501428942933141831706) (lf 4501428942933141831706)) (node (lf 17114783935) (lf 7674611224670521081870) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 1044925280483246116) (lf 2617319431)) (node (lf 3959791659) (lf 7527109335172172431384) (lf 3959791659) (lf 3959791659)) (node (lf 13893181639) (lf 7379535393577343860780) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1728560) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758472325) (lf 1135014319085289502) (lf 15570108464) (lf 13758472325)) (node (lf 495422350108704782) (lf 819754091852234780) (lf 495422350108704782) (lf 495422350108704782)) (node (lf 130306960629901) (lf 7527109351664846848054) (lf 130306960629901) (lf 130306960629901)) (node (lf 140203773452495) (lf 1071984268823871592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 900827140340645946) (lf 1044949469739221052) (lf 1237015)) (node (lf 1107989974220161174) (lf 6641602572536254922782) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729159) (lf 9298077853035035983936) (lf 729159) (lf 729159)) (node (lf 1144050111280365750) (lf 765688905688498188) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302681) (lf 864774695634042904) (lf 1302681) (lf 1302681)) (node (lf 34638576148511) (lf 7527046293573482151976) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 1004393985898496014) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 1098956382189092878) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 107213926793244) (lf 114360350015526) (lf 79791760605869319544422404)) (node (lf 33538124898341) (lf 7600977376260437671960) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455614661) (lf 7822347323339725979692) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542568) (lf 134155384815664) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13892837519) (lf 864785690951942188) (lf 936856480001851440) (lf 13892837519)) (node (lf 92487031301390908245950482) (lf 1144014369366392860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717255) (lf 918834385984782390) (lf 131405532717255) (lf 131405532717255)) (node (lf 7047094321) (lf 7010501413119470108680) (lf 7047094321) (lf 7047094321))) (node (node (lf 12282224791) (lf 900825483422752832) (lf 8781695128555888640080) (lf 12282224791)) (node (lf 4501284809600976371738) (lf 7822230222052832739358) (lf 4501284809600976371738) (lf 4501284809600976371738)) (node (lf 1728711) (lf 7822347340931912024140) (lf 1728711) (lf 1728711)) (node (lf 16980599027) (lf 936825693676109836) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274378863047984037892) (lf 7600770210677578252312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 7527091329569755938856) (lf 140200551866551) (lf 140200551866551)) (node (lf 778319) (lf 122605479002132) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 81367887380500) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3260715) (lf 97866467393556) (lf 90119)) (node (lf 99517145063557) (lf 6346436649659320827928) (lf 99517145063557) (lf 99517145063557)) (node (lf 1144019871287656606) (lf 9371765736944066543656) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1826975) (lf 950363984912433172) (lf 1826975) (lf 1826975))) (node (node (lf 92919001325703) (lf 100066497314844) (lf 8781587019075087368230) (lf 92919001325703)) (node (lf 59926403964941) (lf 9298086838244058185752) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035269) (lf 1144008871808598060) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 950363986925699122) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026924169) (lf 1135001675037114412) (lf 1071971067906097200) (lf 14026924169)) (node (lf 102816485367955) (lf 954865381221548060) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191291231262545068174) (lf 9298086854736732602422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 59380607877168) (lf 747672308961034248) (lf 59380607877168) (lf 59380607877168))) (node (node (lf 13745371906056) (lf 927847081589628992) (lf 13745371906056) (lf 13745371906056)) (node (lf 102816351084699) (lf 7084369466302363254814) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826967) (lf 9371900864724097204300) (lf 1826967) (lf 1826967)) (node (lf 17114816699) (lf 9395732492) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1335443) (lf 3162467) (lf 8560036937906308562980) (lf 1335443)) (node (lf 127005875298439) (lf 7379472332187444281368) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663171) (lf 918826689403387944) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1062965521542905892) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 10939531292) (lf 855777391849996330) (lf 5033517067)) (node (lf 95119165653132) (lf 954849988058529820) (lf 95119165653132) (lf 95119165653132)) (node (lf 13893214411) (lf 9297996781644673400884) (lf 13893214411) (lf 13893214411)) (node (lf 8389501005) (lf 16376291444) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013756563) (lf 107214464090164) (lf 15838576700) (lf 12013756563)) (node (lf 64324987412501) (lf 1144024264971190300) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 900822186498523194) (lf 14027448525) (lf 14027448525)) (node (lf 7852564565) (lf 1098953083654111240) (lf 7852564565) (lf 7852564565))) (node (node (lf 3959676955) (lf 109964249792584) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860077) (lf 7379562407478526738462) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368537) (lf 950363984107126792) (lf 14564368537) (lf 14564368537)) (node (lf 16980484317) (lf 8781713105571002810380) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13221568645) (lf 774708756306296856) (lf 97867541135396) (lf 13221568645)) (node (lf 92919941079177) (lf 6863008534118911098904) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 9371756731943835041836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1071972720931880998) (lf 16443547845) (lf 16443547845))) (node (node (lf 42333143932933) (lf 878301993499017246) (lf 8707908131370195288106) (lf 42333143932933)) (node (lf 4228210727) (lf 810742494416699420) (lf 4228210727) (lf 4228210727)) (node (lf 3984911095072614285324) (lf 9371864822732938641460) (lf 3984911095072614285324) (lf 3984911095072614285324)) (node (lf 9298226494919463764140) (lf 1062972120357503038) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108257235091) (lf 107214598307894) (lf 134156391448686) (lf 117108257235091)) (node (lf 1499191) (lf 6641584558137745408030) (lf 1499191) (lf 1499191)) (node (lf 134705007239381) (lf 1144016568389992506) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041811574325428) (lf 8707529812508821061644) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 423372451913875478) (lf 116561319559252) (lf 423372451913875478) (lf 423372451913875478)) (node (lf 35738356244535) (lf 7822347315643144585246) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 1004407179904008204) (lf 1810587) (lf 1810587)) (node (lf 17047716032) (lf 882783596853985294) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 10134610055) (lf 927848735823216664) (lf 8707800041680603316260) (lf 10134610055)) (node (lf 129205167022219) (lf 9371783742546483036184) (lf 129205167022219) (lf 129205167022219)) (node (lf 15503777927) (lf 9371783753541599313964) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 122608297689136) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080497675) (lf 864783498371137576) (lf 107756703416368) (lf 2080497675)) (node (lf 532529) (lf 98962489376796) (lf 532529) (lf 532529)) (node (lf 8707854107422429315212) (lf 7379562420672666271798) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139654017630414) (lf 630578717843881992) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 2080563219) (lf 954870335869190202) (lf 1099005860212703292) (lf 2080563219)) (node (lf 34638710399027) (lf 7527046288075924013086) (lf 34638710399027) (lf 34638710399027)) (node (lf 679959) (lf 954868680561950784) (lf 679959) (lf 679959)) (node (lf 7919698008) (lf 7231889365801174908940) (lf 7919698008) (lf 7919698008))) (node (node (lf 303139) (lf 83569326391320) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 6715425583125804515368) (lf 4228309023) (lf 4228309023)) (node (lf 6241820749) (lf 14161133582) (lf 6241820749) (lf 6241820749)) (node (lf 3227913) (lf 8781587005880947834894) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 104463537258516) (lf 1106053)) (node (lf 6641602578041397330052) (lf 7084306412609045069848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738289143856) (lf 7822257249148155150376) (lf 35738289143856) (lf 35738289143856)) (node (lf 1925349) (lf 1062965520469164052) (lf 1925349) (lf 1925349))) (node (node (lf 13490004101) (lf 107214866432028) (lf 855777391849898026) (lf 13490004101)) (node (lf 33538393350157) (lf 9371900836136794882072) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595131529) (lf 7379517383576880857140) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 1071979318806954034) (lf 15906726059) (lf 15906726059))) (node (node (lf 1712269) (lf 819754091852234787) (lf 1099005860212703280) (lf 1712269)) (node (lf 133603213598867) (lf 900825483422728220) (lf 133603213598867) (lf 133603213598867)) (node (lf 1712209) (lf 1135007169977778230) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 765686707470549000) (lf 16846332147) (lf 16846332147))) (node (node (lf 48380189507592) (lf 954868679756505152) (lf 48380189507592) (lf 48380189507592)) (node (lf 1126004372998078618) (lf 7822239229252087496734) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002143725928598) (lf 9371900865823608832078) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2072701) (lf 855760899175579660) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3309923) (lf 7674611236765148987428) (lf 1409359877)) (node (lf 1035927981061849222) (lf 774702705234247704) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 55531042086981) (lf 9371900844932887904296) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 116009617195046) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 139648916504604) (lf 1062942977796046890) (lf 13624254603)) (node (lf 1062944631225090188) (lf 774711497837576220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893197963) (lf 7600923348458071916596) (lf 13893197963) (lf 13893197963)) (node (lf 110016824868412175078228012) (lf 122608700391484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46730922074131) (lf 837769597188259894) (lf 130854635290686) (lf 46730922074131)) (node (lf 64324987297813) (lf 1144026463994478620) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 7822338323837052616762) (lf 696403) (lf 696403)) (node (lf 139104664576213) (lf 882780298319200264) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12550660251) (lf 954875282128011340) (lf 12550660251) (lf 12550660251)) (node (lf 68723839311925) (lf 864777996316704798) (lf 68723839311925) (lf 68723839311925)) (node (lf 1007709) (lf 950340894631034892) (lf 1007709) (lf 1007709)) (node (lf 572024230804963390) (lf 666610814203101198) (lf 572024230804963390) (lf 572024230804963390)))) (node (node (node (lf 11074183301) (lf 819738699561877528) (lf 114360215797796) (lf 11074183301)) (node (lf 92919873962120) (lf 7600878297068635340824) (lf 92919873962120) (lf 92919873962120)) (node (lf 8412670172895966150788) (lf 7527091331768779194412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 14966669354) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 864780749256523806) (lf 11945787440) (lf 9887797121270128132100)) (node (lf 7449600043) (lf 900814488306286620) (lf 7449600043) (lf 7449600043)) (node (lf 130305886871693) (lf 954862083492184116) (lf 130305886871693) (lf 130305886871693)) (node (lf 909415) (lf 1071972722945146948) (lf 909415) (lf 909415))) (node (node (lf 117110136316053) (lf 1144014369366392867) (lf 1062953972912341052) (lf 117110136316053)) (node (lf 531458844581478422) (lf 7379454321087469649950) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 121510330671253) (lf 7822320312737077985344) (lf 121510330671253) (lf 121510330671253)) (node (lf 974903) (lf 738667308729532428) (lf 974903) (lf 974903))) (node (node (lf 10671579287) (lf 139651063988320) (lf 10671579287) (lf 10671579287)) (node (lf 4362592311) (lf 1134993975838244894) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 1044951121422778380) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 1098956382188994574) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 1135014318682636312) (lf 765703200144965670) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 7822284261949826400280) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 860233) (lf 122609505796144) (lf 860233) (lf 860233))) (node (node (lf 5301723143) (lf 954870334661230632) (lf 130849266171952) (lf 5301723143)) (node (lf 4362477609) (lf 864791188308672540) (lf 4362477609) (lf 4362477609)) (node (lf 4058707078566841499718) (lf 864791190456238134) (lf 4058707078566841499718) (lf 4058707078566841499718)) (node (lf 7449976881) (lf 6272532570977943535624) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268893331) (lf 1135009369000796218) (lf 8707800055974254477374) (lf 10268893331)) (node (lf 33539064422427) (lf 9297933719155262193694) (lf 33539064422427) (lf 33539064422427)) (node (lf 974871) (lf 1144019866924875840) (lf 974871) (lf 974871)) (node (lf 8389615675) (lf 8781415867995595816972) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 106115691405495) (lf 7822230227550390878248) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241755165) (lf 1004417075643023374) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 6567779561946705330196) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 134150351650836) (lf 1597573)) (node (lf 8412526040113556504708) (lf 7822176175558769311768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362567728) (lf 7379562412976084877352) (lf 4362567728) (lf 4362567728)) (node (lf 1925351) (lf 116009482977316) (lf 1925351) (lf 1925351))) (node (node (lf 11342651529) (lf 107215269134364) (lf 1062942977795948586) (lf 11342651529)) (node (lf 59927477723173) (lf 774706000279355420) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 9297978767246163886132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 14966833214) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422724115) (lf 837768491234181172) (lf 11945869362) (lf 3422724115)) (node (lf 8929061900174174208146) (lf 105559559241756) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 7600923351756606799930) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224480056519836713138) (lf 8560054936911655288840) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563877013) (lf 1135014321366990912) (lf 14563877013) (lf 14563877013)) (node (lf 35738222026805) (lf 7084387480700872769566) (lf 35738222026805) (lf 35738222026805)) (node (lf 729173) (lf 9372081013107238862932) (lf 729173) (lf 729173)) (node (lf 563017031415988284) (lf 1062926485121630220) (lf 563017031415988284) (lf 563017031415988284)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 11006246948) (lf 2483134469)) (node (lf 57727112241189) (lf 6862999526919656341528) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 6862999537914772619308) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 14966636582) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 878294296917508126) (lf 8560145027595900534826) (lf 11476885643)) (node (lf 3288686607) (lf 864783491727163420) (lf 3288686607) (lf 3288686607)) (node (lf 42336231399437) (lf 7527172400960118521908) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590605) (lf 127558314950716) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 46731190542357) (lf 900827140072210486) (lf 127557308317776) (lf 46731190542357)) (node (lf 134702322573461) (lf 1144027563506122780) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 7822347331036307374138) (lf 1728707) (lf 1728707)) (node (lf 139104664461493) (lf 1071931485487333384) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 33537050976269) (lf 1144026463994478627) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 7822320294045380313118) (lf 68723570810925) (lf 68723570810925)) (node (lf 1007691) (lf 1004393985764278284) (lf 1007691) (lf 1007691)) (node (lf 17114816751) (lf 7674593210272011567118) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 1105927) (lf 864774695634100248) (lf 855774093315112996) (lf 1105927)) (node (lf 127554691580040) (lf 9371765728147973521432) (lf 127554691580040) (lf 127554691580040)) (node (lf 4899528711) (lf 9297978762848117375020) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 1062972119015325738) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758472331) (lf 954870333990141982) (lf 12751192112) (lf 13758472331)) (node (lf 7449403407) (lf 94564442800156) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323533) (lf 1144013269855109172) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 1071972723750453328) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087250813074) (lf 878307492936286266) (lf 1044942872669356092) (lf 954862087250813074)) (node (lf 135801968418983) (lf 756691605259616286) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 7600977398250670227520) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 8707601870102859120652) (lf 17114783975) (lf 17114783975))) (node (node (lf 12819095703) (lf 810731499300290584) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 6715389554328785485864) (lf 8523358271) (lf 8523358271)) (node (lf 1663131) (lf 1099000914021089292) (lf 1663131) (lf 1663131)) (node (lf 3260675) (lf 1044913185855340558) (lf 3260675) (lf 3260675)))) (node (node (node (lf 40134926082057) (lf 92369915805724) (lf 936839987327270950) (lf 40134926082057)) (node (lf 33538393350187) (lf 7600959361861928157208) (lf 33538393350187) (lf 33538393350187)) (node (lf 3246987285079943315464) (lf 7600977387255553949740) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 128108608430249) (lf 130856044576816) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13892706443) (lf 878304193461829676) (lf 1062953972912341040) (lf 13892706443)) (node (lf 63225878470707) (lf 954863182198259740) (lf 63225878470707) (lf 63225878470707)) (node (lf 4058707078016750108686) (lf 900819987475267638) (lf 4058707078016750108686) (lf 4058707078016750108686)) (node (lf 7315726417) (lf 6272631650169745866760) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 8781713133058793504830) (lf 10671546515)) (node (lf 4501284810151336230938) (lf 7084360459103108497438) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 1777863) (lf 9371864833728054919240) (lf 1777863) (lf 1777863)) (node (lf 8255332411) (lf 76969840869388) (lf 8255332411) (lf 8255332411))) (node (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 6863008542915004121128) (lf 140200686117047) (lf 140200686117047)) (node (lf 16980353229) (lf 950349691261059092) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 765693303735009300) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 91270471270436) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 6641602569237720039448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 864783493874843688) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 116009483075620) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 113262784528412) (lf 104465013653546) (lf 7379454317793297612932)) (node (lf 95119232770189) (lf 864777994168942620) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443753096) (lf 7527109350565335220276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 8389501035) (lf 15571083368) (lf 8389501035) (lf 8389501035))) (node (node (lf 10403094675) (lf 900827139937992756) (lf 1098976173398392882) (lf 10403094675)) (node (lf 33538661834773) (lf 927851479636181020) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448841) (lf 9371810782835944980538) (lf 5436448841) (lf 5436448841)) (node (lf 7852679221) (lf 882780298319101960) (lf 7852679221) (lf 7852679221))) (node (node (lf 1946378251) (lf 927851479636181027) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504365) (lf 7822257243650597011486) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510288921) (lf 14161084424) (lf 6510288921) (lf 6510288921)) (node (lf 16980599021) (lf 8707745985290935238668) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630814725) (lf 113262784528419) (lf 936838887815643172) (lf 4630814725)) (node (lf 26940786647049) (lf 7822230218754297856024) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 7600869300864496861228) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 950367284655325222) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888523) (lf 810734798842003486) (lf 8560172049193664806954) (lf 24740957888523)) (node (lf 7449485351) (lf 954855485616750620) (lf 7449485351) (lf 7449485351)) (node (lf 3984911095072614334532) (lf 9371846808334429126708) (lf 3984911095072614334532) (lf 3984911095072614334532)) (node (lf 1135037413930598604) (lf 134154579509308) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801187861) (lf 954863187500105782) (lf 130857453863016) (lf 46732801187861)) (node (lf 134152566751380) (lf 138546787385372) (lf 134152566751380) (lf 134152566751380)) (node (lf 64327135043605) (lf 954865382027067450) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135041812513980596) (lf 8781289767206029213708) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 414364153013288972) (lf 113262784675918) (lf 414364153013288972) (lf 414364153013288972)) (node (lf 95509714830349899919687724) (lf 7822338308443889827870) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1827037) (lf 14161117196) (lf 1827037) (lf 1827037)) (node (lf 17114718399) (lf 8560054940210190172174) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 9597689991) (lf 900827138058944536) (lf 1062939679261163556) (lf 9597689991)) (node (lf 3959775243) (lf 7600896311467144855576) (lf 3959775243) (lf 3959775243)) (node (lf 15503794375) (lf 7527109346167288709164) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1826864) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758734477) (lf 1144021518340046878) (lf 15838576688) (lf 13758734477)) (node (lf 4362477613) (lf 837768490630152220) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132676) (lf 7822257256844736544822) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983758) (lf 1071986467847127148) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677910035) (lf 918841538850160698) (lf 1062963868517138492) (lf 1677910035)) (node (lf 1107986125593821334) (lf 6715389548831227346974) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 974937) (lf 9371864829330008408128) (lf 974937) (lf 974937)) (node (lf 7986913385) (lf 6567806579146423091212) (lf 7986913385) (lf 7986913385))) (node (node (lf 12953313433) (lf 900803493189877784) (lf 12953313433) (lf 12953313433)) (node (lf 69823216705591) (lf 7822194198753371848744) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 1004396184921784334) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 8560145012202737745934) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205152083657170948) (lf 98959536447516) (lf 127554489745446) (lf 9740205152083657170948)) (node (lf 24741897609229) (lf 7822338305145354944536) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 954857685445673004) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 11946057778) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 927828394254614662) (lf 878307491996762156) (lf 1044942872669356080) (lf 927828394254614662)) (node (lf 92487031319405306755432466) (lf 864793387331960860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 113813078204559) (lf 9298077847537477845046) (lf 113813078204559) (lf 113813078204559)) (node (lf 60480388137040) (lf 8560027915313891016712) (lf 60480388137040) (lf 60480388137040))) (node (node (lf 12282159239) (lf 900827140743299136) (lf 8781713142954398154832) (lf 12282159239)) (node (lf 105015911276715) (lf 810734800788160542) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023635) (lf 927853679867445324) (lf 2023635) (lf 2023635)) (node (lf 16980599019) (lf 1044912086343614476) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 7822131139562495524888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866527) (lf 7600878305864728363048) (lf 140200551866527) (lf 140200551866527)) (node (lf 1040479) (lf 950357387842568212) (lf 1040479) (lf 1040479)) (node (lf 3260709) (lf 936830091722620948) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155659) (lf 3162419) (lf 801722101559345172) (lf 155659)) (node (lf 125906229469349) (lf 6641584554839210524696) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019321196298398) (lf 7084387486198430908456) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942187) (lf 950367283447365652) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 107214597963804) (lf 801734195516145706) (lf 110511187370119)) (node (lf 33538393350181) (lf 9371873814539030609944) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455598217) (lf 9372080991117006307372) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 950373882530496562) (lf 16040960235) (lf 16040960235))) (node (node (lf 1712271) (lf 1135014320024813612) (lf 1098992666072973360) (lf 1712271)) (node (lf 133603213615283) (lf 102261024309276) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092566125297806) (lf 954863183003811894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 7010510420318724866056) (lf 1990771) (lf 1990771))) (node (node (lf 396330512580509704) (lf 927848738507571264) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 138001260109995) (lf 7379517371482252951582) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023623) (lf 1144026463994642508) (lf 2023623) (lf 2023623)) (node (lf 16846315707) (lf 104463000387596) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1597587) (lf 3195235) (lf 765702099828031524) (lf 1597587)) (node (lf 1035927981128999074) (lf 7527046284777389129752) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1062972118612672548) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 13087014940) (lf 882798990016872490) (lf 9597722763)) (node (lf 129753983303844) (lf 86867861291036) (lf 129753983303844) (lf 129753983303844)) (node (lf 15772262603) (lf 9371783757939645825076) (lf 15772262603) (lf 15772262603)) (node (lf 8389500973) (lf 116011227922492) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 1135006070465789987) (lf 15972810812) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 927853678659469340) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448521) (lf 9298059835337991585850) (lf 14027448521) (lf 14027448521)) (node (lf 7852433461) (lf 9127297032) (lf 7852433461) (lf 7852433461))) (node (node (lf 3959644179) (lf 1135017070347386952) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 7527136360068471586846) (lf 68723570860061) (lf 68723570860061)) (node (lf 14564270233) (lf 1044957718224109576) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 9003074034455920082956) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000375941) (lf 878296495538143256) (lf 801730897652367396) (lf 10000375941)) (node (lf 128104447402149) (lf 7084369463003828371480) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 6863008545114027376684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1098994318696153126) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217805837) (lf 837756396002107422) (lf 8781695107665167712298) (lf 42334217805837)) (node (lf 2886000655) (lf 819749693805658140) (lf 2886000655) (lf 2886000655)) (node (lf 130306155323595) (lf 7822347327737772490804) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413527748780) (lf 1071972722542493758) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117110136283283) (lf 1135007169977434147) (lf 882809985133166652) (lf 117110136283283)) (node (lf 531458844581576742) (lf 6715371534432717832222) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 121510599237781) (lf 9372080998813587701818) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 6272631652368769122316) (lf 2023543) (lf 2023543))) (node (node (lf 423372451913875470) (lf 1135023667417153620) (lf 423372451913875470) (lf 423372451913875470)) (node (lf 4362592315) (lf 954849988864278558) (lf 4362592315) (lf 4362592315)) (node (lf 1827019) (lf 950367282910494732) (lf 1827019) (lf 1827019)) (node (lf 17047716032) (lf 936826793187737614) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 11208351879) (lf 954852741401444376) (lf 8781713118765142343716) (lf 11208351879)) (node (lf 837764100167843978) (lf 7379562404179991855128) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8486430125394151096454) (lf 7379562415175108132908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 116011630624816) (lf 1908841) (lf 1908841))) (node (node (lf 43432789794827) (lf 878307491728326696) (lf 114354578489392) (lf 43432789794827)) (node (lf 35737416605737) (lf 1135006070465789980) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898083468) (lf 7527136373262611120182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1144045712696983758) (lf 76974940848136) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080563207) (lf 107214866743354) (lf 1071986461069115452) (lf 2080563207)) (node (lf 34638710399019) (lf 7600833264370896437278) (lf 34638710399019) (lf 34638710399019)) (node (lf 778311) (lf 9298113881832055013440) (lf 778311) (lf 778311)) (node (lf 7785480280) (lf 7674611223571009454092) (lf 7785480280) (lf 7785480280))) (node (node (lf 319523) (lf 1134990677302804504) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 6862999535715749363752) (lf 8523341879) (lf 8523341879)) (node (lf 8389369941) (lf 14966439950) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 9002947934765865107470) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3178813) (lf 114359142055956) (lf 1138821)) (node (lf 8412526040113757855906) (lf 7379454317788934766616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362584124) (lf 837761896110571560) (lf 4362584124) (lf 4362584124)) (node (lf 1990885) (lf 1071972719723921428) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 105557411520540) (lf 882798990016774186) (lf 92919001325701)) (node (lf 59927477755949) (lf 1134990677303361560) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107668971721) (lf 7527091336166825705524) (lf 128107668971721) (lf 128107668971721)) (node (lf 16846282987) (lf 1728572) (lf 16846282987) (lf 16846282987))) (node (node (lf 1712265) (lf 819754099167117364) (lf 1071986461069115440) (lf 1712265)) (node (lf 6863008549520194945170) (lf 918839882200645660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535523156041) (lf 1144014369366736950) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 7010528434717234380808) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893333) (lf 954870336271843392) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998013082) (lf 819742000042917918) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1777753) (lf 1144027563506270286) (lf 1777753) (lf 1777753)) (node (lf 68727329366077) (lf 882782497342455820) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 2483101701) (lf 3342691) (lf 8560054952304818077732) (lf 2483101701)) (node (lf 1384489) (lf 9297933715856727310360) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1134999473396383784) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 122606686961702) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403045515) (lf 139651063988252) (lf 1071950177185005610) (lf 10403045515)) (node (lf 129753983254668) (lf 810740295393411100) (lf 129753983254668) (lf 129753983254668)) (node (lf 15772246155) (lf 7822284277342989189172) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 116012436029500) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 878304194132918326) (lf 134153170223166) (lf 46731190509587)) (node (lf 270245118056103956) (lf 954876376337989660) (lf 270245118056103956) (lf 270245118056103956)) (node (lf 680003) (lf 918836585008037946) (lf 680003) (lf 680003)) (node (lf 139104664576181) (lf 936823494652952584) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550627475) (lf 954875284275494988) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 9298023791147809767454) (lf 35738221912093) (lf 35738221912093)) (node (lf 761883) (lf 1004384090159480844) (lf 761883) (lf 761883)) (node (lf 572024230268092478) (lf 738668407435853838) (lf 572024230268092478) (lf 572024230268092478)))) (node (node (node (lf 13221666949) (lf 878301993096364056) (lf 127554355527716) (lf 13221666949)) (node (lf 127554691580068) (lf 7822239225953552613400) (lf 127554691580068) (lf 127554691580068)) (node (lf 1630279) (lf 7600878308063751618604) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 122606955495466) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887797121271134789642) (lf 878307491057238046) (lf 936846584397054000) (lf 9887797121271134789642)) (node (lf 7449436175) (lf 918828887084204060) (lf 7449436175) (lf 7449436175)) (node (lf 130306155323589) (lf 9298113875234985246772) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735119) (lf 1044951125986181200) (lf 8523735119) (lf 8523735119))) (node (node (lf 117110136283269) (lf 1144014369366499382) (lf 1071961172301299772) (lf 117110136283269)) (node (lf 4353710854812276670486) (lf 7527028273677414498334) (lf 4353710854812276670486) (lf 4353710854812276670486)) (node (lf 134704470204565) (lf 900825485033406528) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 7010501415318493364236) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579279) (lf 711652306021744664) (lf 10671579279) (lf 10671579279)) (node (lf 35738356211743) (lf 1144001175227203614) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 1062965519932293132) (lf 2056403) (lf 2056403)) (node (lf 3195139) (lf 127552879132686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 1144021517937393688) (lf 11140464678) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 864774697781821464) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729259970569) (lf 864785692898099244) (lf 57729259970569) (lf 57729259970569)) (node (lf 860201) (lf 127557509644336) (lf 860201) (lf 860201))) (node (node (lf 5301854223) (lf 1135014319756378152) (lf 134148203708464) (lf 5301854223)) (node (lf 1466419) (lf 900819985864507420) (lf 1466419) (lf 1466419)) (node (lf 3468348217263261270030) (lf 9371810780636921724982) (lf 3468348217263261270030) (lf 3468348217263261270030)) (node (lf 7449944145) (lf 639585917098639368) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671562903) (lf 1135014320964337722) (lf 8781587032269226901566) (lf 10671562903)) (node (lf 67624059232299) (lf 9371720695450234617886) (lf 67624059232299) (lf 67624059232299)) (node (lf 4353854988144442130454) (lf 9372081002112122585152) (lf 4353854988144442130454) (lf 4353854988144442130454)) (node (lf 8523833459) (lf 9002776796880513089548) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 6641539518842936737816) (lf 1368227) (lf 1368227)) (node (lf 106115691405471) (lf 810740298346299432) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389369885) (lf 1062972117136277518) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 90169885884436) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1062930883168141332) (lf 1138823)) (node (lf 1368103) (lf 756688306724732952) (lf 1368103) (lf 1368103)) (node (lf 1581247) (lf 7527136365566029725736) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 122606552743972) (lf 1990887) (lf 1990887))) (node (node (lf 13490135177) (lf 109962102112284) (lf 1071950177184907306) (lf 13490135177)) (node (lf 59926403915789) (lf 810734797835190300) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 9371765743541136310324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 14161576004) (lf 15772246187) (lf 15772246187))) (node (node (lf 3422740499) (lf 878304193998700596) (lf 104465550524466) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 1135012667535654940) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465225) (lf 7822284280641524072506) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 9127198728) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 1144019869408149568) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026797) (lf 7379535385880762466334) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385241) (lf 950337595827666952) (lf 5973385241) (lf 5973385241)) (node (lf 563017030879117372) (lf 1071933684510588940) (lf 563017030879117372) (lf 563017030879117372)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 90163980402724) (lf 4630618117)) (node (lf 26940786663433) (lf 7084360455804573614104) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906709733) (lf 116009617293350) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624500363) (lf 774706000279396382) (lf 8707718980185845383210) (lf 13624500363)) (node (lf 7449485355) (lf 900812289282998300) (lf 7449485355) (lf 7449485355)) (node (lf 44535388872717) (lf 7822320306140008218676) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 129756532932668) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46730922074117) (lf 918841538581725238) (lf 129756331606096) (lf 46730922074117)) (node (lf 134702322458773) (lf 116554675683356) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 927843784262795322) (lf 1990867) (lf 1990867)) (node (lf 139104664330421) (lf 8560226073697495678984) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 270231922305826828) (lf 1144026463994478659) (lf 270231922305826828) (lf 270231922305826828)) (node (lf 68723570810909) (lf 900806793335734302) (lf 68723570810909) (lf 68723570810909)) (node (lf 614427) (lf 1004396184787566604) (lf 614427) (lf 614427)) (node (lf 17114816703) (lf 765690006005432334) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1006706695) (lf 864780748853870616) (lf 882795691481989156) (lf 1006706695)) (node (lf 127554691563656) (lf 7084387477402337886232) (lf 127554691563656) (lf 127554691563656)) (node (lf 6912860231) (lf 9371765739143089799212) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 1071979318270083114) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 107212987695134) (lf 13153894448) (lf 112711552835723)) (node (lf 7449600015) (lf 1135001672419213340) (lf 7449600015) (lf 7449600015)) (node (lf 130306960629957) (lf 7084387493895012302902) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523735119) (lf 1071979320820219984) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 900822184887795747) (lf 1062957271447273532) (lf 954862087049461892)) (node (lf 855784546461073558) (lf 9297915704756752678942) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9002984002601856041108) (lf 7822338327135587500096) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 747674507178983436) (lf 17114783927) (lf 17114783927))) (node (node (lf 12819095695) (lf 819738698689249304) (lf 12819095695) (lf 12819095695)) (node (lf 69823350956063) (lf 6862963506918730334248) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056347) (lf 950340894765252622) (lf 2056347) (lf 2056347)) (node (lf 3285391) (lf 1062927584633257998) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098481635332) (lf 107213658325020) (lf 1044926379994775590) (lf 9740061028098481635332)) (node (lf 26941055131661) (lf 9298059816646293913624) (lf 26941055131661) (lf 26941055131661)) (node (lf 3837319128084159971336) (lf 7822338316140471222316) (lf 3837319128084159971336) (lf 3837319128084159971336)) (node (lf 128108474212521) (lf 130856849883184) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10671480967) (lf 864785690750451747) (lf 1071961172301299760) (lf 10671480967)) (node (lf 92484965266054652776169490) (lf 100062001020956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967751) (lf 9371846809433940754486) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315726385) (lf 738665108900970504) (lf 7315726385) (lf 7315726385))) (node (node (lf 12282159251) (lf 900825483422728227) (lf 9003083069142965534782) (lf 12282159251)) (node (lf 4501284810151336165402) (lf 7379508364282998194206) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 2023641) (lf 927851480844189768) (lf 2023641) (lf 2023641)) (node (lf 8255266875) (lf 855760899175481356) (lf 8255266875) (lf 8255266875))) (node (node (lf 29140078370853) (lf 7379409281792660979736) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200686117023) (lf 7084369471799921393704) (lf 140200686117023) (lf 140200686117023)) (node (lf 138553297895628) (lf 950350790772703252) (lf 138553297895628) (lf 138553297895628)) (node (lf 3293461) (lf 765693304540315668) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 747687702123823140) (lf 1204363)) (node (lf 100616656707719) (lf 6715389545532692463640) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 9298023796645367906344) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 122606552842276) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 116553869975580) (lf 114360618450986) (lf 1006739467)) (node (lf 130303739125925) (lf 900806791724777500) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 7600896326860307644468) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 15839420524) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013707411) (lf 918841538447507508) (lf 12751192124) (lf 12013707411)) (node (lf 64325524299827) (lf 954873077803057180) (lf 64325524299827) (lf 64325524299827)) (node (lf 6510223437) (lf 7527172404258653405242) (lf 6510223437) (lf 6510223437)) (node (lf 8389566565) (lf 936823494652854280) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959660571) (lf 927851479636181059) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 837756398552432670) (lf 33539064504349) (lf 33539064504349)) (node (lf 729161) (lf 14966390792) (lf 729161) (lf 729161)) (node (lf 139105067245805) (lf 8707800028486463782924) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 107212584484888) (lf 1044925280483147812) (lf 9463472261)) (node (lf 57727649128485) (lf 810731502253277208) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907571875973) (lf 7822230229749414133804) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 950373881725190182) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932939) (lf 878300893987373086) (lf 8560226092389193351210) (lf 42333143932939)) (node (lf 4228259855) (lf 92365419511836) (lf 4228259855) (lf 4228259855)) (node (lf 3394561239868911419404) (lf 7822338320538517733428) (lf 3394561239868911419404) (lf 3394561239868911419404)) (node (lf 1135037413930598572) (lf 134155384815676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 83418980840614172431630340) (lf 954863182198366262) (lf 134155988795496) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 139646433230876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 4280059004650550607940) (lf 9298113878533520130106) (lf 4280059004650550607940) (lf 4280059004650550607940)) (node (lf 1135041812513849524) (lf 6272559594774731063308) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 414364153013239820) (lf 1135020368882270286) (lf 414364153013239820) (lf 414364153013239820)) (node (lf 95509714816837451367415836) (lf 918821191845249054) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1810643) (lf 14966423564) (lf 1810643) (lf 1810643)) (node (lf 9408965512754617893054) (lf 9002776797980024717326) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134560903) (lf 918817891967852568) (lf 1098968476816998436) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 7822257240352062128152) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13490512007) (lf 7822257251347178405932) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 14160461872) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 774711505823563816) (lf 15972810800) (lf 112711552835717)) (node (lf 401453) (lf 864790088797028380) (lf 401453) (lf 401453)) (node (lf 8117504253868195217548) (lf 837769592691966006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663206) (lf 1071986468652433516) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080579607) (lf 927848738104918074) (lf 1071971067906097212) (lf 2080579607)) (node (lf 1107989974220062870) (lf 6862963501421172195358) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729111) (lf 7822347334334842257472) (lf 729111) (lf 729111)) (node (lf 64878971519064) (lf 93467883945996) (lf 64878971519064) (lf 64878971519064))) (node (node (lf 1581215) (lf 918817891967795224) (lf 1581215) (lf 1581215)) (node (lf 4228341791) (lf 774711501327269928) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 116008006582286) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8707718964792682594318) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778631) (lf 98966985670684) (lf 936839987327369254) (lf 10268778631)) (node (lf 59926403964965) (lf 9298077831044803428376) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 9298113870836938735660) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541313192) (lf 14161428530) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1171597) (lf 918841537910636588) (lf 1062957271447273520) (lf 1171597)) (node (lf 102816619602099) (lf 900822184887795740) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717199) (lf 9371864823832450269238) (lf 131405532717199) (lf 131405532717199)) (node (lf 60480388137008) (lf 8707601867903835865096) (lf 60480388137008) (lf 60480388137008))) (node (node (lf 6715326495144419672198) (lf 918841539252813888) (lf 8781713156148537688168) (lf 6715326495144419672198)) (node (lf 105015911276699) (lf 9297969747952281223198) (lf 105015911276699) (lf 105015911276699)) (node (lf 1728663) (lf 9371873843126332932172) (lf 1728663) (lf 1728663)) (node (lf 16980598971) (lf 1062926485121531916) (lf 16980598971) (lf 16980598971))) (node (node (lf 99517413531813) (lf 711652310450946072) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551833759) (lf 7822239234749645635624) (lf 140200551833759) (lf 140200551833759)) (node (lf 778271) (lf 14161182740) (lf 778271) (lf 778271)) (node (lf 3309861) (lf 1044916484390125588) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286731) (lf 3227955) (lf 9002812830075578630164) (lf 286731)) (node (lf 99517413499013) (lf 6715371531134182948888) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 7527109343968265453608) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 950373880517230612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 102258473984028) (lf 11408900138) (lf 110512261111943)) (node (lf 26941055082509) (lf 954846690329395224) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906181) (lf 6863008549512073887796) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846266603) (lf 1044951123972915250) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155209) (lf 1144008871808172067) (lf 1062977062656868400) (lf 1155209)) (node (lf 102816619585683) (lf 1135009369000722460) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125265038) (lf 9298113876334496874550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 8560036922513145774088) (lf 7852679219) (lf 7852679219))) (node (node (lf 48380189523988) (lf 954868679756480547) (lf 48380189523988) (lf 48380189523988)) (node (lf 855786745484361882) (lf 7527091324072197799966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1630359) (lf 9372081008709192351820) (lf 1630359) (lf 1630359)) (node (lf 16846250171) (lf 129751768203276) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 93469494558756) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 7600833261072361553944) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734412161093) (lf 9371873823335123632168) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1071972720797663268) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 138549404860444) (lf 936842186350624810) (lf 10403029131)) (node (lf 1062944631225090188) (lf 1134993975837704220) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 7379562419573154644020) (lf 13758980235) (lf 13758980235)) (node (lf 7315497005) (lf 122608297689148) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 1135014320561684532) (lf 16375513148) (lf 1220629)) (node (lf 64325524299813) (lf 954875276826345500) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 9371846811632964010042) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 114358336749576) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579283) (lf 1144024269602144328) (lf 10671579283) (lf 10671579283)) (node (lf 35738221977645) (lf 7600923336363444011038) (lf 35738221977645) (lf 35738221977645)) (node (lf 119311240331416) (lf 1071972718918615048) (lf 119311240331416) (lf 119311240331416)) (node (lf 2089087) (lf 6272559595874242691086) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 878300893584719896) (lf 9002812838871671652388) (lf 11074117765)) (node (lf 128104447402121) (lf 7379517368183718068248) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 7084369473998944649260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 122606955397162) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887652997285959254020) (lf 837759151492251678) (lf 9003074050948594499626) (lf 9887652997285959254020)) (node (lf 7449436199) (lf 837764092583575580) (lf 7449436199) (lf 7449436199)) (node (lf 130305886871749) (lf 927840485727911988) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1071979319612260414) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 1135007169977540662) (lf 936853181466918972) (lf 99516071190661)) (node (lf 531458844581576726) (lf 6862945487022662680606) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 134704738771141) (lf 7527172407557188288576) (lf 134704738771141) (lf 134704738771141)) (node (lf 1040503) (lf 738667307924226060) (lf 1040503) (lf 1040503))) (node (node (lf 423372451913842702) (lf 1144030866671910996) (lf 423372451913842702) (lf 423372451913842702)) (node (lf 35738356244511) (lf 9298113863140357341214) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 1004410478438940684) (lf 2056415) (lf 2056415)) (node (lf 2080960) (lf 1044913185855242254) (lf 2080960) (lf 2080960)))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 9003074047650059616292) (lf 13355835527)) (node (lf 1053944578930204834) (lf 7527136356769936703512) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1646665) (lf 7527136367765052981292) (lf 1646665) (lf 1646665)) (node (lf 860263) (lf 122608700391472) (lf 860263) (lf 860263))) (node (node (lf 5301723147) (lf 918841537642201128) (lf 127550328635440) (lf 5301723147)) (node (lf 3288703017) (lf 1144013269854748700) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 7600923349557583544374) (lf 1695823) (lf 1695823)) (node (lf 7449976937) (lf 630578718649188360) (lf 7449976937) (lf 7449976937))) (node (node (lf 3691241495) (lf 1135009369000722467) (lf 1099008059235991612) (lf 3691241495)) (node (lf 67624193466427) (lf 7822194193255813709854) (lf 67624193466427) (lf 67624193466427)) (node (lf 974919) (lf 9371900858127027437632) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 8560054939110678544396) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 1143997876691763224) (lf 352291) (lf 352291)) (node (lf 69823216672799) (lf 7084360464600666636328) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820701) (lf 950363984509779982) (lf 6241820701) (lf 6241820701)) (node (lf 3326217) (lf 8781695092272004923406) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 127553281785876) (lf 1204357)) (node (lf 8412490009117514285188) (lf 7527028270378879615000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 35738289143856) (lf 9297996775047603634216) (lf 35738289143856) (lf 35738289143856)) (node (lf 1876163) (lf 950350791846445092) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 105564055535644) (lf 936842186350526506) (lf 110511187370117)) (node (lf 59926672416781) (lf 1143997876692320280) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035209) (lf 7822239241346715402292) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1826876) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358739894408) (lf 878301994975412276) (lf 1099008059235991600) (lf 114358739894408)) (node (lf 8929061901273753084066) (lf 927847081589604380) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750412365) (lf 7379562422871689527354) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 7231889363602151653384) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893321) (lf 105564055797824) (lf 10268893321) (lf 10268893321)) (node (lf 1126002723126591642) (lf 9297978755151535980574) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510288981) (lf 1135023662652194900) (lf 6510288981) (lf 6510288981)) (node (lf 563017031416119388) (lf 936825693676208140) (lf 563017031416119388) (lf 563017031416119388)))) (node (node (node (lf 4630585349) (lf 3244397) (lf 8707628904894762926116) (lf 4630585349)) (node (lf 26940786663461) (lf 9371720692151699734552) (lf 26940786663461) (lf 26940786663461)) (node (lf 97926681115941660810297348) (lf 1144006672785342504) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 950357389050527782) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 756691601501478942) (lf 1098971775351881770) (lf 11476787339)) (node (lf 3288686631) (lf 819747494782369820) (lf 3288686631) (lf 3288686631)) (node (lf 8634004080183119200394) (lf 864790090944610356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127639725) (lf 122609505796156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944596496389) (lf 864791194952532022) (lf 114362363281476) (lf 15944596496389)) (node (lf 99517816152213) (lf 113256140750876) (lf 99517816152213) (lf 99517816152213)) (node (lf 679955) (lf 9298077849736501100602) (lf 679955) (lf 679955)) (node (lf 134706483601589) (lf 1044909887320457224) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550627467) (lf 112163273048140) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 9371810767442782191646) (lf 68723839311901) (lf 68723839311901)) (node (lf 1007699) (lf 950349690724188172) (lf 1007699) (lf 1007699)) (node (lf 572022031244836926) (lf 7674584203072756809742) (lf 572022031244836926) (lf 572022031244836926)))) (node (node (node (lf 13221798021) (lf 837759151089598488) (lf 129753378816036) (lf 13221798021)) (node (lf 1044928033423917192) (lf 819738701508034584) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302198343) (lf 7822239236948668891180) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 1004407181917274154) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121271134789636) (lf 900827138461597726) (lf 1044932977064558640) (lf 9887797121271134789636)) (node (lf 4228177935) (lf 927836086473162780) (lf 4228177935) (lf 4228177935)) (node (lf 114912724033677) (lf 9371900851529957670964) (lf 114912724033677) (lf 114912724033677)) (node (lf 1040495) (lf 1062965524495695952) (lf 1040495) (lf 1040495))) (node (node (lf 810731505810817156) (lf 1144021519950659638) (lf 1098982770468175932) (lf 810731505810817156)) (node (lf 105015642841255) (lf 7600815249972386922526) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 9298059838636526469184) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 7674584201973245181964) (lf 17114783987) (lf 17114783987))) (node (node (lf 12819095707) (lf 756688302966538264) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956087) (lf 9372080983420424912926) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 1071979316256817164) (lf 1728667) (lf 1728667)) (node (lf 3227907) (lf 855761998687207438) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 89620801110044) (lf 91263492030502) (lf 1122313)) (node (lf 1417261) (lf 9298023787849274884120) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9298023798844391161900) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047028777) (lf 129756532932656) (lf 7047028777) (lf 7047028777))) (node (node (lf 9961593097067773902854) (lf 1144021519011135528) (lf 936853181466918960) (lf 9961593097067773902854)) (node (lf 32439284441139) (lf 918834384642424860) (lf 32439284441139) (lf 32439284441139)) (node (lf 4058707078566841499662) (lf 7600959378354602573878) (lf 4058707078566841499662) (lf 4058707078566841499662)) (node (lf 7449944113) (lf 7010402333927667777544) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268893319) (lf 1144016568389681187) (lf 8707908142365311565886) (lf 10268893319)) (node (lf 2287666513556575436826) (lf 6715425577628246376478) (lf 2287666513556575436826) (lf 2287666513556575436826)) (node (lf 1777875) (lf 7600977402648716738632) (lf 1777875) (lf 1777875)) (node (lf 8523833451) (lf 801717702841729036) (lf 8523833451) (lf 8523833451))) (node (node (lf 1400995) (lf 6715326495137909162008) (lf 1400995) (lf 1400995)) (node (lf 140200686117051) (lf 9297969753449839362088) (lf 140200686117051) (lf 140200686117051)) (node (lf 14832804045) (lf 1071972719321268238) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 738671706776043540) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1098959680723976212) (lf 1204359)) (node (lf 3691323431) (lf 9297915701458217795608) (lf 3691323431) (lf 3691323431)) (node (lf 1597507) (lf 7600923341861002149928) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 14161313828) (lf 1892547) (lf 1892547))) (node (node (lf 13490266249) (lf 109964249595932) (lf 1098971775351783466) (lf 13490266249)) (node (lf 59927477723149) (lf 819741997224149020) (lf 59927477723149) (lf 59927477723149)) (node (lf 8560262138234951729288) (lf 7084387492795500675124) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 14161674320) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3025491222364862709779) (lf 864790095440904244) (lf 130853829984306) (lf 3025491222364862709779)) (node (lf 1482805) (lf 1144019866924613660) (lf 1482805) (lf 1482805)) (node (lf 6510223439) (lf 864793389479493690) (lf 6510223439) (lf 6510223439)) (node (lf 8389566579) (lf 74770817613832) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269787) (lf 1144021520621748288) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 7527109338470707314718) (lf 35738222026781) (lf 35738222026781)) (node (lf 6510288969) (lf 950340894362599432) (lf 6510288969) (lf 6510288969)) (node (lf 563013732344234044) (lf 1098955282677465100) (lf 563013732344234044) (lf 563013732344234044)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 855774093315014692) (lf 2483200005)) (node (lf 57727649128487) (lf 7379508360984463310872) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 7379508371979579588652) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 950363986120392742) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 810734797835231262) (lf 9002866885365735079978) (lf 7453250302387237781643)) (node (lf 4228259879) (lf 918826688060915740) (lf 4228259879) (lf 4228259879)) (node (lf 59928820162573) (lf 900818887963639860) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307497500845) (lf 129757338239036) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801155093) (lf 927848737836482614) (lf 130855843250256) (lf 46732801155093)) (node (lf 99517749035156) (lf 1135023662652096540) (lf 99517749035156) (lf 99517749035156)) (node (lf 1728659) (lf 9298086856935755857978) (lf 1728659) (lf 1728659)) (node (lf 134705544077493) (lf 6124958620587021942796) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 414347110381682700) (lf 1144026468625399884) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 68723570745373) (lf 9298059819944828796958) (lf 68723570745373) (lf 68723570745373)) (node (lf 1007643) (lf 116007872364556) (lf 1007643) (lf 1007643)) (node (lf 17114783983) (lf 7231889366900686536718) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1543577607) (lf 864774695835664408) (lf 936838887815741476) (lf 1543577607)) (node (lf 1400875) (lf 7379535382582227583000) (lf 1400875) (lf 1400875)) (node (lf 5302181895) (lf 7084387488397454164012) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 116010422517808) (lf 15638257863) (lf 15638257863))) (node (node (lf 11610988677) (lf 1134996726899245086) (lf 13959299120) (lf 11610988677)) (node (lf 495430047092785190) (lf 1144008871808172060) (lf 495430047092785190) (lf 495430047092785190)) (node (lf 130305886822541) (lf 7379535399074901999670) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485263) (lf 1062977069569114216) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087250813060) (lf 900822184887869498) (lf 1071964470836232252) (lf 954862087250813060)) (node (lf 1107989974220161190) (lf 9371702681051725103134) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 918839883542921280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 8781397853597086302220) (lf 16577781943) (lf 16577781943))) (node (node (lf 8191210140077751713934) (lf 837753097467166744) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341815) (lf 7084324435803647606824) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956932425629850) (lf 950349690858405902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293443) (lf 1071934784022216718) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205152082650513412) (lf 94568939094044) (lf 1062940778772693030) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 9371846792941266337816) (lf 59926672416811) (lf 59926672416811)) (node (lf 3837319128084159954952) (lf 9371864818334892130348) (lf 3837319128084159954952) (lf 3837319128084159954952)) (node (lf 128108541542600) (lf 134154579509296) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13892706439) (lf 864785697394393132) (lf 1098982770468175920) (lf 13892706439)) (node (lf 92487031319406406334308386) (lf 1135007169977434140) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405666967695) (lf 7822338321638029361206) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315529777) (lf 738665109706276872) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671546503) (lf 900825489529700416) (lf 8707908152260916215888) (lf 10671546503)) (node (lf 4501275802401721630746) (lf 7527082316872943042590) (lf 4501275802401721630746) (lf 4501275802401721630746)) (node (lf 1777815) (lf 9371873840927309676616) (lf 1777815) (lf 1777815)) (node (lf 17114833147) (lf 882782497342357516) (lf 17114833147) (lf 17114833147))) (node (node (lf 88253503491431971867082756) (lf 7526983234382605828120) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 7379517376979811090472) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 116008409235476) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 9932505108) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 7010510435711887654948) (lf 1335435)) (node (lf 127005875314855) (lf 6862963498122637312024) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 9371810772940340330536) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 950363985986175012) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 116559171977244) (lf 127554758180906) (lf 2885787659)) (node (lf 130303739125901) (lf 918821190502694940) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302231115) (lf 7822257255745224917044) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 15973638254) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403111059) (lf 927848737702264884) (lf 13959299132) (lf 10403111059)) (node (lf 29140480991253) (lf 109957605818396) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223433) (lf 7600959380553625829434) (lf 6510223433) (lf 6510223433)) (node (lf 8389566549) (lf 1044909887320358920) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080595987) (lf 927851487487967304) (lf 2080595987) (lf 2080595987)) (node (lf 68723570860085) (lf 9297996769550045495326) (lf 68723570860085) (lf 68723570860085)) (node (lf 729113) (lf 116007604027400) (lf 729113) (lf 729113)) (node (lf 16980549869) (lf 8781587004781436207116) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 10000343173) (lf 878288798956634136) (lf 1062939679261065252) (lf 10000343173)) (node (lf 57727112224777) (lf 9297969744653746339864) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 810742497369554988) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1044951123167608870) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217674763) (lf 819741997224189982) (lf 8707800044979138199594) (lf 42334217674763)) (node (lf 7449600049) (lf 1134999473395925020) (lf 7449600049) (lf 7449600049)) (node (lf 3984857050227617071116) (lf 918833286473154612) (lf 3984857050227617071116) (lf 3984857050227617071116)) (node (lf 1067481769849749676) (lf 950373883335802942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840616371454885892) (lf 954870335600754742) (lf 130857722298476) (lf 83418980840616371454885892)) (node (lf 1098977826827436180) (lf 1144052852273938460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 3394597273064513765396) (lf 9371900854828492554298) (lf 3394597273064513765396) (lf 3394597273064513765396)) (node (lf 1103514964915290292) (lf 666609713886167052) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1302559) (lf 1144027568137027662) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 9298077834343338311710) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1810635) (lf 116007872462860) (lf 1810635) (lf 1810635)) (node (lf 17114833089) (lf 9529851918) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11208302727) (lf 918817891968114712) (lf 8707745998485074772004) (lf 11208302727)) (node (lf 102815948431499) (lf 837753100017549336) (lf 102815948431499) (lf 102815948431499)) (node (lf 15503843527) (lf 837764095133827116) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 14965768240) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891447050372) (lf 878301994170105896) (lf 16375513136) (lf 918828891447050372)) (node (lf 4362477609) (lf 900818886352863260) (lf 4362477609) (lf 4362477609)) (node (lf 8707800064226900869260) (lf 9297996782744185028662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407344877774) (lf 1099008065611399276) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910023) (lf 954865381221548067) (lf 1062977062656868412) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 7084324430306089467934) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680007) (lf 927847082797678656) (lf 680007) (lf 680007)) (node (lf 7919796328) (lf 765688906493804556) (lf 7919796328) (lf 7919796328))) (node (node (lf 1581209) (lf 927825091356753944) (lf 1581209) (lf 1581209)) (node (lf 8523341883) (lf 9297933724652820332584) (lf 8523341883) (lf 8523341883)) (node (lf 8389402717) (lf 122605076348942) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 8560226076996030562318) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11342520455) (lf 98960543219740) (lf 1062940778772791334) (lf 11342520455)) (node (lf 33538124898317) (lf 9371864807339775852568) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107132035271) (lf 9371900847131911159852) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108407095464) (lf 14966734898) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 14026924173) (lf 927848737165393964) (lf 1044949469739221040) (lf 14026924173)) (node (lf 100617462112403) (lf 918836583665713180) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532684431) (lf 7822347328837284118582) (lf 131405532684431) (lf 131405532684431)) (node (lf 60480387940400) (lf 747672308155727880) (lf 60480387940400) (lf 60480387940400))) (node (node (lf 1253401) (lf 927847081589604387) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 9371756724247253647390) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827015) (lf 954875277631717452) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 1071933684510490636) (lf 17114816755) (lf 17114816755))) (node (node (lf 95119098552453) (lf 9297870665461944008728) (lf 95119098552453) (lf 95119098552453)) (node (lf 864796144299327646) (lf 819747497601056808) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1827023) (lf 116008409333780) (lf 1827023) (lf 1827023)) (node (lf 3162407) (lf 1062930883168043028) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p39058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4c985531f8752103298dcbd326362f841fc8bd507822f5c555931d872e49d298dc3c126154c662fb87690f554c5e09d85e706af1c94943435586aa16241ab53158bce04cc94453138ed61c841cf8792a5b31dc496c53118ee21b3c3d4530f86b20d5c32e817b044d4c362e085c307154c2e3a38bdd0bee4b2a97ec5ed25f94c263a383c90f554c1e1e2840ca60b0fe494253038e4a1d82980c5df0f254bfe3a787530c4549fe2db927ea5f3168c2a94bd397a62aac97c81dd25e62d0297ec1330e3e4a2297dc3cb08194be65e98bd725ef0f2c94b52f58266061a8c2c5fd07ce4612979c19925e317f41f19184a5df1c843b0518f8e96463a976c5f70e961dc41ed87aa97b306743df8bdf074a1dac3ca879303721a8c5ec51d9a3b20e32975c39725d30f0c2064bd9824e1c5438f8bd8a5cf0bb41a352e585de0e22971c14b0aa54b862ce92df8cd61d8a96ec5fb07d249ea96dc2fd06754b661f081a324d94b5e07c91a6a5ab14d42eb52d38cb219ea968d183004d4b3e09883b503714b3631d820ca5971b3c3d752c98d9e1c0295dc59b030d2f6695d8bd8a52717dc0d1815d25254b1e27b86dea58b1e043bf8622a58701140a792c1803a037a95fc5350efe1c4a95ec2cd21d54aee95a8bdaa57318043c183fb0f794ade07c8502a56b14c42f78552a56714c42a952b18866153a957c52309461372956c6350d794aae24e84e2a55301bc0c452a785c6104a952c5310a9d492e342924a861b047418652a3833a0e5c0dc52a182ba070a939c15d24e54a7e0bb929d88ba162a94dc6c70e0148f6300858b07f248fc91e835aa4ab18041ae925d24a94a6617e838b070e06bc8eb529785c6104294ac5fd25270f740e1529182664a1a947c2fd070d4a363b583990f254a2e17e838aa4db17ec936523da4ba48f2944c595250f14ac2a0528585fa0d62941c3af24c94a063518bd8a4ff17ec3a683e70f5549f61e9840ca4f71b3c3d652798ed649de17783d906e549d6171840ea4e717f41e381a3038549c62f3926f8a56163c2a0526d838615ac3d5526b8782070a934c17124cf1d541ac52658ed21e4a0fcc03b03f1498e2f784330aa149862cf8188a4bf02a48eb525d8cc2197c2c5525b8d221b7292cc61b0c3e048c18952578c3e184c92ac05f044d494e02280dea4a3190c2a68742a49f18d433c524d8c6e19e2925c6350d7d492634580a9053e09aa90bc659242d491e32e86dca41b02cc2eb47f9a41a1fe28f3c65d0d22479c11552458d16099a91fc1f1247d490e321873aa483018c2c548119062204291fc11d0666478291ec06b044d48ee0578268a47306cc1de481d9042207291bc635105948d6306861b0d7d48ce06f9231899613642eb522f88b61262916cbe717ca0e5c556522b808a053a914c6550c45489e22e8026a44b07c4309861b0456005c18a522183e24882911c1b3243d488600a801d0456185418a521f813a031a90ec5a10b1546ce02691b2a4371a1435e5219835e06b4013521780ca08aa3f4c8390fd1485630d86dc8f971f2c004521380ca09a4309822aa42306b41c551f98ca647e23e6c7cd0011483e32086bca41b20d4407482f906a20ba225c41f09ae112a905c4190c5e14ec21852098b42154a903c4d5098e175a402c837100948162e884e0a407107c225520180d6162a8ffc065044d209e0f588268d8b07ac36247ff906e1ffa8fec1eb009e191c108482d8ca619e23eec6070fba20b28fdc42100ce13fc32d8464a3f31eec36e51f78d0e1a242eb51f58c46009c1118623004e1d5c8f9c17b06b947c60f586450e1a084c0078310a3df002c00682270c2609a28f6c6590cf1202634582688fab1f5440451eb883e013c3238446a3d31eec3e347f5883e013c32384488fb304f43ec87f4900320dc40051e7802a09a2272c57706b9137e27285bf09bd1fb641087eca3cb1fac8f1c835103147863868312a3bf07ac0278647041d477641a87f8a3b71a5405a826a904f19143868313001e084a3e8c7d1104e181a8ecc0af23af1a4413446c5861a0c3c007860d04251b06360860b0d8947563298676a3a718e433b51d18e1a0cc439f51cf84a6092c8e6c63b0ced3c3605a85d69ddf1c3431b87389dd747347758f0d05663bba775c2bd05623baa8e6cf191dda0b2478451cb8162175a8e4c6850846132c31186d9095d471e057868b04d9471632e86850dc92d2e335866d169519fe33589f48cfb19fc304867ca38708dc1178efaa34b17fc8d251c1890e11ec2c551bf8d221b7a8dec69304d146ee8dd86f90dee44e28ddd0d90de6436a8dcc38f236f1e1c3c28622a36b46740eb81a9004d126e22d845d0455125624d8573092946ce20f854d0c86112a346c68f0d1a175a8d8c5a5032946be2f081b6a35b127c25e51ab89561422128c1eb03da09428d4c14b0329469e2ff84590946148428151a588b2141a8d1c77d0f491b8e348826c8dc31b8c30986e0a3431d54200519f8bfa068c0e24389833a0e741b94387871217541c3519d82e6069c0eb519b8c6e19da8ccc3930819465e35686b30c4546568ca8b05072a2b4a8cac397075a317a8c9c5fd033246228c8c6af0d6a188a8c7c2ef068d463620c851f0a3a10b28c5c59f0ec146261e69184a30f1bb4374915ea30b059c0e15183814e02ac2eb5181823a0c428bfc1e303f1) (ReplayFast.packedGroup 6 0x153c9c3933f268d4e1e99f834518bd4e163bd87790c454e0e38086fd0a3a1a649408c5aa703148c26d533f8a9e0d1446e8599267e4dfe1cb930ea67f4cfc631537b8b8617543d25379a6d606229a5c3cb08214d1e5a08c82900f20d440352f58ee20f7c93dc5fb24f51eae3b885fb07b61d343d552e58ee206749bc4ecd8ee20f6c972454f91ba153c76652ab85c2436291ec7470ec53b36510859f0cda1d8c2b592f48a9f31b446e866d0a9e31a428b86d1269531c608584da8aa71bec27586992555153e1a28c57033a07645af937b18e223742cc866d26ee311c3aa81710c02153c2d2809508b2149424c858b092618e42e586790db214022a7c34518ae06740ec8b5f26f631c446e85990cda4ddc62387770c0223dc632867d0a3e4dfc212935d0a9e31ac213931718ce30d429184a31d9a175c26d84dd014e1e7c0d88123268d153e3aa81710c0214c42d185510a9e162c2a9814323c248f4994537f8cda4df623885670ec54dee3b8937987c249b295bc60308b2149495b53778e961d8a9bac0f918d14dce2d18552a6e302e4260532b8ee217ec995536f81b2009a29fc52b0a7d280e3a3877114054db61d48412a51304c42f387252511070e2fe81c2a6d715ac3b14ffd9ffa3dec0d990e6a6d3113c23a53478f4a0ce419d804b268d4d9e3cf84dea6cb04ec9435363884e11c29b0c04b02a14d7e09d81b8a6bb17cc2f88c67084e31aa9adc51d0a3e145c6338c65234e31a29acc5c30f494d5e191831d037146262fe9188a6ab202c3ebc00910421f5a99dc3f926754d4e0cc92a18bfa4a822a9c7350aa54d460d791d783de475a9a7c6350c454d360ae8186a5f314c42f892f8a4d717f493553418262061a1a2c34526824d3446e526b8e8a15ac9358358a69b0f4492a5345824e06e29a0c345037e237463681e10f8e17842cc85fd0cda4d1430081990efa1d8c3b287450ad61d2c38a81c3188e0f043de934d18ca4d3c6359341267630d29a7c5a50a624ac49a1854f18ce11e423d851d22654d36363851f26970b8438053458332170c2f88c6b268230d49a28762a6930bf419c53478c82083a2a0c52b024e15029a2c5fd0ad61d2c0e18c4707824c2a9a1c7450e96162c0b88c46a68314ac09d87250a814c2e3be928a90130f4c985418b83de20220c1c18b0aba060a99fc74726654cf62db85ab03714c26295859302761c942f38540a56314c495852638a62498a1a2c77d11ba0d14300930916be2da499e89eb0b364cfc3aa83f90f7a1b1c33682eb0eca1c0437e87150a3a1a649408b62a67f23745af933d13d6166c99a8b5aa67b4cdc5ad83f905d6104c1d48b5926770bf493453378b324cd63a59332a6131df41fd81ab071607c45eb9309266a237499b8c50a67310e42a75335a6121df41fd81ab071607c45eb933507194cde16f83cb21a54cd60f888dd266a23742cc82df0822104c1e58a1d0cda1d8c3a2856b25724aec34881b304d202a47b8533583e218040d583fb02da075c057859904d21a4495c8745266719b43b1530998da1df40d583fb071607c45eb8c4711ba16640ec8a2102c24bd60c38189024e04c40998073186a31ac63292098a6217c439a920897af1d545eb92b8a06f0f4c2084f199e3241c41189036a5c7165497a45538a6217c497143458efa23742a98c7119062db40d5930907160d1417e8c43265b0ea4987c2df08250d162cc834526170f2c62a434585da4c7c2088c4305fa31543a58345046e1d8a984c3c124a9154e46e855307a64952965c5fb0e8e4b2a92ac2df0821154e3a3877d11f631b447b8b5f0b3206ac2a98a2124aa0e2c17687630cca19c463292cf188e4cbc18382fd020204140788c3501ea12549818027087631aa967c161069208e40c445538356180c2cc88f711f61d1c3be816d24aa0e2c1c681d705da02bc9678c4706120c1c17e8c3526061d8c3b08c6b0ce21c5429885f10b46154c2a78c650bae052421c869523e94b3e3a3821707ca0d12940c5f30f4949563a391d98bf60f049654be1826606e25efc53125c52f763a3876907a62aaa5edc3c708192f662f692ce97af1e0c1fc81ab23b24cba5eac3e117a717ec0e14bd18b3e061a5a0c5fb0ee24c22555c5fb0f55280e2fb932a91bb2aac5eb8bdd16822f843df8bdf0bbe23745ea931317a21dac0ce8bd9074a06e42b793010f2a049c38a871f06822f6c8ef85570bde4a0246ecbd717a62d045f083f30eaa180446e87830f7a280c5e882fd261d280e5558bd317ae0fcc3df8bdf17ba177c3aa88dd076a4c442db92cf0372280c093813b02e22f6c29885a324aa06525a0cbd726162f5496c81dd16814c2e5e98bdd15564c2c5ef876926222f443a3931905fa4cb2998c14d028a009a997c60302f206ac0eb532d87820e1c5e988dd07d22d04301817903560e2c0eb80af23794c461da872126014c2e5ee85f70e8e4c2c9888bd4a6570f7c3d55327833a0e7409881b8a6174c9c98553298b0e16141ac53278efa2f5c5e983eb0e8e2f742cc88dd07d22d0430181790356075c1c5838d015e0bf41348bd10d161d84981871517b64c6e2f887a4a533128c2eb4bd795564a645ea8bd7072e4c6c5eb9321878a0b8c870529997a64c843aa860126361e0c3de8bd711ba4a645e88aab264b0ea495353238ec20ca40c353038b324c0a990cbe117ae)) (q (ReplayFast.packedGroup 6 0x511e0bc875507fa0d62a22c5d109c5510e10f87570cc5510605c84e2a87f1d541fe87bca8671d1ca19543d802e053a94ec063253950ee9c285d68a831c542a054398b3604dc1ab5437830e50d62b58760a8671b343d45431894a188aa17d197094a136aa16c75106021c4aa15c5b30f510246048843b092549fe93f9184a85304dc5e8478783560bf4997838b070e1e1c91d54278ed250963a387a8a84706ac0eb5421803a053a9fcc17527f1507e05791d6a83b1a6437f541b8ee249eaa0cc6d50f5d4d1e38a934689fb1a3427e84aea82f1164281540f889a1164a075415894e1372a09c161031150463a39318a81f4fc4634540d80861112a05c63d0d79502625285d6a80f029406f521382f6484a9b3d2b108664d9aa02c3e926a54dd60ae94029443176c38f853c80af2884636805726b64dd40708b5f02ba2b24a01c19903810d5e2ed8356a8030384277417382e6009a9ffc7470ed22aaa9fed33d0f254fee39a8556a7f30bfc09253f78c86111a9fac4a30a011d0e36884f08e7b1d0c306873ca7e71c7c2f29286a7e3127c27653ef8b6a13b2772c173024911ce32e822a80af015c239810b021a2b2451081831dca06cc79253ed8e6a4a929c4c55723d60d0202bc473020a2b24510859f271208b463681e10f924fb42b5818102c2015c0ad8c47265e315c0ce91af27de4b7c63253ef805223e447a84670a4e01dc63387df017a1f2a9f6c59f25c6061c9f68c6aa7d31f5c3ed447398da288456493e90f92167c9c493ad030615a40938131026630d463587350be2155c7938425012e11cc63253eb8d9e1eba9f4d3eb18d628845648c6d00de1f242f0859f27da061c2b4856b0ec21d8c38a86650cd64fa463284250b424ac49d88c6718d2127c25d86e709d54fb62f8859f024e04c49ee8c3518ca1cd42d092b2a7d72b245108c6d0bc204cc2cf853f084a01bc9f4936b8b3e4dac97153e98cca19ac24a8c64a7cf17b43b583a50f254f960808089236947ce10e91f2a7c702a406f53e1a652124a9ead3d50eb94f7e35186faa7bb4df49e9842527b71c542ab47f18f961fc29ecc71f27754f5e027864704254f562b38470a7a719ac3b2537d8cd64df29e8c49f09d54f3e17e8354a79b013422353cba766032a9e4c4a30a054f1e36783e50f5d4f1634c84e0a78713142eb53c18ed24b729d9c21b0fd547be22780ed23dd4e7e015812b0f9b01dc3e687e0a7134e44564529f80b601842815291807e010c2a8528382f649be030858aa48b012c2aa521382ea009a2a9c5f90aa547be2fc93b2a3cf179c94851c9815647228dac6032369470e0d19388a353176c937519f87c2467a41cc329273d07e631981f8906f17b494148358c064a7a418c1ef242520ae0f79244905307bc8f34825846a470a410c1ef23dd207e2d191a8838b17f40e242f983d20be217bc1e905ed0bee0f482fa85eb07a417a425d83ce0972216c419085910be20c842e8863106421841fb83c607ea276c5f909d914f6295853c839317f40e441c18bfa07020e3c5fd038d1eb62fd87ac8f5317ec3d444f38bf213ca278c5f909e113ae2fc84ea89df17e427741f783c607da10dc83504351f8e41a87e28fa720e43e947cd90721f3240bc839102d205640a881e8fcb20843f247f390621fca411c83710451f2e41b87ca8fdf20dc3f746079052181a411c8230c0d1f6e41586068fa7209430340098fb600223e7c7d30011086e3e7800883cb079410d53bf82ce070a9dec01d06254ac62d085ef25611ebe2fd87aea7771d2c8c553398be24ce2186c1f10619482e01c920aa42f07b490b523b83de48ea8ffc1ed23fd497e0f7925ea38f07bc8e351d18c8a47428f0c1f123c1209e1988826a3e30cc48f8449b83da126a9dcc65d237d46f60f791bca35717fc8d546e383de1b8a109c1eb042508460f582108887107c2214449883e1122389c5350e25049629b8124841b07ac106420f83d6083a105c1eb041508a60f68228845707b4115426583de0992113c1ed044d08960f682248aaf14c42ab45518a6215422aac5310aa912be21184ae888b107c2224447883e111a281c5ff0a051196210846484db07bc136426783de099a135c1ef04d509a60f782688a0b17fc28245018bfe1402283c5ff0a0d14262ff85088f7b18043de431383e20c4a18ac1f106290c460f88310861f07c4187518183e24602997c3f7265d4afe3a792bea49307bc92451db83de476a8cec60323394ede21b84dc83af180c0eb53b588b6162a9d9c1c10b6a13b29d8c4590a4a12629bac51726ea4d6a9d7c49f09754eb62cd8188a757128c27053a98a4e124a9d3c6370e72185433c52658bbe49929d2c16106954ce6298873126714e8e2ff84590b154e861f29318a73f0cac824539d8a7639da9cdc4250d32137a417c3e3188d20664178818a73317b40ce83a503714e4e3939392a72f06648c253798d8e1bea039c59f00e619c49bc5395892a124c31b86570cf14e4e2f69364a7230d143e4538f8e961d829c6c3a527171dac980538982ba2f529c3c7210f254dfe2f3813325454da62899368a67f147c38052cda1ce40d42a7c1eb25990d162a78345072e4c3c46e4345868a153c99f8c5f26fe23729c1c3c5081d4dfe9bf87770c021664175866d08220f043b187650e8a1c549c186c70f794d1e09392b2a67f) (q (ReplayFast.packedGroup 6 0x15a40ad815f02ba01bc01786650cd619b433388b516da2d8403b84950fbe142c29285270f96208c5b28b6309421b242754c79908600e4a338c78a8e702bc013546783ba015a418c0af106131e663c8a2b28a6314263cc05718f227ac50e927f0f7e28ba63cc05728ce52b2421d4650072015c63c884318fb07745b3484380ae31f402b884303ba2daa9a8c6670df5210e2f392fd108627ac38f947327ce28bc5eb8a1e8f0f0fc43c34c7d98fa52ac5164c7da5fa07744f54c79a8ca00e49a88a2926a631e41ee8c5c98f331f40cc8bd9187a4d4c9788c4f02ba07041e082fd070e1f04076875528ee1e0c63c87bd035e1b5c134535180ae179ca598a2b145a4e4c38f938d1436287ca398a2f07de1e0c9c78a1d05fa4d42a59d4af25fa3202a58c2fd0f064d46a3b8755070e4d443de54af82ba52b609992baa41f1a2c90754aba8a6314aa54c65902f6089aa53c21504a5529638a93baa947128ca308500a943108c2eb549f8c8a1ce2a4ec0ed0381526e0ac8358a933109426e403980722b4aa3fc7470eb900e602b947f00714e863a693a0a92f19943804039807251945688ad515961c7c9e954898b12075a128c6530c6e188a01cc05704a215d42bb803913a22b4456987bf15ae1d1ca44949715260fc4995943906b22b1c17e8ac2a92f057496c9429158e4a14561548995ae2b1493f94891525525634a80b504d100e602b946504a2119c4e88ad115aa1c7ca2493d915862b149428ac728d2512401c946ca50b15dc2ba83eb2509524e0d1949187ba0712128c25115a54b9e973838a84a3015c128947f8f7e519456885db28fd523e0d5930aa9132b5c56287ab158e0fb43be81ab07160bb43a6816107ca0d1aa3fcad715a22744a34947f23862b1c1f59489250e04dc561948da616065ca45c3e9254152261f58ad10e2a521c3928ac2a90f0bf4985833b0672046c9b05485808e084aa41c7470ec1520633986750c4551fea348ac524fe2b5aa3ec63d28f71a14311425195a2094456a54798fb62074216547785fa51d63c1838aa8e71da43a3878f0eba1b9c3d440398b6e068c01c547182c2061c0c4812700de0ceca31c25305da08541a44251a8ca27441289462a8df068ca36c3dd25411a7e12a849723a24ca201cc5e50a7a4a1c3c9878f00720ee4351869f101e478c216425180ae51a4569815d031201bc38f8a2127b21d943b08425158a19943368745092e23742c3842108b6199412887c1082a09541ac820506620c0431192c521be1ef437a8685228151ae1f18ac4a8d30774549546782c205740ee8b5aa8cb5194514859b18f551962ca858f1455518ea248ac2a8c31b6436b8622a7ab18fc2234c6d8332070a634c4650b15319e3b585b898cb1cf462bc72702760ed480b48f791ee0702623c637233630d630a873a96bf1c2c39d4ac98f061ef203ac5850931015e6368057188e064403a81490f924dcc5af873104261c545648599068a1d94332825496bf015c03a8c47159231b43e48149024e4dcc61a85f10b464a946328c670a3a10942f0805703b22d7c9e2839d18ae1df43d286990c7e12ec22386bf093a127c3428c690a4a4df622c850098cb015c03a85a30f9217c4952842518da16649588c650a3e4df2623c05700ea1f242f885a318da154495984250e2a16646238c650a3e19ac9ea4c4798da1f2403a85990be2015c2d192b30e2a517c46e80990ec21d2c62381712361517e3368764a8b717bc95a85510e2a10949ea544b8b661302a07c6a3289612ea9e2c19903714e4624f85b8a6bb0124222535b8ba61382777c04918d7190c22448f9889e4f4247ac5db0b1e11de213853e88eb03dc0134429889218fc270407ba88a1e9203acc6d00f631946358ac9272208b403a81270f92163c2ed853f26ba109c633842500ae07645af8199085246bc63480b9255d114e184871280eb2b249c8805701261f24564939118da01ec6328c6b045a147c2c785db00ae05fc47c88f500ea319c23a84518ae6161c0ca40758cd6109c23b853f0a7a11c4015812d0e461c64229845100ea1f7c3e58823017a128434e84c088eb19ac02b81d916be147c25885f3085231a429184a30a02140c36380fd278a1bea214c66b0332147c2c7805702fe23e447a844f08e211d43a1842900aa039403a87df0fc21f2c3f4812d019646ba3a1c44f0e8531be323920291f70cdc777834091ef15a4276482f8a1e4f4203dcc6b15924e44636807b18dd1f9e8cb87a480f7163c9848c3500ae02642d288f711f607645af807b0a16145c9ad851d18d2038407e8c6708b24ec425194030be61404332867309c215ac0b3875d0d5a465c62387150dba0c0495f407b80ae07645af81990b1e176c04c822d0b4a05fc4178127250e14fc8d78723084a02e401a807b18ce12e43f3852518d2503c24b86650da21beaa07c0ed281d1f9e02b85a50926503c070810e80f7119c2588527085a3c9c40a87e700f520be02b81d916be066404c91b102b205c441781c2a687149c249810f086e034c0134c6f80ae02642d28c6d0bb6163c637871f14424a1c2128127236215f42c185872686516aa2ec3d903464efaa2dc4970cca1d72a2cc3c10d8e1ef2a2bc6850d7d515621287152549514e0b092e2a8a317443d2544f8ca61b7aa26c049088d512e2d9878ea893179409b8727250d) (ReplayFast.packedGroup 6 0x36f26f5c19503c130be72d81fd0bfe394c61795b72b6656e4ada919f2b62042c06d80fd180e37ac2878c08ab6317242e395b0ab7356cc93f95b6ab6717fc3008c270216036c07e95b3184956de2ff8603169e042c06d80fd2b662d32adac5ff17f6042c06d80fd17f256ce2878dea985f394c0fe86010c0630bc5a98abd033256cc8c28bfeab67180c5a98601185e17242e3919f181a56c617e838eab5f059c0e34e538566394a55cd2e5157156ae32e86e49ca7394cad555ad857238a2729c2a11ca6042c37b8e50ab57391c14d8db8ab5317fc30086e0ab4f19748ff55a5806607da955c5ff0c064aaaad1c5ff0c060ac415e8e551be24aae057806501f545d674d8e5b047a3862888c66d255543de7318e47059639d285bd0b721ee425c1659110a1930f7c1f48b5ca16f43248ba82b5216d432615882bf2191568611e823f1e29567e19c854d066d032601a842d23ca0322acec02d22fd566e03580650a054b1e342865d258d56668f5844700860952acbc48523d5400eacb9003064a410aacbc31b06323fb2acac6d50f59564e227851309d95646368851709dd563e38683109adf14746b74d718a2214546b84d6f8a2e147c6b7558d8d0a1aeaa1dc5f32875562e245863900861122ac4c11b015a009aac3ca652562299aac2c0650835560e2b481c28f53145c36687a90ace13aaac0cf73206a0a54874557f84ce09b405482acaafb010c31c848b088d44d689a90d70dea44caabdc68b0c820a7435f55798536011c06f55778cd6225aabac107021a1372ab9c5f10be6480aab8c4670ced406624b8eff821a124255ac66d15692fa63358be89de33bfc11e823704823bc277fd019047e08cc77f5019a0323bd2816d02d2152416413890e6a05b55c41398285205955c681e827921213d467a890591f220a1c8734f51aae23dec1428f50aae30a44145903caadf19b446e556daada415c13d8f8eaadb09fc13c8f4e9ecb429c7b2829120555546ab695511ebe09f47a5555185065542ab6cf9320b609ec855556baad609fc148902eaad73da413c8f52aad3077c01c55678016005c0a855658b321d82495c92b125a4bfaab1c0210026037aab0d09b223a09fc7c2555f8cd6268aaaec01900364bfaaadc641041d5566aac851f0a3a2662aacc9a30a2a26eaaabc66d17c55556322820caaa7415c7c7828721c9554614a9028aa9f011c105506782663fda818d03120ce09dc820554d8d22099a80cc2392031552e2cc9332aa9300740aa45ad81f21b7a0dec641041906d60da85ad0379551e3908a60aa8b012c2ab55438e962dbaaa0c04b009e1542a9fc6170c3a1b7aa9ec6150c3654ee36f87bc8fe3194c33b85b18c161b7a20dc22b0ea619743de41a1a5be32620cfc02b2542071c2d881990342067c02a856d027e106c3f8553987824d4a96fc59925bd498e2d092632a6f049c63e5535aa6a1a943518c38aa6b33043538c40a68f167c9dd9347030d54ce24f84c0aa6318f439d552da54a54b4959552fa5664a9408e952d809a053aa95c5c10b860e32a94d25d0455549e8ce952703ae46d42e984610a05549e2c381770a0654962558026aa47174c0eb55218b42498aa8fc689095d54762d08498aa373dd40d990e0aa33184c33b5517808a01242a854b98b3e52e2a8ad4810ced544e044807f004d52fe02394beaa2315dc2c38496aa1f118407b8502aa1b025c249550b8c361cfa772c1a71dc949e60d1839f24f154260ae869eaa0f058434f5505834e175aa81c1612575540628794ff893e13baa7ec77d071553ee0d68310a9f305840ae8b6ea9ef1c44188417382ee05ca0e4c3e3039153d60b0815d152d53ce3a5874715f153c60ff8026a9df1b446c554ed8cd632ea9bcc69926f153ae3518794a9d31a8c3b58794a31f059c8c7464d8c9a4fa2a73c4af0bad072607681c8a9cb1dac1cf9300a31f0f648c754e38bbe4c4aa70c7810f79537e8ee87ea8d531aa43ca54dd8546471c15654db8e421c7c66554d5a9aa5374a6d908905223d62a6ec271050e0a147af54db84f209ec7b954d5a9aa40d47a3827f20495356a6a8f45051640a2a6cc27105120a1485554d784f209f487454d584ea09cc7a554d38c2a1cfaa68d0ed1f0209fc84b54cf809653363228212a997531ca64c3e907be2e02964c66b2591531e1f183d707ca2e82a62c5990b26167c54354c3891a11fc2c554c18cae19542c547f98bb64a1a1dfc7f9077d52fe32082a1042552f60b08186a9771c942f19286a97319ac9bb54b78e8e1d2c52954b58e8e1d2c68654b38b3e1d8c2b58186a9570e2c8de8386a8cb003413453f3853e062a9e2c2610c4531fe2c993f298fb05845e84c798e4a1c845444bd58e3e324a5b2c19d0bda0e940dd48b58bc24f12421c7212775208e1f582fd2619055e96c8a1e82a7055c00781528d931c7c3b044a18cb208aa01cc03900ae210c2508c7d0f7e31fca028a288d3f04c495d44a180ae210c63c87bf0072179ca3284a1145e4c2450d869f25ea287a34fc7bf145e1d1c1f5948705fa4a1438a8355250e14f43ae8127084a1994335866d066e288c46e82430d3d128602b81dd007204cc02b884318f21efc2f3946509422da4641819902ba50a461f8bd518be0faca3294870e2a4a1a250c13300ae1efc2f392870a7e18bc38c8425083204cc95d818326d6)))) (q (q (ReplayFast.packedGroup 6 0x108404a85a5092541d67b88f8704ee3d7281ecef11e3e40f41189074ab77176c0dd55b582e2162aad8c39d033a06e2ad5c17906b9556e0fe8254aa7325f4213898ca7e726dc4d38427138d47161aa821d043e48648db838a9c9707f419c479781e612ac2814371826614fa1b7c3710b6e0dba3c8c7910b561e5a5a7c4011c2a180430191c5169e28bc5b68ad72a72100470a86010c062d3c5b691c515ae28bcaad9352969f3854725955b0bfe18043678b4ea38b077c20250f78332570275bc5b725413a4e2cf93769c9710542024e25868218f470ec3370e1a1ce270ace111b6202a49f98dea9c23385470e8e4d050a384270ec2732389385672f8e1504f2391a6f5ceb71bd60a141498e709bd738541468e248897012431f844a880b10046ec8057080a36c46f58e5f1c2a09e41498e47244639c26f5c4011bb2015c2028db11bd63874139828d1c22488c7124deb8802376402b84051b620a141388eb724463932202d0f7080a392c6f54e4f8c3a09a2202c32f1d2610126e7c4cd23d510162008dd900ae17242e385810b060e3cad88dcf06b2101475395ab1c9d3a4e19a84012b7620acada4dc39d4e3a4c6e155bb8b02171c19783350e2643dc10281eb0b921804301838b2b6a1a2cadd80210c46571410f8402ab7710040c555b18802376402b85c90b8e0e3cad885810b060d642028ebd9cc63a6c7534e019c023af429d8eaaa1ef100487b820f009601046f555ab84fe370aa65c6010c06532cad594c707ba3382ad9c00b001a03eaaadc4010c02180cad98b6d2ab636cc86455b3880218041f483dd07c6318c6d98c54ab57180430194c729962e42ad4c3dd16d9568e197838aaab718043018b6d07ca2d6a9fcc26504ce003476a52ab84d20e3a945c1f103de0e3a911c0a927e547161388e1ca2eb004406f4eb79d6e397c1448e1ca1ef190432295b49dbb011caad4ed58c16083a74dc28d04e63a6a768c0a904c93b0e31d8ea1808e083a74dcec32492393a749c28b1cc539fe32c82249b6339fc6dc8dc1050a36c273fce7f1c2a0a2c70e4e8f847a0a1c46e4e8b806635b273fc2870522397a73ac1a32541392e3018e4a9cb718ec72d4deb8b06180c2b88dea9cb7092472ac041041d392e04981e09c7312dc5664e3380ee38b63f287fc9c33184c35f4ddf836614ec5684dd9880e376a6d4c659249d369601892229b3b00cc04e8d6da9be07ea202c6010c0610126b0cedd175d2ae61f08cd48e0b396c719822f1c3108a602f8228880b531ca658da919d910062008e5b157208b42028e93056e38cc15f8e292b451016ad984019cb62ae42008d9d05820acc75095ab1c95100620084151b49100672d8ab905be38b41a18d6d0412081c0f58dd9157208b413783170c02180c7478ddf080256c473a836104be0984ad583bb101e201c71c82232b861c1420282f70e5a35847454e39845a089c30b802702220bd473f4ddf9b66377c7494e2d8b02160c1ae835b1cea56c26b6cc27157135862ff86011ada1b546b04ddf8c02180c6d48ed11bbd38a632e822490271fb44094de982824fe26d2c5810b060d72202c5c70b021804301942d0e260c142024d9d9cb6379411691ff0cb204046f48d9d1b4937a61208e9a9bbf36a4300860317260fa468d4dd98f1656ea6cec2411b3936ce2e485c72515309e8ba8e191cb608b4117823b1c66309c6ce4c2f80be089a613c05f181319641134ab9957210546ed4ab9985e02e455c81fd054656a46f880af1b652d3e3708ec695732ae42e385c907160bf45a78e92980749fc5484b4f8c062d3c300860316ae0f8c6014b4f87d20f945a24ab99812309c2ff86010c0637646f48ab9169e2d5c36a8ec71cc656ac71c4ab981da2ae26ecc0af0dc6377c7634c278c02309c1f483dd1821309e300860316ae0f7c5a34c09985e02e41548c09184e37647274c278bfe180415882b7057e38a48e28e54981317fc3008e631c8e0b0c87b91c51c5916ee2dd8571065e0cc49594ab98bfe18043018b4f18122ae46134db38bfe180c9558db3049539d6300860306f610026f8cdf11bbf39d415f8dde9ceb3b547314df19be23b1c15e8e74ab8f0f541e783c9170138e615c8e38a9bf537c06355c58b92171c2c086010b06180c1c5835b0805570e113801b0c4556d62e385bb0f4a56d2ae0c76924d956fe111835aab7b03b40e255ad87ce0f6c5c94edd87b2346a76ac2c1057637a49558e389da30f741ef8bae9bdb19741134dd9856a17fc3008ec7055e471471c4dcf8c02180c2004da98c02180c1e983d1078a2e82617c5ff0c0236a46e785ff0c021b8461741e580b20792617ce5b1b5230bc6ec829f1dba1bdc0858ed49bb718043e34dd9854a0a8c07e85ff0c0237b48e28ed11bb60abc6ec4ed1856656b26f6ce55056637c26d9c05b01f536a672d8da91b660a7c1608ded01fe3b426f6c6eb1bd93b4637886eb1da136ce72d8da90bfe180c15a82bb058238a46ed8065014a03ea6d4ce5b185e0a8c15d82c11b664aac6d455bb8c021f02ad8c6010c0656c420155b980be009a6efc2d11c5a4aac16a8ddeab6f1e2c3e055b1ab621002a65c6010c06532a358c6b10c4556ae2ff86010d2256aa6e7c6e11b9d36f605786e2985f30bc14d8dbcab6b18043e255b38c02180c20a8402a33f05742cd81849ca706648d74c2f985e) (q (ReplayFast.packedGroup 6 0x14d43a8858aae0b4a440ca57038eaa0fe456457018c7e110ab7fc59d0a795bf60b88194abfb116429295fcadf705c4b7cc09923615bde9138496adeb0c5ca6d87251b1d5bce399872d0c455bc62c9853caddf0ba4b0956ed824e0d029b8c2a505461a649b856e1a3d65b8422356eb8cda156ab74c7832c820e343edc695095d1f5e3ed80350fad4ffe1ea93feadcf0bf472556e5884a11c2b71c6c71591489e2109226adc318fc15254558cd6329a3f4c7e90fc11d963b2945508e15b7e37182aaadbb025cb6dc6350ced5b660fe9694adaf127cafc564f8bd2593ab6ac71528bd5b1eb638026ada71d4c3de56d1838e0d2c15c8410ad9f1cc495956cd8e621ad43d251a58a4a4692b65c66b0a361c02b64c51101da58c2b63d213043a01fc07b846100d95b1612b82a2ad87025c24c56c1808e596a61ac60918695afe893832520a1400e801904922260c7c80456bd8c1e188439d56bb8c421ce2b5cc5cb0a115a0e3049682ad6f185c31087592c295ad630786170ced5acea608676a42f092c90b8254ad63185c1134f078c2e108430e84231e0d5abe1f18d0c98df013c63756ad8c16184c33c56ab80960842b54c6a70e05123e247867cad4f025c12956a580965982b51c1fd06815a8608e8312ad3f470c51e461f8c22187c35f5141844e01a41ac513da282437c37a913cad3b02d4136569b88ba4872b4cc68b04d55a5e89190db050a413ab4ac07f043a092ab49c1eb03de0a8a2d4c2552902466a261c1f1060e47d225fc4bf0b52130ab48d69107c20f6468656919a860f9c66e568f8e6a4e228cdc255049619648cd568d83fa0ab25f4c66d17d15a2e08e838aad13190410856878d161aeab42c6350cee5a0e30986baad031a2c136567f8aea15dc1ac567d88ba021c24b567b82ba2f42b3cc60b0c361ceab3bd66b2a6159d6305861b0e7144feb3a82a4a273436c89c86ef227d58fe126963f04a959d6305957eace715c42eb56718e1a591ab37c63d0c7e155ab36c5750f7959ae306861b0d75319e2fe8c66acd349e4606566788ba1262b32c7212c99598e0b38bd0acc31904109447581e611d2555c74707d22aaab2fc25f0719597624e9416acb71914108565987d20f746a146518c7a1ce2303c34706960bec3288606acaf1d2c9dd83470e2a5956176833aaca717fc22c921caca316642ee87252c91593e3b5964e89cb15d4272564f87461aa2b26c599286d592e0e080e10a111e5e22c8796ac93109c29e56478c8a1ceab22c63d2b1b5634a7086baac8715d456456418c021e0c786838ca7134acc2d09388ac7f017c115550b8c16542ab1ec1eb066d58ee2cf81890ec601bc3328252ac7309641ba4aab9d6e2aaab1bc205068158d68c0958f0c1a186c35f87a4ac671a6438a87a4ab8f0f341e38ce0a9d3571ca748ba0a06f0b8c81b56318da253fab17c39317b558b61a381270e2a0bb419f544b8b56512ab15c3d5082158a639096278d461e423e9ceb724f51a76350869d0fa558960e285b724f5588e2cf8762ac4340fca639092ac3f587c390871f1959587e65887251ac95876737961b9dae1bbc76d561983fa092ab0bc26b0c16084ab0ac4210a66162ab09c6a70dfd584630085310be21ddc8c1560f81a2035c013560da49e18d470c50318606582213ed03104fa0a2413890c684fb443c13e90969e7f3e0429d8f3eac173dc425a90d6ac1305ac0925607a1c640e414990fcac0b05bc036560383e207b41ad5601a1c643b429d8ff8abff1174036556d812a576cab654e9878e53a2afec499092657ee31c92029bcb37946f1858aabf314ac2f185b8abef227c4508026956b221444180268ebf19ac55a46078faa181a2adc75f0ab61d92633c1a318cd57d646088c3004d505e2929416ab870e54205c2e9081556b63aa874f062152ee2cf8137297517ee2fd856d0b5e49ea23bc5e308ed2836336866b141953a61e183c9172146ee0f695c292571d544955135a37644d2a6bc5e929d149de0d19276a68305849a0545f8b3e517a27ec5bf09f90d5e2cc8356a7a7165c9e954c9879e56b26b8c5171ae14f1e3a693c6a98f09c4a6b5477a9921e9ca6340918b420242510c58f1441504e1fc94768a5f167ca0941178a5e045aabcc0a92af157ce0578264a91f0fdca4754498b2a51220fcc1e303f157c6387861b0c2a1b7c38887bcabdf163caf6c5db0a7d533e19a94cea673168499c55eb860a4afaaf4c2ed06ee095c154526d87aa49b2a92c5070a0a1184a9255e78a3e1c0a8e2c2fd040a080c8e2521d8a624872275c513089e13aaaf2c5d709fb02c427e53058eaa4c12af1c1710132207aaf0c06108fa119270ece1d0681577e0d586030efa17cc2eb5593893e564a3d4c7710f51575620f84210c2e183c2d095d4a17f42fc880827322b55776134838cabaf575c48286a713615766aec89210e3e249aaedc6170c1e19e2aecc7250e422712aebc6a30d4a23f2aeac4910926574e04b8678ab83149cae05177883e188430785a30aa24a940a5873aa07b0264ab65023a2ee43fc37591789e0f1b742844ef18cd6216a412cef1207a2094811823b1e0d55b620f84210b4a125a7b2d56d1ec957462b581c2ab9f07ccaa882932ad557361bf85d6ab9755fc15255c98c0214cc21095b58eaa56d2ae2d0e31fa20acc85255338bba143ca9955c1883e) (ReplayFast.packedGroup 6 0xa403b4f53815e09b27a5cf531e955c261fd81ab0f061804b84583d83561e0c95c941f071960eead1824cb073106cac2817703ad2f7e2d18bdeae571684b95583787d6446417e838706aa0cdc19c821f043a4cc439b872f04c6188a88cc3eb23891a4e349826aa0a34464893831920a160d63458687071960ce8eb9831802a089a063c0310366031ac17c09d01955606819904d046e406a7a9cf532b020a141438f92ab033d4c7be82912b013d4e149829505123dca7a5cf531e963d1c14b95809e970a347a54f53a07e3d4c145905ab05b4974634582b8d26099a9c8c5f90bba4e42c14c11b029d4c761e993ea8abf0f1498e44e98abe13a42dc58278eaa1ef2a15c4f109de159ca1543cf8e8e05841e7834b0f5e0aec2085825838e07142b485b509e5608e236842cb0430dec371581f853a59827f6d00920260c9c7f6581d8d1648eaa07c51d281d5f7e38f938ca93f527c19d514186aa18543a89140ad3b05ec1ac562587aa5892b25c1590b0e592ab18c5df2645571e2889630a9d3571ca7444fd8ba613f2b04c1ad2c1148962c797de88a71d4422944778b2211da34ac6952d3948861a7837b24424894136545b8b3a516a9eec59d27b947160f591c4a86f167ca1b575baeb61372c0dc3310e1a1d02c0cc3e90d9e5742be7c6012f9d605e32e925ab02b049c8d458138a4e137aae8c7ad0f5e16dcae858118c8a1d027a5c28f1e951c9e393974ab01f533cb5287a4b01b18f43a05739a99a5ce4109580b860e0d62c04c423083e138a261c30909851da63b48794b00f14dc29a8310b00b145c36897d4a5a718ec12292d2b007117c2815801a34e32aa60bc0ed182d5f2628f97c8afff1a943ca53ef8ad24fbab86c7150ab558ceb86963309751e5e2928796a0c3147483057fd8b324d32bfdc1fd066d31de04b8254984b31dc0fe8c24aff3145c66257f7894e02dabf9d7850e5a5fcabfac5a527455fce31187332f09528629994a0afe30644129549fa93e0cdabf7c65b0dbd5fb633586faafd7459c857827721d95b9630786210e7d582618396088aa75b942a9563d83e258f2bf4c08523615f9e16081c6afcb148cbf1c4a30a095f8635c87a490371fcc40d57df8bb614f2ba4c5370a6a0c52991c76b0d4a5d22932c7470b321c849919264a53317fc94c48f78b6e16cc47b444188821542beec3e927d548fea90923f25615f6e2cc866b0a3e5ccc9ee540f884a503abecc58500d95f5e9588a74a83b01bcaad452189461484be884e10d8e5072beac56909e15f4e38f875cafa3128c290937caf9f128c36c92d58c4646dc96a5081889a4872830c66d2d51049618381249e6b3cd4830823121015f361d08d16af9719acaf357c98a2e3522be3c0e327d14e56958843327295f1639296feaf8715f40b792d0af83117c2c557bfa98219e2bdec04d09251b4e36993e8af770bb41a657b98742015abdbc7152ac95ed63568268af670f7466a57b18d72036cb4657af87ba4d4abd6c47107ba560abd5d52f257d5ea68c180deaf4f06cc25f57a5874217aabd1c715290550be2f98527012e4ac4219872b092a19cca179480af434acc2ab85a123d551663a29458af3f147c28e8d46af3b18fc901579b864e4132b54c2e72d515e6608e979780960552bcac69925015e4e10e806caf234644b0782a8af1f147c2ce85f127b958d608e9634af1b49fc4ea578b8d8e4cfe335933ea7ef15449fb92b2af134cec3e357878be6036c35c9736af0b50b43f35031828240c2bc1c127235d5e062d281492e555dfe3aa8537023604749d19764ab9305c43aa83f92efa2b24300877d0a6217c42d195c90b16486432d846509f2175abbec1f103da0d7abbdc3a91169571e1ea95c6aef31cac2294a1181da2842bbbc21d2bfd5dd633682eb0e015dce573813716715dc6a3087bcaedf07c40f78386aedb0eb4b97531b8e6a4c6ab47c5f12d1d5dae1e89296aed30eb42f5571582ba5c52bb3d50f24315d963aa83f915920d7c9dc8390aec70ed4b1457618c7e18f4952575f8e424e3abaec04502a15d6e31f86bcaeb30edc2f553c98a464f22babc50f01da53fabaac7150aa95d4e1ec92a0aea3184c35e574f8a3e145c68f574d8cd6156a83ac69920ea0a0c1479086ae970eccb96574987461e52920c52708661372033c06724815d1e397942cae8b016c01346c98b261b22a07c5e9281d5d0e0ae816714a140c60d69030885310a426e574185be303a2f5c5eb018a06ea76ac04701520a6c76a8268ae7f0f1c98e528d8e3e4a32b9ec3d108191f6608987d8ae771cdcb9cc43f0aad4e6e9cd8790ae6f128c29184e0ae6b18a40fd5733824e52ca405c25f071d1f663ec880aae6318cc0fd56e38e8a5b8ab97c2e908255cb63528790ae5710ec94895172a82014247cc50d11f15ca61e895bcae4f10cc2d092270102124a9cac52727295c961718700ae430f44b9057238dbe2b22b90c3ab081950d62ae9434ae3f13d42c552438aa2490c95943cd8e960f32b8ec5e90f2a16cc25d571b986a59e436f571987a24c7ab8bc4070f851d96335859d0eca159c970571583320f440e15713817a4fa2b68c4070f910f361e681672da15c4628793f095730f9c55c570f8cda19ac60956ff8bc6109cb7f570d8b26178c29e570b82de5a6ab84d6e90bad5bd6b7a94db19a14ed63ab93b4ae0f))) (q (ReplayFast.packedGroup 6 0x62c43a592e6b16307741e58056a5cf058497358afa4ea0f3c51658ad8ea20c241ac54418d325102c55c3cb263d62a60a58554a4eb077c02b927515a932065168b6b190262ac64298a918822b540f0935329620f8c62954b187de52c2c55caab145962a6516815d0d3e2b5298ed83d284549d60ec8b6b079a314c93a83d1263e31b4620856b26764c74642527598c22b541e38407102a49d218dc1610b3610341a3831b2979509e9a98ad4a58301149608150a1671b3ca134fbb9f760acc15e90b29f773f6c1588fbab14f5504a66582d8cd62d82900d2013059541629b9504b0d31c34c34504ba1ae41e4117904aada700bcb6958a587e60d72c50d07b047a41b2a0ac3e32829627e29384e0ac5b41bc7e082c521114d0626693d4a547008401281b12941361650e816713d535f6aaa9545041535ce0cc8bd8998718e4a264c258b464a925e0c5ef2a8926d602193d48f9b186c3a0433d84de1b020c0c1812ed62f020c0c407136626d40ec8a7f1656309419e8d851ae617840c092bb030606d40dc8d7d02b6057c014819b0f99060620381d914fe36146128b2b026204cc6618d83314206049a04d7d83b229fc6c28b2b0bc2309419e859f2576060ca5992a3037252f42b4846f1a6216d467e932f01c203e42768d7c867b0cf49a04c259b0a076453f8b2b0b3e101c6b9931f081a330c1d6833d184a33f40b0874b277658b4a5e433d87520cf46615341879633f2996c3af081d361e8ef85549ae7356c5958d73313e361a6b9c0731ae616649968cfd297a4d04a2998a4b13f356c59583af313d4cb62f080731ae6629c698948f265a330ac53d2a3264e4dfcc52c127198648246c1433d875e0e5c19e8d86b13f4c3c6ad4181b14a627c0c058a59ab617843e29209024e59ec9518bc1067b523c69841819ab606045e88127067a1cd43e2433d8aae47ac19e82fd0abe34c20c0cd5b0bc205740c08bc1254634c4c51d48f0f8962862cc8189030615aca1a81270e2a627c95985a125be35cac4fc5f10f8962763c59716a68f05849a3589b87aa5742aa2c04f2a8962660b9858ab12f1d541ae505d8b664172a16c6eb0dea3b623bcc77928591aa62f683b70d51102e1d6840ab12b0f549a9589380aa057c0c258918e3e1fe2b32c1312cc9623e1d78412b11b0534b95588b8e6a1f22c44c5e7026606dac43c12703055f1e2f885d6a4e3120c2aa464b8eba489432586272f8d1b4e2c785e124e2394c29f8035013a18bc3695885880e1f1ac41c08d032962063c587c8aad707f4ab553cb85b64f2ac3fc3d3283161f621390f88d1f1a3c2575727b0f2174c2e185272a42490440d811b3052034cb939330b0f7161424954c7a98e19e2c3cc5d30b86149c21b80d909b901ee2f986b900f561de27b86e0b0eb61d41ee83df16ad61d65a383e918215efe31d97bead571914b555873865e0c32c11c1f103da0d52b69c627304542e60d5878307f60e32810d0c1058a420a79ad0b9204208e479a50b983e608fc79a4f11a17211b47884e29844a38a4b6958718c6a1aeac37c5ef0866136ac36c2e121a161ae1e295c2a69344649a457ffa3b61a2c906826a9adb5ee46b657ef83e207bc1c857c38a6a0c4a6b6cd6d16f95ee63908725178d5dc61e883cb078a2e0287ad0f121ea1b9c87955b5a58a5dc26b6c71f16f118b630095b4852b0a543168d6caea31824ba85675acea502abc0c58b0d1a5fbab5fc16b2f85597e33590fea98f19548c3d1c10cf945868b0918722b21b9c8ad5161a2ba45843799164a05340a4a6c94c7211140a681a905b04ee40a27f6c71f27cd20e67f688392d7d410e1939042ac730c748284321a0920c84889556baab6093402f841aaaa3009c90c965ea6bf179c9af54898be61ae48d154798e8e612aa04c5ed076e5ffa964c25f004d4a463b583a32c710dce3b583a5033a0dca905c3d3263d446e1e29296a0bb159c279504787324c1a822d4090c45401e17192c8a00b01ac1134ff1a9121ef27f7d29127ed035606a80dd004d3faebb787830eaa0e348f992189e8b1064a3c4815872e5ee23f9d66f0aae4acc26b85a128991f3e3dd86e0886319648ff432b895a1a5c2ea80b68647120c221431f84de1afa18cc63b23d9078e19181e3063e0c9c18c900686470cac218905d06464112218c31b0652411a195cfeb1fde0c747f8431f83c64014190901683c70cac192831f223504feaa8956b052e0a047a240bf8e121c3c19f40bb865614ec0f1862f08325e040fd80bb00121f3c40a87f32416031409f40bb817602fc218813eaf0314ec20c87f70ff61ff43e587f3103a04fc05e920a85f31c1c17c41f9805e07e403b55af82f2609c2ea81d6a82b03b4ad740858b4a489c01380850925206e04a85a50bde10cca9085272f02124c0a1922701a6505209ec13d0863206c218586986664602c33c6370e7561962548508b0c75a041565861823606c2927d683249d617e57896c915dd61765c7933516a9616e5aa86a3169961664b289431392248c93c88d4aa87550c46c41f99c5a07e2c2bc66530ab16643b155438b321d8c2ad87212a85614e39096eab0a31c84ab2584f83320712c26c7470e963252838c2e120e1612e2cc866b0eb9612602098478c760842c22c5370a620552c21c3a529ad4b1e26e84e3258e1ef43e056ab866a5aaac20c055307f) (q (ReplayFast.packedGroup 6 0x26168f3932712412576433871f10d521d6853908f050a40aa325c5c10f790f0e4ae864b002614cc01284210042006c4c2855f07862ad443a883d0b4a18b45a088ac90eb004c012864b12ba26142af802100360f0c55a8421168222b4300875524e621c40bc921d2bee176c94686d311510f0e2cc874b078626ec41e8161063622041a58e93266a14bcae182150cca21d40378879137b07f412749bb8e96107c21085a5012a615c24b4985930a192a4dcc665207926a62d2862c926f24dc95249858abe22924aec95d0c96105c3e386d12ab214a4b5a89850cd654fc8bc4985aab214a44cc841729fe0d8430e80210c2e006c13686df078a5b24810916d119e0ff4115495d8c9625742af889692bb192c3e4895d114a17cc20f84230cd626144c9cc7109c5261634c82e32bcd25762af864a926f1cd40a7489b8bde45da3d4c5330842168c316464b9322192c97a89968c97166432588e5082e1084300866d0f524cd449881790eaa224c0ec889b10b225ec9b5921d1319226e03981d910b11ea6472866d0a2e18042cc83610a6610840f0956d112625ec227933708e224c431685a3131a54e4bef89930eee226a325c4170c9621644c8851711d216641b08ddb0f8e1f243bb87a90b4616944bd844f08e254e42f981d925451ea629984210c5a24c40ec945d1199192e3d4864b11ff24c43a598551321192e3d48361082e187401086170c96119c28a96b504da1b7c36890c522f2442415981051fcd192e0bf897b0f8e07840bc86031322187421086170eaa4874449898d2fbe264c3bb864a8f53105c20f861d0842185c332866b12f6025c4c88497092a1684293898d12fa127c3d4899711fe24c436f92932b222334070891f87fa56ba47fc16125c6224a474c6650cd640f44bd47718ee250ca468cfb91f660b1c7f1489b8be64a8a431c58f2c9120ee9498870827f573c09f476da0a2410c19043c987921dc4aca46c98efa267a20bc6c9130a1db44df841717ba26f220bc76d137e105c43186c9130a26ec2cd889b312a234441d895d0efa267c2f889b9026652f449b948f2416247a41dc6c9168226123b6c9bb082e218c30e8617107623a43bb889b0eda0584325893691d3105c43189bb0d9226144de883b113659941d7840d123e23a44ae81ab28260f2c49b48e98d92261482389bc9077105c36481e08edb105c431841f295a1a7c95d89b9123e049c2f893fa882f26ec3648985113614cc210841712ba2d044df92eb126e18b42d189b92fbe26f4369973f11a11b4e3bb861d0c2e192e36f943e882f226c20b88ff137a1b244c2919327fe24dc4df933b2e42247a20bc6c9130a226c41d84170efa23a44cf88d10332462449b81711352247c9b982fd267626e493589bf07aa5894936989b18da1db43b7816502c61b4c36489850332462449b82fd0b3220ec20b812702720cec38a864a93531b244c2841f26125dec4dc81270b4615424cfc60303565282474c89b0b8617cc2f889a913724c2448f899f024e23a447fc1d911a123a6364898503324624bb4893711fe0bf49858337078207f492a88e8933f1b244c2889b0be226e4984891f0be626a48d484770e2a267c0ec88d103324624bb4893711fe5b9cab646c98d9226f49f6891f27b617c444d930913714f6e9ed81df10c54f6e9f6817f1376247c20f8013004a226c0a78131251259349ed89b8a7db593c4dc81df10c64fb449b8161137652b444d564f83be218c9f6893702c21b244de841f0be21cd42ab8127257626ea9f6c6c9137a593c20f8823250a4fb436489bd2c9e226c1f581df10c6167c4dc948702661c543fc89bab16754fcb8146c993761664b27841f0d9226e4c5987150e42247cc248863316a1684942899f126e01cc3a58e9311d262de3329470b16b107cc2488632c9e1554952812710462f440b08936b16726ec2cc964f0c3a185c3b0874b0e8e24dc4df86df2e051b2644d878b2c9e188429c98b5316604ec48f949f05fa1b243a58936b16b26ecc48c599024e6242c59c9bb31531664c4856e585ce4342b27c95d316626ecc54886311361784b72891f12ba107c3b5938d074a5f7c38a89b927322d943ca812701721a642aa85570b4217bc4cf89a900e6593c474968d11fd62a64ae98a9316726f43df92f5137d62a64dd96e5123e257420f889b2fbe4e344dc87153093168cc5456e592ba5b944dc89bb0c42183c18b98490e761efc4df8715315d62c61ce819d0bc206e2c57c5992905612618b841f00260094c2485f1254a155c2d1814eb09326eca7189bcadcb0c5c29c96e50e4a004c012889b02aa04ec809424984926122c0dc60302f2585287bc3e921ed5f4e2e685c70b154da62cb9368a95717c495252e78c7a188a93ad54b0ad64aea80ec3b502624ff2642c645303516462c8866b2fa5320677b8235203931863a598548943092c250825498a708ac8e74c418be64a625b5c3e528312b5624c8495086e489a3bcc72d0ef128b62e984da920749d45168ad512062dac9a98c4107ba3182620d2751902240e9738c53315e31841fb932f035603c448182fd2955240ec578c6125ce314c0ee805715aa240c620931f17ae0f4c64258af95aa07742af8056a84f569c1ae52e7a5ce2dac93a8a2d190231841ec9426a5cf49d45168ad503ba015c9758c61035662bc642878307f6) (ReplayFast.packedGroup 6 0x239441b84ef082e272c3a383d52831239641b86db132120de36d83c309de06fc0f087c7106e224c47689310e964cdc47288e930a923b699d87a912324c244c6483789de0f0c36d87c700260094010801b079a20dcc598ab4906f13bc41b84168db71efc27784170db6077c476886c934719b417387008db71efc41d8aab11590f0e1e1841709de268c0ef86db1115268e27783c3082e254c445883781da0f44c2746db90762142277c3c30db613bc4b246db89de26c443486db084614cc41b95df121226bc4e189a3291e52ec49149a3914a21a448489c30266268a4dbd4bd1285268e63e8942906f13bc45289b110d2272441b92fd138520de36d84ef106e250c0ee89c9114a1dc44c8483789de272445289b10db606ac20b86210c1e4cbc07081dd13220ebc4db89a30e2a1cec41b9413139526de0098025029e504c93e89ca9347107c2aa85570b4217bc4d189af0a1b113c28693f09363076436d44ef8db6077427749a58e964b7a4d0c99f0b824c34ad183310aa9267e95283350aa1261619783310aad258e0a7855692b3187430b97230f8124b62d088ce91c31c7ca298948919f107c0098025029e5af42aa47f9826259323add3bb127d1b4e3a595648bb304cc3fc44ef8db60f0c20b841f084217643ad885109de233c03788e10e2a1b4c4b185a1092e155433297328da717641e18851082e13bc470871f12da222c97194530ad624b4369895330fe25ca470c5990786180c210938f231624b43a28179243a258c98a888a919f222c20f8183024e04cc4b192610b425d54a1a44ef92a621444ac866b1116144c20f936b0ab652cc4b18715024e155c2f885ef12da256c24f84ee8eb71b6c2ec83c302da1664301875b0ec2156c3a296150b4a19ac4ac475b8bb20f0c20b8953133225cc0b685990c061d6c3b187450e96585449685a307fa258c38f896d0eee54fc3de475b8eb6199433688e1207a4b7c4ac45d9919e17643e289098be21b222ecc5d90d922422499c3d32821176646787c5119e105c2ec8893131a265c3a393091232523c5b589308bb324cc2ec88cf082e26143a3987f082d261621185332bbe16644e389b7115a127c28793091252523c4a7874b28a61d8c43685a527e6269c25d86e711f124ce4678603126626144e385f5115a4c24494948f2d6e253c0b6945310d9261649988cf082e17d44c289998e8e61fa4c2c603112626349848919291e5adc0ac816d25c62162499c4230a66577c484c8cf0f89239e4d8893510c24f644d644ef875e1034c4782bf057a13ba467c7c90f06267c2cc84230a66577c2f888cf113226b4984891d291e24d43a59453266a4b7c3b1886111ce26e44cc48cf8f060fec0d5861d0c2e233c36f8ff090b7268444b893328a6216a467c4170a1e1e0c4cf85f101c2564ca7f86c7257250fc2ba88cf1342225c499945303b2216a467c41f0842041408084928f5f0bf4a4f46db8c3a0f0c46486170db61f043e483ef0f5e20fc36f841f00260094210802100365c0c56495f50aea1d14749852f25c219940378497119d1ebe36d87c9078623243e083ef11aa54fcb818ac90e8a242433587af119d242646c8599083e550c3ae87150e3e612446947af8cca19b481e88b28db70f0c4648013004a008400d86db03be23343e3953f25ee5c0cafa46db882e235428b861d0c2e07843df88db0db61d1c366942b0f5e0af486e490581da3f8a480c50f0ace4f42477c095236123b607686d507d2609241dc15d033252723b8c3af25f517ae29d901487870f0c5a085eb03be20f40ee883a8bd7105c1e18b410b32004c012819d0bc21dc481085eb12024c9c48283a1130a0544476813323ce1c543df892912120d040fe927511dd26165a083c3082e0d8428b8771204217ac30e861713765ad43df86db134e113c3358fe6920b24042f0841f11fa06e447681270be21efc2ab8735125124063df886c91fb17845f048ed8f7e271a2f5d0211682178400980250c2e183c2f5815111da1dac1d2932329c64f9c38f87951202248434c8b6501725a3433c90430cda4482476c6210c1e1ce42f0819d0b3221ac4e28985026606e4482834103fa49d482145eb882e2d0481089bf0bd60e94a6b88fd10c117ae307861d137e1aec2f0819d083e21ac4d89327124e2f740dc81bb0bd6049c05c8903134a5a342d088ed2daa15525eec5e1264e249c307861d0d76067420f8905134a16845ee81270aaa1c54a2f88ed2d1a042caea4bdda35e02e4b46927511d926fe2f0819d083e108c2f78bdd10d64c9c49389bf235e06e405c890509ba149c4d2d6b5134a19ac0399369283a23b24dfc5ef137e5f6c4d24bdd8bde06743b583a517b9410e47697df11d540860ef83c29fcf1874010826d0da21c0427882b321893ee638a93e69f671c7c4e14b418786105c5a087bf0ee2272a5a0c41707862d0445289c90ed60e947f689c30bde272420f84230c3a183c7d984db09ba036c35e4fb38bda042c20f842309c61a643ca4bdd8bda107c21181bb28821e525a0c8a5135e1dc44e587bf308627224dfc127026654844e24905874a0e8448248fd8bc24c9c1b0841f0c3a00844d8891d0ed64e341d297df16ca4e6438a8795135a02e409385550d3216844cc807311ce5a34135907511f92616aec89849377168449bc5f1083e004c01289370aa1))))) (q (q (q (ReplayFast.packedGroup 6 0xae419d8e310c8a45b26d2c5350a66194c31d862290270ae46ea47cd9d4a380c6d28de6896f06cc1dc42c59c1612e47024251818e392434881ef066e0d04aa682fd1052094414a82870516386a128c5350a66094214ac24d0f5e2372063c0c7096e07c48498257017214d429982950546082415486850c460ac432e8e911c621f341628de2852b09d406382951bfa12dc2988e8d1c2e06cc1988ad10c6231bc29387f4852b12dc06390931bfa09d4019809f062e3a3415881b31d221f346f1921f052a1fac74e91dd2e6a204a717ce970dee3a72703c033006237ca6f0c5310af215bc71744b7818e424c25b8e071bc138bebce970100861262703ce0703e2408437c8e089bc3381c37b8e0a896f378425b81b31d5a1bdc75a44b784ea02e42de82571bc20aa42e584e1159a3a7425b8e969bc33a5c06390930df2204e0f890211d31031e84980c704ea095c05c85350a6637ec74081b31bc23a1471786851c720a8c10481eb102538e643b90210df23a1a717ce850172172c2de8e890552138471c4de1818e424c1588e8305661f346f048138c4619741578e2e8c633a8c29d8e9485bf18c40fd40c79d1a0da42e785cd04ae0bb41c78dfd04ea027c12b80b9062e06cc56382a303fa2ac416f80c710260ee28d0c5350a6651f28c5c243185d07560ea81e0a3131bd474e5179846e38828b6c65d0c4519ee233867aa18b3a7c1638e30a1270ad474f5083885a41ee233867ca0eb5d0468c50518a6215e42b784970932133c637504b8a6214dcbcb50478742240a821c0432f3940863299020a07b18e424950218a6a14cc31a947aa0371a1436f4fe38a6214dc01f8fe29fcf1e7c3284fe58f761f0a01ec03d0a6614dc05297449fc706440a84fb38a6214dcbae4f578ade59ca79fc2731f253cee79d8f3f1eb20a047b94f3f852e0a0c8444f3b9efa424c13f90e89e6f0a1c1478e229ab7082419c41818302356a78ac6090c161b72783c5ff0af213ec2eb476d8b961402190c76d064241423b6d6390ed938b601681f700f338b403c4f01a3420ffa1c0c3812b993bc63a892289dbb04740a84be19e7e3dda2b2c5df0f290b3616282cd21050efe0d5947481770efc0fd4037806e02ea14ac033052913a62b284e897bb0fecc1e45d98b1e17622cac171312d0dc62ca837090c717744314b6b853a483a5a0c68525592ae6384986691331e1444c485b82f6216a4e2cf07039113f62e584fc8fb70a8476e40b5816a1f6a303c5690c0d067e2fe819e8bc7178cb1949bf8dae5f3a4dcc5f32fe526c62f9978493430584b2b495db04647d24acc1192efd24862df96e891d7147c9ee48e98f065d922fdc7470bf5239e2f7973891c3167c977489b835e590244cc7512ef1216e0439776908f17bc92043d587aa2ae2123c247185d2106520813315cd114e3c28452906f012422584d72a3a4f523e6c7bb30ed11062f78440847308e4780906d048241ea11cc239046a08dc79442399e2a08e486c47af8f9a1ebcac047cdb142406a3d7c22f046643623adc60b0f991b6e106820b0c16003413544ef89de0aec15c8f3a89df3d5c1608f3689db2eb438f8ba8882f0f649a941c98db607243e442e585ca104a1e1c1bf03c109f617e8e4b04d107260ef84ed0db60f0c0098621004a183c0e48739298a054420b87af09de257441b875b068223840fe893f0e9651c496f827d10b520de7d989c88eb7238449f933711d513be3108013004a054420b87af0c1e1ce43ad84ef10d2210499b92db10991d6e30e8417002600940a886210c1e1ce496d834103fa1af4277886b108a1a941db916689df4c543ad4417a98a576420b84ef1386271449085e1203913be2ec92891245105e4339309108d09f61e186db09da18740e495db09de004c01281510c42183c39c84070332105c01c86bd04fa4b6c44c88371136042c4ae88e11386271428b83b70d4a456a44dc60f0c3a1af444d85272bae3e1a44dc60f0c3a1af420f84df2bae239c2888f9c9133107c05c80c53026239a41bd4c5106e21a4433886b076e56ea41bc75b25fa17644e4427d8db6183c30e86bd012e188439c83c3083e004c21095d9106e084c13e83ef04963d2c9dc810b159215d424941c98786226441b83ef0c3a1b6c20f80210c2e183c00d81c90cee576c2d095d5012e149c08586bb2d1a52c413484a12a56267a0e4c41f084207242d095d5021a125a0e4c3c3113220dc1f7878309de13b436d8417083e185c00d889b12b215d43aa8555254a08ac0e485c30bde145c4d0983b0a524bcc82588de91cb04a410d489b882e13bc1e184ed11360fbc38a86db078625643a28755039216643ae41c989de13b40cc841710d2250c0ae81c8913720ec7784899878620dc1f786db119e15d44ac44ed882e13b427796c9113113b645284170a2e1b6c45484ef09da105c47287150e3e2284958889b112d239636d88a909de13b441e815d078606fc20b80130c420094010860f00364eec55a889b112e149c07d80ed278207047f288ad032e504c39d489b907a05748f744ed8db622a445285df09de105c0098621004a0084307801b11361ce4afb871f2b82225c28980ed112e113c27884ed0b661e3cabb96b50dd6442a41bc7c10db70f0c27786db106e239447481bf114a07840cc89b12312250a4d8d33b0f52248c98489c291d3) (ReplayFast.packedGroup 6 0x6741ce877f0ba21d9c2e08a8d1bde2a0c6ef8a510eaa4c242cc8a892c9622d4b29812714ea490c33585730ec614242b580e1280537be3bb878314c20674076949087130f741c44de39a822f2c6858ddf873a49da6ebc6331aca04ec39e8dd6908f211cc3792b101b6502a6ebd61f202d37562f093268fb31ddc0fd8cb10fb207745be47d98eee07ec65887770f06328c0ef946f147d044e08980310fb20be2128c25121c1368e39087909b2f1ddc3e44ab7878a2b1a3f6c40703c11f360b896a106b118ce2d19242896f1c84893448f8096611a191c3d1078a2e7a128d14d056a0b0412842c5aeb61b02128cfcf1ea6428a0fdc7772da107de29b97c283d34324ad48c62818f031c37586f71da5031e76d86f11d9d017e0fd8251018e39240f785350a6615e42bd83230d1618cc02f81e92442198c973834083d314d42988fe7067d017e191831700be07ec70382c503d207dc3fe87ed0ff6204412880c71c9217342bd87bd156e1f347018ea5238e0d84247989d096d2ade191831700be07ec70382c503d207dc3fd881104a2031c72482bd057e383475c8def0366102455b4d9586821e7c7124633864607ec319879f068118ce31a83410c6314d42988738891f3a9491c8e0286470c5c02f81fb1c0e0b140f481f70ffa1fb4128863106461bac37b8e0d1d723b4c0d9848f019d0c8e05c82ad1c0e14c475a8e0b1db606cc3788ecf0c660c8c25880ce8c6714c456885351d92365431986370e721e2c17180ba8c630944318961a956f0ee427bc361238d123e29884b109723b2c191c639064507a60fd82511c4e07a43778e2083d307ec0f48251091d07a60fd82511c4e031c72481e90cb20aec70742c5850e07ec0638e491e6e09bc1288e27303a13da0fdc1fb04a2031c72485790af60b1455b826f1b2e368a55bc2c503f6017c12880c71c92237414e8ab72c390b160fd8251058a375476c86f51db5375616281fb04a21bacb0e4da3851636661478eb4858b07f410281fb04a2031c72485350a6215e42bd8d9b0cc6510cc0e82c50f3e1ce2162c5cf04a2031c72485cd0af615f419d92210f7a075c746828b1bfa3a440d982c49b2f19046cd820f1042198a6cace0b1dbe14ec7644ab783f618c6128942c83f702e43188da504a22adc0fd8e9c956f09443188d95051602e42de86310b963694271805f04a22adc0d98e0d0dd6382a55bcab703fa2b326caceb5103b1bac75c4631818e39245b58d9b0cb209443cf8631102738d415d8eb88c63031c7248d9b0cb20a74345805f03de14d4299853105162374a4087f50c6237d491d88128c6314c40d9863115a1123e71386eb1c45017e02f825105763a7a0fdc4b90dd63b2a02fc05f03f60a2c71a41fb80be07ec72082510dd6390a0fdc1fb00be37d411680c71c9214c414e91df1c762dac3cf8e351bbe39120fdc05f045a14c47078287047a08ec71f8d992b1638ec0fd84b5091e38f20fdc3171c1e37d4018863303f61ff440e908289ef0b046eb41e983de14d429984f680bf017c0f486591c2e08f474c41e980be08b412880c71c9230bc6ca81e924420cda6cacd95057e389a6cac23b057e369a162cac515ae0f9c54941e99c3e08ec6d1405f9d1a031c724805f058a08b412881e903de60c46cb8da723fe0b046ca4d978a6614dc02095b883d3366c11682411b2e06cc145803101720cc473e8e9903d2044c2188da51bc6375474a4d979b2e3a8a6eac09d00aa487c20c93b29b2f16f42e687a50172172c2988d971b4a138c74a8e9d0c621e3425c8d809b4b172c29885bd18de1fd424184e09b2f365c76c4d9b83de14d4299868b0c82188a02fc65900be090474c4d978dd63b5a02fcd9b018e392402085330a6e07bc02f8027015e378c12882c11d3d0b1612880c71c9207bc18b85330a6e38341628dd50cb238241208d970082017c01380af1b49375618b80c71c920b141288e0d045a462c6cb82411c1210c46d2c2c11ba90b1611681ef0a6a14cc2988e071be60a1c11e823b1c12365c21886592b163754702809d0c6607ec3fe87ed01960b1427bc68b269d09466fe8e8d018e39240f78da504a2507c6de80b9055a3a04810836104de381c0d98e37056e36940638e4903de507c05c8dbd055a4084703826f06c23a0471b8e83062e13dc3c583bd101e4774ad28e1f06f61e7c19f44f789ee101c71c44f789ee18246d280c71c9207bca0f80b91b7a0ab48108e0704de0d847408e371d060c5c29a85310772203c8ee95a51c3e0dec39c833e9d0708bc8bc4e3989ee369470380c71c92507c1378dbd06c202e415681ef20423a0471b83171d0608bc71c4e839fca387a71cc1f71c7212c4b414e398ffa1fb406744f7818e39240f7941f1b4a02e41569021015e46848df833f09ee608475f86f91d8138de18b8e391c1e07dc3fd881107720ef420384090f1638da740c65d23420d0271bcfe51c6d38e611695a71d05094674681b31c723a046d280c71c9202e474282ad04a13a160f790210682468432e8e839c1e08f471f4e818516369470383171bc6487c3f591dd2b4a385a71cc2b91bc5379e006826c9b4b3a346d28e91018e3924298828b0812379cab480569bcf07bc34885350a660824311865d056e38c26d2c0c71c9207bc3488da51d32379c14e91889bcf1a440f785350a66507caa68de306f6)) (q (ReplayFast.packedGroup 6 0x1c4a7a6cf8b1eea0a147a65027a04e412484c827121a1409e8fa9087050a409a8fac27904e640ca8f7cb15003a00342f8952d229a16849ea51e7a5861fca8c7cb79155628ea8bacaab13c13db6008802302a258f27b4c3e9151d3d7e1f48d909e7f007c8ba4e4da31e59641ef8bcc9c8f17e4b6b4dc1a9a237047cb8275215d370614582731ed936e66da8e5f1b7209fc7234db59b8239341458db49b8309d41398dc09e773cec7af8f6904ea3cfa7b4cf5f21560a2c7b44f5f851a0a3c13b8f5ea0d7007400780dea03f0ae48354ef98a625f1a11acef9046a407a8eecc43158630cc9728b58a3430f5c686518facb22e728c4c1f505ce40ca8bcc5a3229d45b63d58c8ea29f17c49eb98a7295545362f88556a29304c445a5143b14e4a92893c5e10375444e09181b0a1930b547e45083801e048c919504d8be25caa81ec00d2a91404e0c8803f029d4026305860d1fcf4ef41354fe58c8a52127e7c57d0af60d627a9c04104153cde58a982929cd3b7e1f78679105a1d4c5644edd8c7619e22cac3f30b293b2676483549db74f3cb8182fd1d9319747644ed98d8e1bfa76bc77f0e121ef2769c61524293b3e1c394f707193b2e2f997e09d93089411387552d393b0602596a10c1a084275fc16f2fd13a9618287129d3f149c35c84de9d2f436411d904c91630ca49c7464f8c9e01645a948af87ae4a4202ccb4715220e942ef876b168a1e2c02c89e91d2e5f7c9c68b510e2a168c0a592b530b61e5202cc161074a06742ef876b115e22c43a5938d0e2e1c7495d8129025e2d943ca8e930a5e0f5c1ba834b013e1a0c02c464f9d3e3a949798ab080b3016432793e89d4b517474fc78b037e2abc5ff8bf31d2e0e949c697df17fa1c54a6b8bf9256217bc5fb8bdf2fb6281a74bce9f1d2e2fb274fce9f1d4a303c5aa918f18013a962cc872129ca5d7c5f94e9f96862f94a2e8be29d2f2ffc616966916a53a462d293b09d13002c10184a09d0f0bacaa5977528b21042742c4a32701268628e93de90331e0c1c846abaa6e2682315c62b1c3220643554e8382a63b7419c4e8184d2525413381af0bad391672293091ac5391645a93091751390ebb88e4307ae0f8c5c94e43af662e0a720c267113609a271fd5e503ad38f61a28ac29c7717c4b674e398bda4ff21dfc3fb077d38de198965a9c3318ac01a842c9c1718a411f917e8f6b14744f147818c12386239dc5f309c10c3e2f79298824b4864909812484a317cc26e41878e76061a0fdd279149d061e0c381dd1b2d061e3da8e0b061e061c0fd83a50f021e0c71b89ed07ba1ecc1284e378f6a0c3c0c381fb074a1e043c187b31c6e0f741284e37874a1d9c2e08b7b1fda535c9808b7916ee1c549588e35afb62dd2710c3d707ba2dba70fd03d0cf9385e005943c9c1f28f4bef8a3a9c1b036c2704e0b83be365a704c5ed2625381e09393989c0b163c9c94def843e0d726f1c13b026229aa58ac00d284107ee0c3830f03f61e0c3b38b15192e4c4468b4b1583be1e0c39d8b1503ba2dc258ac7830e760c3c0c38ca114664bf464f877f0eee17043d98b152486049cbfe4b1582ba500c07087830ba215cc284883b19391cee0c3830f076a17b43b39386861f1e0c58a873b061e077c4eb4ddf8b325d7a58ac73b03be0c3c0c389d329c6278a39dc18703f61e0c57d8add29c62c4a187c30f15c62c540ee873a9baf0f5c1a3473b962a0c3c0c3877f0eee1e0c5528b0524f20e7c57a8dd70e7618dc31e83dd07e61ecc8a491290dce44aa6ebcb15061e2a940c38783160a49e457a83f3073e1c841ee914e962b0c3c0fd8b128fb304dc588430f830e07ec3c1830f15f6538c56e430f8f060c3c56d81dd28de2a523d8c17907e6499a1c4c1a32ea50c3e0c38721061e1dfc3bb87830b82538cb268127248616849e98afc861f1ddc39e81870ece0c3c570871f0bbe1e3c2ad86990cca44f2187c1870f06538ca1c8b02830f1f643bb830f071227942cf87b10eaa1ed43bf87830b822ceca1c8b372fb62c842d09243024e5a841ac8159030d1f3609b872520251ec63bb87d9061e1e0c5838af7231e2a9c0fd81dd162918ce8c78aa687131ed4187877703f62c540ed8aa70f061f643bf85c10f661ec41c487cd0c661cf459b87252286437c377855a87132c1c8c78af6861f377c18781db1bbe1f640fd877f0eee1e0c2e08d690bc234640ce839d268a375a187cddf061e0e243ec4dd79a320e746eb43898efe1ddc3c187670b821ec43da8de302e20d64b5086332612363a187c7b50fb21ddc3c18389173e0e746ef8def171e0bbc1874e038c7218dc952430f8f061dfc18791129bdf1ddc2cc87830efe17043aa817106b25a843199317178d0e266ef87d90efe1ddc3c185c10f6a37bc3aa817106b20bb4b50863307124c2469e43898ece0e226f7c77f0eee1e0c3b385c11bde0e7466f83e30eee1e0c2e087670efe06646f7839d277e337a6f7c199116a4d7c09386331a7a49dc6834ddf9c0637bc6ef87d90eee1e0c2f08131257605749938b9e9c0737bc6ef87770f0635046fad7af179537ce33e91209bdf377c3ec81fb0eee37bc6b48ddf0eee07ec3ec8def0f0635041fa839d02621dfc3d88c7d1a1605e41ac96a1201137be3bb87830bc24c9c0ee8d189bbf1ddc0fd8a6f0fb21ecc6ef81dd13fd377e3bb878314c2) (q (ReplayFast.packedGroup 6 0x3841f582fd1f9e0d541c388230f825c0ca58889b1db64c1434893b904fa07f40ba91a7066e054401f919a996b50148598bc697d71dc41f6819b127e2faa472c12f11c92fae65e8b7926ea03849a98cf117d65c0c363883b057a33148d3933f196932f62f09509197933c62f0918f280a32f65e397b920392fae6c98bc91ae6333a49fc77103360fb40ee87bf127e28a669f94051735271e5e49509199d24fe1f5976f0efa1efc2f9893f1792271c9ba883b01c2362c25185230a065f8ca87857908be3b4c94c919724320364270493f87d624fca438715280a0fac98585d305fa0d542f987792ede234ca2f8b512232087c10e8337232e4864026804509c524fe0a9940516f204c449f83b105ba3fe249fcb67286e1c54a444771833629743b88a6b127e4c045444a1387a20b8c996493f94d60784433d48f264a28ea3b8c19b0ee229740ee886595120fac43388650bc227ec0cc90f715161e0c3aa9703127e28ec17e94b106b20564a0180e126d124fe1f5886710ca0ed439081bb2e961e44b7580b914521a6450982a9055a47cc348825f03fe080490c84c307151dc63a681dd06371b3c4fd83e92ba1066e1f6819b06361dc43e4493b927624fc04b951319e203c4086851f20e60b3c7e24bd181a64dba44ec1dd17351dc63b8889d15e62f440ae935328062fac15e82d5267e33c25f5c15d280620ec07091a719fd2f460ee8b8a913b1dc45f5819f03ba2a8a0cfc89d02c2166c18b874b17a214bc1f1819e97d707745f54c7582c21d2cb1d4c21899e0ab25f5c77113574bcc2cd874b27764cdc7498715316e2d42499d2f3178d1dc64f08a4d151224cc3b88a6a926729340ee89e125e627ea18dc19b06362b8459b8ddf15e50c6e18d819b1266341cb328c8e9267541c66689330ee232b2499d507193e4f1c66783ef0f061d2c97093371d2632d45f5866525e62de40d598392d4d0c6e0cd8a3b1512377c526419b87da24cc0cd831b16224bdc579431b863626ac6748cdb2eda313ca44871528be5ec45fe49ab8be626ac68a976d18ba1ae41e78d3f0eee52943d249aba5ee26aa5ddc3cb068d26ae9e385f3131226346b389ab07f642e49dd87152346522435986ad25fe2f747208b278afa508a4d5d2f317510c6e4f08a4d14ba29aca62938f2eda1c54a448a28833724cc4d5819b15c22c44579874b07960c6a0cdc93313562c9c2f0893d19d224e4647815b875204c434f8413030606d40dc815b02be00a40cd93ca964f541c97b8cac935727845268a6b315628ea499c1dd0f7e24cc6848b3925e62f22499c933135629ee9e39405171526b6aa58bfc93572bcc93f8aa292672784526939713f51d363df8a8a87db0fb469589ab25ea360a1f6c74d1aaa0fb44d68cbc87db4b9c5dd83ed1356360c6bf948f126636024d6c74d1aaa26ac6c1920b164d1d3659389ab1b0607740ef8bbb280a29ea1f6c9ab1b0635fc67b874d07ca4bdc6aa89ad177606ac1f681db14f64c646c0877d07160bb497749ada5b626ae4d689ab1af22eec9488d55262634ac3df8d81268a29ec610934f197a2c9c1db935326ea31d40708e2526d30fbcb81928f28260bf49e7869104be174c0d68ec92772544c13e911926bf505c8cd534f9af22eec9488d550f7e36049a2934f14f530866bc8bbb268a29ec9488d550f7e36046108cbd269f35cc5934e2587c633da610cd7f1af22eec9488d55262634ac1f78e2518424cdc76d8cf69c4b35e45dd92911aaa1efc6c08d7f0bbe2c9c0cc81b90376049c05c934f03fa3894b46534f9af22eec9488d550f7e31d43608f86a68b35e45dd929103be3552989cd7917764c4ca378a7aa62735e45dd93131b0251740bf8b27264f0f7408953139af22eec94887bf1aa935e66bc8d2b262635542af8b26a62f0f140895313964e4c4c67b8d791a561efc6c0876b1afe177c1d28b650f2a02e434c8d7f29c632f42ef933726463084b468c74a62705e43aa83f506b235e469587bf1b022c9c1d2819d0ed635fc2ef8b6526461e5405c8c750d3257a26bccd7903b229ea6bccd79164d4c06171988e9af306ac6bf8d790f7e3604b328cbd077e504c1768cf725df05843a58d7f0b364cd41a48c21042a58ea6bcc17f07f606ac6bf8d5525ee33dc997810501f235e4977930b197a054c171851702623fea977cd7f1aaa4bdc67b81ab1b025994a098cbc9d23025474852e7a52240dc6c152dba4fe360a948cb27252229ec96d8cf702e20f442af931f1a564c1465e52dba3262c9a948c17f080e0f0a089c19d06e617b49f3939916ca4d5c089528d855a4a341514f299d2e3ca2946d7612d0d49f67a58294a4ef3b447a5523ba3d6267a6f1c7af04720104b4447d99bc61f644ec509faa1e128c9394fcd9f9a4364159909ea0833fa41949040a05f14c4a8b97a890eb21d491d8279205d48ee91d90568eb31c243ac52738016005406f526d9e2e09e47845267a15a0b047da52618efa0e3a920c28b215148ee43a8273207540be853827121c940a621084230a020722812d02924764094139828d205d409681f8281204948ee81494d9052658827c3d23b24823dc41468f86a4830a5c14590daa47743447c19239851e448a919caa501da2cba914c30324214856b488b8d173a0f6c5e6520f8efa60aa8ffc0a904d547d6a32820e817f1df4182872d017e) (ReplayFast.packedGroup 6 0x5a410c8a890f7e028210cc16912be077410c425b85fe544a10cc25b26a608624afc7bf2f5e07745e3489d833a5e920b4c89d02d22c0a44ec95f12c222742b683ed14ba262e351851d26a64dd44c3c2bd05aa1bfa4b0cd3b166a257e1d2856d29ae0fb249ed201314915b60ef856c9273522c6c848afa2460a2482447dd9b223d7c5e9456d83ba15b23c9c6ed21cd15b62b684b101ba364459a8bc50332522c543456d83ba12c406e856d1a761efc6c78a87166a270c4e08bc51ae6332c3c98c7b0fba20ce9798d048fbb036c3c183ef0f7e1d54b8193cf05fa208ca098ec926d24464b6c83370ba6486402692c68f271efc6c78d7319960fbc13783b7296234141f1911c8e931454bf6469b882a43822b6c56d0962037459a8c7b25ea36443df8d8f0ed650222b6c1df096203742b687bf166a363c1d2869b0e5230a43368df321a24f9c89093990a4e1c54093911f06821bc4104882d22491ca60fe85619c0e158234dcb35150e054c39e96f5199604c480b456d896203742b645af8d325a322b6c1dd150e36448e18bc48ac33ee41a0425b87ba086206ec0dd0012096c88d8b1084b7077c0b4c1dd1546068ca3689e0827b0b54380402ba5ea2ce2004c02b03b20022060c5af0eea4fa40b484570ad900ae06e825b0182002434d834302fe04f40159317178d00ae06e800904b61a6c060813d00562f6a09ec343175235941ee817f0225030634d80dd0012096c3a4881501825cf42b040c187da1ca418b881502e205fc0ce85e11752015c0dd81b90182049c4778d4b0cd6147c1ee859918da560c2b5816308e21d74317813c8e531ca42b083c7081630f23a4c3ed01ba096c2af8ba9292603b4bc38d5c8e5316645d483dd19fd1a6e06e825b14764baca2e8ba88ac361ac5b343f58b82174426e425b83be002202cc7472a9500261f680dd0012096c3e482f300b251bc2af8ba907fa375465687550eee1ef41b0856107ea015caa6825905ba42221fac5f307e915862f9881507eb1ae4bd887a52daa3062179c55f25ea359a12dc00901ba096c2f087bf05e63754a3781dd16f22f1c3b583a516ca1e5499180b90d322d9cb46986d16a10bce3df83431512077499389fa84b70284a3781dd04334bd45e440a1a5ea2a2a015c3a5072e3592004c0dd033a17840048a3b12c20c5c02c816125d6261c4c583d727761d2c9708e930a5e31f499b8347069619a4333802b02520bcc10c80a10e521dac1d2879506ea1a6c12d93e8814320cc3f2807680b3157c5354009833a17842fb94c512be2e6c6ea8059127a24e464787bf1a0e1dac1d2939916ca1e4cb1887950e3a1c5c09781290172313c34c869b2d1a2ff44d6856b0ac21d240c485b90fba01c4050800880b3257c5cd8dd507ae1efc02c83f50d5633341d2911c80b351742f08361126622bc5bc876b074a2d943ca933701721a64b468058973729340ee945d13f5257e4af8b9b199e4bd46844ccf87ae1aaa5cdca4d25da2a2a4b0c9611baa4bac6564961a5d629aa4afc95f12c128ee2af8ce892c3333c6ea8a8a915f51740ce8933115e2d9a4afc95f1baa45b24afca4d1d9a28ea06ec0dd12be077c4b0976b162125860ec8aa292bf257c06e83ed12c2284e0ec8b9a92c3077c68a83d114260b8c69e840f08160ea462e8c9f24aa25823a1c0ed0e85257e06e895f19ee34ccbc48d2b03b234fe9928b789a6734ac97b81d9171534ae0ec8ba8987b4c7c61e4cf792be037467b83ec85cb0eb41724cf799ee1f24695978903320f44b94931f198a5e1c2058c3c9a5733c499d87c9195a33c4b8186c7037e34ac02b83b105ba39140938d332df64cfc6a54d3380ae0b746568c190cda07d49664d2b87f25c0c3aa817129121c54a8596eb18320d7410f97870dbd33fec278c6d01c203b42b58d5d0ec6469c3358d4a99ef33fc67b91931426341a67bccff19ee0f448c9925508162ff4bd88c4e99ef33fcb8c8cf699ff4bcc6744cf7879a323a678d8191acd2fae28481c892bf077c06e44b7876a12da0cdc6652ab5056e5e38b8b1bbe2de206ec3ed03360374581815b16220784997810501f22cb43e4932f01c20b8c28b8e692bbe1ec624e959082b727842cd895f166e056c8598b390f620bf45708abb0ad623820adc95f07d627842cd889f11422a8c0ae815b16721e0cb818abb05fa4a149e793291d920e2c10e91192692065c0d69219066e070401f80e12686466a55dcb3707d6228439e8ae10e425d2ca2f855b03122b4455d866500de095489e81ff16d63faa4afc3eb13c2166c2f987bf0efa2ce43b881ab265e0e3405794830e2a468ca4497b48ee31efc59c815ba2ea2a8a06ec3ed0ee203745f58d1502b6327c4af93011a79257e68a85f312be0f4c69f87772eda317435c87a50e2a517c4b0d7b11815257e92a840b18165ec462e415b81ba2fac68a877112c2257c2f0815a97d703743e480dd0ee2066c1f68beb265e523c07080f9020a32d499780e1291e4c9466297f92b220b8c24e8e692bbd32d66568d5d300a1a7a5f5c1e101bb077406e493f8daa145ca1540dd81ba1dc41f68b9b02ba500c070935310760b5415e8d33234e4cfc69040dd83ba066c1f5893f0ee20fb45f582fd10460d547e79823196a33c44698bc90f061d54a58889b1db64c14a0981fd2426174c19b80dd009a4b1c9b44cf1a6ea)))) (q (q (ReplayFast.packedGroup 6 0x582269dc5ff0eae5f02699c6230e6210fc6124beb8842108c5f54d2b8e6a5a8a690d1912635342621984de9a0f03f442d4d05ac1e043a40cd219004e097c40c4cff870e53ec1c64cf7a4321a32678c3af1c7133a692c868c99b746dc8224ccf88761552666c04f0929308e67c82171845332e2888d34998b140c0e44cbda7ae491265ac107055910e621c855485e71a8c1794c9f9f724ac2647d1f70d7931ee2de97f48a83150419c4c7785fa4a3c1aa967f1f9e098492e91ba98d3098412f8623004e1d5cadf4c5d8e66356a615c1271855313e0a38207066d30f659b8b548a3314649b14c2b81265bf23d6c5cf03ad1b561e986d50f5a61fa614c3ad075e240a5fec04b05591eb682e87ac97f30f441e58b9097b72d441ad407b81b601ea5e9c08909412f261d483ad187d2f1e1cb83a919492f0e93f8a30976749fc6434b9b872e0ea46504b8b828e081c1a04b798be64aba21ac4df09c210d4a184b6783fa392c2a0c541066d2d462c5925d2009210609d8840967307b40f5824a901705ec909921910151ade0a395fc8d631adc3584b378796495259ac10b05592aee39695ea95173dd47bf82d11ea92a260a398828e8714543a14a8782f24c122d3c1c930364adc2d3425baefa0d6412d825494f7035c0284a4d81f2548c95b4a478eaa0ff4ad54a3b8eaa0ff450949c7938e4ae2514c6530b6220b2509cd970f7927ee7e092bd2111278629291a70f2e037c08749c787f61624a1149c387f606ac1c849c1802e05ac63449ada4be3d2a4d5c39707522dc24c4cbfb17ee23e45fc489f8c2a227a4b0c397075e2e7a4afc64f185924ee1cb83a9146524ce2af8a4291a75d3c691974f0a2a34d244fc61b0dbd0b668d38a4681df03bc16c486781f24f22432c66f0e011d3636884ea8c0f0b8c2fdc51d0e010bce28e86fe82b71d1c2cf83e502c24eeca838e9318fa49ec1a385fb0e0e1894094876f0c0d037606e815b05e64bdc0ec976b17150bce17980dd02b61d340ec8d3f267640dc5e4474d8abe284a2fac0f500d90bcebb580dd805603740ad8cf11a5503763a6815b0056358c06e81d917525b246ae92f319d226344c482f32e061b1c36c85f51a96169422c8867012a4ec4292886490cf16941fc9703012649a418494610cea4ec22fac5990cd65b2c3b1856b28060af463642f397521664b648d5d25e633a42f08d15113a524c1ee805701c231b42b582f32a963062179cd15131a262404982f3195a56c43b181270cd65bec6a542f3ac321de40fe821f23220a9415695cb0d2a042c36b850482b70bcc97b82f30e9a227c0ad8a4d10ce17d20adc2f311a65db4499851d0e9a227c3be85f50356056c627903705c63424208936d07f63a1cc1c83bf191e2ff418181fd1276093c33298550e021d1436392b882b7523c99780e101f2257c363970302b5257ea8093251989234e44f8d0512660bcc3a685f5291e4cbc0a98ccb020a03e417181311b1214447fd489f80561f1c179802b113e17d4499874d0eee50fc36388d30a3a3a1cbb6855f181631744af8d21012e0b8c9b687010336327a4afc2e32d9524ce17980dd12664bdc682493392660bcc06e874d0bea523c9928cca9267037417988d38abe34ea179c02b14d60bcc674874b02c2358c06e93bb266e1a7c95d93ad30aa1c5460c8cad024e01bc33288d31a2a00ac535874b02c217d449993c71acd24cea3183be91a7227402b81fd067e0bb46eb42f38056358c1798a6b0e9a17d4997948f01c203e465a42f380563454015874d05e600ac6b180dd14d6227402b8dd5195a234c3bb943f0d8e0ff40bc8779131a262449c8d5d120224ca49cc77701f21b6436b81d723225bcc9ac4933aa964b7cc2a8c191a9619940fe8c7691a700ac535946f1751228628894fe913f28ec66d48659c3e19e2419c74b25c11f76c3c92188ee31e3437e47518056358a3a6c02b0f9117d601581e08adb5f2c16097ec86371d441ac42198b4a0254afe419f8a365fb2015c1df0055056e36794ee805707740ad877103ba056c59a89e1166e2a8c0158af3033e210c570402b82b62784551815d166a15b42cd85f5005608648ba8b388433227c450856d04322aea0adc1dd0fba056c18d874c8fbb07740ad87bf0fba29ec49947dd8fba15b41f6802b02b61efc4198153138e463c098851d0d3e5ff43a385690d9e4b844178bb317861494806483387d61efca43871507d60bf43549329279e4a3c419859b0e8e51e4a2f875d0cca0faca0288d317662d4404b91c504a920ce5e4883302ba500ca2f80e11856142410f925a8fbb2f140cc815b0f7e24e20adc1dd02b627ec0cc87dd25e229323eec15b0fba2194015493397924bcc68448339076362a354c5d10ba60e2a0adc15b0f8109f6bac85b70d51056e3ee856d0bea00ac65e827d1066056c9798c8e906700ac2b685f50fba09f441989331a0d20ce015856d0bea1f7413e83ed1356262c5c5427d997a15b41f6827d199a262c5bc427d87de4a3ca588f6d04be098476d821904fa183cb5d47dd978a20cc5438bc50ada17d4015815d0332363c4e189c11ae6332c3ee821987d60bf47e7928f0eaa5c0ca58930511361a44764921304fa4464b228337008a0ab20b4c51d0d46261a050c2152f7500ae0ee802b14ba2c0c0b48d3d0f7e28a2015c16901422cdc3df802a8143) (q (ReplayFast.packedGroup 6 0x1a7c09882bf057a15a40dc81970b6a075c27980f91a710b462af82d088ef04f4207c7150e6a176406e440b8c964aca1d7c06f0fd90b46b6882d1310a1ddc137813d02fe101c20583af05c610441e0840f08ee0374a56813326d60dc40af818324ea1994335806f17e607f40fc8fe9049e559c20d44778eee1cd498d8ecb0d321ad43578cd9125616b2207c3af05c604f420883c1081e1ddc0bf840708ee0374a56813326d60dc40ac818324ea1994335842500de07843f6c1ab284660e4082849504a62fda23bd76f0eee1cd498d94890d321ad4357847711862e1c97f85ad8a3a3b645094477921216b2205d6d105a2621409e92f71286250466e82e3081e2e341fd85ad01ba04cc98a8715291233e423b8cf3081616fc95b8d010a221fb40ac9423020a435a3f6d2e30279102ea4490b904c22aec8d186b525fe396420545ad95761ddc29887350be24c6c69094890d6a1d4c205440fae2a04f2205cd792e1110260fe8e8285a35b442078777254e0ea409e859f0fda5c5497b8c87121a243c5b783fb035642e4c1c8261252e1024460840b20da094c16882cf21ba3efc32985ac918304f45f1955700e649d4743936b1916049c28e80dd2a4232323f6c3a925ee3242207d2a707520f3ec2683cf206e32521e7c13d2c4619941e78161079614bc59b834b00de529c5f8440b80de01fc0c4815927c90ebe1e586ab02790c8e25185232a1e3552172d86530e104f6bb5813c85330bf45b3413d8abe0b946ec8bc51e6a1fb4203813d1192231c81b82e325ee2e845c081710eaa0a641e08a1324d20d7436382ff0cba4cfc5ca85a5075e47ccaf196fb1512009c06e8127066631fc3cb832317321ddc8b6851713622d74b778b96875f19743638b4716a230bc33697750af2364c74c42999e6a04f497b8b8105c6231c46482e50fda102c92a840f16ba2d1c8b68960827b04f41e992cb027b0ebc94b83c1027a0b943f68bc50bc2166479a817126760bf4c1193cf11b659fc10e8a8924324c2c6788bcf16da30a4a048c2b267904f694b83cb075e0b946ec8bc51e6a1fb45fc82e32da204f45ad83ad11822e1c14c851d0596584a460c0930f06230446183c1206217cc61982031cba226c013816f187a43ac99f87b7170a16942938ad52382021261ec3c105aa0b447e0958520dd30ce0498b5b15762304461824b04aa485c32c8fc1232e0b547a5902524be43aa09ec2e5075e07f41e582e32da21fb45e28f3501265ec45c38255242e1474332813d1f7d0ebe81b82e5178a3cd43f683af02e24cec17e8b5724aa552c1e08d3e875f3cd42038c331c7a0ebc1d68c3d068a0b8c20883cb0f062f1479a8b452dd63a1c38a851d29122e1a71ecf35081a0f2c9878b44987b30f45c74c3397222cdc5ab42e5aed60b8c1724959872e0eb461942e5a6da0b9479a89ab27062dc245cd60f23225e44156825f29e110d610082ac85cb5dac9928f352da246ec8e297030d8e1d541fc88bd11721fb40b88bc505c64cfc5ba85a505ca47ccb7d926906ba049c4ac8309043e38f45ac83ad036a02e40628b770be6149c8cb84349c7b583c8c882ad0552091474891be85cb4c9479a96d123764714b8186c7178a101c5a182e50cda5bac71e86070e2a52245bb51c59e6a4c9481b8b7ea3775dac95383a91e6a4bdc5b74ec18e5a3b028c9d8610bad463e08590d6978b40dcbb58bc4a0bb4bc46854bc5a54e0eb41d48397075e3cd43f68bcd17962e745bd8b6926e64cec5e28b8d0b261d2c82e809303fa09548bac6650ec545b60499619043e07f412a87792db2464415695cb2c1e182c0a096fb0ced33de67b86dea0e72e3499a8b52a0bb2e3459b8b52a08b081c028501d839203e44e2500d8e2a3b2a802d2b1196d3fe60d481d69fd74c2406e4fb9a7aa0ab270fc699130d364e2858e1f105933c617e96e72ff62d9c38a8127029633c46c94f3583b21fb25cdc2e31736104a752d2b523d51fb620387ed03c124ce1e9840a8fdb40dc3f64299818a0a623f6d76d0fd90a6635382988fdb1fb451789331d4a157c50f4ea58fda05e498282e326da286a499c7ed25ee28723f6c9330fd924eea61867692676214499840714761b1c1fe875502f25df47dc96d10eee3a949538397127621443bc893905c6296c28b8e870e02282433281fd1e693ee620381e11d4a297c1cb988512660ff499049339d4a4bdc4994ea5b10a5b4420381e121723a9499797031ebf03e49dc8a469d4b3a947af92f705c621342cc83bf060606ac3c183fb307242e412f928b08223ee4bd881fd2a262924127851d0cca1d8cb7187009f730b8c503906d0cda5bac16886070e2a52245244f5fa5ee293a752c2e326da3a942084f55804e07fc9dc8653049d3cd68f9817927ca0952769cddf13dd3b061828e4a9d073a0cb514ea5879628c274fc451092539169c28d209c4b4f141c649218ba6248270cd0292a49382e06d8e9e9c0f1d54c5249c38f06270a6f9c32f1d81375e0168e0a9b2f12e470c47858f0a3a92318c6370c613646198967086e3179c1b84b1180562c4227ec5c509f916a659c85a89b1f0fe47f54d8b8b065afa4acc78312b124862e589209b1301bc79a4d83a44e12626c0c7852e8d35fe0d784a725a935e6a3092b89acf1bd43c84d659c0619da6adc14d088135565e8810e9a7f1d141ac4d3d8286) (ReplayFast.packedGroup 6 0x386c72e82871b7d34e63be8e80977b2ef472e4b339e823e3429d8f9684f7414c851827b1f1508c61188b3320dd0c6612283188e131c24b234d0585363b425cdc069094127ee5cd89fa848309048684b37966e40d478b823f21cd33c632e9832999709bc1344c9d8b125f62646c43323a5320602e926e978f2f1cb164c7f8082596a516c5c3145908c659982312069316e8fe873518dd3116106820b0c16519261ec5c1240930ee2e094449867170c9ad4c2f985e454c2378f2a985f11a42358f2e985715d4c3d4c298d22513a118c2311e2d301e00a800d01352fe62f78e0297e718ec4164bd38c0662625e4c17303ad2f1e5e38fb5055e3ec25e3c2b3203d1c461c2871106292f16909835a819f193c55f40cd808e013c2714001819a00040674bbd80be36fa5ddc6950a112ed675d8ea90a7637fa120d12104823c925cdd267056a0acc7eb4b37966e3bdc1209058966f08f411d8f2e9667320411d822f1e052b5623384469513119c2358cc322a9091e329824693570a6c92f4961890647aa064c09d0191256601a828f0972365c8f280ce9283202415140c988d212d431380c8927318fca26493385c22af2495c2e305c2306a48acd571ac6109c6a6491392262bec1eb8aea8ed31da41e283d31611244e1e283cb15d1205e367881691e735c46ba851b1af523c636786d11b1923068d08d42914319ac54e48178da22cca404c68b0d2a4834136476995f60f7c58b45e98bd21da23ffcba50d462eb23f7c6a317791f86306861b0d791b560a798292d151b3639290168d3b5d84647464baaaa32f4105455f984e2d42279c79f23cd0ebe29184a32ece4a620f2c1e5075e501466981e5075e11de098967a881b4c2451e43af8f8e07941d781df151e297c1f083ce875f1f1c0ef83ae858741bc1619088879f105488e43af8f8e07945479397149e0fac54783e922390eb60539860875319aca2d43978d9a22820f2c7c703ca07745bd41e583ca1f1c1a392890056167c8688bcd247a1994336866b0dde2d4c5da91250b42025c9d886e084b7096c5e6434783ba1f1a1a2d1b71c490cb600581ff17a5046608c952c85b71c840988e3883cb07940ef87c684b74f1c5c641e593fa001c0ee8a6c827b4c240154007827a5c5400341a1824e48245dc4007827a05fc203800703c103be86882872091001e07781a12eda096c0f28007027a101c2af88f111e64bdc62283fd02f20b6c1a2877708ee28ec36382e305a226c462d851d0dfe1a6498d937b01ba075c1b880fd020a582a16dc0071852103420982b1057e4264aa6912484b75db412d42d18eae37ba12dc1e5000e157c81b8c6283cb5db412d878307f606ac5438dd9000e04f420382d1068a08b485c81e5292a3be406e94ad02660dc49b5815903061094332866b075d0b460038c29254d096e20398a3000e202494b41e58e9607920d0c0ef04b6001c0d091952e5d096e00381a1232a4c1c62f41a1aeda06820f9c57d0af64c720d0c1a1150e001c97b8c5083435db40d041e58efa001c09e816128a60f2c06e83471df20bb4a4a838e8343001c81b8c8281df03bc0d08007264a5db45ac41a1a64a001c0d08959254d06860c3800707f606acbf78bd7264a001c09e825b075a0efc61882ed03c903be0d081f305b626ac20682d101dd0b6e003832d12b2103412d817905b50cb609e869f263e056416dc3d309e507ce0d0800703e60b445bf893316b10b46003931f26da0b6c1e98b6c83e7001c0f983cf265e038407c82d1075a001c0f983cf265e038407c972f05a3310c36a8c3a84b7104c16d800725f630c20f9c1ab0c06001c09e943907524c7c098936d01ba0f040c194b3036a01bc33297170efa3be4a4a839105da0cb40f982551d1d06860d092a683cb1d2c0b08bba83432f24003c13d02fe101c00381e082bf484cb2940ef87a20f4c5bf402faa265e4c682400785c60b44203988514761b1cb6881a10c9611dc3bb8ecb07fa1d540df8343027a104c1cb933f04b60374a568133262a1c64391936b06e215a40af818324ea199c20c802f00ee1f7c3f087ff0fde205c0f2918d2da61bfc9e8869d03ce001c077425b8d8e523c0bc85310be24c6c3f6869903521bf437f86650cda1474603895b03fa096a325c2e305a2101cc428a3b02f20ff43aa977d2da21ddc0d08779291e04f432580dd262a1c547658413072e259469689391a6a244c9bd88c103ad244ea47896502f20ff43aa977d0ef224468c8890d8cba291a460c0e12b8d192e1688407310a28ec0bc83fd0eaa5df4b6881a10ef2523c20983970c951fb63018e3e8c971ddc98d86990e6a3b2c36389651a5a1bfc49c8cca83430b44b68813d080e1fb4c428a3b0d8e192c99288c101ba52b409993150e324dac9bf83710ad6057c0c1866512262444212846d005e0684aa5807700de199c1718e0b092a1f8464d850b0d3a1bfa460c2d102f25b443f6988507fa101c51d86c70c964c943aa977d0c0623041718413072e4cfc48a8c992e4e594c90e8c9b193a113441748c1ada217c429882d102f262141fe84071476192c3bb860303ae03f46de95e50d720aa23f6d885080e0b44b688a3b1736192e0bc83fd0eaa5df43bb81ab265e0e2c85c80f901e2040407a9427060e09840e48f550dbd16b637182a889e7157c09e8bc7081a0f0420985e1194a))) (q (ReplayFast.packedGroup 6 0x254c3bc817903e614b468a813324ea30140fe82d12d4610248c88045001a5b7a29ec0070e2a1cd42ec8d1488470d1c98c853d081e108c296d31903e61ddc76583fd0eaa1ef436381792efa1de40ee931b0d3214b44868d208a5b001c4dd979f2fda25ea211c53d26320d1c20783fd02f21d54bbe87770f7a06743bc81f301ba622405c8423121a46449bd852c8847108c2d3453d800e077498c834710b20ff40bc87552efa1ddc3de877903e6244438a87330f3e1e84a308a690a7a1cd4535453d800e07742cc85e110ae214c3de86c7033a07cc29592870a7a04e409684251346299c21595c712024e4441780e701d61d743b987750c99268e06d84e30ba614b2488c85907fa1d543bb87bd0d8e05e4bbe87791d96299c2da81d712224dea2dac0e101f2540453445ada3d63ee2296c1d70f7a03c42d6452181b6496a25fc1dd0f8907ce98c85210efa523c0d5800703ba015c30185e1068e42e4a4a8ef901ba07ccaef84bf0a5a147435380c5098216d4c44452d800e514c67244bf800e299c28e86a7018a12fca99842714d24adc53241f387f607ca290d319068e1ddc00381dd00ae407c4d182dd0a420e842964521800e148466a8d0f28a648f463e452d800e015c16e852d04b2037498d882b2111268e98c901f081e0d1c3bb89a3000e077402b81790eaa28ec52396030d8e553410f82dd24160e84990520b92a626c4905851d1a214c8612c9088a03f0d1c3d39319000e077402b8a55074210da4d1c9a32632077480f877d291e06ac30187c72172525477c80dd0266514c98fc00724ea2fd280fd3191346523c0ee901ea63b1cd48a691df0681268e4d19319000e077402b931d0742335499b8c04a63b407c00380570f8e1ddc98e96e518094c7698e889d00124bbe415931aa03f001c80f520bac261bfcbca8d10934707744d183fd0f8d268e0ee9319000e015c97789a30742301493a8073024e04cc9058d0e934707749779319000e015c3e38a3b0d8e553498e8c052182268a98ec5e1033a227400481bb03721cd405c812729aa477c8a652ef800e015c52a82dd0742096484492ef2a9a43aa98cc1dd0f914c5e14c983700550c6e180831aa627477c4c2530f84060d02977d2ef2be64222980c56b30a94bee39b814d06814bbe87092eb85aa3f02973c3a50f2b2d943b58795017216ba96dc6351dbd4b5eaf4833aa5ab188c966d2c5304e1a4434282a4a58f166c953c74b27761c5495352bd85ba4342823c2f9208d4aee38a96eca55f06cc86852a7b16e3a4a781c5a31e0531e629c8c7885e33314a9341a5834a0bc2948c029243d45e60bd9792954700ac5514939a6e645e22fcc4d7127116ee2dd8b4e818317e40604c6983de31a279bd8451e6d056e3d5815a9aff007c6bf508380fe4f92674c01d210523b600388ec938314dc4e048478a4e211a0fbc1f719d1378e1168de28c5712e431552058e2a1cd4902526f840e0d0402282a2a4cf4cdc50b525b8d620ab292cd68d05461e6c4045255824e482467a524799c24cdc60852458a2e1474542978714fd48162ec802a84cf17cc8ed882b04ce099476880b309c6182c0068ef90891023e2d2808ea3eb19ac2c78c6d2b0615ac8a9c4710a76612a860d2050a3e343a290d4b9267e33543638a3a886f06742f0805714e2096416e889d0376299c05c85f3086e29948fa97cb14d21a64b9b4437a2a6015c16e885510b2149c2908a690da21bfc34c84e11866137c24e91db094e10dcac890c102e603843dd81d6a47b049c905d20901b9481628b851d1a264b5c68851f585ba1b4499f51e78946148cb9b950f17a1407e02b82dd148a282c8888217203d474e553813313fd47168e18aa4932322940038990a37733ac0038af4975f2aa40038baea343001c5844a5d8e3e29728c6c3dd014545b606b82a69d1302247444ff9abe63fe413242f185e2045a2f2cbab000e2a921bac9e523862a9a17cc1332731028e0ce876b0bee22d49c581130bca04e40968c6d06ea0dcc05182f902ca4d527ffcfff21fa14ec8874a8181da2a0276dc3f91db5454e28f851714ca4b5c5345125a36a03c401340098a5a0022857d51304a93cae0cc88fc8a5b067447e441d883a14b479550598e3e437a2f2c52b0bca16e2829c5930e3e4e6c29e501f9cfe41b280bc14d199f16846674fefa5e2290a7f4c66d13d13f5ea378d2e9f7f2e3ca5c8bb69f6b0af4a014fb18d0a609a21cc5a108713d562f7973a9e834c540154f35991231f451a4f2d8c12534a047c171028e023c0ca4f2b8ed606742dc4f0383223fba76cc1a315f52eb65d68007154d0f56a7483d497531c8486f4aa39752001c5514ebb800e2a62747cba3000e2a72743c199309e07041e0949a9c7b06645c94d618c1654621eac3d51ac233b234ec5310d390f561ea8e3c9d072b943e689e49c7f0f841f38ae882bf1e5c0af4e3da9922e0a71cd703265e1b1ca004e338e964e922f4c6a30bd1228645094b29c4b03745884d7588de38cc6eb4c2f985e35d26ffc685248d37be0be921c9bb336c477c4d978d160a7432091f49b2705149044d559aaa228a6c6c24d0496194cb6e4d7ba14a3fd429d90ae9af359bc35e4d75a2b23cb423691509adf4e14389919091e735bc4794d7184ea3e3a6aac007131d33162108423198934e63458d39105534fe0038d5e850f) (q (ReplayFast.packedGroup 6 0xb7434d46a1833a00ac00492f514025f7c09985d911fa2f3c93a871507422d5c5b6988903fa02e415682a308121abc6f3468f801200bc5bf464d833a411c47e4147828e4c3a312c6170c3a1b7481445b58a3a145c4c0881b1aa5154ebc58a3a80130764004453d8ba61412278c1f103d60ce2240c2e1089f147c43244378cfa1694bdf44238dce440a187c66b13410bbe6438c93193e14f464942a78aea1d3c921412d98ea085471941118056168421140e7a33a0c4a061c25f1d9d0306b148ddf149102f6298830e80a34b7c53b402f827662c2004c00903ba039c1a38187000e00bc02881311baa540c0c18cd500de06ac1fd94b33072199411c825317e90146073802f03ba00241a38007148a4c243a58a6b00a20fec05e80f9284646742bb87c90be204b205ec1dd000e01440d58009005e29149848a6b0e96039c1a381870c064b7c53298512aca168453787150be23be4a9792b1016a270a028c1dd000e00240178a45261229ac3a5859910b22154073834714aa538c53785f100a203e496f8a650b424ce48d2938f28c21c54bd5405183ba001c52a8a6903ba001c004802f148a4c2453594e314de17c4177819d0e96166442b885301ce178496f851714ca6154ab285a10c4a199c38a871b295654bca969587084a39ec088849f272212f405e80c3018100be00481dd01ce0d1c0c38603000e05e41fe8755287e5df4363802f03564cbc07080f101f20724a138051054e1f2477c85f1093a1a3ca1797c91c725f6c6a442a78c06039c1a3818703ba0024a1f86c7005e06ac99780e101f20144098835701b901460038a692a02299c9848a6b0a6217bc3d885d6805f039c1a38187287e1b1c3aa817900120774003802f02623754b32869f287250dc68c85691a2a1c5429885f121825f6c68792b10b424e8c68893d11a2500be0738347030e50fc363875507fa05e400481dd0f4e17840038a55033a0e74017930914d6014453480f90db2594c0eb8a650352147c33597ed267e06ec21b86e30d3202e47dd91cd054d01460ee8007001216642f08347261229ac2f880e7030e50fc36383fd02f21d54bbe86030a2e01440eb81bb0172113c53388f927a24204532444f90b25c9c532844f0cd6154a028c8590d8e05e4bbe80e10b6a509c2788a67285e113c532402f83ba001c00494e314dd002607381dd000e28d42f0800919123cd49dd852f1d26514c093871500de19946569455005e16849d88caa805f515428b92b10b4232a49598555093e17c421284bb0d4632c2004c0e703ba001c51a8347030e50fc3638009265e038407c8cab2a0232a407e80f5020a05e41fd81ab0b36245c48c88e90f92564418385f3093a44949db864c8013077400380e7146a325c0048c891e6a4eec7499453024e1c54656800728aa4ac42d08ca92566610c2f88cb08013077400380e7146a245c48c8347030e05e41fe943f0d8e002465580f9233a075c2e981a9256e1b8c653851f00e65fb499f8be70d320b74b63805703fe45b2004c0e703ba001c64b80e7068e061ca1f86c70eaa0ff40bc81dd000e245c48c86030a2e0024654889d2a0223e448093d100ae0384653954b089a46740eb8be7243a420c2e781a910b6054c2c58027005e583c24081ff00a100260ee80e7068e061c3e4943f0d8e1d541fe8179000e28d42cd8917123217cc004864d285e5c9ca1381d68c9b145ca2a8ca70df6113c275869908e212742128992801312c406e80090bb2403440a45a783fe128229ec4b1190e322c1d280090bde5f6a296c5170a3e29ca25fc51d0a2e29e222ac5e10056531463c9364884717c49a341f38be6219c2bc9298825b5edca9640e781ce4c641a381f3025a103ca44845501ba514c211445595760fec0d5877d2516180c484845488474c640f980e7025a06ac3be928b068e0fec20794892172098412f83bf0606523cc1c8abb03ba180c003893119ca108c06e84559df2348449087530db24ae2211c00712624a2c099931f11ea544c671948104a504e6ab38340825b0774003859910b2215407381ab03e64c643be948f148a1d2c1a383fb077e42e4c1c830304be4cd4505951330ae094a073c1f303ba001c21180e714aa33542cd81610e964eeca818715024e3a4c297866500de0cec1768349259e08544de8c0481cf12fc98c877701ce067421181f303ba115406e87351d9604b42968c7c825b07cc25f931903ba108c0ce80e708aa037439a87771d964c6c2f885310c0604b409c931f0a5b049cb4744558eee178400385d902660dc4c4494530e2a02e47658ce5096a12cc98f81fd2d1a4dc43578007026623d4671826d0f2e339c36894ad0ad220ba09cc1fd1281039e25f93190eee07740038599084629140ce81f30c064cd450581fd01ce29ac29887350be24c6c4a0812d81725e0c3f940e783ba001c0f99319084629142cc933514165ec453381fd0e9606742fb92df14ca14b42f081f30a3a16cc9b8877303ba001c42b8853033a1a5495b8a690da2571c41780e70ad21154096853d0d321a8415680c1017204e48d7453d8ee616cca2584bb018610ac060412d825a0692296d5f91c8e127495b8a68897f12fc21181dd0a5a001c97a8ced2972514c63e923d1aa114b60ee8423000e29149768a708847108c0ee800726320d1c1fe87550eee1ef452a853d12a2) (ReplayFast.packedGroup 6 0xfcc06585a12a4210cc9588527024e0ccc93a93292a1a2d52065c009005e5f6c5db4031805e17bc004803129c6327c39140318ed60e940ce802f0bde12c42f08c9f271a4e642b28715024e1a640dd80b92e6e59549cc819d0bc20e940dd80310bee10749c687170e3a1dac2b2800906e60ddc0f3809f05061a0c06587eb05960ac43e8933f0cce2ec428b8700822f045c53147239c6a27b238dc185066601bc9f0468f851e4392315cc9914ae2f64692453f8a7e2dc209cc1391401055e0ab8a2e8bb32dc45b792ed16fd14fe97a8b7e88ab19ac8a94371a7422db217cd2f5179d04f69798a50822f4b9493f8a4280f717cc3f3402f80564c240ef813d0056045c03d802f06c2163c2f082f90f7e0dc429f8419309a115493f94531481115648587df14610dc60998bc310810be609e802b022e066403d82f923524bc45ea42f9827a00ac08b819900f604cc179d2f1146104f6015930903be04f408b807b05e6045ca57802a85e71efcc0c8a40827b077c0158117027a52bc22a413d8056045c03d802f06c2163c2f0813d235214fc20c871f147e249417c413d80f600bc39e83eb0056045c0998a3f0e3e04f216cc0d701a20494b07413da86a437c7da912c822f077c015802f00f6054c08b813d0efa1efc1b0800916fe27b436783710bb21c8c38c87150e8e4b840998009116e22ec3c58007284a16dc3b7933d31120b645ac83bb0c563b2c4078b770fa214749a842d985163fda08bc07b02a600ac004873d1ada17644f68c5713fd028e9788a5280f7077c017807b0d1e028c0cc92f100560c5c1b0871b0f7e0b6497e87cb128a251c08b42d98f7e2944015871f286a500c63680e1057a03b416a82f3267e292c16c8a488e37294c4a5894d05f11a3e01580a30b1e17840ef868f0dfb0bf42a083eb251e0a6488c80211c9d1a3e1f593cf251e00ac2c785e105fa15043548823304606640038edb0f82605ca43930b240a286443687150f3e06bc33692250eba1094935964b24262a1410380470a2e00e427196a914fd028e0ef871b0056028c347858f0012001c3a592c714020fbc3c187bf13fe1c7c510984b084a27d404b875d0cca55ac24a80390a4e09f44fb468f80122e444f787bf026662a45c740a380121bf434780a30f7e212e99b8b568d1f002438f85d90d1d1bf600489ef0dfa2d1238dc02b001217840ef871b05fa163c2a08b67223252c446d471b80123b6c5ab8a010dfb04cc93a407bb032077c03d4219a34e0862347d33713d101ee015802f216601ec05180090272514c0158009027217641b8862f240a04cc45f871b0e8e4b8438c86cf05ba50942db876f267a622401a80c5052e3d1433386fc82734f1c4f740a380121a3a03dc1df30321e9c3e083eb00560024a438715240a1d1c41f82fd0b1e46a409383370eba44647f4402f805600bc051807b03be1efc09c9309194504e670292fd1465028e0ef807b0f7e028c017802b062e04e44b3896b14c20be63e581168273066409c802b0b1e0be409985d926a605749ba9889030a1e3407080b900de2126087864d8a16261a17cc3b705f2163cc5481270c9a07f470e8d95227d193652e8199141219b43ae856b2806070c07082e105aa03b499f82f314b6295c8d38a5885f34bf450f41398056178447e81bb14c2297405c87912e5a1a643518a1f2d1a29645049053021a149c33e8240814700ac017800900f627c409998a90f7e2e7a017c1df014601ec01582f90f7e00bc09c8e0f147d0be601582f90f7e0d9e00489ff1baa2df217cc58f00120be49c989ec8147077c03d87bf0c9a00aca2e813901465f7c5284139833a14ac2f085f70bb24d4c47e937531120dc41b383a1006a18bc2dc84b3305e1fac8f187cb0859028e03d875500560c5c326945d01465f7c42983a1120621ac7b683dd292631b407080ed02b215ac541835906ba0bfc09c96d903fa583c151869525be505c53a4139942e19b417090f1274e302418c81388c9b01ec3df864c8e3700ac099800916b649d45a28e8908111a3e8e989ff2a062e3a326c19d005600242f097df23a627fc93a85d90c9a2d5438a81fd06820ce40db811d02a202e4006986324dd028e1e083f326a621244258a51074a028a03dc02b00f61a3c38d9819261232923efd30925c2045a38dc68f00f600ac18b871b12de25c442d84670fbe045e0cc858f026617640ae937531120dc463e9275022d216e0158d270f961f7e0ef8a628f9719ac9b541178e320614c49809d308200d43ef88050f960bdc08b471bb0321a3e03d802b00122e843478b7125121a860ef89f08d1f00ac0ef8747001227c409985d925fa552c97087150e321c8c5cf8b47172a4b1c04b837117021b3c00485e1284a16dc3b3876f036e00d4347851d018a12e45ae819b0df51a3e46488c5118e2e5c7a28649136101ee015807b03be1a3c972802f10825ff4520468fa5ea1a3a03dc1df0d4200ac3e0871b25ca06742c7852b0bc217dc099935302ba3cac9ba988906e248141b38363022e0e84c498035013a106421285b9096660bc3f5821b136601ec483471b80561f0438d92e5248a0674a4983dd01da2a14bc38a7f10b629dc20a885690b747d447a485781c2505c292869521de0acc858442b88561c8c912485387ba0f3a38dd2e5145e0e8438d47b18f365ffa38dc3dd0dbb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168410492fb1c0618e431a952b055a097c0858107244e124a1d4c53108f64a746f74377938a04143124373888e036c90382ac86cf0a8c18dc0b91ca50be639795ea85df0edc87281bb051e456a141c32f1b0d05ee639883b144904be17e8355025e006cb58412fa51e098412f82fd1b02039419b8339029a051439b895c81cb4a3c12f8db32ede081c104921318ed01c601483eb05fa0d54354928f2ede00bc3e0875529623b6cb818e87306e5b9c0fe821f237e03846629417021a466a014c1df0012089c0728599005261745c7807106ce4b1c4ff40e583be00a4113807107ba0dca014c071044e039401481df06cd00a6004802f044e0394038802901960be2014c009044e03940148bbf00e2227448182f907e61d544ff851d11b2235c0948b5503fa1074ae586bb30e25914aad963700de621a094d27530da0b840d9918f1ee103960ef8071044e03943e083f3025214741ee94932d9231b4541856b10ae4b7c53a4129a8de01c2072c22700523f5c53e4071844e00245cf8071194654240ef8a6080e3089c0048b9f01ca00241138b9f00e200bc06598191a8901c61138009173e01c4072d2f319bd01c61138a610012089c5cf9353005234bc28e815d280601c46928073181e1f0407289030d4e261a072c3c112d225b40fe841d1c3e572a038c009044e2e7c0148d2f0a3a00bc2d080e5181e517c93a866d00e2447c38a812724e24482072c96912da1f043aa80912d9234da038c009173e14740ae9403062e25a44b6896b12ce001caa592750cda5aa49d68745025e04a448183bb00e205ec4078d3701ca086a113c28305de1dac1d2822700520024a7185650d462dda141c2ef044e00a4c2183a50ed615945b2819d271a1c549cc812706760bb41bb828301721a6400492d716c50bbe113802900122e5c17780092ec62dc2177c009044e0bbc5c0859900124cd45a392c70d4105eeb29879702be05ec998808b0876035c82242ef844e002401782ef019642cc5d042ef8bc200241138029172e09f43e083f30eaa27c4351851d16ba100446488c7005e0c6c1778b950cd601ccbf697cb168e0b040fe841d2b9661c4aad8fdb020e5372177c6a30a3a14c42d082ef1732127c3688901105e12ec4d0954b089a10943328b470b16025ca88431b8a3a261cae38b9905de15b45ca42ef9192231cb2980910f2e057c0bd8b4726625b546674227863605fc1778227005e14e400483a929c651747108112875300bc0bf853906864c9a18dc2ef044e00a4a71831b28de28e218dd84305df077c014822703320bbcbb1898b1465089e0ef83a88197052c2d196fd02e214c430087a90eaa0fcc2ca928306364974113918b2bc60d0439b80ca875300a41d484b12f5e610ca2e8a4889630ea4c21802907525ebc1a183a5062e217c42e918c87530ea425892f3148512c601483a913164bcc66c43a987521f041f98755005e12c428e86a32d92296c2759403309e0564b298a570adb5fb415f97ca89d7261c42b856d14ad12c64c583a8883b182c30992cc8123149422c809102bd0ea63e0802914b20574a0180e126a6256c1f998230eaa00bc16a883b057a34a499f8d1d282e057c2df988c86e75d0c636436f824e155421297a72e390cce004947685df326c5ec8a5881971804b1e83f30eaa18b42ca96fd25061984ada84648063147c1d4402983be00bc01880cb005229841778cdf24c652e469242ef82ba1a7c65193530782166401785ef03ce5f6c69240298196066401887c1005e0cccb32802906de0bbc1b994b90c550dbe0cc818726ea03849a983c1304e1b1c1b782c50c550dbe95891a72e3500a619980cb006200a401785ef06e65f6c1b74373a6ea03840ae8599005e548429381271ca6061405c806f021d0dbe0048cd7266e4b1c327402981960ccc01887c126a60f040ae8599005e0dbc0f3802886df4d4c9ba82d5058b0af499f4029a6ea05749a98599005e17bc25885310bc20b1445a8e5324ea0614c4983b7005260fc3f4982e858b066416281bb076e316406d93750c0220ec16a82c9057a347c7bf8f592e6e1ecc40442c5a6ea027405c812f12ae255407084b1107603a468f88e50946148cb9b97e30fd61a14162826f305d0cce065819900621f0401785ef0bc20ccc0c38a33076a551c9888ddf037206ec3c885b31486049c05c869907e6609ca9097370d8e18ac2758a5a866706647f7802f07e60ccc1b78a5686670fcc4278851005e17bc335851f066605340a283730e86296a1b9c4a30a46479c23a93790a090cce335884f10a23d54a2d85730aee0c6c3a18a5b0a46528a065c00900621f0401789f1173e032c5c0926329722e52065c0092cca2dc401783f301961684a9084332562149c093833324ea4ca4a868b468197002401785ef2fb62e52018c03128de032a0f3c5a12a4210cc9588527024e1c6a065c0cb00621f0401785ef0bc2079c51f95b1024e54844758a7483cf517452883f3005e079c1b7c5a12a4210cc95885270e6e0ccc99483550922124c32c95d283cf16640ce802f0bde29d4335851f03ce0e8448180db07ba1d0cac18a8308e2128c291949883cf517452883f3005e22d4093945b2cfe0bb41ee949306de0acc34d40cb80625174017853928de4c9a018c7c1005e002401889ff06ce032c5c792631f7d032e004802f0bde) (ReplayFast.packedGroup 6 0x35c083815f03760ed41168be925424dd415e90d88313049c36a9013009601141568699246e062411683b5116908b6502818f8cda3ca20c4c19925424dd40708848830b00a401781690f820fbcb818ec9060e1b1cbb7805d0312063c41c8185140a120451b418f8d8e00bc8fe85570aaa17bc2bb85a11c0e19748c5818f076a0904b148a0e831f28e45f489a083131b1cbb7819917b24a849ba8147030a0af45f490e70ee2442a0c2c5a1087215b20a3d1fd0aae1554a9585a113560af45f48ffc81975dbc15482ad04be09840ff862324260b42041c0cb0f060fbc300814b2c7a168c29881470e6e06140468083031e026420d96b3049a3644986838b22ee48620c2c1470f061804298881f0b1205bc56484a11b220e1c98686911d01051e3c1814b0b4661241a092b5028e107c8f58ebf0132106c116825282f70d04141833a82d3077c00d405d8cfa3b7c304805c80e30f8c67e4061aede554202ecedf249a10e2029c59b0311006e03881990052006c1e083ef254243dc051401b80e200a401785312ede017474487c10f0648a4029801b00de0434083810100fe025c662841b004e486444d838b0bde0c1436080611c321b1ca308737040a58dc1268f4b024e19948cf89a1144901860cc85e111e60bbc0cc827d25e2287200dc053005201743e0878324525dbc038802f00c2094c12a95850836081400a801b00d606140b483232b3205eca958985070d05eea4a91d70a1105a6038805d00a601843e080290f06094c20d8185044201a4ac28199005e17840b4817b076e06ec45a80b9021e14a418d8575159220a436f86851e750c6e09380b9076e18042989201256a1edc38a8791051e546c97590ea82d301c402e805300c21f04014878304a6106c110801b002a095410295850c023a24bb78199005e14c42f081690bde09f41db81bb116a02e4093810f255e0a3c3c887152bd6155c19d8cdb099a0e0c79d427d83324bc441d8c4c82d31b0406f8168830b094c035802f0b4259f424c93b10866042c36081691f0e05ee9798a1c82d3066495093751f0e05a40bd406180a600a402e87c10f0648a40388199005e01840c291cf0ea6194c5644185ad6a19943c1976f2b0a091420d8659002a19dcb6d860b04d254ac8128d650aea2b2436386df06464bc44d08c4a80c3014c014805d0f821e0c0388e89005e00242d08673030a092c03080e1020a5754116845d092632349ba940302ce361413e8a4880c3278433986750b421e0c300976f039208b4aff858915921b7c8df861b2a5601844cf902f0906043a116d2292ede009c90c838b071a0c141319480830b19cc33a80290f821e0c300976f033200bcac282450456126c00d8069243a1d3c3db91a500c21b049398f4b02f64bc4b648c4c80c314c42f7972719b5014e014805d0f821e0c91480711d125dbc0fe8053021a041c080807f198a4b24151405380e200a402e87c10f0655ac0fe802f242e092c250822100a619dc8cd96db2c6e5a34093831a80a7014c00d81fd049601a4110866504de1f04300822d2ede0c5c23386752d364bfc3a2874f0f6e098429091a50546042c1b3812700c212fc7938e2d20563ebc159903a80c30d0438a859b0eb9017601480710f821e0c714802f00ba01840c284bb04721ebc6038e550c1609a4a959313070d06163c192291c525dbc29885a1030a0434083808101165754013921911360e2c2f786c124fa38dc14141858b4208e49d881851422281c0b39402830b06640ae84b080c300bc332867d1dbe16843058e032a5609a43cb8a2915921d14c2a405d805201c43e087831c5218040cc802f0a6210ec0c283870d520e2c1308373097608e43d7806f021a041c020809b04122dacaae950f00ba018461988f30b1644cc2c68189141912ee0cc856502ba4a84a0182bd25e20b5499f8bf686e70e1c12f930d0f0648a4714976f311a0dcc08680812baa20621b9d2270b4208e49d884990392041401395ff02b211ec0e041858f0648a4714976f0a620dcc2b985770b1a06142a48d910a86151c3d7889b0aca12ec0378188897729ec25d41858b4216342bb85730f0648a4714976f0a62152c1a087af024e05342a28565113605740c2806f0975152e3c192291c525dbc298832f040e16cc2f7889b130a12ec20f806f021a0ebc0c4852d0a9516cebb797a10b7e54ac12f84bb00de043404d950f11e606242a5ca0d226506260ae81888977066411c856526ea0384036802725e2237a1b9c3050f0648a471486012ede14c425d873730d236443d7856d0aca152c2f78d5b01b61544151838306e5152e0ae940301c25dbcc34856d0f0638a43d7854b01ae042c06893f7198a009c2df85c32a1e0d143a984630cc61b1c97989888adb54842a580d70216034491381070931152e15182ad04c21aea25dc7831c5212ec2758341024e152c3d7806f233e15922a5c2390a9615969798a068a9706640ae92a12806394c07080b9055a043c34c864c89d70cbc752855489771e0c914976f2562405c25d834109d6043408380810546097caea933089d713ac08580d11b0513ae151928d04be152cb7b44bba02e4ac41828783245238a4300976f03320cbc10497a10aaa54ac20f825f04c24bfc0138ac92d360204a308159047212c6a01847b81da4bc45fd443b8f0648a4bb7867d1dbe)) (q (ReplayFast.packedGroup 6 0x3c06b804b05460c848c095ad0c1a59ac3de85ef0635061641c91fd053a061224dc3ef03be061c714849b128e252c41c805d23fa15542c6864d06e754241b9464da9ea14a49548238893719341b380c10935252e36a80d717f9251e0158153005e1f34326494583be036c15691fd09be0434293867d047212fc2f795450daa155a2e3c5cd0b8e53049c243e193c6297c1f08a3c928300ac0a99066925b0b848694925a49a3b741a049218b4647f4aa0965b184924760b898ad05fa4a3c8188c5d189e31a248dc7150e6a3d0248cc59f2665244618e90ca921b5e8441c441d8c3a107209ac1350256086a485d6ff257623d21f3c3e70d552426a40955a920f41b486d86a3184523f6572802f19a123ce37990e6861b0c84186883891d7021cb3340c381860c2e8db9219004e0e2c1858344886b4bcc5e640cb886a032a046c5310f52168c013862d011a052422847df8fbe3282474c02b0cc2536c98a8a3c91cb32441f18b7a91c30d0408e833891bf2ba496389d691af4f1c54b48c7847231fc3d748c5954a2a9c54a94e3153121864308a4691834f1c52748bf87ba2f2a13ec5a30a6209f2458c02b274e4162420c841173a21041f18cdc81cb0fac090812f05fa03942a0802a90c35c0cad3932e90bf2aa497a8a9890bb00244f480c1142d0f961f296af1799216e5fc8ede90af0fbc3c1854290532f2c0178aa68e131c2450a48198cb648720fdca5f151a07ec4fe47df9a822e746b98a5e8c671cdc40c882929c618ca20bc0290fbe382420b4829a9c62bda40cc82915d1045e08b89f0882f342c20b8bca9017079440c880b073a5a7a428cb7f1baa2802427d2e514a601cc92a927490935ff41e783292dd521061eb83dd171920a66ef8b06903f286497289e88fbf1c8c3ef8d40903307941ce8cd2901707941ce8b7a8fd32c24574927f15310f861ce81e487b70f841ed8a968fcf1dbc1ef8af88fbf297c16d8ca08fa30f9446047cb99ba0e94685476f87ae0f94584439f96762c141cf8ae28e6f2a9459d8af5160a49e457147238e4635041ce8cd08e470ed41d28ca08e3b35041eb8d0a8e3719b42a24717b0322caa2cac59516791c2699a8a4e8d43022c04080608d073da44fe45ad809a16b2331ca05155a2d0ca028bf08cc300ac0a98c648c9f1334610464d939e275410b89cc818706bc00e80c28c575c0c36382e10cda17ea2d9ca8d076a28f22cad3c715e915b65008b912a0e2dfa2b2cac118062aba25fc4bf0055152e0808107021a0a8c1568cc5237e1ac428185bf2519152601f86d48937126c528454380420054006801d00c112fe2a184be8a8b00ac2c9802f26ee156c38f8af68a8700bc5568529955e377c55f44bf97da4c2455e44bb97da285455e843b18590dbe28e836e8963293c4ea801b14a1085e1f1821720e1126e9338a8c89031684184447b88f62bdcbfe87212fb6049c57685a12a421544a078aee88f716641f183cf11625ff222ec9d51bbe279221dc3b505b510e69cb8a8e875335cc9798d0a86e700241b381310d3e540c2b588e1171d0d9e76989fe86374afcaf88383137d0c3e00487f902710c26a9792112a590bce0ef80c085df00bc06085a30a621f0413ec1710c021d545a88594845b5dbc10081ff1b221c245af880b06b1051e06d829b2a565e82090c309228103060148169005e1f041f787832ede051c0608e170daa012c01f8013008a128412a824b05460ab43aa9703043e4ee404896da818300bc01481690f82051c1f78601024230d4060822d2c7e311c55c80970942092c034969a845b59e461a96bd2ede1e0c29887552e0647cc36f82d901220ab48cd9677011217bc1d740c1acf230d4b5e976f0f06066429881ff2c8e1c246c88ed7070e4c34354838b0d8e1b7c12f83af035a11d4a8996c7282e473c17983b517b20302090c02f005205a43e0814707de1e0c0908839045a09f456485750ea60a9c2aa86392c7d09f636387b705e6092c6c68cb4845b1e0c3aa91f308a609f412a8101021a0224662822d3016018213ed7032ede194c13e860f0c6a0b64156427da5aa24b433b4121805e00a40b487c1028e00241f7820104fa0a9c564812105de0ed439091631ace43b2177c3ef15921b1c3c18199005e0bccb5382ee85e718040cc841b00d25a6c177c2f303324a849ba83e3057a4cfc645412184920482153d76f0aea1d4c3a782a7119e170c1a241218c0214c43db86530cee1684a908555256625848e0930d2a56048414d83a9021d09f60ff87830c0206643aa970323e61b1c1168359060e0184210841f243a155c2f7827d076a2f64b14886084fb246c187891c845b15dc0ba88cf00c106266c8870d0b510616a958556828f00a43e083ef2ede1e0c0b4802f030a051c36a804b001e004c022818905460ab456482610aea56b497f930d2ec1051e01483ef0f0638a40b4802f00ba051c13e822d05de1ebc6ef8a0685df596c63f8d9104724c34b9584ba84fb1c540cc8bd904fa1ebc9dd8be284fb4dd407081992d8231fc11c810f0976149423d4147828e08b41da883923fa155c2f780c0845b444450241478f0638a40cc8bd925424dd40a387af07c62f8a0a3d1fd028e590c2aa4185805e00a40b487c107de5dbc3c181990bc21d54b818ec9060e0c240c4805d030a5af461a96792c8e54c436f82ad0172) (q (ReplayFast.packedGroup 6 0x1a410b969b0e9e1edc29091a530bd085eab388fa830b1e0c1f78aaf1c5219b411c97fd0a8a051e093805c8183166499b874b017a07f4ab58097254e199412589cd0eba08540b383e30e2a0d341768338817b273c548807f87c61aaa012c7c100fe0fcc0ef80bd004a004cb5e814f028e249c45e8923018222020a3c1df028e06144e4843b10d106160c288d92a1221aa0c2c43b018220fa0a3c839083e077c4548871114a20f4a7185df0e422ea4a24888b005644c40a38f89026a1e3c9e98958817b1f0403f8185017a077c10b80290e461f7c4298b7a842f2a544e9946f15b506163e0807f017a077c0c280290fbe38246fa8a8c830b02f41f988c5030a2c141cf821187ba44720c2c18707e6609c36381df30461d540c2818913ca067ea378b0683131664a71872113ae5934a24812700564f4c3b08afd01225484580890115fd06160ef812513ca2c1c55f83dd10910496a7187212dd62ac205ec3f303be061cc1398230eaa02f40928cd115c628f40c491f3030a114c09681fb0d321b1c3aa82110db202443588cb7033e32fa108c6850d321b1c36f8cc72d061d2480241fba5fa00aa0c4c1df030e12ec33682e121b2250491b894b00b9049636381df30460494017849b03f647cc0c28453031204b4060815d28061a64076813d1992024465c4189a3e61b1cc118453025a1a64342813d03122dd20fdc1df093600bc179807303f632e493a8129024e1474a908cc083f70bcc0ef81210935049636381df15ca2a544e98121155a06143638ae503be274c0908aad23e6608c2298125025a1a64342813d15be062604892b12d061b7a09ec51f2fd904d60ae85b71d6e0af40e0412db046252c16c80ca824b077c4e9815d0bbe21fc43d8361304609bc203802b02a61c7cc5482d901961a643c8878f077216dc40781c101c603a409a41218cda517c170877130d902f605e818707e6077cc138755027a30d4b3c86df024a3b24090924d025904f61f981df0312061cc1381fb027a00ac0a986610f9a2a320fdc4bb0cda12dc546813105c23fdc86c9237129506260c383f303be609c3aa8b3b13c651240158189186a59e436f8125157a49348884189827a24cc5d44185824a5c6a05ec187017a0fcc0ef98270eaa07ec38a8c352cf21b7c09281852dd606220fdc187017a00bc1f998270d8e077c09e8185031200bcaa5856b0d3e18ac1708a7d089e5f5a0c4c85d2a122d520c2c2ef076a1c8416d96eb13d104b66c89531166a44d205ec3f303be061cc138755017a30d4b3c86df025a049639e8543304647cc116809123360224a898549024904b661a8187304e59e436f873d0e2a608c3aa8ec902423644a9882ad0ab6035c0af875e817b0fcc0ef8187304e02f44f29439005604f455f866d05c261b486f90d9064e2fcc81940bd87e6077c39080bd025a04f62298187304e608c09e85490daa252c0ff8d8d0d0a095410f86352a2904f62298839028e07fc065829d1b1d04b639080c32c9a156c0938665030a44f2061d6eb139d02f622983f303be608c3aa802b02a61f3441c96eb139e47cc0ff82d91b1e2dac065407f8f8201fc0619859005202f444040c3804a188418896bd083e004c0c383ef03be1b5498685572bb2030c096892281870844061407f80fe04f40c4873719422dec648872307b20f3a0c4c029152a2b6456d838903be274a09ec07f017a1cdc0ef841703f502f6014863280ff1f041f781df00fe1c5405e812d147a4eec648412d825a126c9dd824c825b04b418d40bd83be02f410b8af51676210c4f140bd827a59e439e845d017a1c543698a9708f6014c986806f031102f661a924d044a231c294407f83be1f041f78187017a0d9c03f80c319a22b8c472900b223a44b40d9878d1f0a44a406d829f2cd633fa061c0c3042f085c21d83a91795085e4fe8a4f0b660f8c1e740c395ea2a9459d872107c644b203fc0bd03be1f0410b8373030e0fbc0ef83672ede04b424d94f90186085420d807f04420934749874b069219941768255257e0e1c10093c4849b2dbc0608c928187077c24d859b29f214c41f7824d03fe051c10082a70f7a103415480c32552094a126c24b049a041c1568d8d0c6a0a9c3de449b947e03044f6412d952a2b644e983e302590dce47e802b005e2b649ec89d2842f061c1f781df06ce085c10843679c2e15242d386d4842f0fbc0ef8217027b0dcc0ef8367018204f210bc839028e061c29881ff04020a9c20687bd0c02117410b841b048a01a4b4d849b15ee52e4590449b8e4244f2206d76f053a563467f952b070e0ebcaf842178552030c129810d2269030e10081ff2ede092432991cf018646fc29280f7021d08460158153005e1f3422e40bd83be1f0405e821719a22b8c5f6821111d1085e3e0821706360bcc108c1df07de061c71482110a92252c96d823884230fbc0c38e2900ba378c11c87af128a04340808107008247f4bd082a9042215542df82610c1215cc2ba85032a750bce5f782f316850c6e56c93371559085e38d84be817b0c6c0ef840d07de061c714821709361b544a580d700960a8c1908383230257c405e966a8937077c20683ef00ba061424d81311fee403c37a901089372a34c298a14842f2bd455282171579103601581530f9a10344f1431b83be0fbcbb781871c52251c24d81850daa) (ReplayFast.packedGroup 6 0x1fe4b758a18854f0c3c126d509296e612c53b4217a6a64bcc5294111842e04440ee87a7045b077c03f4225a5b2275a10bc1110e8e07740ef8217044a4b7c5558a9c844b60644e6421782221d1c0ef831700264c0c01585a12f6e07ee2f8877d082a0c220e1d78d139904460ef8317002604443df81dd13ce50e42cd802b0be25f6c59185a1038601fa0f3d52d2a5e05d41ac41c38be21efc456877d07d6226418487150f3e5bac3b08ac10e8a47cc096411180261efc08841a38f7e004a088c1df0026279c57c81a3287204420d1cb2329e64b7a0cfc02900fd06261ed8af907b22aa20c2c88b031103065f98edd0caa1ef205ec5ef1849004e0ee801281430b84432407f80fe217cc0c946f161101fe4eb89cd25b2279a012ca952892273200dcbcd258e2e42009c7c1004a01fc00d81df0182004c05080bd030a2f2ca378d40830b009403f801b03be030400980a1017a17b40c292e7173906162f692e707e6608c0fe841d002603044b295cb03f6067c0c28d230cd6068c69698710a36556c08681011fbe43fc15e91688347067c298982312ca07f420e95cb0802036c2f786b129ba0a8c40482d1043e09b43d985872c3246ac0868d3511a61b44482419f8efe5d1a05eca5f0e522a32050c0250036004c03f80c107e602845e58d41185a0f7449640a18142009400d801300fe03041f9819f173a2d4c3368fed074a00ac9f391210e2a19f405e92b10fde448a0cfc01301820fcc0cf83a510a5067e606866d05c24bf486c802b0cfa02f486d86a31a5a036c2938d08817b19f46d4924f247e0d52050c025003601fc06081df13fa28540ef80c10026297c54683a507ba0b8434d401383be0fccc118edb28264c149e7928f05fa4a14b8180bd03fa5b9c0d68587043e5fec9dc8621002602840a840c187e6608c014802f1db64c149e7928f250a5c0c05e8d8103fa5b9c2c3821f277202862a5919b00d71494aea401b804a01fc00d806b014203046858cdd0f9617b43ca40c183fa4bcc5e5856117390286050806b0036009403f895f0182342c66e87cb0cda4bf49cc912127ce00ac09384150cfa249438a85a10caa194c20540c1803601ac05080c112bd028600d80a103be27f2050c01b00fe4bcc0ef8a4e80d7006c012807f07de5dbc42b8783245201ac0508b8d11aa067ca89955b0cca3a4a0cfcb8d01822d4a050c19901424bc44a140a187de1e0c91488572ede0284a89955b0cca3a4c68583ef2ede1e0c91488572a26556c0fe824b0cb2077c2509585042e0be42908cf92d92340409496db19e65a3428d810b0d463f848b582bd220104a60c284a9282d02860cc905d07de1e0c9148e2925e62ffc33682e121b222c433e8edf014218d448340c18e962462035c1df13fa06649788a4e8037009403f859900d6006c09080c1171e4a9cc2e41218b32230c99b92a711650306014802f05f2006c1f787832452215cbb7812103fa4b1ca89955b0496199432c8521170e1a8c28e89a10e061b1c3de92170b0a1b4415f82c101822e22090c01b00520fbc3c1922900521e0c1f7802f02421684050819f168a2e1c28e8128833f4cdc9dd8c7d169a616c38a836e82432d2c7498b4500e62e12050c5a10d424e5200dc02907de077cbb7801b26ea03849a9802907de1e0c914885701424b1cab589490cca20ec16a82bd2a26340c19185fb19f50286014878307de00bc2cc8e29269a014c093806f00ba08e49798c0080d7009403f802907de1e0c91481df10ae5dbc0178599014227fc4f7883f0e964cdc42e81fd2a26556c12586650cb21d7438a95eb06821484998921713ee01ac351851d13421c0c36386d1057e0b044fc80c185ca3f72050c19925e212c203fc1df004a028455289e300fe228c45280bd28de2c1203fc1df01422a940128af500fe278a050c1df004a028455388a71152279403f8af7033e02f676d930505fa4a1442b9369269207f42c392132ff60404082804d0926466a050c59903be177c05080bd0181033e38f93d281830fccc1187550bbe009406781fd23e6048420e95cb0d3203044388a990ed61e3c38a83410672049c18088a1030b025c48440c183fa572c34c83f302ba03040b3c15d28de2bf4335813d2bce0afcbf340c183fa166404b955b0182079cc384121b04620f44e689d707ba1dac0d181c302b20d6417682ff06f2583cb6240cf87e6608c3aa85df004a033c0b3887115220484170945f00e619b436890d90e2a2a7455088b1202e057a0b3c16728de2ac20b3c3f328be01cc33694b30e3e049c01581672a4251bc57e4167a8be1c549c485c1304e1b1c09040cf939a273c4eb82e10cda0f74a4990f11cc20384076867d18ce59744ef40bd87e6608c0128edb28264c149e7928f250a5c0c37e81fd2dce4c5c0cb85d302b2161c10f91bf00561cbc43881c10a9603849af40a183be009405080bc818300acc4888fa817b02f44ea8a9728de2ba205ec0bd266e033a05ec599254e237ca2e89cc8143077c3c1802507de48a442b976f0182028457689d5152e221433580730e862abc578956b1d12544c23a832315de5a144d0968d0d8e042c70c40a18b321d2c99b80bd03fa55ac95386652d6a27343ae951302ce0f8c38a824b01420ce2060c783004a0fbc914976f080203044ea8a97110a1a840c281fd2ad6485c250824b0ce6)))) (q (q (ReplayFast.packedGroup 6 0xddc62e826112ba035c10382ad01471e7c19c406183be01c4065801303ba1efc028801b082a1df42a185f10e6a52249c48145029a13c41bb80610146039476081fd1a42544c088c22104950396460859f280a41ca065c01b00261efc028807103ba077c01580e5298a3db41bb80cb065a102420a81fd00263b043be854324521e7ca8982a504c216a2072ca8f179a057497140cba0e6501438440a3886a3432038c1df002607743df80510036202c03883e1173a39349a9407183be004c0ee87bf00a2006c0728013014601c41f5976f03be07743df801b022204845e688d50e8e032c48c8b52824301c40ef80a3022211dc028411180260facbb781dd0f7e006c43480cb142a1a0c49640a38026077c0ee87bf00a2006c01580a301cb334c51e940516f5028e984805080e3006c00987bf03ba096c0ef801b00261efc0ee805100e23434a028a4e80e30f949a9843880a3004c00d8051160a1efc0ee8b3d154a077c8e189e280a3004c00d81dd154a1efc59e805103be278c0388af507d65232038c0130036077c4f187bf03ba2a9459e83e700a3077c028801b160a278c0d18b3d03ba4712028c0130036228c4528ae303ba2a943df8b3d03be278c3a3815d00a20faca14802b0196246455e40518036004c3df8594803701443a393eb002601c400d87bf03ba028c01781df0222039402881210e8e0164995873509e210042f8853103ba2d1c464813882430fa4028c013022201c400d87bf03ba028c01781df01ca1cd427884010be214c409080511742236c500819d025e2d5cb6c81fd1a56392c99882ed01a25a34151825706f21d9c40440518242028c009801b03ba1efc0ef811100e200bc072873509e21de40cc935318da07144368a630ad215ac07080ed150a066c40f812900a1066e2cc866d248a038417080ed0e021c0c54286c72f0e4694b478a7f14ee049c23884b91ca504860518013003607743df81df022201c401780e50e6a13c420085f10a62048446d8a01025e2d5c09cd6d903fa34ac99880d124b104be93a8073034104861ee80a30026006c0ee87bf03be0444038802f01ca1cd4278897314c64dd40908c112f625b640fe8d3111c21474b0785af130d048693a8073024e482469340e581ca0484a0d8a330fa62dc2090c3e90a7d03966528a4128de2dfa051c0e501460774038812128362a62090c0e50146077c03887d30449039605181dd00e20fa41ef8a988147077c051801303ba1efc03889e7155239d458440a3802607743df807115520f74584401b802601c407281df03460484017801b06660024a0d81170d564d4c5c0401b8012006c0cc8217014604bc963929319c104be004859930ea491c99a884e824301c407281df03460774090812f1c7e1f4c0e1412f82422a5c3d58a988243279c57c8b0903121aaa072c0710222004c07285f103be068c09780090bb20484108412f8222068c0388ae715b61eac56c4121a5ca2eca072c1a3005e01c40888adb15b24bb4573407181ca00bc009807107d604bc00981110f7e0394017807107d607740ef81212ede0ddc06580590cc50486bb785f10efa290449480cb17e201cca2f8cbb0e2a1202038c2db01ca00bc0098735291217c49c48145024e1df498d869909e21efc038874703ba077cc0c8139024231f45c393eb00b21b3c28e83c1168a1bec2a1951303350b6e08880e500e207740ef9819054f27b45b788bb116e056a038c01303ba1efc0ef80e5005e17c43be811104221cd498d94890d3201c400dcb911402006c42540718332085c051807126ea0a6628e89868423290464a97db268e168465d40e58026039415383eb042204be17e87351c9604ba072c59900261efc01585db054e084414c837701c9084610881dd03be044454a82d99556274a153c21103ba606446b42118b32004c0ee81df0f7e04444f38ae7115a22ac554821100561cd4a448b2b2d1e1774093966315f260dc0724211915a16642ed821105320392108c9e70b3253cc57c954b254e1592096ccbb309a612a088c2a703be08440098111005e0b643d385f10bc2002418b812d02623754b26818329661c5403786650cd61b3c5ca94250b424ec42db952f0dc24d5c88b412d80124bd44f840cb91321df416d879f019604b407e810722f216148f942db91321df42f891a323220c242bb82d0854f0444017801303be08443d385f100121d1c2cc82a707d62264bb7837705b20b6c17282ef02621a7cb2681590e2a0b448c891a285df16643a380090cfe1d8a172cb4b0ec50b6e18b85a12f4607ea16cd81904210a9e08882110e8e004c3be802f03be1e9c2f88009062e606418781390e2a541ca44890d2a964fac5a283c106cd084615381df002604443df841500120c5c16c839d0422214216cc00914c654245d042a78026044401781df0f7e0024172889906ee1054153976f0efa17c418b82ef05b20b6c18491a3121a15d42bb9191024e1b541ae82d12a8a196415f82f3140249d45ab42f3aa1222d4506979a85b71c543cf82da85b35dbc18b80fd01ae041c36a890d27ee0b6438a857322f20afa177c11103be004c3df802f05ca22641bb84150efa0c5c2d081fb0e2a1e7c15f812d1a0e032a172c009062e15b40cc950901450a9e3be85f1062e036c35c94893012252c38a872b2a420a9c16dc0cb057f) (q (ReplayFast.packedGroup 6 0x468c622952a80a71f0402982fd066e0ce409387150e6a46a4015405383be014c017802b02a6030c0928aac818720e438a91a9026e030a029c1df0f8207741f5801300a607ec1128715019601860308a92844b004c46e877d044907ee6218b591586501450d40538f8217c429881df0efa07741f580130422525412d828300a61e7c69c857103f5014ea4a85f10efa3d2c6f580a91df20e0cb3f951700a6400a141c67d0cc62fa461387af1d2e3a0492b8f1f1df60a14797425b8be21df400985a103f61e7c7a58deb021661bc817422583f620e42d085490cfa55bc79442178efa041c2a48f4b0f3e20e2108c5f1070e535481283070f3e48ac3f9407180e22a520fac2750369079e5729189157d06ee1d881bb16aa452450b41bb83ea0b9c81a419f805e00ac0a9873d1d05033e0678abe82bb605419b4135808e3e1a094c27f2115033e0048bef16aa542450b40cb8b32520c15f40518b46032a012c02500a200bc00980cf158e077454981df0251033e0128051005e004c0ee8a93019e52c40ef8060819f00940098051005e00ac56181df28722742012c1dd2b6e0fcc028802b005e177c00981df004a62a438f8a2108325cb41d1888713ae2a64067945f02ba1a9457e8ab10f1e025c2db87670382609c070954d01d2038c9cf8eea804b56dc3c58051002652c439e97030d8e00bc015871f03be177c35291a91442106401287270f1e04f443d89d315be16dca2f815d03822ab404b813501d2038c9cf8f22830b5f44580417593ce5dcc8d4416783364c4cb3f414587660e8c56d4121870e54ac1838120825f22bc86840c1870652547ab4053a37a1b52028c1dd0f16004c0ef80510182014c09740c180a2077c3c580130182014c014819f07e61d54c118167028a1b040dc81752c622a6457f96c911160244580417582ce48ec2e098270d8e58c4352813d15f9059e2d096310d4a275c0b38a98828b17bc3aa91f3304605140dc8205133e107c21981bb06aa0d6410f8175258a2f448f39827237e3cea0a2c6010d3a5d842ea8fb10d7903063c5805100a6077c009819f07e60304b3f84e5028a1b040dc93130b82609caa68ded24e63cea0a2c1df0f16014402980c10b42067c1f9967f002617bc989814481831e2c0ef805100a6067c0c280c0838b55340e1d82b304d03063c580130d820fcc02880530372477c0e1819b0b82030480c932906620a0a0e1d23b0b82609c76481bb866213aa0dcd277204906163c581df00a2014c0cf875507e6004c2f7818503360516028878b00a600a400981448337477c4cf4185a47e10cc293932906aa0d64a548490828b19f43af8f511da240b2029c01329621f02028c1df0026014c028887710f22b0c54989d129c61c84bfe815d158e049c9328ad72dd64f4c3aa970311ba2b2c36380912a422b3cbab8acc824b0164573405180a2014c0ef812500fe0fcc3aa81873046609c3639631030a2b6a092c05103be1e2c00983eb0371039618383eb05a2608c00985ef01ca05349eb81219b2206ea072d6db0d0a071435e8b152d4a183c857405180a60144092963115b501461f58053002603942d084e52b6e5c0c3638cf100a20ecc09080131e76553c81241218d32368a072c1df2b6e5c0c009878b07d6608c0cd405383be1e2c009802907d6014cc1181c3028a15d42d0967f23e60c1c07297030d8e079c1da821102621c8442289eb14461e44b1387430d32048451385ef17a25cda0f3ca1b16b230dc9a982c526e907163428d78828b004c0ef81c30f1600a41f58145024207141da8a1b16b24d4c9ba9535053107160f396270e4217a4621414580261e2c01483eb304605140e287c0842322d499e931116b1079ec11878b028a071409081e7024e589c38a8555084a1c84a9a851d2e39079e2ef933d29d5071646787550c02608c2f781e7186a59e40e2924308821834c568d7f242507162f79703186a59e49288e850dbd070e029878b00520fac0ef80130373068cb3f830703724f5c6c881bb0bde54ac36095791f0d06eeaa2896283730fac3c581a30aee0b442d080130f82061cb81814d0d825b6c34285ef04aa1af42a4966e83470facc118013028a1f040c39703029a4f5c039930d1b22155465e86d483431b8434b41398c764752039d3d72285014e00981df0342237402985a10cfa55bc89083b5143601cc61b40538f1600a41f598230026077c0d088dd119e192c0a295b7030e04e409086a3209e448c86d83b50476286c0298b5882735c0c1f598230a62004c2f7885b052a33c41c3838d060e0d44b9391e7027106860ef83b70f1600a41f585df002656dc0c3970303421394678952b071a065c0dd81b90172049ca6a8f3b2cde08320d0c0292e060facc1180130337192c0a2814d935a40920a2c6c10bde233c3f097512a625d84a97952d0c4646dc0d6868b072104e63aa8601127904be0148ac7152604a6a3789d082432d8c61c8d731449039607290b316d903960cc90f718862f6451740cb82925c12038c2d915cd01864e88aab15ad01465618aad15be0b9c227401b8fce1dbc5744013802607743df806100363934038805103ba006ca0d8b9c80a30144038c01303be07743df80610036350c547946f17990146030801b03be014496c940514bd018603880130f7e1df4030877907d60bf42a19229251e) (ReplayFast.packedGroup 6 0x584405991e12d42309430693cd26e617c4270843f0d32048449c81a1000e0b8c0db81bb038a147c57e8e8f15960f1c13d41c5800e2a9456983d104f506ee7b291590cd62b2a0dbd1950346147c37f41a3800e2bf41c98ade8343015c7b281a104f6049456e8815192d06860cd851f1a1e0f745d1419b9a2e0f745d54175811a1ea429885a30c5a0144030846102ea1ddc2f886010336050c0138e192c2212ac2eb80b3033e30949a080510a62168c316808d08c21ea403081750336050c01396110c021ddc2f884ab0bae02cc3d2819f8e621cac3cf832b0c45066e04685a300a205d42f897e527ed05d602885310b4618b423095c90eee01842f887a909fe13ec7839589015a4be471d93f70e561e7cbc3862304ca1a5a0b3ca3b07fa47ec8da408d8a62168c3aa860102e24804523808c82bb478497c408d811a14c42d1862d00c2119400a86010eaa27043d487770be206c477c815d095e34cc29885a30c5a018423280150c021ddc3aa89c103623be42f8815d095e1cac61292070f49057630087550b4614c40308171240227049b9861b06260d6a046c75502e2580c2f886010b4614c469e83f906ba226c5a8821d0119055e2f896cc829b263c004888e828f245c003887c826f238c0038872824b0ec41cd83a715f504862f8879f0d72111c61240e581a6129c39d40c39692001c54840618eae1854309805102e2168c9b9853100c224e4061835d06b603949da94c10b160a54231812106f63f9a090c6190c2e168c2f8853129aa40942fc8c250aa21e740a192d081cb1d5c0b885310b46030c1ad835d0e0a039446e8093049503966d88deb1c220dec92440c38eae497410f855f1c2a2372030c0131bb6014429885a302e21d5c2c5846300c2186430b861301860ab415280a9004e34f4abf40cf95660e4c55840cb873a3012061c5310b4605c492e94c126e617c4490809304a5024604490ff220e1ba4884408981121bcc376910c8113108c880407fa0461bc437b917c80e31bbc37c917a80c31ae4009805102e2168c2f8853100e20a7c3cf8c2500c25b82038c79f0d72004c0b885a30be214c497c8c250b5a01866ed93b480b3362479340518be205c4028405384e63cf429d8f6280730a2c13f8ff30a764232012c02500a601c403081dd00721054c11802f03be1efc009837701124af41d883a100b202446528ba100fe4dd416e82c9059e0b548349095043e3c546ff9385263502461d083b107d217845b886cf05ba1cd4a12933f0b6e2e5490492b1024e2e5c06281b681131b741d092cb17424d4c02c407fb0564bba038c039004a1efc0ee822c80c3004c0ee8061152600e456380250f7e2b5c8e181df13a101860ee8013004a1efc01c81e900c22db49a981df145d01860ee802500261efc01c81e928362d749a981df143d014e0ee8053004a1efc0ef803900fd014e20a805280b327c4c0c8a6280a700940ef802f0be21efc01c801300a6237403880591baa477448d81670682049c93a4053804a077c01785f10f7e00e4009808900c21cd40b388e10122030c0298f4a80c317c46be809123b6014c7a5810b01a661bc135867d0d2245841d883a100c1014e2f885310f36492402940918be214c4a6a90251c22034c3cf879b0996464c3f940898be202246be809120d6030c27990248187476c054924903621a4c6f58ef881233d2ca6a879f23de5a62044c5f10a62059cb478b4f024e022405c8f4b0f625352044c5e11ca606dc0ce8b9720c22d1a038c15713d5016602c8c6280c3329402c8be480a736c4bff402583ba077c012803900522c1c0098aa706ea2cfc1f98b0712060f7412c82dd038a422a01cc0392e06004c01287bf120652c41f5805300c2077c0d185770b4259fc07286c1029a4f5c09089ab1f0d018601c801329621efc012806080a700e400994b10f7e0094029806183be067a029c02500721efc00994b104fa033cb8181dd07d6014c8ef8f530a9e0484678823880a71efc06780131206079c0dd8a3f05ce49d4336814721b100e61f580130f821df4029803905fa4a3c6d988231f9e34e41bb931b23464464015871502b900e63e083eb03be1df40ee801300724f5c03885f1229e0224c0785570b421c540fd80610ff228bca3c8a2280e3077c0ee802f00560244a1c807081232734c0c89e681134f5c3be85f1229e603cb3f855701821e7c7f28f3a8073014c3e083eb03be1df40ee8013080e5a5406180390be20ddc0fd80890196024419080c106110246125981704aa199444c85f12d2a5dbc3be8715233616a4131809107164864b9581270b3250dc3ae8747145d0246a4a877d060e0d4c1c1802701223be4ad98df08197092c10f8255113217c4bb7877d070e0e3418383530ba6032c3d2952d0b425b6a065c79f233616a404881a0811317c4bb7877d0112025c08681070a92486441c838b071a1e7c06094950e764fda061c0530f82077c0ee80cb018600bc03840c3ad2a0fac0ef976f002608441bb9495024a092c12a821f018504963be8089020e48646ec40cb80a61f041f581df042e092c12a821f0cca030c017802b02a6531441c871528fe05d2061c3eb03be1df400985f10422525412d8d65018259fa029c3eb0f82004c02980c303be4a1494793cf1046066ca4387331042083a061c05307d61f040099555037a))) (q (ReplayFast.packedGroup 6 0x154438a812702ea05a49c7894e82eb00840a585f1083e04b4612871502ba002403587bf315e236a096c15d001201ac012814b0042107c0ba8127229a1c5409688c3277620fa096c12d0296008420f8175024e453439a806b02ba009493f884d2a12243a096c14b0042107c0ba8127229a1cd438a89bb02ba002403580250f7e236c126812c82eb00840a589bb00d6057401287bf02ea05a44d3894f297221b20bac15d001201ac01288c32a0620fa0b4c06b02ba009400980310296072420f8e5324fe02e40628b7912690576010814b00d6107c0ae896502d24dcc39a893710d245342c69285024e26da0b4c14b00d61efc009803112460ec40f2415d829601ac0ae88d500421efc4e580130062470c1d0886926e607920aec021029617c403587bf13961d1c364932b12c901ae035815d000e2334004899082bb05a4010814b0be205720b4c021029617c40358871039217fc20f85330842168c612816d0e2a162c3a2817a80d705a40ba8007078601ac4bd866b00421ea447f417baaca26420aec9bb02ba225cbed899082eb5dac449416982ea224c1718175112658ac0b44175800e0712035c02100d607220a5c7c9002600c430e860f02ea052c3618f868297008430e860f029505d601081c9083e187430795630bde1af4742414b8bde052a010c17b0f92004c30e860f02f61af4010826902ea04fa0bdc1bb000e06dc0bd81c3119a0716c0c8996838706ec0bd8013006200bc31281c90c3a185c30785230a4a26bc35f95630cee557c35380c51f4106ee0db817b115a21c445281bb004a49fc44241bb9126626c3639029020a2faa0dbd01d02f705ec3df81b71116446c44941b7836e1efc0bd81c911264bdc44280f9265d06de0bd87bf11265dac438419f85c64cfa0bdc7bf000e1ddc0db897d0be6001c0e485ff1322002446692a3033e23b40bd41b7800e26344c88009119a067c0bd8007001223340cc851d0b2614cc21089a911da25ec4a984270cd65eb20cfc007132200241e188cc82f74bcc4984175821603f46624169932e001c456415d90b2001c41e414b8d7a602209fcf3b02430aa4018405d853e4f8a02bc2ab027e00c6018812100ae240c0ae805d187e35cc0dd8a2a80af057400380570f7e00c464187472fba0486018814b16d100c602e815d000e015c004802f004a00c45ad8b590e9605a42f8812116da3b345ae877d0da61c5496f8b610b424ac48a792b32c6a0c820b4c15d000e015c012800916b6377c481403182ba001c02b8025005e01740b48c312a1228742d1817512064c441da933d024e5d8c6259521006231220bac00700ae1efcc0c8c5482d34bcc0ae405d82ea057402e8c51033e052e0ae800728cd017602e815d001205a40bd8903029627ac9dd95031d261c54093800700ae00bc004982d2a4216845b186a306dd05ee0038057005e00242f892f313d63a4c9a385a1305905a60ae805d0012001c02b8175143a2d6c0a587bf155631520a5c0070296015a02ec17502ba001c02b805d18a200240178b5b26e6052e0b489028243001c3df805680bb01740ae800700ae0d8404181db28ba2da2041c02926e600ba02ec15d000e015c02e890326e600bc3df8c83000e015c01781db272e2da202ec15d036e04840e1814b0b46020c0bd87150da6020c46e815d000e015c0a581c500ba44420e2c00700ae076c0e241c38f16001c02b822718bd020e0ae800700ae1e2c0ed8083038607165b493971905070e3c5800700ae05a41b841b782ba001c02b8539005e076c0cfd2f316d105d60ae800700ae00940db815d000e015c01281c31456067c0ba8c5f2386320c1f987bf12060e94a4983dd0d360acc85141c382ba06ee00381df00ad06de0ee8b68833f0574003805702ea067c1f881791ff1067e0ba815d000e015c0128b6918be001c02b954d25b2320c1f981c282eb05740038057004a001c02b94b10f0e2da4c0c8c8282bb05d40cf805702ba0f44549415d833e015c0ba815d07962b120aec19f00ae05d443b815d033e015c55b8174833f51a40ba946b004a2b4a0bac17503be2b4c4e880250b362b1429793351d2638cc03788dd0cca529a0bad29700ad023e047821882bb0f4c5eb8ad6824300ac02b800715a101c6038807e819f0a34065c2772131023623e84890b15018635381a080a3014402cc75502e2580a028c7bf00c24dcc2f885310b4618b43aa860102e20234b29812107f20ff43dd805102ba618497c85512df654843cf91c12bc211e44908b5122c205d402c922d019e001c065415d8a62168c316808d0be21ea40308051016604843dd80ad2c22067c61284790eaa05c4b2995e1021d014609087bb07f21d540b8808d2ca64ce42d187a900c21ddc3df80510be214c431686011df21a540ae92272c22129c05884ad033e188c612871308f20d3c0ba88d1059a42720bac1750342144469f8b2e8343355c0038b2882eb145c2da851d02cf001c592415d80c217c40b885a302861544af0819482431d54300808d2e1605c4b2987a900c21ddc02885f10a62609c67b8755011a05c4b298777304e01849b985f10c021b7c0fb9268811b168c3d480610eee1efc02893730be214c4316860102e2359404684612b92059c0ba86c70f7613d427c85d724d20484091815c8243180429887770be2175c9b9814330c2) (q (ReplayFast.packedGroup 6 0xc22edd68d0061099e13782668bb309bcba8437586ea00c22e3c26f1a7116de1378e548b6b09bc75045b384de492a2d8c26f0fc116be13789388b5b09bc960435986b200c21a2c345006116a6b51803086ab0d54018435386a600c21a8c3510061169e1378c8e8b3f2e2c018418b84de062a2cac26f2f5115b613794068acb09bc835456184de3cfa2afc26f213d156e13790088aaf09bc3c0455584de3f922a8c26f1d01153ebc380308a97382c018454984de453a2a2c26f19d1150e1378e408a7f09bcbff453384de4ab2297c26f1da114a613796988a4309bcc0e44ff84de2d0227dc26f28ad13e613793d689eb4dc401844f384de59d2277c26f290913ae1378bdc898709bc34944bf84de60aa25dc26f292912de137980e896309bc47344ad84de5332254c26f28151286bd88030893709bcb30448184de5a9223dc26f105511de137923488eb09bc30f42e585ca00c2232c26f2c2d118e137960c88bb09bc72d444f84de3b0a223c26f2a991106137941e887709bc8eb443984de533a21ac26f17ad109e13792c2884709bc418442184de494a20fc26f24bd107613791de883709bc8ed441984de209a20bc26f23e1103613786c4881709bc8de427b84f600c2204c6af00610a86150803083ff07fc0184207840e00c2109c26f04250a6e14d8030853f0a7c018429d853a00c2130c26100611006137919483fb07f4018420f84de083a132c26f04c90fce13786c281bf09bc06f426b84de09aa156c2ad00610fc635a8030840308040184209841200c2151c2a300610fbe13786bc81a3034401840d781ae00c212fc25f00610fa6765803087cf1ae401843e58656386206dc0db00610f8e7c58f751e9a0a34abd8f9887c30cc41978038841b004c0188555041909e6724827904e609c470d42799cba09e470943dbac0235ec13b85eb22a90f3e4cf8072878f0a347d041b5802600c40da86451d421e7c7c343b987723dbc1398f5a87730a2c13f90848417082c14582731dc109061208391851609fc84342419ee209cc7ae420b9dc609fc78441bd851613ba0dac01323be06d4320820f0096453400687db006200ac0c58038836b004c018820b1d42182c304860d072247fc3df81bd048206d46068abd07420e7e1d480cf224506d60098ea10c1647fc0838025002600c476180b923be07740858565092a00bc98e81271ca606d45a5839e8483004c1058ea10c161824306839123fe3b0c0838240875f0a048454241802600c4120866d073f0ebc1cf9106875f09cc14690c2872307ac3be91a300f655e420a952a84174dec0de801323be00c420a820b0efa4c6cad1820d80a600aa105c01327f204fa0dec013037a553c10586db027d082e009820b001e0034106860d0c1606f49bd877d075e0c441f595dc80a70e44029828b051a3e6c7d2853b1e850ebe3be8013255500e66e080392c022ccc13a8ff50a764292029cfff052e2f8201cc03900a62f821d4d0db210e0a048684083a42a020c0c487e8873f0a048484391ac022ccc147901522aa14ec8b34389a2b6415c14490e4825f004c0188389209e04bc14690328713004c0188389025e0a1486d412f802604bc0184389802600c4149812e86f31a4413440218042171a1bbc02112390c2e010830a81ab008406a407b804201ea0afc02102bd0dd60108d6e86e700841d7437180422f121b7c02117a50d9e0108bc886b3008445c434580420d12191c02106450d560108d2086a70084722435180421ac21a7c0210fb90d360108bd086930084841433380423bc2196c0212a250cae0108474863700849a4430f80425bca0b9c02102e50c260108d8a85f300846c742f380424462042c02101090bbe01089b885db0084a1742e78042130a172c0212c1d0b6e010921285b30084a1d42cf80425622166c02124310b160109480857f0084a3042ab80424e12154c02126610a9601092fe853300844ae4295804246d2141c021237109f6010919684f700848c842698042188a013c021004d098e16e90e884b709cc850424da4463c4a116c2731de5089e88390e7052e3dea112caf50742337210fd041206905161db8144843b004c0dc8030842f434486f8327206508462c38577275107ee00986be83ef2e940038a9e83db00842c1857d00c648648e5802683d35f246a685151abd079e8ce932f2b1d0796732939d1bed070e2f795310aad05ee0098ed0828f42449208f6680b300fcbde401982f600640e1891700b2215444780092a12232a02cc01902f6070c2cc891703d607c41908715271e016400c817b038662bc4ca405980b224ba00fc00710dd006600c8007206e22aa00cc01906c2001c0bd8147003e21bc1e381e4803f0e4c00381c925d2220a00cc00702f607bc0118011003e07c400c8889138621bc1e68ab500b20f0a0f2c00702f6051c8cc888883931d540f681f107fa05e41af41c5800e220a0e1c17b1aa906ee0f781eb2d26535401841b7854a4094018417b802600c40f781eb204d05d6a44803082d318242d8415d804207bca39414b88c203dcb02412d83be32bc0038ae280d7004c01881e507423282010c021029617c403587bf025a22944568025110a057443886c90f56222a0aec12d00d6052c4528025110a1efc93f88ac825b00840a585f100d61efc20f815d0b32009409685a3184a) (ReplayFast.packedGroup 6 0x3e443778f948f0f3dac3778f668597004c2b281fb0f0e1e0427d8f5905963dfa3c3c61d0e923dd23bfc0130aca1e0427d833d0efe06d412282dd15151e06320877f83f6159435747719b6e0a146d741fb8d1615940fd864101df004c3b880ef05220a2c81947719ee23e0c1428f488edf4394148903a831700340c5475fa14e35c487247438d5e004caa2804f00961cf601c802a88ef048c08d833a88eb004c2b28db908ee11d42ab86af0c8209a4344833d23ee3be429b802b18de4d8401c464d859a02b4167864d036116b63af8eaf1d5a47da2b6d11d213609cc869456580260cf43b58641297e155c27d87bf0f3e1584155831f08ee011c06f80a7015615b4abc81df0aca042c0ee84150a0a60d439e8025062a0cec2d687431df11cf600988f10e7a3b1c76285a68ed7488c397422d8d3e0a141168ef48ebf1d7c8fb8e6b04e639423afce4904e639a230fc49b0c3d1d5e90a94770a3e0f6203fc69b0026105403f4749851609cc7b04743a996398c7538e9b1b691cf61e098351c99169e39391f70b4e0c7c3cd92308e6f1c7c85b472fa04e004a394c1df004a2dec51e8cd3280a2b8a393c7a309b20cf2391ca8113f91c860358ae28e371ef456484be8a2b11bc28a912e8e270cbcb50434989761b3c1a4467f8afa15e429b867e8e131e6c2d3420f8c82012c107470589760e0436e43d99a4e33d41ec8bb88dfb3d747b882731f051b7e1398f7a8dbb12ec25f920d04c91b6e2ec96da8dab101c56e46d3947e0edc4e946cf83160034c0f4113afbe044a364c50f275d1b16345831e880f001c203976b1529101e003840725ee2b62203c007080e40dc5734407830e50fc203932f1ebe42e2203c40722360c8a361c3c508211b060ff80268d7f040499745198b2e1462312c60b0c4903061c280c0861b0c5c18646bd90522eb235cc3430fa11ad6abf81b6886b072421a46b180765cc21bcc1ef06f1052e03e814a8d5f535415144f189e200621bac3f106e90d16bb783448a8b14dc2a246abae0231bc9ae82ad9e960ab2351c0d105511a866a4800716351a7e9368ef48d3b392434e8273050239ba34ece5d04ee3ad234bc151067d1a4e06e8b028d072c840038d4e8cff01b40134293865e1202144c2891c26388c1468e1a85130a2414282931cdd0a2675a82891cb90ed658583b51a9d198e0ff82ac87a7101c1e883d3175d198633091008c9f198c33f864f1de919fe144828d1ded198e7908efd050a3cc2330c2932075193e1498f168c9b048c19d464b9f3a0a347bc463387ce137a302c00915650bd6400880505ea0bdc002860504b91886166838e8c3312ec2eb43798ca60de2092c12506460e841ca8adc8beb33ac0048aea8bdb148408745b58b6a436c86c86e721b916d689c86eb0dea44ea04dc4670135145623684691e4d13aea6f917e888f17fcb8f440189a24f0a0b3c51d0a2e059c20041e983d2001c04844018a3a145c6a943f3a3ee18fc1f943bd800e2ba20a1c143004d0eee00389e6869313e4271432395b6001c64b41f3877a001c1dd41e79a2e001c58241d18c820fba007c7c903a20d1c3dd8323069242e4200800903e6227c27581e70936003c22344eb83e6227c1a381d10f760c8c1a490b9080200248ce8447862642e4a238913223a426c88a812506d22b6a1a4c441088e13ac1df4323868e1eec0e88323088219342f987c886470d1c3dd81d10a2a0d2419185b50d0a04a40f986df0ca6197412945b583d60d1c3dd8323040614540b990b90f6e074420080090c560a548f98913075f16d41d790f304e642d21d7c28d075d16d68a590a304ee4382191c1d1068e1eec28a8349080207ac2f6862b027e46742da832302d117b620e83472172002432081290f3e1f6c10785f32a8a012c01c8b1130d62c0a1a4c1eb008205cc1a48107041e190409f458782e617d4013451581e218820e8c3470f761f240f9889f03a20f9c1a387770be6036c0f5812103ce18ca0e8c3e7068e0fec0ba87b703a113ae9979423233a161c1888867113d0f2e1e583d71a2d10061a381eb0a2a227c3e485f30eee1edc3dd85ed05ba100432580f501e213ac22081e70c8209f432e86610c3203fc327466188824724327c2c30c39192e2f983470c9619363488447164e150a325cfc121c20b2484445ed868e1ddc2f981eb07ce0fa40e881e70bda18ce30186e30d2a005400681a90bae15f414a41e79b7a18aa0e8c64501b60d1c0f5860303560efc1a2833123a2196c0f3853103a204142c5854709bd10061d290b909d6508c348857d0a850e9620097cd16250e661d28b3b16260e64582462b81fa04fa2f6c0db024114561a3852301f2128c433950f0b0e1ecc3dd81d70b8614521d2c0071a2e0e946b441f38946148ca8783470be61ddc0f9851583521862094c6410bd902460488b2f0a2a2c7a048c51f0a2e2c6a03fc1291ee901c604880710dea01fa312c613094a0b62311c2b32155188606981a92fed187e27c84da8c3b43847c5827521451866301950503d6009c1a6804f09b9185e1d08d408c1f5d841f943cfaa16332a137c26f079d182613791fe8bf709bc90745ed84de486a0dcc26f2a9d055e13781b88063055c01845eb9c1a00c2060c26f01810dde1bb803080e709bc039430b861600c22f4d4dd0061035606a80308bbf193c01840138026))))) (q (q (q (ReplayFast.packedGroup 6 0x114c149845030e186217bc57504dd0bd60598f0c85b70b6c1af42c39836001c55e4023a3ee0c7a008c1f10022008c34b42b38d0e1e22151c2a310120ab203cc02d00f25672157c91121a10a460f581ef036d09fe269833c84bb0e24330828d050a418a12bc76f1ef1090e3bc827a846f010466641b99fb23f4429d8faa82431df42614115861e1e1207fc6051835031e05480de816f0b0c143828b0522384a04fc6b500bf1a4434281b6807b027c01e841d0026017a01ec03d0f161f24009809f018e00f43c5804f0a6231bc0f585cb0a6e16f412e80b704a61214043802701522dac27040c7807a14c404f8c6f0af215bc122824320a21264266805f002613e4114857b08720ee46e6405fb10200f6063803d016e017c31840b7813e191c29a812104ba0de42b680b701fe39ba05bc28d0229017e04f84830a6231bc2e585bd07ce17aa01ec09f0a6231bc0f585cb0af215bc13f849900be095c1f3873b007a0a6c72482b31cb1017e04f853118de08dc2bc856f04fe12640f5853709ba031c04f86470a6a14c43a083350b9e31bc13f8c850b9a172c2de84e1177a0a74724838f016e017c0dc8dca816f37dc6db8e57036602da13fc531013e149c63741b980be1be46e440c7818e06e2114c57b0e922ef2063c531013e31bc0f58535018e4084090827f06a208a47244121813e107412e86731b35031e09082af05ea027c6d28d05013e1a7429b81210a6a0abc17a831309060bdc32980c71cb10bde0fe8edc85eb027c298804f18de173417e84f923fa004c1f4827f05f21f0a157c121300e0cbc0dc8e590a62027c02f82af089636ea157c09f090638ba13fc29b053a369212ec5311c921a74225827e837306e412bc531013e31bc11bc41d0af215bc29396c2837314c404f8c6f0b9a06e2114c65921890486298809f18de173409081b987d211d2090ce59013e14c463781210af604541468dbf099e1bdc7564121813e13e419d841d009e14c463785370af215bc22584cd04fe39246cd8673093202640a84115813e1074027853118de191c0f585350a6e15bc34e857b1b9a133c054802711d60de406340ff813e107434c804f0a6231bc32381eb0a6a14dc2b7869d0af636dc26780a91cd2009c47583790dd239ca05bc369160d027e233836303720fdc19a832f01fe07f405b809f00263a3472c8e951d4639f43c681151c920a6c6dd84b91ab2001c4ac41158026173c2e6825706d20e3c83a40b781fe06e41fb832f066a0c5c2e685bd0f161e9414e8e491d1a39647518e7d0e0e0da40f9880f101a201c17a82fb022a1d2c15882af0695027e07f809f0452392204fc1b907ee0cbc090834301fe082419a804b062e0d8c0f58257013e3a7415080b72042424a04fce771cba395c737870706d20a8417b8db70faa027c401825d0d021aea090c0ff046e392409082a11d3908de07f8229853a3a7205bc5790ade125c05b8490824307ac1b181b907ee0cd419780ff03fa08dc12b81210af215bc73f84972d0608a211bc7810b9a173c12b838f0a623a3472c8ea31d3239f47188369046e302c38f8c0e8f03095c090902121891dc62bd8dbf0e9337341468db68af715ec6cc8e5c8af70a2c14b8e6e81ff06e407f827f1c920fdc19a804b06c617342de957b0f4a14c429b87c903be054207fc3f7009607ac2bc856f0af61a74054874901fe042433f84970c3b0914227457b87ee083c0f5857b1cba18748108245102518762bc856f0c3a125a2bdc3f70af215bc2bd8fe3092d15ee1fb820f06c607ac2bc856f08ba408412284932af603fc724827305a739cc71582d31bb90ace2bc857b0afa15bc1598de487ef0fdc085874983d614dc2bc856f0926124422e84dd81020b921fbc3f703710ca60f2832900be37421fbce5900be36ea194c1e500be0ca21dccdbf0f1a3742194cdab0a76371205bc5cf0b9614dc0408103016e009a0dcc5790ade06e41248efe837306e40098328837315bc2bc84970c76412c0dc83630a6a14c413f8e490e7e55ec0298e8d01ba38941d38ae0865315bc2bc84970c7614d4298873f20963a341dc86d51d460ca46fe43b9a09615f48d881e10b9a14c42de83b90f4a13721dcd04b0afa46c4746829d1c920ee42e785cd0a6a14dc1c6838f07ee0c421dcc0070a6a14c429b831307720b2c656832302660da46fd43b9800e14c43ec8dfc837315e42b783b9002606e4277863b012e125a1dcd4bf0af215bc3a484970c7614c429a873f0b9a16f41dc47498af215bc124861d821212422b6ceb5103a39722b2ce4904ff09fc6df82731b6d09fe13f82751cb9137600380091ad232bc62b8d6288eb004c3e443638a4e0d8a1dcc7a50f910d8e2e585790b7a15bc26d84dd0926124422e82a08597101c51a42c38ee20a1a0fdc47b0025051e0a3827f04ea439a03fc07f002615940fd833d00261abc32082130f461e7c3a1407f80fe0cf4009422b86c60ee203fc0130aca07ec0dd86af0c82155c155807f0f3e10542b6878106760e1c3d187bf03be077423a811b036200547268025045501fe20a856503f60b2c009807f07220b74161407f802618743a4807e8f031abc009832f2d1e00ac63783e187c21aba3bfc77f1ed51b7e7b386df1f211dfe3bf8f7e85971054165477f84e63e52165c0130f0213ec0fd85650efe0b2c3c3c78704e6) (q (ReplayFast.packedGroup 6 0x122c33e430b9226001c00483cb0be90ade1fd836684db09b415292b8848f001c58f423d89764df2016c2b71faa43a4016842882bf113c14d402d805a0c2c83f90e9056e3f540af813f302e1eec15e914a82bf0adc7ea89ab0c4500b6874905b036e0ab420f815f22be08f415b8fd5020e042c798915b00aa00b20afc30b20fe06dc156841f01ae036c9dc981700be416c8748291056e3f541238f3100aa08ec085915b151207e48aa86392406330c15291ed2ca6057c5cd430b856e3f5415c90e8856f04148ad80fd1f2613ac8aa84b509be098c09f80af055a43a414886f1097e0b7417082e322ca457c60a8dbd056e194c112863b061e0c2a15bc0fd027e43a43e793b9056e452a275c0fd027e02bc156915b21d20a4402786470de212fc8b2915f0ca611043488dbd237e47e4185c0f7061513860038b1888530b048b2426384c6004a15bc2b720fd100e12c82dd211211ec874425b84b6459a12bc2572aa50fbe21c83ef0a7e1aba12bc257050a0a2c7a743f38152029c708827924610fbe3cf843924461cbc3e443e18a6a09e40f7868b04d101ce2f88ef91eae10140398e108767004c014861687530ec41d98b3a874707bc2808e1908c20572141c283070e06ac20141558b46545c184414fa40e5e7205ec14f017a05521c8c03309d50c560068314819b106c27c80cd09c602a4232438f8be60d221c6c34703c10cd615f93b8805b00b46ba4329a1ca1e4c87540758aea01d218dc63d060506b600e84bb0dba102c0d685d6862b1d6c66543038d160fba180c0dd066a2a8c1e68b10845f08ec1178f0485ff0c0c0134233846641da14cc6e721d60a5c1c7425ba1da0a3c7cb42518e561cc413442258d2247e2110c28b1dd107c614682971dc5056e847828121c9051e0ad8146814b029407a802683cb079437b88f283cb456437a90e482fb05f400940cf8752033c12d912282fb0edc1d18184828f5fac0a3910e82b75fac1468273218d051e140909682471e1c13a86ef051642b2046c1470dbd021e26c84d7254a15cc4334083811a048c0978083008e07c40538027002613842ea819700fe15ec14984d90fe6134c26b94bf0fb602e4015855f03be0cb40ad81dd03620df407e808702fa06e43919889246506e601781b903ca2a5ca458af883cb00ac2c792a68373279c4e6918513a905f601580130f7e04a4a6287bd0aea16143a2849302fa00bc0dc89db0b2227920dcd2a70e6e2bda0bec72331122bd49ec8b3a82b7048c17e81dd036102360418013025e01fc2bd829309b21fcc26b94bf0fb619040f8808d05fa0bfc924817d0056056c2d3417d80fe16041a6841523e502360418013025e01fc2bd829309b21fcc26b86410056488c0ad85a70c0202320adce49176a09cc0f2408d8106488c0418013025e01fc2bd829309b21fcc01587c10f36105403f808309ae004c09782930af619041c697490b4e38040ad94cb1d35021e043808d04e606e2046cfcb1f8614ec7d440879f6e3ef429d8fa68107004c09780830d9e023404387a3002604bc149808309c201fc356879b036a15ec32081f104060c14134817d044217ac015822506521002112c01309760942110c4c7099a481c77c803d085105f6009829300fe15c42bf85bb005605f426687f50ce65b0a0bece0102b60a2c6d68dd30a76371a0adcdf91cf214ec733408d802611ec041c013082a5584097807f0af6021c2b28db90d5a1e6c3df87a30c821d0c24d83e1099a481c091815b01060c04012829903523932041c12307c2004cab081f1062a18543878083039a0bc4372801b13f6002435c82248107004cab085651b7206c400a80ad010605f4087808d0eae1bf41c8875e82b7004c2b280870f3636e403f812f0af61e8c3a1849b07c2481c09184cd098e0a4c35681b50f7e190434c81f1060a0c6c16681af04d2056c75f8bdf0851056e11080130aca0dcc19686e104a6199433983f302b60b74381415b8a3e145c048852d133a266c6bb815b19dd0fce478877f048242b413a90ea87c3004c2f583e10055021e20a812f010e1f0400981d102521a1cc134087825e17340098605083a013c03f84cd09aa0cbc2bd81f103a204a42d88b6b0d0e36e46e0856507e6065c0918315059a06ac3e08ac90aea4ad43fa802b1d7e021c08780e10e3e1af4ba181c08c0b04bc03f85cd0bd60cbc009857b00562dac01c45eb8bde26122e6c07f025e004c2bd849b1782120427c873d0d9e004a2bdc4390e1a0cc43cf981109f2070a2b6c6af055a14fe345879f095112fe37986f921d10e16252860b0bae18942f78738825f04bc03f838509b203ba1c2c0130a7e1abc2b68385097d15b6097853f0d5e1a2c0098db1016e154229fc76b025d13862ea85c90b9e170c1c1853e89bb2b943529696871343d41c486f50dd645c21c4c38922dd133e13686e329c10fce90383f288eb0f140f343f7827603721dcc0510f8d0e3e3738f7e87131bbc8b94369962a16bc81e418586d2004c16e8b050f7e2c1c35297cb15fa436c03f847b0a4e409c86b81290a2e06121b4cb05161200949e38ae886c727640048a6c829305240ce8e3c82933b6454d41438292050a1afc5e50a3a07da1a8cb112f8a2c321a1c1df02a5039e99780e6866b0374579430f81ae198a17cc6f70de245941429064808b054c05484210bde) (ReplayFast.packedGroup 6 0x314014801d0e3903160098091014a10541d783d703090296009852f03b501ae00e8af70052342a00ec01302fa1a94131401b8196024400981b500d61064052840d30e60814101801b0a5e0314388801d02410316009931b0f4a00acab980528037029406287bf082a0244009813f075e02e40a3801b0742067489340a58122004c3df8415004a05143df8025014a004c29780ce814b029439040cf804a0244065801300d610643df81b5082a0814101832f0ef207740679817063239341c440cf836a0a4427280ce818b1efc0c280c51a86077c0ee8a5f280a2e72067c20d2ae61e94959877b03c61122062c1850122032c009806b083206d43df8025001200bc20698730be216bc959931b022e16343b392a719c251dc93d406b8122004c06780c50f7e04d400980cb00d606240738091005e054498d4189809606220edc01301223e1a062c0e70196004c0358439082a02441d780c5005e17c43d281518ef618247c340c58122004c20a83af01ce032c03584390522054413584c30c26186c03d957907c6076c06283a11a5905460488013082a01ac06581df02a1076e00982630d360a3c7c54151875e02a400e804b02a214c42f881f481cf032c035804b0f7e10540488013030a039c59e83df075e076c00e80a91b86077c0a885310be21b720edc091002610540c280e70f7e2cf41ef8265075d06261b4846481cf039c0c287bf2836009457c81dd28ba2aa2073c0250f7e006a035c7bf01960244052806b004a062400d8025002600bc2f881fb09f2039c2a4914d04c61684067984d0e2a1a9c066984b1965062603587bf0196105405280910026062401781db01ce07ee39a833a83b7004c131869b051e1bdc7c5810b228d062601281b50f7e06140c48ae715f2166495389e728ba076c5544189a8360612035c7bf00d6061497a8b3c80d7004c04880a50f7e01ac19d818904521e8420a813f03ea393430186dc83eb04fc6e186dc8313004c29781478f7e10540488013028b0ebc09ac1dd1c99032e048821c81671a9466840a581220c5c00c8013014a06dc15682891bd604bc80183210152182421083430986186c1c2810b0a9a28b2052c14504c60c5c00984f9026a084c256860d014a5a84189855b003a04fc0a380df07b612c401540a5862e04d4109860b095a3e1c304814701960aba048c0130166020c0c380a50121061e80183ef06410516009839b07620612059c1f50166024603f8091028a135c26c87c1002607443438129082a1ef417b84f2828b024400981d10d0e190418185d90252020c20a807f2ac207ec3e087bd09e615d42f7826f099a32343af83290df20232048c083028a02443208013060616c403f833b09f2070c39e409183ba004c0948641060607443438145041e08ac0488029082a5584726802900261054ab09827108102460098083082a55840fd875f0aca36e403f81dd030e481c0c493f50122025c3e0966d092506262c293290f7a0622115c0130aca36e4041807f080207740c341fb802605f41d9822b0309061e00984152ac261840568187304e21040148185045627ea0c3ce4d005200940c441458026074432083030252020c03f84ef04fe13640ee833b01fa5f8c0a283ad0b5905164fd817d07662cec28b8b3081671cbc04181f500fe004c34592490a5202cc2f784d109aa095c2998f51095200ac009833911fa40f437c81452c0102ce0098529016649246d880b70836020c2eb831b0b620ce40c382b283eb01fc00985f30f36029405192490a52106c05b8db1241902960ee81fb0f361e7c04184150f7e07d405280251c9907d603f85f30d66004cab084ef06763af403f81df061902963cf87bf00fe004c90a8189005e02945e0849a814b1efc90a8189005e07ec0da879f09e2020c03f869900260cec09382ed014a51dc1ec97cb04e607d20c4c18903090c362658fb301a6464a0f1c2c52d4d0446843828d214102f60678012814b004c16e90868147004405280bd010f020c0514011836e1acc052844f0f3e1e6c08886af09a6135c06c80d303c6021c9588495012a02040088026810f113c05281b70d661e7c3cd86af0be6021a0f1cb4f0a6e078c2d342e78a6e069c2d3408781a603642698b4f01fa09e443a85a703c60b9c0ec81cf03d2134c043801105e10b9e0d881e906e65f8c8f4976e824b35340048b0a822306dc3cd879f014a2d3c22786af04f204941f9923109e2078c1a682e70cfa5b6c196811085cf1e7c06c84f10f36078c26b92b105ce5d746ca41e3969e046c0f142e7969e02140a081e38a8a0cfa096c4a33005049635784d3036d029639780a50f8d039e1d08ca5194200940048c8724fe2dc205ed025089d02963df87770032113c2f986af036e0fcc13c84d30d5a1acc43a82a5014a039c3cf80bd080e2dcc1e180fd025902f606c84d70c0248c400c8125036202f41b981e306fa54f418841258a8a046c0f140e78d5e113c0db877707e6036405286ad0d6609e4300923101ce0fe4173838681cf06dc34c812530c2444c3cf81e308060c8a052c6af036e113c13c86010eee48c42698019034e0c341fe943f07961e7c0ec80d92456029417881e3113e039a186c1b721720f2c3cf830c825b04b4203851f0a2e6004653444f87ce036c02b4429980a001c55843cb8daa101c0048cae861f))) (q (ReplayFast.packedGroup 6 0x30e170807a8023004c06180112ed63a3a008c0c3000e0b8c06780f90022038a067c0c3019e001c073932f15fa068c98340e781860b8c00380e3a6962bb2067c0c3019e001c59182e325ee104457683c5150e2bf2067d0370187004c58581171d1e039c67198191aa2020c06180cf00a24cec6a59309194d033e009811707863a3a061c013022e3a3c58598191aa2020c3bb86011a1e0f74a4980e101da030c067854f0a460e8412c82672fc61eec85140cf80262c2c06781171d1e60646a880e719c61d540418d0f292603b4061946f14ca01446a59309194e1de41ee8c6d02c615ac2b1815901d2038c07087770c0206642f085f712f225d44bb8d470166227421580ff057e04b4bdb8112825b1a643d1827b0c92117c284849d0b72178c26087750ee61f5a089c59f26f61e946f485bd0b7e3864284810b021a15cc22885db055a37cc5ed40ff8c160fc410486b481cf004c585811725e63a3a067c013048e3532008c0130c06001c0618087163e03fc591801115fa06ac71c8435150e42e4b818783093a127c36a91bf16320b8c20980e702ea3be479640118026001c0618b1f01fe2c8c04380cf164228ec363977500f64c1c00986c70eee0d841fe8755000e22540bc80c3072a068c3bc81fd02d20d7416882e3078a085419a835505ae004458e836d06d6391c58c40ff800e24fc1e480e1265e2bf2067c0133101030e00986a080f701ec003812f002601ec067976b0185033e009807b05c64d2c06788610d8610a203dc013028a04d450582c3156603fc5a48137028e033c0a8842907ba524c63680e1182e15a42b58113183a1ddc0288c1926122f9c3bc808f18265c3cc2585190e2a305403d8523025905460098ab3026a282c0a380cf028a4cec5f39309183201443e4414780262acc07f92f31691051600980ff1692606460f4135802603fc5a4817f078504be81b8ac0824b439478b846b21c5045e009812481df004c3e240e780260ed41d58682819f004c557800717e9032e0098b0d00120682062c01308ea066a05ec16b02820652059c0132f3e147428f84e0810f004c0f4404580261f1a017c013008a15b4017841d010617cc3cf84bb09c5020e00987c8805f004c0178045827e1e7c3e4402f80261f2404184bb005e0114101879f01cd020e00987a10f9101fe036828d1f461bbc7d0406d844e0a647be40458026622a017c43909f200bc02285ef0691011621c84f9005e0e3c18a84ac805f04fc3cf85b103866032012c01303d607bc008401d87fe004e20a802500260072015cfa51f020a3412d401b85ba4322009c025008e004c0158ed51356488c05495791996182c2778107021603f4009802500360bcc665861b0c2607ac0ee840b03be00bc3df807b2636105438a8417298a01c4a7e8665032e06e4a5a875c805f009400d81eb0026102c20a9229004e1f0438d85890b0a01b41228070805702f400d80830195009620a81dd004a00ac043802e805700ac017c2ad0216004c14481b703ba0094054801b169e077c009812f261a1aa419b842109b6567c0d6975c8057077401280130e5e0c6c0978338804b105400d81df0026033c30087bf0f06045c062802515c628f466880b3005a4bf403f85b1005617bca9880ef0e5e01143f94025825e1cbc98686a90716065c012802f055a02e4893402f805e004c03f868b060610fc299966f2aea049c59b8255116a2d0a012c1df004a004c56c814513a50316009801b03be03143698025025e1cbc98686a9026a2b640a2cae509ba1d2c9ec92df00fe1a2c015884715bd04d6009802f076e324ca5c93470b4232e208bc1170035033e00d80cf022f077c009812f261a1aa40c3832120060ab40a9854d18e2109a088c0b90559033e00d81df0e5204bc9868111019e2a541538b7e819f077c0678a3113a64e5c52040cf819e2aac64a411199a62dec57193971921033e93f8ae7005e4d1c74985a129d9032e20a838680831b84038401d802601043df801d00360e1c5b58f8680831f0400e804103d6006c009877d0f7e06d4102820305e610541c3930d0d5253f491485cf0b920b3406781170b8e15443d280cb0c26205c3ac8110822f06bc21d40cf808206d410181eb0036007420a94fd059a06bc2e485cf0f7e1df491486a9261a0e1c17982050026171c2a8843b0f4a4c6c309802f0eb2044447880cb8196033c8b241118746118428481ed0846016c49d825281cf138cc4f8c6a803b020c00e40cf8026032c875828f1f29032e00980c11efe0a347d140c1852e0a2c8864041818200ac0208013003a13e42408b6b03a21d6c01c40c181820072062c3a919a20edc57140c18082004c27c807f090216c40e140418036004c020841501061b3c1c34041836a006c009813f018206bc9bd83cf26f612b4020800b0b861df425b813f06fe0e0c2e487710a924134b3f85510c26314a060c13f00361df400984f9018a0fac1c580c12f32032a060c5f101821522065c0130056474402940c580361df400984f9082a0e2c20b91a30be200acbcc8052814b0a2c91c409183e23c82035c06b01221a3c7c74091852e192a035c02d22020a2c7ce402982220a0413990da8037024400d817b003b3e1c009401b803600a40128091082a004c1d781dd003a22fc6a040298036024403580130122029420a83af0036) (q (ReplayFast.packedGroup 6 0xc0400e803900960b3200ac00b020a0a1c35792d3178d002e14380650422002c36d801501c60d1a00ac6af0fea16bc0c2400b80ca0a1c3578211083a002c26384f9009e043c32085651b7206ec243867304d21ab416c82ab04fa1e7c0e682ef002a4a7400e870f2aba0a0a134c211050e0194357841d048a13fc1d042118106002c143827500220194007c6af0c8206ec3568db90aca043c108831f04d21e7c1fa8045054a4afc14991b1030a075400787bc863f0fd433986530caa10dc1b581d50f79002e14386af0c820cf40058687063d09d63af8125002e11ac0becee704ea3c2a005c0650b660a1c3af83ab00160044092817d08d6005e7c682752149002e00583ab00ca16cc143875f021e1abc32085651b7206ec18f868926fa1e8c2eb81cd0f3e005402580392f420fb406e851116590056326821280170eac08781bb0016005400b80f5010a06121d5c0650b660a1c357841d048a0e8616e83a080cb043c14386af0c8215946dc81bb071a013c27c806523d631bc03a85a1245e4a7419483ab24120b3c15480b100e50eae032833c8653170434382ab0c1d01961c682870d5e19042b28db909aa01942ea870880cb0a1c357808d0ebe019409486f906510196087838d050e1abc0bd81cd09f2013c0dd83ab00ca1e7c32643ab8d5e0e34129841c803b0b2400e9560850f17b41d583b109a213342938011050e2dac1d985c71d663aac2368da08767367c754846d1d610a1e1d88287076603bc34584d11b620e6a1d9c4d1016d0ec619e957b075f1e8c05b43ab8d160eac00885ed075b18d4293831e875718d434581bb08ce14840878533063e17cc26283ab008a180415286770ca6196417b847b10260e021d5c68b0a661e6c31a831f0be6397c72e8550875317cc09087a4874b01141d1c7770f490e3e78b838f21cd0e868379089058e43aa1cdc7050a850e66156863d07090dc615f850885870074161837084770ab48e386ae846318d436241e583ca1bdc1cc41e5873643920afc07b020e08c4016810b03ca08ec07e815f17e627ea1cdc6eb22b908ee03d810704750e6637490ea84631f6c1188da9166d08ee792904904764342063c0c7036d0e3e23690e2871b1254617801085bf0c9c16f438b8976136a05bc6af1b6202dc2e343878492123c0ca4385855a5a1c357438388b200421bfd37301050df69588010849f07f412743598a2a44ca123c247000e2a82183c17107f25dbc3aa98ad05a249a48f9830706b10d3e28780ed2eae5c4447b84e885b705fc19a41af8eaa5c0c1fc941305fa4a3c2e981af069e61e416d959b27710dce3aa83fd05e6003c1b981a9099e028c041437382f20ff40eb8dbd01fa1aba1b6c051010508a64ee800704510c2e1b086b48027004c185428380260a0a1a8c01306a10dae009838c86d3004c1e54073802601ca1afc01306bd052600981488597004c1654365802617d21b1c0130da9079e00981e683ef004c0fb435d80261792007c013001d059e00981668647004c191434380260e9219fc0130731068600981a080c3004c0304339802646ea19bc013175d0cd600983c2865b004c5d6431b80260f520eac01303a90c5e00987fe862b004c495431380261da2188c01312290c3600984ec85ef004c50942f3802628ea176c0130fb10b5e00991e88593004c72142c380263c020c0c01303010ad600984048567004c6ed42b18026260a157c01312fd0a9e009888e8533004c465428f8026263a140c013125d09fe0098d5284d7004c654426780263392132c0131aad098e0098b0e84b7004c6ae4259802632aa12bc01314d1091e0098ba6845b004c673422b8026357a114c01314cd08760098a6c841f004c522420d802629c2105c01315f508160098cd48407004c68841fb802629520fac01312a107b60098b1283d3004c57541e380262c320f0c01313b1077e0098b1683bb004c44841db802622320e8c013195d071e0098a9a8387004c5d541b980262e0a0dac0131725068e0098b72833f004c4f9419b802635aa0cbc0131a35062634f822d1dee09c47854187904a093c03d4185802607820bec20b1e2e3c2c15a8f3282f7004c27c8175080a481a0bac531007a1fd20a6c0130299056604a801082a308e403d4147892a00420a2c0131602001c68941398eaa05e49d140998132004209bc013077104d61e880ed0a2e071c9f79728825f0664bea81c0825b179c29c83f72b61045e34c813e81d307f412a40e380261f2408b80e3002603a400840e3802628ec008866b01c604bc04387f10eaa0ff40bc8361025a1b1c0828dbd0e0245a415890bc825f004c51d80110cd6038c1b086d70db204bc3aa83fd02f20d8407c812d83ae06a4267812c825f04e4b6d86b4825b3eec878812d1fa60b24854412d86ca424208bc11701c6004c1b08475252d045e08b80110eee147c33592df0e8a1ef43639724822f0f0494b40e3822e04b40718007002220cc57a4117822e038c008932f2e0619ac171810501f2021c3f890fe825b045c0718011025a1b1c0cf412d87f62b243a292de822f004c07180070022079c96f82e30e96154c57440e38026038c00981d906c6004408b80f9265e52e42fa41178026004408b90b9277220cc52385f4822f004c51d80e9906617d2073c01306c5038e57d800903cd033e36885130141) (ReplayFast.packedGroup 6 0xa4017846b244642f2017d223217500a6083800b04e60932011c107001609cc08584950022008c234846f24463c3a011c1070216488c788401b892a004400d802300723c72011c46908de3c6a00dc4950036004200ac015005602dc00b4015802e190400a8211002e002c00a80230a4e55ec1204023802e1e7c3cd8015007a19040dd802b046e125403a810f09360ad4014817b004500a615a81cd030a169494e864c802b00443358014803b072c0e7401ba1fe006c78f4015802e02340158015003a0d24005808d002e00ac15a80290516372c2e34029802e00ac73685c6803b005cabd808c803711ac87d40158c8207c400a40178052005c05980530056007409f8771012e002c0358105005e01fc05280c1052e39c4382801b071100be09f87710d2200bc022406b827e01c4220810e802f01ac015802900a60ab421c813f0ee2005c256904d008a542c017c2b30735005e01482ad08ba01ac01580530f3210e4017813f0ee20ad439a8c6f010a043c00b80b50bae07340c285a51d3d0216014813f055a01ac322872d06f20ad4015805308721dc40828045010a04944e3858911de0612042c2b50db9014e01482ad005e04fc3b8801123d6042402980b300560acc0228d61073501ae01481b9027d014e234846d00d60434048800a805f00a409f82ad005600bc3d291a30ba21ddc61d80cd313e0d1c3fa9373030900a6083800b0052014c085802b0716014c08580fd01a60ea404285550e5a19140518379020e0a4406c861d02424c6c015823d0e2a10940be80d901a619fc0d6852f0e0a0d340168c9d159202a417483d321a502a671296f10b56179c0ef92dd038d028e08580aa810b042c05f805301a60ea408580850992048c051986f079d0216015805302160e2a029c1070016042c0158053044e02a4090957901be10843d280a30c9e0124042846b002241341e74227836e011c06f810b00a601843cb8166844314dc3cf84770b4d04563ed94bf0ce604541624211812e16da0f8c0930b6d0796266979c839f07340e78294837b15f43d641b9805617ec3d2417d8fea1cd427c415b858a19cc29a82d88213056c08480a521c502ce11380a5078e3e42015c5f3005602cc0304091812207c4110410982b6029414b90fc81671e8c2f9802b0a1616fc0b3937d282e1104315406d8a1613ec282816680c30044059851b034100ae01580b90f463e1a015c5f300561e8c030810900a7014c10840618f4617cc015800b0216014e12e957900da0a3485f402b80a617c42f987a3055a1e84637802b02b60b747be80610d4e032c0fb81e307da14ec729415b9eee3e6c1468f8c80a7014c3d1800702b60974051810902fa0d8a0adc2e90be655e4085806d82b642fa029c5f305d2014c03087a31ef9014e02980070371014e00385f300a601b40c281f70322002c1d3839506c62bfc0de83cd15dd06f62f985c328261c5a0dcc1b90b1e014c09385f10be607640a9806d045252f4577948f30d62bfa0dcc5f100a6049c0dc8b110be601b41f641b9800e1d440048e531545014e2f885f300a60fb40dc8b1100db1a9c17496ef0e061b1c33287a300d906e62f880dc80a71e842f885f30f460ab46378052835f0bdc022417d874e05f20c4c5a50021057e12a818f00f5055e32b86530a0d04a654b80070371046e0f280071399031e08382ac81470ab405181070c9d02fe0db82ad0157107c03840a3810601bc00581b7055a02a4090931b0146004405f808508d602ac12e40bf818e3bbc94040a382ae06dc15680a902424c6c1448291056a028c02480df0a4e17cc94084c904ba0e0438a95df008a06bc20f830105f20bdc2c980890e8a1d72051c157036e0ab4054806f05120ad40518421017e02ac24a811b0e660de46158045024b0bdc3d087048237028c0db82ad015210841a040ab82160ab2051c527036e17cc1c54085ac0e0a34b03828520bd01ce19683b7038d01760de82d2807343e423690fe805b489c2c3400b801600b401c804909ae18fc225856101be017405380ab067a155c155807280cb125c0084039805a002c03281eb008e52fc32082b502160e34051861d0b4e029c01c81d905ce161c9138014807300b4005810b071a01940f580a3297e0ad402387270c82169c2ea8595014e174c30e80fd02be061418481290a0a00e4042811b2df100e60088087024a00e48ae4129856a19040f581290ca6062408d8193010a5aca032c00b00ca042c1c64065805a002c91180648147397475690210de23ae2032c02d0c6a020c00582791c22028c2d385b30ba6042c04180a310ea0194008937d02cf059c0d08511045708ac0038b2e84d3488c05141898f3e09f419d830522250196092818910ea0194235827120a908f62e282b50c3d0796073819e805b002c016817d03ca107c1cf4211805a439412e82772af2429a063c04923d6031a0bec10b0015048e6b08cca80cb429423590a680730aec83e4017888208f2005c00b1f0d00561b580e30309002e14386af001600e46e7803900220a1c00a808d071e005c236817c80730a1c00585270d5e190427d8015011a048c868401d8cda01ea00ac00b020a002c00a8045050e1abc18c8483091a149c19e87a304de36e41d6856523ee1e7c342847f003a247c85c81cf0026558200ec5650d5e06ec0c289a92c0a)))) (q (q (ReplayFast.packedGroup 6 0x6ac43082d1068901ae00380cb03ed00be99d8202804300bc010804500d6014c0ec8009000e4eec10e406b80d619b403d866500420114017806d03b2038c04b8083001e0fc4003814d08120a943d1879f0eee0024301821d00de1d4429885a129564acc9d88835009a0054b848f370d460a8a037c0e3012e020c00783f1000e053420482a500124c240e8824f042a01bc16b84730cba05dc526901a80df05843a592b900260d2a036c04501061ddc007806b0cda01ec33280070042038c017874b001201b404b81d9049e087410a816127761c549bd983907820d2a036c0830eee0024003836926121d442f887a50e2a4eec034406b8042001c0178e9300d307640734021805e4bcc01040538e2a01260418047801e17cc1f383a2804300bc003835d0042011c0cf8c7d277604cc38a89a506fa2a8a023c35d004200bc0248527008d0126017835d004201243a58599000e0a64049805301b6043c4d287630ec20044332881b0b4a4ec4475830d01f60f9c0724053801e014a024c04906b901762918527048e033c0084053800e01cc005402180420612024d33700f500861ae802f0042011e4d2801080871b4447c402186ba07dc003835f0bc2169404a8043048e1b444178901089a15640109175092d008621291ad0d9202e434c831700420ab2021c02f1d2200e63328c60805f00bc041800706720d942f08129005208b422c804304ce147416d8525041e169404a8e91092619942128021007203848d294170d8e127437d84bd0d32044201cc00706ca04a401c83388087001c19c8365025200a4116802f234e0384021402f808e04a40cc80110106003c00383390052165c16d822d041e153c133802f0ad631b40e082bd05aa5b2a023c00706c900ae332866b00560cd2021c0070073500c2b5855d26ea083c017c007005208b43b186650cd600ae74880108053145c368802a804b4dcc3bb800703ce00240da8149005200943de83c1309e4efc63680e1040a15ac0768145011e4b7c00840258052079c0038009036a00bc3bc8024805f079c017937301ba001c007877707d2080c0048149036a07d42f392f3069e08140a28171057e08241f8890b0f4a31ec008402f8d8e001c00481b503ea1ccc39682bf028a145c015c0ed025d00a60f38007001206d43aa8025a5e6081200bc00f055609ec3d24015802e0054332970c802b005c4b08021009e191cab991eb18de07ac011800f2f4200548fe8673048a0aac15987a508120a8414e827b021e009419982a50e1e00a4c148ef8805313f40149079213a0b1c89b4029801e102405884af0ba6498427e80f905860c6c86986f12255009602791eb0c8e31bc1599573004216840ba802523810056637804f0c8e55ccbd0801712c247ac2d081750046003c00a87a50542043c00781fd056a07acbdf806300560aa200bc1eb0c8e31bc027957323d616840108175004600a43cf8799005e48bc12880170b4212642bf91831b0601c434681a70309005e00b813e805f008c0148c5b04a631bc0f58647009e55cc8f5817508f200bc01c879f0cba094415986910d1a487409f80a7023e01a401340398f3e16d2017c79f008a1edc2da402983d6191c0279573004600a401787a50556197c1298150805f07ac0078409007100a6011804f18de47ac323957300425e841d282b3005e00a4022402f801e16840f5922f06ea0cbca97402998de47ac23c921d001e013c32395732f4207ac2d08021004600940c281fd065e074c03d837505ee197411c40218046013c0ba8c6f23d6191cab98021005e5e842d081eb032a3afc2c1816b004e00a409f879902a900be3cf97a080570b3c058802a8043063463791b3009e191cab991eb0b4205d40f5800f005e00843d284090566470401cc2a5008900be63791b3009e191cab991eb02ea4dcc49080450746003c20497f103d604dc0c685a105660114152970b2a5100ae1598ef88047008c04a8023281a17c478140298f320bd2011c023018e410c4da80290086003c1f895730046003c39a84f11b26482415a85310f36020417282a905ea1aba014c9b50086003c1f895732086008c3cf85a100de4acc093952f0642060c165402582325e82011c00f00460a748f5957d012e01ec33681011f99008eacb957d2269005e3488070802b1ddc022400f804600a401286af083a005422e80170cfa5ab423183ad001d00a60158017004602dc00b8d97004b009400b818b0051009600b8025005255ec00a845d0016091401186350056084c15a8521021e148c2e38c2900b900b602782cd029d00a600a802500461174120800a804b005c1d78023802e005431a8025297e0ad40f582210c3a011c011810701fa19dc32b855701a60d342c396050309009600b80290aae005c00a96db0047005c00a80230ce61f6c13484628047041c0858017002a18d40158023004a034c26b84cb0d5a0364615802f0fb652fc30e8115047a056c110802d036100be011802984d2005a011c017002a18d4017802900460ad4a5f82311c2100be01e83e0804703f400b80150b66469408586350056460c011951f008e08c4036887480531e6c00b40238056165200ac017002a042c08380230bf2135c22580490c7e20dc6f0857f08b615842d0802b06521652011c015020e002c085801b04e6125400880170046) (q (ReplayFast.packedGroup 6 0x34e1c18502819f0d640a340cd83de09b2065c00f010503160d582b68183003c1a9401380260b2205fc5dd0d9102e60078302816f003c31940b5814e1cea059c00f04f502c6007833c8157003c1f440a9801e1022053c00f07cd029600783f08147119c221409788ce112204ac4670889004624c801081231244008408f89260042046c4830021022e2428010810f10cc00840858a4e0042040c525002101fe045801080f311f40084075812e0042039c43d002101be33a801080db1224008406b81020042030c5a100210176133800715dd0166107800713a9015e101800715fd014e0fd800713ad00c61de8204805f3aec0da402b84ae001c4ef4025845a001c57840218776083200fd1a1032d005e0e282808017007c14c40098106001c0058009004a068c00b8021005e070c0da8dd5033e01445018336802f00bc00780070016002414c8017048e00843be8899005500be00580091546001c0058009004a068c09d8357038500960048025030900ae0188045057e5c0a012c083001600241bf8aa3000e070c01080250eaa163c0b885e1002e091c2ff800f00a6015c017802b00d6016448596fd0d6e004202cc0530042002400b800b048e17fc00381c30bc205c41bf8aa30b1e00943aa800f00ae00bc035890b02b100be0058007001200840128017048e1de4007933b06fe2a8c14c871323a25bf40238101021a00bc03540578a820d6c0fe831900f62f6c170866d1cd9014e010800b00120dfc55180070386005c12385a50022014c6f484770e2a218c02c40538b4a00442b780250eee003c005800906fe2a8c00381c300424cec00b824700a6003410381b11216310403540538b4a00442b7800b000e00240108025002e091c3bb8779001e0dfc55181c326760a64029824300ba06c4620806b10c6015c38a85bf0f4901760058007001200840128017048e1de4007837f15460a640e184ab00ae0166015806a80af1694008857312160824195837080a715cc0058009002e091c36c805301e646aa029c009000e002c14c8017048e00840138223029500ae007854e804b002c0048007066e008497a8747036a020c00791d906ed002e0108335000e009402c819b06da001c012875100164c240e8400b800e009402c819b051e0cd402980212676079c00585790a6a172c0158523020a09941b8889d01fe020a015c5cb0a6a15e428085031b7a0afc07e856504121aba005c007004a01640cd833500424cec3a8828f02e2014c2ff800b06860cfc2a78265005600bc08080fd0bd200540fe8315086e006a017c779267605c4017801101fe5bfc15f87150a7a015a015c025000e01640cd833500424cec005834300a60cfc2a782650eee1de401587510eaa0a3c0b885ff0a4a042c082801101fe5bfc15f871502261e8c12182a31a7607f40c983150cfa3ff2005c0250012001c02c819b066a008499d80c50eaa05c4029800b0a461494082831100ba1aac8a295c50ae61eec5dd400b80a60094003805903360cd4010933b02e2002c0178083004a001c02c819b066a008499d8053001e153c07f80610622110c8a8400b8bfe040407e800b010617a42a7801503fa10dc1c6405d8a46041422386ab06223f448ab82c121c501663d3804480af003c2cf8de907c900960418045001e014c2a78021066a014406e802b261200941ee930118d900be22c821911de16942928058804b003c0108007005e147401283232e061b1c38082e1060e01ea012c02126760092017c02f04d5014e0418045002e08ac003802105b6095c028825b00ae05141ee8c6d02ca06640b1856b0ad2163c29581710bc20abc15885fd00ba394caf691a9006a18bc029871902ce09fc25984b90b721dd4b8986670d961bea02ec58f024e23bc008808708a9015e00b80070042014412d933b26120962021c13901c500f62bc96b880130024010801704560114014c3fd02f229340714017802e145c004802900ba07dc36893d1089a010c008849f00ae008402287550c02001c14c818502e202542d289a9243a5f4c2de803d01ba020c2f19309084a068c24b933b2042027a02ec4e700ae227c0b48045002e00a40418009000e0084007877707ce036c940871500da067c09b80dd0e7e4894250842500f60174319406d8e2a0024003840f0ff2068a02bc06d002e00a400480450a2e1b440c28083000e00240109703036a003c02b805100220374050812d00f612840d1406d802e002402280290a2e1b440fb80432a02020c07593d1089a003c0088009004206140bf80511352025406e8da7007a389c215807905c239ca02bc00f0012149c2a580db22ba3e7c9b38425036657bc5514017808a01b40f38083000e0a3c27380210c021d543bb806f02f20dcc07183fd03b20bcc0738169113e005c1b48131073a015c06e81530e7e1b3202bc00f0a6217c4b4d921d0b421fb432d81a9034e46fc80d802705ca550402b401789ce008403782f3113e038c0bc80830eee1d54300800f000e0a3c00b80dd10320d5200bc02100de0ff40bc807301c2075c2e18007051e139c179889f02d2020c0ec80e7148e197400b8715262901ce003806f004201b41b995c704c901be03681e7033a001c0e180c52b7901b6041800f09ce008400380452e0605a444f806d03860cd499d80511fd60742036c3f902f2) (ReplayFast.packedGroup 6 0x2ee03580898cca02e40af406b8df21bcc035800121fa032c009866502bd01ae37c80010de643f40658013018d00ee336984080031be4379850b0076000404484411f92032420f8f7c800300ec37986f90c4e11a40008f7d053640fc28580890cca10940a3806b00ea01ec6f68232807711a431386f90dda02c414f80011efe02c414f86f90172189c23480011e8e00ec7b980830f160b5c3cf8f751f020c9c35881450175000625a8035085a47940004023804618fc06a410982120c94193879f200104263cf821e81ff1c9404840f58b321c043b186c70e8a06ba029c05315a900be029802e81b3014c06c401580a60052011c05300450256029809480bb014c02e40f180a60e62077c05302cd03b6029813a81d3014c1af40e380a607da058c0530161036e0298180810b014c04240d580a61aea04dc0530135033602981a0818b05640c240c19332008205ecf19045e08d205bc109021d02d61b080fe815b0d8411d400790c2001a055c0c5000d029e1b08148813f0d8404f40a38d7e001a04bd4fd000d023e71c8006811b2a1c003408b88a6001a043d0b9000d0216b84800680fb58240034079a676001a038d32f000d01b61b086e280cf0bf400340639dda3f0c2368fc680af094c9dc85b480a7014c042866b0106015c0658067014e07f40614057a1b2015c02980cb01b602141568063014e020a031c1fd20f5014e02980cb00ce004c031406780a6015c1564063816e020a029c0cb01b5013e0c48159011d011e32a8678805b1b44096400d808e02340458013030e004c023808d0116063c02380810026042c35793b9055a0214016879f0c7e02a40dd808d001a01ec074804501220a9417b9221064100360c280470102004c08586af27720ab4042802d0f461e6c31f80a9020a180c02289c7019a0a8c006853103c9011e009810b055a011c026800d0bbe18fc05186af020a5a0401685f10f3e011497c92b3030a15dc1fd9422809320e41a08090808f18fc076402d82160ab431f8384803b5304ab840138026020c05380148027004c00a80828027191c027801d012e011c1b580130a8e0122009c647009e007404b804706d607ac009874f0ea603040414013809e07f400e8047030a01ec01682b502ea014c061806302f2074c00990d280c705d45a8807104710076023818506d607f402781eb003a03d4078802700c6012200ec08501b6013c0ba81eb021e01b40358079003a01f4253806680fb07ac1b787b906cd01c60ba918680c75aac1988ee4808f011c0388158808f018c2e88071010e191c027811f03fa07ac02396ab0e1602f40ca816f01aa021461e80b50ca1011e023808280c7036c03880630c8e013c08f81fd02ea01f40b781952d5602ac041407d856a07ac05e8027094e175c0568085021d01c6323804f06fe025a031c5f30105010633790fe805b01040a6804f0c8e00b426680ef010900b606d802d021d010603181050082174c033c0e3010501060a681052062191c027811f01b60ad40ba81eb240e04fc130815d00820a94033406380e206ac0c2404183fa0ad4323817500c603dca63804080e301c407a818480e30ad40ba814d240e036c027813f02ba0754914402d82020ad40ba814d005a07f406d810d00fa481c187804f03d6053c0a8825f00e2009c3dd922882a31884bfb82fe829f0ad40ba9207009e191c03580ef812e4c6c041407d809e07ac0d582cd00fa0612016c10d01de07f415a830f03d605d4027814d005a17bc0a79207008103be2e980e301dd053e291929909464a7c166402d829a0ad4027864702ea07ac04b958b010a01ac166802d00823104077414d8efa1e0c077414b831206120a2c7fb10220f140f94131806a04c2004c0091d15050e0048d9c827700241a8413980120e4209ac0092521032600480c8826700243da40bb801202ea098c009243d04be00482a680030024000412d8012098a092c00913c5048e00481e8824300240f041178012077a08ac00903b903ee00481da81cf00240e340a7808a0454053800f01b6039c15682492269039e00c811501ce029c07181130c86129415284a70be6003c06d93ab027e0ab40878695009e03ec2a3811f23a2075435440fb8d2a17142e5806701f60efc0b98116823f06242d180968233439c885831d219d045608a8084822f174c2e285cb06f65e045644115808e1c54ba64047808e0112074c09901d10256637809501ae0ab2089c5bf28a104261b085e88173190405c829c81db133456a40df801207b204dc00903c50246004836280af029c04140539902026a018c3830102023a017c0910046004200fc2bf0a01001e04181e7000e147c029859b25c219ac9e98567296611c4093853b2f1e1a4a003c0df03ce0b8c00f8007028a145c36887010dfe199434c9134800f037c02b802f000e03b40188312820f03e40de403181be4bdc014803081db4a5c06f4057aed6037a00fc0df03ce007c017813501d9007e00f80df05c64bdc018805701c203fa00fc01f01bd03fe0bc850b0eaa0ff448f81d70d8e042c0d486ff099e045a02bc05701db02040a24057ab8e021402b40e7801e036c05b405381ce014a00fd037003d03ae1c180810a0d039e004820b03b25dac01740e58b46050cb7e40e3801e036c05a40df8012082a06ec3830121036600895fb011d))) (q (ReplayFast.packedGroup 6 0x1c00580010196007430586110c6a18ec156830b01a2035c05540078016001c0c2800301960d740078aa311ea218c0938715005216a407f400f810617c42d180030a361d92005c00b0002034c25585d301d60044087807f001d0046005800101a612ac2e980eb0196035c007c009008a0b5c1b381c925ee005a005c00905c6001c1ae800101d61b1c1c1804d0309000600480cb000e03e407980f705c6002c1c180e9030a013c07e8013055a1abc34c80010e05002e00780290012000c332851b05c6002c065859d030a0d7404995e70d324ddc09480e5012a61f4551400f8012000c28d82e32cbd001e00380290706020c00881bf030a0624027802f0c7203f40114007802200541c181bf0106001c0a5802e800f01d4041800f01ae01143bb8383037e17fc03781850312013c00380fd2ae614c49b980eb00321edc0aa858a802b000c00880cb01a206fc28d81850126035c07e8015003e08040098f27003a033a00fcb3902be007c31b801c803f06dc041937b0092044ca878505004e017c112811d0616025a00ac0930106032c15080a5003a057a008c1bf0376005415686af010600b427b8011007e0614049815f0496485c32c808b0165004600481bf002a00b41568083014a1abc2ff807b030a00a41c180c5029600440238431007e0f4405e8225003e162c0c68048805b0ab40878185032200fc024401d82ae55c200ac01d002a020a014c07b20f600b200ec1bf030a00741c1804e803b000c28d81bf030a0074014802d00f6024c0678f26805b000c004851b05d60102014c1bf030a18ec01481010126055c33d4029837e06140dd810f01e603dc83d80030012032c0df81ff03fa009c048816b032a168cbe283012c5e01f200ec003037606fc2ff804b019600a428d8185032206340c98f27021e03cc07b80270a6e04740a0802d04020074067402d812201ecb558387018619c408c4029837e052c01880dd020201d431d8023905a03aa00fc5790ed9006e17180098006007c004851b0046006c08b812f030a0ff40bc8029123e01c40de81d7233a1b1c2e981a911f204b4021806d0ae60284281807b021604348bc80cb0d821aba014c00301c203e4286812c803f000c06f81d901ce0024011801b022e020c0288e2501da19ac048851900f215a405392948013020c00180230036045c00780df0bba147400485770312052c03082f302420ff471286c7287202440468029025a127ca80890101c224640eb807b035207f403684f48013037c00d81170eee008c3aa860100120ff4a1f81790d8e007c09681070085007e001851d2a024f44070844d037a162a004c0030036045c011812f01ce0614028800902e205643008383010200c4316970701b201cc2e5801e8047020c01b81d90006048c06f802d0b3214742ee933500f6006c08b8777001e008c0968121277631f438a87a50be23894176853b012246b40fe8110805b000c34c800f004604b424f803901be14740918599266a01ec01a83c1005a571c3a686fb0dfe0ae43328e330066048201ac0030246037c2cc851d0bba4cd403d8699004604b424f84c1017e00d4097801b022e02a405282a50eee003c01c8037022a03ec3de86c70f464f44a7f88f90df615a422b80e1026202743328669037a1fac019808523c6086c090842f02560692011c0df006e048c097803b007a1b1c2cc8083001e4cd403d805300461a6409e807501020bc406b810e8047048c06f85990106015401d80390226140c011808080ab1c549c740538036045c3dd803d807200ec28485d1006e006c08b85d31fe200f428381230f72014c09094b90101014e01c80370036045c300816d0b16008c0c4404d8312000c28e8083292e00ba01dc0f9006d00e6001844d01be00ec096802d105d00de01b8123007204b401dc023070500e6a0a80e6806f037c0919337010601ec007802300720614019c18901320032011c8330245006e00d981901cd006e00d8068801b00440068064803705fc0c2801b00464bd4038402382fe06149e383648037000c07080f9072e04b2001c0030135001e0c480d88007006c81b80db019a0b8c9a5805d02f20ff417986c70006104407a86ff078a199434c80710146021c00380f900ad000e285800301de03e4a9180d280375dac0714009ad9204b2002c2e321fd000e28d851f01990006044866b00ea030c058829f01720004001903b000a0414058800d20723bd42368f471f5a04d43f587e30075001600180b90002043481d400381620a7c00180011ef200140868ee2800b02c4001829f00023de40068f7708da08fc0fc8055020a3ce2001c0b1053e02e434580010cca00cc002800921ca006c78e80230c7e375c11f800301aa1fec3fe878b10221f9403b80b700a607cc0268108801300140588009004718a4ad08138801302c4002800d013a002401181051f85002611f8008804702740018665016200140068023020a018a011c0b103f200260828eec800b02c414f80b9007e18a405c80b1000a085c0a14005800200147e0810321c90016000868b004601ac3148005021a3f12002c03301620a7c05c81ef020602bc882832705be00243fb8003000a201401b403f8f3e03c201bc05b006e3fec01f8027023a433438380ad05f501ae87c81031f85000637c800100d61a2c05d802321a9) (q (ReplayFast.packedGroup 4 0x3d4332866b0cda00bc03d807500121c5400682f70d8e000c0168024801b032c2ba85850019000e04180cb0022000400283c101ea19ac336807b00ea199400e80030dfe11340708699001a4dec2bb81d703090026004800b000200141e080f50cd600bc003956527761d142b3802505ee1b1c009400b800e00b419c40078022061400d80830eee50fc36383fd001e01ec00086ff0e021a64332866b005e01d40038057010d001e065809f000e07f4870800b0121003e041801100021ddc17081850cda4a6ca1f40018a16000407740098022007c08d8027002e00bc015800f0012006c00c83fd011e005400380e1016a43ba00cc01100b2006c0164017802204942cb801f023619ac9bb8059002e008417986c70051005e00880270045004600f8083006207641ae80330b2e19ac9bb8129026e2a8c0088019002e049c38a809100ce0cea019c1d906ba03a40c48159019600bc123801b0da21c0400e8665089a0032018c01b000e0012017c081000100260608008805b4d2c0044003aa02000a014c0090c0e000a013c1330005008e8038008803f5dac004401d905e000a00cc8630005005eb288002802b571c0014013a7a2000a008c8f50005003e24f800280170e4c0044007878a0022002c4110011000602280030012002c335851b000a) (ReplayFast.packedGroup 0 0x22801b000e000400580050782)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39058 : (runProg 6 (evenMask 217) (s39058,get4 s39058 0) p39058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h56 h60 h64 h72 h78 h80 h87 h88 h92 h94 h112 h120 h124 h128 h176
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u176 := posOk (f:=f) (i:=176) ((endpointIff z 47 (by decide)).mpr h176)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s39058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z7236 u88 88),(R u1 Z4 1)⟩,⟨Z922,Z4936,Z922,Z922⟩,⟨(R Z1622 u87 87),Z5361,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6200 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4140 u78 78),Z7552,(R u72 Z174 72)⟩,⟨Z1104,(R Z5037 u112 112),Z1104,Z1104⟩,⟨Z1874,(R Z5501 u112 112),Z1874,Z1874⟩,⟨Z2681,(R Z6498 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4348,(R Z7674 u88 88),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1284,(R Z5141 u78 78),Z1284,Z1284⟩,⟨Z2043,(R Z5688 u112 112),Z2043,Z2043⟩,⟨(R (R (R u56 Z2865 56) u64 64) u184 184),(R (R Z6796 u28 28) u92 92),(R (R (R u56 Z2865 56) u64 64) u184 184),(R (R (R u56 Z2865 56) u64 64) u184 184)⟩⟩,⟨⟨Z567,Z4562,Z567,Z567⟩,⟨Z1507,Z5247,Z1507,Z1507⟩,⟨(R u107 Z2236 107),Z5826,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R Z6980 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7405,(R u65 Z30 65)⟩,⟨Z972,Z4956,Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5391,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6330,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4168 u78 78),(R (R Z7593 u28 28) u92 92),(R u1 Z201 1)⟩,⟨Z1140,(R Z5066 u78 78),Z1140,Z1140⟩,⟨(R u45 Z1899 45),(R Z5603 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u56 Z2746 56),(R (R Z6560 u28 28) u92 92),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4448,(R (R (R Z7736 u28 28) u92 92) u94 94),(R u65 Z446 65)⟩,⟨Z1316,(R Z5163 u78 78),Z1316,Z1316⟩,⟨Z2076,Z5719,Z2076,Z2076⟩,⟨(R u60 Z2959 60),(R Z6825 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u45 Z633 45),Z4600,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1527,Z5267,Z1527,Z1527⟩,⟨(R u107 Z2270 107),(R Z5996 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 Z3196 128),Z7027,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R Z7432 u88 88),(R u65 Z64 65)⟩,⟨Z1008,Z4990,Z1008,Z1008⟩,⟨Z1775,Z5441,Z1775,Z1775⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z264,Z4206,Z7620,Z264⟩,⟨(R u23 Z1158 23),(R Z5087 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R Z1967 u166 166),Z5630,(R Z1967 u166 166),(R Z1967 u166 166)⟩,⟨(R Z2784 u120 120),Z6610,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z488,(R Z4494 u112 112),(R (R Z7764 u28 28) u92 92),Z488⟩,⟨(R (R Z1359 u92 92) u94 94),Z5193,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2178 u170 170),(R Z5745 u112 112),(R Z2178 u170 170),(R Z2178 u170 170)⟩,⟨Z2997,(R Z6908 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R (R Z746 u16 16) u143 143),(R Z4674 u112 112),(R (R Z746 u16 16) u143 143),(R (R Z746 u16 16) u143 143)⟩,⟨Z1572,Z5291,Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z6068 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R (R Z7109 u88 88) u94 94),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,Z7474,(R u65 Z118 65)⟩,⟨Z1077,Z5010,Z1077,Z1077⟩,⟨(R u107 Z1828 107),Z5462,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6461 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z4272,(R (R Z7652 u88 88) u94 94),Z300⟩,⟨(R u56 (R u23 Z1208 23) 56),(R Z5121 u78 78),(R u56 (R u23 Z1208 23) 56),(R u56 (R u23 Z1208 23) 56)⟩,⟨Z1993,Z5662,Z1993,Z1993⟩,⟨(R (R Z2837 u87 87) u120 120),Z6718,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),Z4531,(R Z7788 u94 94),(R u43 Z522 43)⟩,⟨Z1466,Z5213,Z1466,Z1466⟩,⟨(R u43 Z2217 43),Z5772,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),Z6963,(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3075 u28 28) 60) u64 64) u188 188)⟩⟩,⟨⟨(R (R u80 (R Z826 u78 78) 80) u112 112),(R Z4915 u78 78),(R (R u80 (R Z826 u78 78) 80) u112 112),(R (R u80 (R Z826 u78 78) 80) u112 112)⟩,⟨Z1588,Z5326,Z1588,Z1588⟩,⟨(R u45 Z2333 45),Z6126,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,Z7159,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3559,(R (R (R Z7248 u28 28) u92 92) u94 94),(R u1 Z18 1)⟩,⟨Z927,Z4941,Z927,Z927⟩,⟨Z1627,Z5366,Z1627,Z1627⟩,⟨(R u113 Z2506 113),Z6214,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z179 72),(R Z4146 u78 78),(R (R Z7569 u88 88) u94 94),(R u72 Z179 72)⟩,⟨Z1108,Z5045,Z1108,Z1108⟩,⟨Z1878,Z5588,Z1878,Z1878⟩,⟨(R u113 Z2713 113),Z6518,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4368,(R Z7679 u88 88),(R u72 Z392 72)⟩,⟨Z1293,(R Z5147 u78 78),Z1293,Z1293⟩,⟨Z2048,Z5697,Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R Z6806 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u140 140),Z4566,(R (R (R Z590 u16 16) u28 28) u140 140),(R (R (R Z590 u16 16) u28 28) u140 140)⟩,⟨(R Z1514 u94 94),Z5251,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2240 107),(R Z5838 u112 112),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3153,(R (R Z6999 u28 28) u92 92),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3771,(R Z7414 u94 94),(R u1 Z36 1)⟩,⟨Z986,Z4960,Z986,Z986⟩,⟨Z1746,(R Z5403 u112 112),Z1746,Z1746⟩,⟨(R u49 Z2526 49),Z6352,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4184 u78 78),(R Z7600 u94 94),(R u65 Z226 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5072 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u109 Z1930 109),Z5609,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2754,(R Z6574 u94 94),Z2754,Z2754⟩⟩,⟨⟨Z460,Z4468,(R (R Z7744 u28 28) u92 92),Z460⟩,⟨Z1326,(R (R Z5167 u78 78) u112 112),Z1326,Z1326⟩,⟨(R (R Z2096 u112 112) u120 120),Z5725,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2971,(R (R Z6843 u28 28) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z659 109),Z4624,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1531,Z5271,Z1531,Z1531⟩,⟨(R u45 Z2299 45),Z6032,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3232 u64 64) u191 191),(R Z7041 u88 88),(R (R Z3232 u64 64) u191 191),(R (R Z3232 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4073,(R (R (R Z7444 u28 28) u92 92) u94 94),(R u65 Z68 65)⟩,⟨Z1031,Z4994,Z1031,Z1031⟩,⟨Z1781,Z5445,Z1781,Z1781⟩,⟨Z2575,(R (R Z6410 u28 28) u92 92),Z2575,Z2575⟩⟩,⟨⟨(R Z269 u8 8),Z4212,Z7630,(R Z269 u8 8)⟩,⟨(R u23 Z1162 23),(R Z5092 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1976,Z5636,Z1976,Z1976⟩,⟨(R u56 Z2789 56),Z6638,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z500,Z4508,(R Z7771 u94 94),Z500⟩,⟨(R (R Z1384 u28 28) u155 155),Z5198,(R (R Z1384 u28 28) u155 155),(R (R Z1384 u28 28) u155 155)⟩,⟨Z2197,Z5754,Z2197,Z2197⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z6936 u28 28) u92 92),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z750 u143 143),(R Z4704 u112 112),(R Z750 u143 143),(R Z750 u143 143)⟩,⟨Z1576,Z5302,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z6078,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R Z7114 u88 88),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4104 u112 112),(R Z7489 u88 88),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),Z5014,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1849,Z5466,Z1849,Z1849⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6470 u88 88),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u23 Z317 23),Z4288,(R (R Z7656 u88 88) u94 94),(R u23 Z317 23)⟩,⟨(R u56 Z1216 56),(R Z5127 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2008,Z5666,Z2008,Z2008⟩,⟨(R u56 Z2843 56),Z6727,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z532 43),Z4546,Z7803,(R u43 Z532 43)⟩,⟨Z1471,(R Z5217 u112 112),Z1471,Z1471⟩,⟨(R u43 Z2223 43),(R Z5781 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3108 45),Z6967,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4921,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1592 23),Z5343,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 Z2337 45),Z6140,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3373,(R Z7190 u88 88),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R (R Z7253 u28 28) u92 92),(R u65 Z22 65)⟩,⟨Z933,Z4945,Z933,Z933⟩,⟨(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160),Z5372,(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1650 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2510 113),Z6300,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,(R Z4151 u78 78),(R Z7573 u88 88),Z183⟩,⟨Z1112,(R Z5057 u78 78),Z1112,Z1112⟩,⟨Z1884,(R Z5593 u112 112),Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z6538 u28 28) u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z4425,(R Z7685 u88 88),Z406⟩,⟨Z1304,(R Z5151 u78 78),Z1304,Z1304⟩,⟨(R u56 Z2052 56),Z5709,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2937 113),Z6812,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4572 u112 112),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1518,Z5257,Z1518,Z1518⟩,⟨(R u43 Z2244 43),(R Z5856 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3180 u64 64) u190 190),(R Z7004 u94 94),(R (R Z3180 u64 64) u190 190),(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,Z7421,(R u1 Z40 1)⟩,⟨Z992,Z4979,Z992,Z992⟩,⟨Z1756,Z5431,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z6362 u28 28) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4191,Z7606,(R u65 Z233 65)⟩,⟨(R u23 Z1150 23),(R Z5077 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1943,Z5615,Z1943,Z1943⟩,⟨Z2770,(R Z6582 u94 94),Z2770,Z2770⟩⟩,⟨⟨Z471,Z4476,(R (R Z7752 u28 28) u92 92),Z471⟩,⟨Z1342,(R Z5176 u78 78),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5731,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2989,(R Z6852 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z665 u78 78),Z4644,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1536,Z5278,Z1536,Z1536⟩,⟨(R u45 Z2308 45),Z6044,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3238 128),(R Z7086 u94 94),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨Z87,Z4080,(R (R Z7451 u28 28) u92 92),Z87⟩,⟨(R Z1039 u92 92),Z5000,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z1792 43),(R Z5449 u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4228,(R (R (R (R Z7643 u28 28) u88 88) u92 92) u94 94),(R u72 Z276 72)⟩,⟨(R u23 Z1166 23),(R Z5096 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1983,(R Z5645 u112 112),Z1983,Z1983⟩,⟨(R u56 (R u23 Z2797 23) 56),Z6660,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4514,(R Z7776 u94 94),(R Z507 u78 78)⟩,⟨Z1400,Z5202,Z1400,Z1400⟩,⟨Z2203,Z5760,Z2203,Z2203⟩,⟨(R u107 Z3041 107),Z6941,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4906 u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u23 Z1580 23),Z5314,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2325 109),Z6094,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,(R Z7138 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z149,(R Z4124 u78 78),(R Z7504 u88 88),Z149⟩,⟨Z1096,Z5020,Z1096,Z1096⟩,⟨(R Z1858 u164 164),Z5472,(R Z1858 u164 164),(R Z1858 u164 164)⟩,⟨(R u60 Z2648 60),(R Z6480 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u72 Z328 72),Z4326,(R Z7662 u88 88),(R u72 Z328 72)⟩,⟨Z1266,(R Z5131 u78 78),Z1266,Z1266⟩,⟨(R Z2021 u167 167),Z5674,(R Z2021 u167 167),(R Z2021 u167 167)⟩,⟨(R u56 Z2850 56),Z6779,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4551,Z7809,(R u107 Z548 107)⟩,⟨(R Z1488 u157 157),Z5236,(R Z1488 u157 157),(R Z1488 u157 157)⟩,⟨(R u107 Z2227 107),(R Z5791 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3121 45),(R (R (R Z6972 u28 28) u88 88) u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4926,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5351,Z1604,Z1604⟩,⟨(R u109 Z2361 109),Z6160,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3412,Z7200,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7399 u88 88),(R u65 Z26 65)⟩,⟨(R u23 Z953 23),Z4951,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5376,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R (R Z6312 u28 28) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z187,(R Z4160 u78 78),(R (R (R Z7588 u28 28) u92 92) u94 94),Z187⟩,⟨(R Z1119 u150 150),(R Z5062 u78 78),(R Z1119 u150 150),(R Z1119 u150 150)⟩,⟨Z1888,Z5599,Z1888,Z1888⟩,⟨Z2734,(R (R Z6550 u28 28) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4432,(R (R Z7695 u28 28) u92 92),(R u65 Z434 65)⟩,⟨Z1312,(R Z5157 u78 78),Z1312,Z1312⟩,⟨Z2060,Z5715,Z2060,Z2060⟩,⟨(R u60 Z2949 60),(R Z6821 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u45 Z622 45),Z4592,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1523,Z5261,Z1523,Z1523⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5974,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u128 Z3185 128),Z7012,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7427 u88 88),(R u1 Z44 1)⟩,⟨Z999,Z4983,Z999,Z999⟩,⟨Z1771,Z5435,Z1771,Z1771⟩,⟨(R u113 Z2551 113),Z6372,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z4202,Z7612,Z247⟩,⟨(R u23 Z1154 23),(R Z5081 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1962,Z5623,Z1962,Z1962⟩,⟨Z2780,(R Z6590 u94 94),Z2780,Z2780⟩⟩,⟨⟨Z477,Z4489,(R (R Z7759 u28 28) u92 92),Z477⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5182 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2155,Z5737,Z2155,Z2155⟩,⟨(R Z2993 u124 124),(R Z6889 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u142 142),Z4652,(R (R Z694 u16 16) u142 142),(R (R Z694 u16 16) u142 142)⟩,⟨Z1540,Z5284,Z1540,Z1540⟩,⟨(R (R u45 Z2312 45) u173 173),(R Z6056 u88 88),(R (R u45 Z2312 45) u173 173),(R (R u45 Z2312 45) u173 173)⟩,⟨(R u128 Z3244 128),Z7101,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R Z7456 u94 94),(R u1 Z91 1)⟩,⟨(R u23 Z1044 23),Z5004,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u107 Z1815 107),Z5455,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z6454 u28 28) u88 88) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4248,(R (R (R Z7647 u28 28) u88 88) u92 92),(R u72 Z286 72)⟩,⟨(R (R u23 Z1171 23) u151 151),(R Z5115 u78 78),(R (R u23 Z1171 23) u151 151),(R (R u23 Z1171 23) u151 151)⟩,⟨Z1989,Z5655,Z1989,Z1989⟩,⟨Z2830,Z6678,Z2830,Z2830⟩⟩,⟨⟨Z512,Z4520,(R Z7782 u94 94),Z512⟩,⟨(R Z1409 u92 92),Z5209,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2212 43),Z5766,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3047 u124 124),(R Z6959 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4911 u78 78),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1584,Z5319,Z1584,Z1584⟩,⟨Z2329,Z6116,Z2329,Z2329⟩,⟨Z3326,(R Z7143 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,(R Z4132 u78 78),(R (R Z7525 u28 28) u92 92),Z165⟩,⟨Z1100,Z5029,Z1100,Z1100⟩,⟨Z1864,Z5488,Z1864,Z1864⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6488 u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z335 72),Z4331,(R Z7667 u88 88),(R u72 Z335 72)⟩,⟨Z1278,(R Z5137 u78 78),Z1278,Z1278⟩,⟨Z2034,(R Z5682 u112 112),Z2034,Z2034⟩,⟨(R u56 Z2859 56),Z6785,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4555,Z7834,(R u107 Z557 107)⟩,⟨(R Z1492 u157 157),Z5241,(R Z1492 u157 157),(R Z1492 u157 157)⟩,⟨(R u107 Z2232 107),Z5817,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3137 109),(R Z6976 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z906,Z4930,Z906,Z906⟩,⟨Z1611,Z5355,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6188 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3491,(R (R Z7229 u88 88) u94 94),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R (R Z7238 u28 28) u92 92),(R u1 Z8 1)⟩,⟨Z923,Z4937,Z923,Z923⟩,⟨(R Z1623 u87 87),Z5362,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6202,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z175,(R Z4142 u78 78),Z7554,Z175⟩,⟨Z1105,Z5040,Z1105,Z1105⟩,⟨Z1875,(R Z5502 u112 112),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z6502,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u72 Z386 72),Z4362,(R Z7675 u88 88),(R u72 Z386 72)⟩,⟨Z1286,(R Z5142 u78 78),Z1286,Z1286⟩,⟨Z2044,Z5691,Z2044,Z2044⟩,⟨(R (R (R u56 Z2866 56) u64 64) u184 184),(R Z6797 u94 94),(R (R (R u56 Z2866 56) u64 64) u184 184),(R (R (R u56 Z2866 56) u64 64) u184 184)⟩⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z4563,(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,⟨Z1509,Z5248,Z1509,Z1509⟩,⟨(R u107 Z2237 107),Z5827,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3147 109),(R (R (R Z6992 u28 28) u92 92) u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,Z7406,(R u65 Z31 65)⟩,⟨Z982,Z4957,Z982,Z982⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5392 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),Z6334,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4170 u78 78) u112 112),(R Z7597 u94 94),(R u1 Z213 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5067 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u109 Z1918 109),Z5606,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u56 Z2748 56),(R (R Z6562 u28 28) u92 92),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4452 u112 112),(R (R (R Z7737 u28 28) u92 92) u94 94),(R u65 Z449 65)⟩,⟨Z1317,(R Z5164 u78 78),Z1317,Z1317⟩,⟨(R u72 Z2079 72),(R Z5720 u112 112),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u60 Z2960 60),(R Z6827 u88 88),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4604 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1528,Z5268,Z1528,Z1528⟩,⟨(R u107 Z2272 107),Z5998,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3198 128),Z7031,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R (R Z7434 u28 28) u92 92),(R u65 Z65 65)⟩,⟨Z1018,Z4991,Z1018,Z1018⟩,⟨Z1778,Z5442,Z1778,Z1778⟩,⟨(R u113 Z2556 113),Z6390,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z265,Z4208,Z7623,Z265⟩,⟨(R u23 Z1159 23),(R Z5089 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R Z1969 u166 166),Z5631,(R Z1969 u166 166),(R Z1969 u166 166)⟩,⟨Z2785,Z6616,Z2785,Z2785⟩⟩,⟨⟨Z489,(R Z4496 u112 112),(R (R Z7766 u28 28) u92 92),Z489⟩,⟨Z1360,Z5195,Z1360,Z1360⟩,⟨Z2193,(R Z5746 u112 112),Z2193,Z2193⟩,⟨(R Z2998 u124 124),Z6913,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z747 u16 16) u143 143),(R Z4676 u112 112),(R (R Z747 u16 16) u143 143),(R (R Z747 u16 16) u143 143)⟩,⟨Z1573,Z5292,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z6072,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R (R Z3312 u120 120) u124 124) 128),(R Z7111 u88 88),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4096,Z7475,(R u65 Z125 65)⟩,⟨Z1088,Z5011,Z1088,Z1088⟩,⟨(R u107 Z1830 107),Z5463,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6464 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u23 Z314 23),Z4274,(R (R Z7653 u88 88) u94 94),(R u23 Z314 23)⟩,⟨(R u56 (R u23 Z1210 23) 56),(R (R Z5122 u78 78) u112 112),(R u56 (R u23 Z1210 23) 56),(R u56 (R u23 Z1210 23) 56)⟩,⟨Z1994,Z5663,Z1994,Z1994⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z6719 u88 88),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z525 43),Z4532,(R Z7789 u94 94),(R u43 Z525 43)⟩,⟨Z1467,Z5214,Z1467,Z1467⟩,⟨(R u43 Z2218 43),(R Z5774 u112 112),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),Z6964,(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3077 u28 28) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4916 u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1589 23),Z5340,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2334 45),(R (R Z6130 u28 28) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3353,Z7160,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R (R Z7249 u28 28) u92 92),(R u65 Z19 65)⟩,⟨Z930,Z4942,Z930,Z930⟩,⟨(R (R (R Z1647 u28 28) u64 64) u160 160),Z5367,(R (R (R Z1647 u28 28) u64 64) u160 160),(R (R (R Z1647 u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2507 113),Z6218,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z180 72),(R Z4148 u78 78),(R Z7570 u88 88),(R u72 Z180 72)⟩,⟨Z1109,Z5046,Z1109,Z1109⟩,⟨Z1879,Z5589,Z1879,Z1879⟩,⟨(R u113 Z2714 113),Z6524,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4421,(R Z7680 u88 88),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1299,(R Z5148 u78 78),Z1299,Z1299⟩,⟨Z2049,(R Z5700 u112 112),Z2049,Z2049⟩,⟨(R u113 Z2924 113),(R Z6809 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z4567,(R (R (R Z591 u16 16) u28 28) u140 140),(R (R (R Z591 u16 16) u28 28) u140 140)⟩,⟨(R Z1515 u94 94),Z5252,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2241 107),Z5842,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3158,(R Z7001 u94 94),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,Z7417,(R u1 Z37 1)⟩,⟨(R Z988 u87 87),(R Z4961 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1748,Z5407,Z1748,Z1748⟩,⟨(R u49 Z2528 49),(R Z6354 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4186 u78 78),(R Z7601 u94 94),(R u65 Z227 65)⟩,⟨(R Z1146 u94 94),(R Z5073 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z1931 109),Z5610,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2759,(R Z6576 u94 94),Z2759,Z2759⟩⟩,⟨⟨Z463,Z4470,(R (R Z7745 u28 28) u92 92),Z463⟩,⟨Z1327,(R Z5171 u78 78),Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5726,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2978,(R Z6849 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u109 Z660 109),Z4626,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1532,(R Z5272 u112 112),Z1532,Z1532⟩,⟨(R u45 Z2300 45),Z6034,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3234 u64 64) u191 191),(R Z7044 u94 94),(R (R Z3234 u64 64) u191 191),(R (R Z3234 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4075,(R (R Z7447 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4995,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1782,Z5446,Z1782,Z1782⟩,⟨(R u49 Z2576 49),(R (R Z6412 u28 28) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z270 u8 8),Z4214,(R (R (R Z7633 u28 28) u88 88) u92 92),(R Z270 u8 8)⟩,⟨(R u23 Z1163 23),(R Z5093 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1979,(R Z5638 u112 112),Z1979,Z1979⟩,⟨(R u56 (R u23 Z2794 23) 56),Z6642,(R u56 (R u23 Z2794 23) 56),(R u56 (R u23 Z2794 23) 56)⟩⟩,⟨⟨Z501,Z4509,(R Z7772 u94 94),Z501⟩,⟨(R (R Z1385 u28 28) u155 155),Z5199,(R (R Z1385 u28 28) u155 155),(R (R Z1385 u28 28) u155 155)⟩,⟨Z2199,Z5755,Z2199,Z2199⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z6937 u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4708 u112 112),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u23 Z1577 23),(R Z5305 u112 112),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2322 109),Z6082,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R Z7116 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4116,(R Z7492 u94 94),(R u65 Z130 65)⟩,⟨Z1093,Z5015,Z1093,Z1093⟩,⟨Z1850,Z5467,Z1850,Z1850⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6472 u88 88),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u23 Z319 23),Z4292,(R (R Z7657 u88 88) u94 94),(R u23 Z319 23)⟩,⟨(R u56 Z1219 56),(R Z5128 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2017 u167 167),(R Z5667 u112 112),(R Z2017 u167 167),(R Z2017 u167 167)⟩,⟨(R u56 Z2844 56),Z6735,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4547,Z7804,(R u107 Z542 107)⟩,⟨Z1474,Z5220,Z1474,Z1474⟩,⟨(R u43 Z2224 43),(R Z5782 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3115 45),Z6968,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1599,Z5346,Z1599,Z1599⟩,⟨(R u45 Z2338 45),Z6148,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3375,Z7191,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,(R (R Z7255 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z934,Z4946,Z934,Z934⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160),Z5373,(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1651 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2511 113),(R Z6302 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z184 72),(R Z4152 u78 78),(R Z7574 u88 88),(R u72 Z184 72)⟩,⟨Z1113,(R Z5058 u78 78),Z1113,Z1113⟩,⟨Z1885,Z5596,Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R (R Z6540 u28 28) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4427,(R (R (R Z7688 u28 28) u92 92) u94 94),(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5152 u78 78) u112 112),Z1305,Z1305⟩,⟨Z2054,Z5710,Z2054,Z2054⟩,⟨Z2942,Z6813,Z2942,Z2942⟩⟩,⟨⟨(R u80 Z604 80),Z4584,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1520,Z5258,Z1520,Z1520⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5862,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R (R Z3181 u64 64) u190 190),(R Z7005 u94 94),(R (R Z3181 u64 64) u190 190),(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R (R (R Z7424 u28 28) u88 88) u92 92),(R u1 Z41 1)⟩,⟨Z993,Z4980,Z993,Z993⟩,⟨Z1768,Z5432,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R (R Z6364 u28 28) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4192,Z7607,(R u65 Z237 65)⟩,⟨(R u23 Z1151 23),(R Z5078 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1950,Z5617,Z1950,Z1950⟩,⟨Z2777,(R Z6584 u94 94),Z2777,Z2777⟩⟩,⟨⟨Z472,Z4480,(R (R Z7754 u28 28) u92 92),Z472⟩,⟨Z1343,(R Z5177 u78 78),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5732,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2990,(R Z6853 u94 94),Z2990,Z2990⟩⟩,⟨⟨Z688,Z4645,Z688,Z688⟩,⟨Z1537,Z5279,Z1537,Z1537⟩,⟨(R u45 Z2309 45),Z6048,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 Z3239 128),Z7089,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z88,Z4081,(R Z7453 u94 94),Z88⟩,⟨(R (R Z1040 u88 88) u92 92),Z5001,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u43 Z1793 43),Z5452,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z277 72),Z4232,(R (R (R Z7644 u28 28) u88 88) u92 92),(R u72 Z277 72)⟩,⟨(R u23 Z1167 23),(R (R Z5097 u78 78) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1985,(R Z5646 u112 112),Z1985,Z1985⟩,⟨(R u23 Z2805 23),Z6662,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z508 u78 78),Z4516,(R Z7777 u94 94),(R Z508 u78 78)⟩,⟨Z1401,(R Z5203 u112 112),Z1401,Z1401⟩,⟨Z2204,Z5761,Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z6942,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4908 u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u23 Z1581 23),Z5315,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2326 109),Z6096,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3323,(R Z7140 u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z161,(R Z4126 u78 78),(R Z7506 u88 88),Z161⟩,⟨Z1097,Z5022,Z1097,Z1097⟩,⟨(R Z1859 u164 164),Z5481,(R Z1859 u164 164),(R Z1859 u164 164)⟩,⟨Z2664,(R Z6482 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u72 Z330 72),Z4328,(R Z7663 u88 88),(R u72 Z330 72)⟩,⟨Z1267,(R Z5132 u78 78),Z1267,Z1267⟩,⟨(R Z2022 u167 167),(R Z5675 u112 112),(R Z2022 u167 167),(R Z2022 u167 167)⟩,⟨(R u56 Z2852 56),Z6780,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4552,Z7812,(R u107 Z551 107)⟩,⟨(R Z1489 u157 157),Z5237,(R Z1489 u157 157),(R Z1489 u157 157)⟩,⟨(R u107 Z2228 107),Z5795,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3124 45),(R (R Z6973 u88 88) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z883,Z4927,Z883,Z883⟩,⟨Z1605,Z5352,Z1605,Z1605⟩,⟨(R u109 Z2363 109),Z6174,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,(R Z7215 u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R (R Z7401 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z960,Z4953,Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5377 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6314 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,(R Z4164 u78 78),(R (R Z7589 u28 28) u92 92),Z191⟩,⟨Z1127,(R Z5063 u78 78),Z1127,Z1127⟩,⟨Z1889,Z5600,Z1889,Z1889⟩,⟨(R u56 Z2736 56),(R (R Z6552 u28 28) u92 92),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z437 65),Z4436,(R Z7703 u94 94),(R u65 Z437 65)⟩,⟨Z1313,(R Z5158 u78 78),Z1313,Z1313⟩,⟨(R u56 Z2061 56),Z5716,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 Z2950 60),(R Z6822 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 Z627 45),Z4593,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1524,Z5262,Z1524,Z1524⟩,⟨(R u43 Z2249 43),(R (R Z5990 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3186 128),Z7018,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3946,(R Z7428 u88 88),(R u1 Z45 1)⟩,⟨Z1001,Z4985,Z1001,Z1001⟩,⟨Z1772,Z5436,Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z6374,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z255,Z4203,Z7613,Z255⟩,⟨(R u23 Z1155 23),(R Z5082 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1964 u166 166),Z5624,(R Z1964 u166 166),(R Z1964 u166 166)⟩,⟨(R Z2781 u120 120),(R Z6594 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z478,Z4490,(R (R Z7760 u28 28) u92 92),Z478⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5185 u78 78) u112 112),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2175,(R Z5738 u112 112),Z2175,Z2175⟩,⟨(R Z2994 u124 124),Z6898,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z695 u16 16) u142 142),(R Z4656 u112 112),(R (R Z695 u16 16) u142 142),(R (R Z695 u16 16) u142 142)⟩,⟨Z1541,Z5286,Z1541,Z1541⟩,⟨(R u109 Z2313 109),(R (R Z6062 u28 28) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3246 128),Z7102,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R Z7457 u94 94),(R u65 Z115 65)⟩,⟨(R u23 Z1056 23),Z5005,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u107 Z1818 107),Z5456,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R (R (R Z6456 u28 28) u88 88) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4252,(R (R (R Z7648 u28 28) u88 88) u92 92),(R u72 Z289 72)⟩,⟨(R u23 Z1203 23),(R Z5116 u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1990,Z5657,Z1990,Z1990⟩,⟨(R Z2834 u120 120),Z6690,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4524,(R Z7783 u94 94),(R u43 Z516 43)⟩,⟨(R Z1410 u92 92),Z5210,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2213 43),Z5767,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 Z3054 60),Z6960,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 Z809 80),(R Z4912 u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1585,Z5321,Z1585,Z1585⟩,⟨(R u45 Z2330 45),Z6120,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z7147,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4137 u78 78),(R (R Z7526 u28 28) u92 92),(R Z167 u8 8)⟩,⟨Z1101,Z5030,Z1101,Z1101⟩,⟨Z1866,(R Z5494 u112 112),Z1866,Z1866⟩,⟨(R Z2677 u120 120),(R (R Z6493 u28 28) u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z352 u87 87),Z4332,(R Z7668 u88 88),(R Z352 u87 87)⟩,⟨Z1279,(R Z5138 u78 78),Z1279,Z1279⟩,⟨Z2035,Z5685,Z2035,Z2035⟩,⟨(R (R (R u56 Z2861 56) u64 64) u184 184),Z6788,(R (R (R u56 Z2861 56) u64 64) u184 184),(R (R (R u56 Z2861 56) u64 64) u184 184)⟩⟩,⟨⟨(R u107 Z558 107),Z4556,Z7837,(R u107 Z558 107)⟩,⟨Z1503,(R Z5242 u112 112),Z1503,Z1503⟩,⟨(R u107 Z2233 107),(R Z5818 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3139 109),(R Z6977 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z908,Z4931,Z908,Z908⟩,⟨Z1614,Z5356,Z1614,Z1614⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6190,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3493,(R Z7232 u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R Z7239 u94 94),(R u1 Z12 1)⟩,⟨Z924,Z4939,Z924,Z924⟩,⟨(R Z1624 u87 87),Z5363,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2499 49),Z6206,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,(R Z4144 u78 78),(R Z7567 u88 88),Z176⟩,⟨Z1106,Z5041,Z1106,Z1106⟩,⟨Z1876,Z5508,Z1876,Z1876⟩,⟨(R u113 Z2708 113),Z6510,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4364,(R Z7676 u88 88),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1287,(R (R Z5143 u78 78) u112 112),Z1287,Z1287⟩,⟨Z2046,(R Z5693 u112 112),Z2046,Z2046⟩,⟨Z2893,Z6798,Z2893,Z2893⟩⟩,⟨⟨(R (R Z587 u16 16) u140 140),Z4564,(R (R Z587 u16 16) u140 140),(R (R Z587 u16 16) u140 140)⟩,⟨Z1510,Z5249,Z1510,Z1510⟩,⟨(R u107 Z2238 107),(R Z5831 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3150 109),(R (R Z6993 u28 28) u92 92),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R Z7411 u88 88),(R u65 Z32 65)⟩,⟨(R Z984 u87 87),Z4958,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1731,Z5396,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6336,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4172 u78 78) u112 112),(R Z7598 u94 94),(R u65 Z221 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5068 u78 78) u112 112),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u109 Z1924 109),Z5607,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2749 56),(R Z6570 u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z455,Z4461,(R (R (R Z7738 u28 28) u92 92) u94 94),Z455⟩,⟨Z1324,(R Z5165 u78 78),Z1324,Z1324⟩,⟨(R u72 Z2082 72),Z5723,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u60 Z2962 60),(R (R (R Z6839 u28 28) u92 92) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u45 Z637 45),Z4616,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1529,Z5269,Z1529,Z1529⟩,⟨(R u107 Z2277 107),Z6012,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3209 u94 94),Z7032,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R Z7435 u94 94),(R u65 Z66 65)⟩,⟨Z1019,Z4992,Z1019,Z1019⟩,⟨Z1779,Z5443,Z1779,Z1779⟩,⟨(R u113 Z2557 113),Z6394,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z267,Z4209,Z7624,Z267⟩,⟨(R u23 Z1160 23),(R Z5090 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1972,Z5632,Z1972,Z1972⟩,⟨(R Z2786 u120 120),Z6618,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z495,Z4505,(R Z7769 u94 94),Z495⟩,⟨(R (R Z1382 u28 28) u155 155),Z5196,(R (R Z1382 u28 28) u155 155),(R (R Z1382 u28 28) u155 155)⟩,⟨Z2194,Z5752,Z2194,Z2194⟩,⟨Z2999,Z6933,Z2999,Z2999⟩⟩,⟨⟨(R (R Z748 u16 16) u143 143),Z4688,(R (R Z748 u16 16) u143 143),(R (R Z748 u16 16) u143 143)⟩,⟨(R u23 Z1574 23),(R Z5298 u112 112),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2319 109),Z6074,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z7112 u88 88),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4098,Z7483,(R u65 Z126 65)⟩,⟨(R Z1089 u87 87),Z5012,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1833,Z5464,Z1833,Z1833⟩,⟨Z2628,(R Z6466 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z315,Z4276,(R (R Z7654 u88 88) u94 94),Z315⟩,⟨Z1212,(R Z5125 u78 78),Z1212,Z1212⟩,⟨Z1995,Z5664,Z1995,Z1995⟩,⟨(R Z2839 u87 87),(R (R Z6721 u28 28) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4536 u112 112),(R Z7791 u94 94),(R u43 Z530 43)⟩,⟨Z1468,Z5215,Z1468,Z1468⟩,⟨(R u43 Z2219 43),Z5777,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),Z6965,(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3078 u28 28) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4919 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1590 23),Z5341,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 Z2335 45),(R (R Z6132 u28 28) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3357,Z7161,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3598,(R (R Z7251 u28 28) u92 92),(R u65 Z20 65)⟩,⟨Z931,Z4943,Z931,Z931⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R Z5368 u112 112),(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160),(R (R (R (R Z1648 u16 16) u28 28) u64 64) u160 160)⟩,⟨(R u113 Z2508 113),Z6222,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z181,(R Z4149 u78 78),(R Z7571 u88 88),Z181⟩,⟨Z1110,(R Z5049 u112 112),Z1110,Z1110⟩,⟨Z1880,Z5590,Z1880,Z1880⟩,⟨(R u113 Z2718 113),(R (R (R Z6534 u28 28) u92 92) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4422,(R Z7682 u88 88),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1301,(R Z5149 u78 78),Z1301,Z1301⟩,⟨Z2050,(R Z5701 u112 112),Z2050,Z2050⟩,⟨(R u113 Z2928 113),Z6810,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z592 80),Z4568,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1516 u94 94),(R Z5253 u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2242,(R Z5846 u112 112),Z2242,Z2242⟩,⟨Z3176,(R Z7002 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,Z7418,(R u1 Z38 1)⟩,⟨Z989,Z4964,Z989,Z989⟩,⟨Z1754,(R Z5410 u112 112),Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6356 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4188 u78 78),(R Z7602 u94 94),(R u65 Z231 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5075 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u109 Z1936 109),Z5611,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2768,(R Z6578 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z466,Z4472,(R (R Z7746 u28 28) u92 92),Z466⟩,⟨(R (R Z1328 u28 28) u154 154),(R Z5172 u78 78),(R (R Z1328 u28 28) u154 154),(R (R Z1328 u28 28) u154 154)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5727 u112 112),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2979,(R Z6850 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u109 Z663 109),Z4628,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1533,Z5275,Z1533,Z1533⟩,⟨(R u45 Z2301 45),Z6036,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3235 u64 64) u191 191),(R Z7070 u88 88),(R (R Z3235 u64 64) u191 191),(R (R Z3235 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4076,(R (R Z7448 u28 28) u92 92),(R u65 Z70 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4996,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1784,Z5447,Z1784,Z1784⟩,⟨(R u49 Z2578 49),(R Z6416 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z271 u8 8),Z4216,(R Z7637 u88 88),(R Z271 u8 8)⟩,⟨(R u23 Z1164 23),(R Z5094 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1981,Z5641,Z1981,Z1981⟩,⟨(R u56 Z2795 56),Z6654,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z505,Z4511,(R Z7773 u94 94),Z505⟩,⟨(R Z1386 u155 155),Z5200,(R Z1386 u155 155),(R Z1386 u155 155)⟩,⟨Z2201,(R Z5756 u112 112),Z2201,Z2201⟩,⟨(R u43 Z3018 43),Z6938,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4904 u78 78),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1578,(R Z5306 u112 112),Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z6086,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,(R (R Z7132 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z4120,(R (R (R Z7502 u28 28) u88 88) u92 92),Z139⟩,⟨(R Z1094 u87 87),(R Z5016 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1853,(R Z5468 u112 112),Z1853,Z1853⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6474 u88 88),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u23 Z320 23),Z4308,(R (R Z7658 u88 88) u94 94),(R u23 Z320 23)⟩,⟨Z1254,(R Z5129 u78 78),Z1254,Z1254⟩,⟨(R Z2018 u167 167),Z5671,(R Z2018 u167 167),(R Z2018 u167 167)⟩,⟨(R u56 Z2846 56),(R Z6736 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4548,Z7805,(R u107 Z545 107)⟩,⟨Z1475,Z5221,Z1475,Z1475⟩,⟨(R (R u43 Z2225 43) u171 171),Z5788,(R (R u43 Z2225 43) u171 171),(R (R u43 Z2225 43) u171 171)⟩,⟨(R u45 Z3117 45),Z6969,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4924,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1601,(R Z5347 u112 112),Z1601,Z1601⟩,⟨(R u45 Z2339 45),Z6156,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3378,(R (R Z7192 u28 28) u92 92),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7261 u94 94),(R u65 Z24 65)⟩,⟨Z936,(R Z4947 u112 112),Z936,Z936⟩,⟨(R u128 (R u80 Z1661 80) 128),Z5374,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u113 Z2512 113),(R Z6304 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z185 72),(R Z4154 u78 78),(R Z7575 u88 88),(R u72 Z185 72)⟩,⟨Z1114,(R Z5060 u78 78),Z1114,Z1114⟩,⟨Z1886,Z5597,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R (R Z6542 u28 28) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4428,(R (R Z7689 u28 28) u92 92),(R u1 Z420 1)⟩,⟨Z1306,(R Z5155 u78 78),Z1306,Z1306⟩,⟨(R u56 Z2055 56),Z5711,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2946,(R (R (R Z6819 u28 28) u88 88) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z615 u92 92),Z4586,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1521,Z5259,Z1521,Z1521⟩,⟨(R u43 Z2246 43),Z5958,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3182 u64 64) u190 190),(R Z7006 u94 94),(R (R Z3182 u64 64) u190 190),(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R (R Z7425 u88 88) u94 94),(R u1 Z42 1)⟩,⟨Z995,Z4981,Z995,Z995⟩,⟨Z1769,Z5433,Z1769,Z1769⟩,⟨(R u113 Z2549 113),(R Z6366 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4193,Z7608,(R u65 Z239 65)⟩,⟨(R u23 Z1152 23),(R Z5079 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨Z2778,(R Z6586 u94 94),Z2778,Z2778⟩⟩,⟨⟨Z474,Z4484,(R (R Z7755 u28 28) u92 92),Z474⟩,⟨Z1353,(R (R Z5178 u78 78) u112 112),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5733 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2991,Z6869,Z2991,Z2991⟩⟩,⟨⟨(R (R Z692 u16 16) u142 142),Z4647,(R (R Z692 u16 16) u142 142),(R (R Z692 u16 16) u142 142)⟩,⟨Z1538,(R Z5280 u112 112),Z1538,Z1538⟩,⟨(R u45 Z2310 45),Z6052,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3241 128),(R Z7098 u94 94),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4082,(R Z7454 u94 94),(R u1 Z89 1)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5002,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u43 Z1801 43),Z5453,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,(R Z4236 u112 112),(R (R (R Z7645 u28 28) u88 88) u92 92),Z283⟩,⟨(R u23 Z1168 23),(R Z5100 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1986,Z5653,Z1986,Z1986⟩,⟨(R u23 Z2807 23),Z6664,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z510 u78 78),Z4517,(R Z7778 u94 94),(R Z510 u78 78)⟩,⟨(R Z1407 u92 92),Z5206,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2205,Z5762,Z2205,Z2205⟩,⟨(R u107 Z3044 107),(R Z6947 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4909 u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1582,Z5316,Z1582,Z1582⟩,⟨(R u109 Z2327 109),Z6102,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3324,(R Z7141 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4128 u78 78),(R Z7507 u88 88),(R Z162 u8 8)⟩,⟨Z1098,Z5027,Z1098,Z1098⟩,⟨(R Z1862 u164 164),Z5482,(R Z1862 u164 164),(R Z1862 u164 164)⟩,⟨Z2670,(R Z6484 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z331 72),Z4329,(R Z7664 u88 88),(R u72 Z331 72)⟩,⟨Z1275,(R (R Z5133 u78 78) u112 112),Z1275,Z1275⟩,⟨Z2028,Z5679,Z2028,Z2028⟩,⟨(R u56 Z2853 56),(R Z6781 u88 88),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4553,Z7815,(R u107 Z554 107)⟩,⟨(R Z1490 u157 157),Z5238,(R Z1490 u157 157),(R Z1490 u157 157)⟩,⟨(R u107 Z2229 107),(R Z5797 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3125 45),(R Z6974 u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z894,Z4928,Z894,Z894⟩,⟨Z1608,Z5353,Z1608,Z1608⟩,⟨(R (R Z2381 u78 78) u112 112),Z6178,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3418,(R Z7218 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7402 u94 94),(R u65 Z28 65)⟩,⟨Z970,Z4954,Z970,Z970⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5380,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6316 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4165 u78 78),(R (R Z7591 u28 28) u92 92),(R u1 Z195 1)⟩,⟨Z1128,(R Z5064 u78 78),Z1128,Z1128⟩,⟨Z1890,Z5601,Z1890,Z1890⟩,⟨(R u56 Z2737 56),(R (R Z6554 u28 28) u92 92),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4440,(R (R (R Z7733 u28 28) u92 92) u94 94),(R u65 Z440 65)⟩,⟨Z1314,(R Z5159 u78 78),Z1314,Z1314⟩,⟨(R u56 Z2063 56),Z5717,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u60 Z2957 60),(R Z6823 u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4595,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1525,(R Z5263 u112 112),Z1525,Z1525⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5992 u28 28) u92 92),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3189,Z7023,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4052 u78 78),(R Z7429 u88 88),(R u65 Z62 65)⟩,⟨Z1002,(R Z4986 u112 112),Z1002,Z1002⟩,⟨Z1773,Z5437,Z1773,Z1773⟩,⟨(R u113 Z2553 113),Z6378,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z256,Z4204,Z7618,Z256⟩,⟨(R u23 Z1156 23),(R (R Z5083 u78 78) u112 112),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R Z1965 u166 166),Z5626,(R Z1965 u166 166),(R Z1965 u166 166)⟩,⟨(R Z2782 u120 120),(R Z6596 u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z483,Z4491,(R (R Z7761 u28 28) u92 92),Z483⟩,⟨(R Z1357 u92 92),(R (R Z5186 u78 78) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2176 u170 170),Z5741,(R Z2176 u170 170),(R Z2176 u170 170)⟩,⟨(R Z2995 u124 124),Z6904,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z697 u16 16) u142 142),Z4668,(R (R Z697 u16 16) u142 142),(R (R Z697 u16 16) u142 142)⟩,⟨Z1544,(R Z5287 u112 112),Z1544,Z1544⟩,⟨(R u109 Z2314 109),(R (R Z6064 u28 28) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3263,Z7105,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4089,(R Z7459 u94 94),(R u65 Z116 65)⟩,⟨Z1067,Z5006,Z1067,Z1067⟩,⟨(R u107 Z1819 107),Z5458,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R (R Z6458 u88 88) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z4254,(R (R (R Z7649 u28 28) u88 88) u92 92),Z292⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5117 u78 78),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨Z1991,(R Z5658 u112 112),Z1991,Z1991⟩,⟨(R (R Z2835 u87 87) u120 120),Z6692,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4528,(R Z7784 u94 94),(R u43 Z519 43)⟩,⟨(R Z1411 u92 92),Z5211,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2214 43),Z5768,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R (R u60 Z3073 60) u64 64) u188 188),(R (R Z6961 u28 28) u92 92),(R (R (R u60 Z3073 60) u64 64) u188 188),(R (R (R u60 Z3073 60) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4913 u78 78),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u23 Z1586 23),(R Z5322 u112 112),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2331 45),(R Z6122 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7148,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4138 u78 78),(R Z7533 u94 94),(R u72 Z172 72)⟩,⟨Z1102,Z5034,Z1102,Z1102⟩,⟨Z1867,Z5497,Z1867,Z1867⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z6494 u28 28) u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4340,(R Z7669 u88 88),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1281,(R Z5139 u78 78),Z1281,Z1281⟩,⟨Z2038,Z5686,Z2038,Z2038⟩,⟨(R (R (R u56 Z2862 56) u64 64) u184 184),Z6789,(R (R (R u56 Z2862 56) u64 64) u184 184),(R (R (R u56 Z2862 56) u64 64) u184 184)⟩⟩,⟨⟨Z559,Z4560,Z7843,Z559⟩,⟨Z1504,Z5245,Z1504,Z1504⟩,⟨(R u107 Z2234 107),Z5822,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3141 109),(R Z6978 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z920,(R Z4932 u112 112),Z920,Z920⟩,⟨Z1617,Z5357,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6194 u28 28) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3495,(R Z7233 u88 88),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3557,Z7246,(R u1 Z13 1)⟩,⟨Z926,Z4940,Z926,Z926⟩,⟨Z1625,Z5365,Z1625,Z1625⟩,⟨(R u49 Z2505 49),Z6210,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,(R Z4145 u78 78),(R (R (R Z7568 u28 28) u88 88) u92 92),Z177⟩,⟨Z1107,(R Z5042 u112 112),Z1107,Z1107⟩,⟨Z1877,Z5587,Z1877,Z1877⟩,⟨(R u113 Z2712 113),Z6514,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4365,(R Z7678 u88 88),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1292,(R Z5146 u78 78),Z1292,Z1292⟩,⟨Z2047,Z5696,Z2047,Z2047⟩,⟨(R u49 Z2902 49),Z6801,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u140 140),Z4565,(R (R (R Z588 u16 16) u28 28) u140 140),(R (R (R Z588 u16 16) u28 28) u140 140)⟩,⟨(R Z1513 u94 94),Z5250,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2239 107),Z5837,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3151 109),(R (R Z6997 u28 28) u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R (R Z7413 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),Z4959,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1742,Z5402,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6338,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4182 u78 78),(R Z7599 u94 94),(R u65 Z225 65)⟩,⟨(R Z1144 u88 88),(R Z5071 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1925 109),Z5608,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2750 56),(R Z6572 u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z459,Z4464,(R (R (R Z7739 u28 28) u92 92) u94 94),Z459⟩,⟨Z1325,(R Z5166 u78 78),Z1325,Z1325⟩,⟨(R u72 Z2088 72),Z5724,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2965,(R (R Z6842 u28 28) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u109 Z657 109),Z4620,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1530,Z5270,Z1530,Z1530⟩,⟨(R (R Z2294 u112 112) u124 124),Z6018,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3211,Z7040,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4072,Z7442,(R u65 Z67 65)⟩,⟨Z1025,Z4993,Z1025,Z1025⟩,⟨Z1780,Z5444,Z1780,Z1780⟩,⟨(R u113 Z2558 113),(R Z6404 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4210,Z7628,(R Z268 u8 8)⟩,⟨(R u23 Z1161 23),(R Z5091 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1975,(R Z5633 u112 112),Z1975,Z1975⟩,⟨Z2787,Z6620,Z2787,Z2787⟩⟩,⟨⟨Z499,Z4507,(R Z7770 u94 94),Z499⟩,⟨(R (R Z1383 u28 28) u155 155),Z5197,(R (R Z1383 u28 28) u155 155),(R (R Z1383 u28 28) u155 155)⟩,⟨Z2195,Z5753,Z2195,Z2195⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z6934 u88 88),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R (R Z749 u16 16) u143 143),Z4692,(R (R Z749 u16 16) u143 143),(R (R Z749 u16 16) u143 143)⟩,⟨Z1575,Z5301,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z6076,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R Z7113 u88 88),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4100,Z7484,(R u65 Z127 65)⟩,⟨(R Z1090 u87 87),Z5013,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1837,Z5465,Z1837,Z1837⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z6468 u88 88),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u23 Z316 23),Z4284,(R (R Z7655 u88 88) u94 94),(R u23 Z316 23)⟩,⟨(R u56 Z1214 56),(R Z5126 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1996,Z5665,Z1996,Z1996⟩,⟨(R u56 Z2841 56),(R Z6722 u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4545,(R Z7792 u94 94),(R u43 Z531 43)⟩,⟨Z1470,Z5216,Z1470,Z1470⟩,⟨(R u43 Z2222 43),Z5778,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,Z6966,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1591,Z5342,Z1591,Z1591⟩,⟨(R u45 Z2336 45),Z6138,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3359,Z7164,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R (R Z7252 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z932,Z4944,Z932,Z932⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),Z5371,(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,⟨(R u113 Z2509 113),Z6294,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,(R Z4150 u78 78),(R Z7572 u88 88),Z182⟩,⟨Z1111,(R Z5050 u112 112),Z1111,Z1111⟩,⟨Z1882,Z5592,Z1882,Z1882⟩,⟨(R u113 Z2719 113),(R (R (R Z6536 u28 28) u92 92) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4424,(R Z7683 u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1302,(R Z5150 u78 78),Z1302,Z1302⟩,⟨Z2051,Z5708,Z2051,Z2051⟩,⟨(R u113 Z2934 113),Z6811,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4570 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1517 u94 94),Z5256,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2243 43),(R Z5855 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3179 u64 64) u190 190),(R Z7003 u94 94),(R (R Z3179 u64 64) u190 190),(R (R Z3179 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3813,Z7419,(R u1 Z39 1)⟩,⟨Z990,Z4965,Z990,Z990⟩,⟨Z1755,(R Z5411 u112 112),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6358,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4189,(R Z7603 u94 94),(R u65 Z232 65)⟩,⟨(R u23 Z1149 23),(R Z5076 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1939,(R Z5612 u112 112),Z1939,Z1939⟩,⟨Z2769,(R Z6580 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z470,Z4474,(R (R Z7748 u28 28) u92 92),Z470⟩,⟨Z1341,(R (R Z5173 u78 78) u112 112),Z1341,Z1341⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5730,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2982,(R Z6851 u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u109 Z664 109),(R Z4632 u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1535,Z5276,Z1535,Z1535⟩,⟨(R u45 Z2307 45),Z6042,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3236 u64 64) u191 191),Z7076,(R (R Z3236 u64 64) u191 191),(R (R Z3236 u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R (R Z7449 u28 28) u92 92),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),(R Z4997 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u43 Z1789 43),Z5448,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),Z6420,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z273 u8 8),Z4220,(R Z7638 u88 88),(R Z273 u8 8)⟩,⟨(R u23 Z1165 23),(R Z5095 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1982,Z5642,Z1982,Z1982⟩,⟨(R u56 (R u23 Z2796 23) 56),Z6658,(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4512,(R Z7774 u94 94),(R Z506 u78 78)⟩,⟨Z1397,Z5201,Z1397,Z1397⟩,⟨Z2202,Z5759,Z2202,Z2202⟩,⟨(R u107 Z3037 107),Z6940,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4905 u78 78),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1579,Z5312,Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z6092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3321,(R Z7137 u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,(R Z4122 u78 78),(R (R Z7503 u88 88) u94 94),Z141⟩,⟨Z1095,Z5019,Z1095,Z1095⟩,⟨Z1856,Z5471,Z1856,Z1856⟩,⟨(R u56 Z2647 56),(R Z6478 u88 88),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z322 u8 8),Z4312,(R Z7661 u88 88),(R Z322 u8 8)⟩,⟨Z1255,(R Z5130 u78 78),Z1255,Z1255⟩,⟨(R Z2020 u167 167),Z5673,(R Z2020 u167 167),(R Z2020 u167 167)⟩,⟨(R u56 Z2847 56),Z6740,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4549,Z7808,(R u107 Z547 107)⟩,⟨(R Z1487 u157 157),Z5235,(R Z1487 u157 157),(R Z1487 u157 157)⟩,⟨(R u107 Z2226 107),Z5789,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3119 45),(R Z6971 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4925,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1602,Z5350,Z1602,Z1602⟩,⟨(R u109 Z2360 109),Z6158,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3382,(R Z7193 u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7263 u94 94),(R u65 Z25 65)⟩,⟨(R u23 Z941 23),Z4950,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1678,Z5375,Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R (R Z6310 u28 28) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4156 u78 78),(R Z7576 u88 88),(R u72 Z186 72)⟩,⟨Z1115,(R Z5061 u78 78),Z1115,Z1115⟩,⟨Z1887,Z5598,Z1887,Z1887⟩,⟨Z2731,(R (R Z6546 u28 28) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z429 u137 137),Z4430,(R (R Z7694 u28 28) u92 92),(R Z429 u137 137)⟩,⟨Z1307,(R Z5156 u78 78),Z1307,Z1307⟩,⟨(R u56 Z2057 56),(R Z5712 u112 112),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u60 Z2947 60),(R (R Z6820 u88 88) u94 94),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨Z1522,Z5260,Z1522,Z1522⟩,⟨(R u43 Z2247 43),Z5962,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3184 u64 64) u190 190),(R Z7007 u94 94),(R (R Z3184 u64 64) u190 190),(R (R Z3184 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7426 u88 88),(R u1 Z43 1)⟩,⟨Z996,Z4982,Z996,Z996⟩,⟨Z1770,Z5434,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z6370,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z4201,Z7610,Z244⟩,⟨(R u23 Z1153 23),(R Z5080 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1959,(R Z5620 u112 112),Z1959,Z1959⟩,⟨Z2779,(R Z6588 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z475,Z4488,(R (R Z7756 u28 28) u92 92),Z475⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5181 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5736,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2992,Z6887,Z2992,Z2992⟩⟩,⟨⟨(R (R Z693 u16 16) u142 142),Z4648,(R (R Z693 u16 16) u142 142),(R (R Z693 u16 16) u142 142)⟩,⟨Z1539,Z5283,Z1539,Z1539⟩,⟨(R u45 Z2311 45),(R Z6054 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3242 128),Z7100,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R Z7455 u94 94),(R u1 Z90 1)⟩,⟨Z1042,Z5003,Z1042,Z1042⟩,⟨(R u43 Z1802 43),Z5454,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R Z6450 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4246,(R (R (R Z7646 u28 28) u88 88) u92 92),(R u72 Z285 72)⟩,⟨(R (R u23 Z1170 23) u151 151),(R Z5101 u78 78),(R (R u23 Z1170 23) u151 151),(R (R u23 Z1170 23) u151 151)⟩,⟨Z1988,Z5654,Z1988,Z1988⟩,⟨Z2827,Z6674,Z2827,Z2827⟩⟩,⟨⟨(R Z511 u78 78),Z4519,(R Z7779 u94 94),(R Z511 u78 78)⟩,⟨(R Z1408 u92 92),Z5207,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2206,(R Z5763 u112 112),Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z6956,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z776,(R Z4910 u78 78),Z776,Z776⟩,⟨(R u23 Z1583 23),Z5317,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2328 109),Z6110,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3325,(R Z7142 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4130 u78 78),(R Z7508 u88 88),(R Z164 u8 8)⟩,⟨Z1099,Z5028,Z1099,Z1099⟩,⟨(R Z1863 u164 164),Z5487,(R Z1863 u164 164),(R Z1863 u164 164)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6486 u88 88),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z333 72),Z4330,(R Z7665 u88 88),(R u72 Z333 72)⟩,⟨Z1276,(R Z5136 u78 78),Z1276,Z1276⟩,⟨Z2032,Z5681,Z2032,Z2032⟩,⟨(R u56 Z2856 56),(R Z6784 u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4554,Z7833,(R u107 Z556 107)⟩,⟨(R Z1491 u157 157),Z5239,(R Z1491 u157 157),(R Z1491 u157 157)⟩,⟨(R u107 Z2230 107),Z5801,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3134 109),(R Z6975 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z904,Z4929,Z904,Z904⟩,⟨Z1610,Z5354,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6186 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3488,(R (R (R Z7228 u28 28) u88 88) u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,Z7403,(R u65 Z29 65)⟩,⟨Z971,Z4955,Z971,Z971⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5381,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6318,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4166 u78 78),(R (R Z7592 u28 28) u92 92),(R u1 Z200 1)⟩,⟨Z1131,(R Z5065 u78 78),Z1131,Z1131⟩,⟨(R u45 Z1892 45),Z5602,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2745 56),(R (R Z6558 u28 28) u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4444,(R (R (R Z7735 u28 28) u92 92) u94 94),(R u65 Z443 65)⟩,⟨Z1315,(R (R Z5160 u78 78) u112 112),Z1315,Z1315⟩,⟨(R u56 Z2066 56),Z5718,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z2958 60),(R Z6824 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u45 Z631 45),Z4596,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1526,Z5266,Z1526,Z1526⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5994 u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u128 Z3195 128),Z7024,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,(R Z7430 u88 88),(R u65 Z63 65)⟩,⟨Z1005,Z4989,Z1005,Z1005⟩,⟨Z1774,(R Z5438 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2554 113),Z6382,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z257,Z4205,Z7619,Z257⟩,⟨(R u23 Z1157 23),(R Z5086 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R Z1966 u166 166),(R Z5627 u112 112),(R Z1966 u166 166),(R Z1966 u166 166)⟩,⟨(R Z2783 u120 120),Z6606,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z484,Z4492,(R (R Z7763 u28 28) u92 92),Z484⟩,⟨(R Z1358 u94 94),(R Z5192 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2177 u170 170),Z5742,(R Z2177 u170 170),(R Z2177 u170 170)⟩,⟨(R Z2996 u124 124),(R Z6905 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨Z1545,Z5290,Z1545,Z1545⟩,⟨(R u109 Z2315 109),(R Z6066 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3294 128),(R (R (R Z7108 u28 28) u88 88) u92 92),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4091,Z7470,(R u65 Z117 65)⟩,⟨Z1076,(R Z5007 u112 112),Z1076,Z1076⟩,⟨(R u107 Z1827 107),(R Z5459 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R Z6460 u88 88) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4268,(R (R (R Z7650 u28 28) u88 88) u92 92),(R Z298 u78 78)⟩,⟨(R u23 Z1206 23),(R Z5118 u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z1992,Z5661,Z1992,Z1992⟩,⟨(R (R Z2836 u87 87) u120 120),Z6694,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4529,(R Z7787 u94 94),(R u43 Z521 43)⟩,⟨Z1412,Z5212,Z1412,Z1412⟩,⟨(R u43 Z2216 43),(R Z5769 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),(R Z6962 u94 94),(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188),(R (R (R u60 (R Z3074 u28 28) 60) u64 64) u188 188)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4914 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u23 Z1587 23),Z5325,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u45 Z2332 45),(R Z6124 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4139 u78 78),(R Z7535 u94 94),(R u72 Z173 72)⟩,⟨Z1103,Z5035,Z1103,Z1103⟩,⟨Z1869,Z5498,Z1869,Z1869⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6496 u28 28) u92 92),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u72 Z383 72),Z4344,(R Z7673 u88 88),(R u72 Z383 72)⟩,⟨Z1283,(R Z5140 u78 78),Z1283,Z1283⟩,⟨Z2041,Z5687,Z2041,Z2041⟩,⟨(R (R (R u56 Z2864 56) u64 64) u184 184),(R Z6794 u88 88),(R (R (R u56 Z2864 56) u64 64) u184 184),(R (R (R u56 Z2864 56) u64 64) u184 184)⟩⟩,⟨⟨Z565,Z4561,Z565,Z565⟩,⟨Z1506,Z5246,Z1506,Z1506⟩,⟨(R u107 Z2235 107),(R Z5823 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),(R Z6979 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z921,Z4935,Z921,Z921⟩,⟨(R Z1619 u87 87),(R Z5358 u112 112),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6198 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3498,(R Z7234 u88 88),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39058 ok39058)
