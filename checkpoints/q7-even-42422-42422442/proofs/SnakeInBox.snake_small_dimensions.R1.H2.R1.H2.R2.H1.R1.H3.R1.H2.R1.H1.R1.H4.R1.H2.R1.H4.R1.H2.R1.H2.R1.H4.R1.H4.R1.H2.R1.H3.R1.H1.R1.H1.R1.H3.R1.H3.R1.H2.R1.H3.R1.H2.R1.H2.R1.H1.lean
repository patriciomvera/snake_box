import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32195 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087801360) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 7379454321087469649950) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 720654014831771656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1135037413930401964) (lf 93469494558756) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13490266249) (lf 112163071557667) (lf 13490266249) (lf 13490266249)) (node (lf 7852236851) (lf 1135007172930797608) (lf 7852236851) (lf 7852236851)) (node (lf 134705007206549) (lf 10738565132) (lf 134705007206549) (lf 134705007206549)) (node (lf 2039929) (lf 134152364916786) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 918826688060915728) (lf 10403094675) (lf 10403094675)) (node (lf 1126003272882405530) (lf 954873085050912840) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 8389369933) (lf 7674647253467540111374) (lf 8389369933) (lf 8389369933)) (lf 3227907)) (node (node (lf 105014032031887) (lf 1134993975837704220) (lf 105014032031887) (lf 105014032031887)) (node (lf 13893165191) (lf 14966423564) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 747687708834709540) (lf 1892455) (lf 1892455)) (lf 3490127))) (node (node (node (lf 1335443) (lf 116559171977244) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 1008906382693105694) (lf 11611234469) (lf 11611234469)) (node (lf 131405532684431) (lf 936836692550746120) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 8707800041680603316260) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 139650862964862) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 1135007173199233068) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728711) (lf 93467883945996) (lf 1728711) (lf 1728711)) (node (lf 136905574121656) (lf 7674728343549600366652) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1499287) (lf 116560447045648) (lf 1499287) (lf 1499287)) (node (lf 17114341567) (lf 1008922877649223764) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 8781695092272004923406) (lf 2089183) (lf 2089183)) (lf 3408145)) (node (node (lf 1368227) (lf 1008900880973791260) (lf 1368227) (lf 1368227)) (node (lf 128107132035269) (lf 122606553661476) (lf 128107132035269) (lf 128107132035269)) (node (lf 8121032805) (lf 1062940782262845478) (lf 8121032805) (lf 8121032805)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 954849988058570782) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 7822338308443889827870) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 103363220307976) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 8707908129171172032550) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835717) (lf 1135030264486920288) (lf 112711552835717) (lf 112711552835717)) (node (lf 171531867463720) (lf 9150593961442522431532) (lf 171531867463720) (lf 171531867463720)) (node (lf 761931) (lf 107761535320076) (lf 761931) (lf 761931)) (node (lf 68727329366077) (lf 8707800059272789360708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87970997764232) (lf 1117002666804314128) (lf 87970997764232) (lf 87970997764232)) (node (lf 12953526433) (lf 9298276015816687157320) (lf 12953526433) (lf 12953526433)) (node (lf 1990885) (lf 6567779561946705330196) (lf 1990885) (lf 1990885)) (lf 3178789)) (node (node (lf 127005875298439) (lf 116561118134300) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772246155) (lf 14966669354) (lf 15772246155) (lf 15772246155)) (node (lf 1117020816129196200) (lf 11946688562) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3506545))) (node (node (node (lf 13355835527) (lf 1135001675037114412) (lf 13355835527) (lf 13355835527)) (node (lf 12886311080) (lf 9372062969021915398174) (lf 12886311080) (lf 12886311080)) (node (lf 123159329751244) (lf 78074720927756) (lf 123159329751244) (lf 123159329751244)) (node (lf 1135043461982863572) (lf 8707908131370195288106) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 113810124955783) (lf 123151744991248) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685041835) (lf 1117004869988712524) (lf 12685041835) (lf 12685041835)) (node (lf 1826971) (lf 765699907113009166) (lf 1826971) (lf 1826971)) (node (lf 1139544861982818492) (lf 134156391448686) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10478020865789331144716) (lf 1117015860944044048) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 117111478853765) (lf 9371954912317672259668) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 7674674278363839266836) (lf 7047258149) (lf 7047258149)) (lf 3178821)) (node (node (lf 57728185999369) (lf 1144026463994478620) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 1062965523690389572) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 13154648132) (lf 8389501029) (lf 8389501029)) (lf 3506557)))) (node (node (node (node (lf 1106053) (lf 123151745310736) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 9297915704756752678942) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465414) (lf 7674485120582419595272) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 9002812838871671652388) (lf 8523735119) (lf 8523735119))) (node (node (lf 2885787659) (lf 113262583898190) (lf 2885787659) (lf 2885787659)) (node (lf 4094107685) (lf 1008911880922333224) (lf 4094107685) (lf 4094107685)) (node (lf 1098999269653364884) (lf 7674584201973245181964) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872496543863466033208) (lf 103366441533496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1220629) (lf 1144006672784883728) (lf 1220629) (lf 1220629)) (node (lf 8389107757) (lf 1144024269400817736) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 7674692289463813898254) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 105564390883356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 1004403881503293454) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 846766900637040676) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 872488965) (lf 123158389325852) (lf 872488965) (lf 872488965)) (node (lf 103915460059301) (lf 900825489194156062) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 10738532360) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726417) (lf 9003074047650059616292) (lf 7315726417) (lf 7315726417))) (node (node (lf 42332338626565) (lf 1135019269370642508) (lf 42332338626565) (lf 42332338626565)) (node (lf 135802102669479) (lf 9298059827641410191404) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023647) (lf 6936804511016068513804) (lf 2023647) (lf 2023647)) (node (lf 8523833451) (lf 8560226102284798001212) (lf 8523833451) (lf 8523833451))) (node (node (lf 12282224791) (lf 139650191573008) (lf 12282224791) (lf 12282224791)) (node (lf 12819292319) (lf 1117015865776078944) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 130851414065166) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 3020234789) (lf 12886392860) (lf 3020234789) (lf 3020234789)) (node (lf 1044949476249747652) (lf 116011631378500) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047028777) (lf 828755800662409258) (lf 7047028777) (lf 7047028777)) (lf 3228003))) (node (node (node (lf 13221666949) (lf 1008913529518686238) (lf 13221666949) (lf 13221666949)) (node (lf 7449436199) (lf 9371864810638310735902) (lf 7449436199) (lf 7449436199)) (node (lf 53331750395921) (lf 127552476479496) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131093) (lf 129753513033766) (lf 8121131093) (lf 8121131093))) (node (node (lf 112161729912970) (lf 1135043458626453624) (lf 112161729912970) (lf 112161729912970)) (node (lf 12416639145) (lf 9372062976718496792620) (lf 12416639145) (lf 12416639145)) (node (lf 1007699) (lf 114358605185036) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675216444) (lf 130855037943876) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 101165808386184) (lf 954875276826345488) (lf 101165808386184) (lf 101165808386184)) (node (lf 1630403) (lf 9298113888429124780108) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 9002749779680795328532) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 8486322021408760414342) (lf 139650862661660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 42336231399437) (lf 1004406083345154104) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 1062950677867495480) (lf 16040960235) (lf 16040960235)) (lf 3408249))) (node (node (node (lf 1122313) (lf 12886392899) (lf 1122313) (lf 1122313)) (node (lf 1573032) (lf 7379472340983537303592) (lf 1573032) (lf 1573032)) (node (lf 1745107) (lf 8559955859918876213260) (lf 1745107) (lf 1745107)) (node (lf 2023543) (lf 9003074050948594499626) (lf 2023543) (lf 2023543))) (node (node (lf 113260302033034) (lf 774706000279355408) (lf 113260302033034) (lf 113260302033034)) (node (lf 16845873323) (lf 1008922876978135124) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 1044923084010487822) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102)) (node (node (lf 85837127663780156267462668) (lf 1144050653250650128) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377182341) (lf 9372063005305799114848) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 8707709960891962720276) (lf 6778560549) (lf 6778560549)) (lf 3342661)) (node (node (lf 15637749927) (lf 1008922871206674460) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323589) (lf 15839420524) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 15570567272) (lf 68726792233005) (lf 68726792233005)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 138551552344080) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 7822194193255813709854) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 720657313366704136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523735119) (lf 8707691955289546227748) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 123158188548192) (lf 11476770955) (lf 11476770955)) (node (lf 7852204069) (lf 9298167911833444024360) (lf 7852204069) (lf 7852204069)) (node (lf 729159) (lf 8560036924712169029644) (lf 729159) (lf 729159)) (node (lf 136905775554793) (lf 9002947957855609290808) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295408773) (lf 954857684640038928) (lf 14295408773) (lf 14295408773)) (node (lf 16980123837) (lf 1117004870659801164) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 8781505941087655018510) (lf 16980353229) (lf 16980353229)) (lf 3293449)) (node (node (lf 15100813471) (lf 1116985074618007580) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485877828) (lf 1071979316391034894) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 1062939682751217700) (lf 16040911047) (lf 16040911047)) (lf 3424599))) (node (node (node (lf 2483134469) (lf 878294296917508126) (lf 2483134469) (lf 2483134469)) (node (lf 12684992677) (lf 1008911880251244574) (lf 12684992677) (lf 12684992677)) (node (lf 53331750412365) (lf 8781397851398063046664) (lf 53331750412365) (lf 53331750412365)) (node (lf 202317522337872) (lf 93469628776486) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 42334217805837) (lf 1117005970372755534) (lf 42334217805837) (lf 42334217805837)) (node (lf 7010591510958326464662) (lf 9298077842039919706156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2023575) (lf 7231970430594467725324) (lf 2023575) (lf 2023575)) (node (lf 2072827) (lf 127555966140476) (lf 2072827) (lf 2072827))) (node (node (lf 12416376981) (lf 116561118134288) (lf 12416376981) (lf 12416376981)) (node (lf 1144019871287656606) (lf 1144050657679884408) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709890896033) (lf 765699907515662356) (lf 123709890896033) (lf 123709890896033)) (lf 3490077)) (node (node (lf 1026915284316102818) (lf 116560447045660) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1044949476249731208) (lf 950360687451242532) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915945) (lf 1062942981286101034) (lf 136904835915945) (lf 136904835915945)) (lf 3342697))) (node (node (node (lf 1006706695) (lf 1134996726899245086) (lf 1006706695) (lf 1006706695)) (node (lf 4228177935) (lf 8265096195010743402526) (lf 4228177935) (lf 4228177935)) (node (lf 5436416017) (lf 134149546344456) (lf 5436416017) (lf 5436416017)) (node (lf 136905641320661) (lf 7674692304856976687146) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1140973575) (lf 92361661317136) (lf 1140973575) (lf 1140973575)) (node (lf 136902151184553) (lf 113262584053838) (lf 136902151184553) (lf 136902151184553)) (node (lf 104576584825608356753915930) (lf 8781713105571002810380) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105067180221) (lf 129756331606096) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946378251) (lf 1144026463994478608) (lf 1946378251) (lf 1946378251)) (node (lf 46734412128261) (lf 9371954907919625748556) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 93468420816916) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 22542605918217) (lf 1117002666804314140) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1004407183125233724) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 936852087324147772) (lf 16846282987) (lf 16846282987)) (lf 3506553))) (node (node (node (lf 9740205152082650513412) (lf 116561320263764) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308953267) (lf 8264916056523206393896) (lf 16308953267) (lf 16308953267)) (node (lf 1744981) (lf 765699906978791436) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 6936804531906789441586) (lf 16712130791) (lf 16712130791))) (node (node (lf 44531361898509) (lf 1008893184392282128) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819194011) (lf 1117015865104990304) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 8707601871202370748430) (lf 1810525) (lf 1810525)) (lf 140204578824383)) (node (node (lf 10551960982613777399830) (lf 100066161573916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 116009215295500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 107762072190996) (lf 15638241445) (lf 15638241445)) (lf 3391821)) (node (node (lf 11342749833) (lf 1117015860944044060) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323533) (lf 720652915320127496) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 15973220462) (lf 130307900154029) (lf 130307900154029)) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 13087719452) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 9371720695450234617886) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858267791) (lf 765699906710355976) (lf 114912858267791) (lf 114912858267791)) (node (lf 139654017663206) (lf 8707709969688055742500) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 13624270987) (lf 138551351017507) (lf 13624270987) (lf 13624270987)) (node (lf 7852236821) (lf 918834391085056044) (lf 7852236821) (lf 7852236821)) (node (lf 974919) (lf 7674611223571009454092) (lf 974919) (lf 974919)) (node (lf 136905708437736) (lf 129754720993336) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 2080563207) (lf 12886392848) (lf 2080563207) (lf 2080563207)) (node (lf 1564735) (lf 1008919579114340430) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 8707800029585975410702) (lf 1040479) (lf 1040479)) (lf 3244301)) (node (node (lf 303139) (lf 900814488306286620) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 1071972719723921428) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 801732003874881574) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 107215269904414) (lf 9463472261) (lf 9463472261)) (node (lf 15906349229) (lf 7822320294045380313118) (lf 15906349229) (lf 15906349229)) (node (lf 44535523123217) (lf 101164197019656) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 8781496947082539794470) (lf 16443662515) (lf 16443662515))) (node (node (lf 81000834017453136398098442) (lf 1117009268907638868) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076653869361651826838) (lf 8265096202707324796972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901717) (lf 103363488743436) (lf 8120901717) (lf 8120901717)) (node (lf 2056435) (lf 134153036005436) (lf 2056435) (lf 2056435))) (node (node (lf 10805747849) (lf 139650862661648) (lf 10805747849) (lf 10805747849)) (node (lf 12953575585) (lf 8265069196502723313736) (lf 12953575585) (lf 12953575585)) (node (lf 123709957996704) (lf 1044923084413141012) (lf 123709957996704) (lf 123709957996704)) (lf 3440927)) (node (node (lf 1368103) (lf 139650191573020) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 1071979317867429924) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 846774597218435122) (lf 136904835670185) (lf 136904835670185)) (lf 3408241))) (node (node (node (lf 11208302727) (lf 927848736896958504) (lf 11208302727) (lf 11208302727)) (node (lf 1360147563424301070) (lf 9150593953745941037086) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 123709085573321) (lf 7674485122781442850828) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905641205973) (lf 104465013653546) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080497675) (lf 109955994845200) (lf 2080497675) (lf 2080497675)) (node (lf 12819341491) (lf 138551351492732) (lf 12819341491) (lf 12819341491)) (node (lf 2056413) (lf 134149814779916) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 130857453863016) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269907) (lf 1008922871206674448) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 9298276019115222040654) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 8707664924895688933396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522863)) (node (node (lf 57727112241161) (lf 954875276826345500) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 14966816828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 12617777212) (lf 15772246187) (lf 15772246187)) (lf 3391869))) (node (node (node (lf 13490004103) (lf 138551552819324) (lf 13490004103) (lf 13490004103)) (node (lf 3825623061) (lf 105565331456040) (lf 3825623061) (lf 3825623061)) (node (lf 102762974726248130400632852) (lf 936836692819181580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 9002857882564526833714) (lf 17114783975) (lf 17114783975))) (node (node (lf 1225023080250851340) (lf 774711497837576208) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 855787295240175770) (lf 1144050657008795768) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321693) (lf 7674611224670521081870) (lf 6510321693) (lf 6510321693)) (lf 1148555359906676926)) (node (node (lf 88521357615247) (lf 927828389891653660) (lf 88521357615247) (lf 88521357615247)) (node (lf 13893181639) (lf 950373879980359692) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 127553281785876) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 12416524425) (lf 1144050653250650140) (lf 12416524425) (lf 12416524425)) (node (lf 8707854109071898132676) (lf 8559919828922833928200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 91270471270436) (lf 139104127393965) (lf 139104127393965)) (lf 13087719440))))) (node (node (node (node (node (lf 90117) (lf 112155286855696) (lf 90117) (lf 90117)) (node (lf 10994736873683535806474) (lf 7822176178857304195102) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898083468) (lf 6124958618387998687240) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298226494919463764140) (lf 6789203550022498926628) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 900812293645844612) (lf 112163072270412) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 3422855189) (lf 1144014372185554984) (lf 3422855189) (lf 3422855189)) (node (lf 134704470204565) (lf 6125057699778824273932) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528306077753) (lf 7674692312553558081592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 954855485616750608) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372394033306) (lf 1008916280579457096) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241755165) (lf 8781478919489890746382) (lf 6241755165) (lf 6241755165)) (lf 3252619)) (node (node (lf 105014031999119) (lf 1144001175226662940) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503777927) (lf 116009215311886) (lf 15503777927) (lf 15503777927)) (node (lf 7047274535) (lf 765702107344224292) (lf 7047274535) (lf 7047274535)) (lf 3539279))) (node (node (node (lf 1597587) (lf 116561319460892) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 1116992773750194206) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125297862) (lf 1044923083607834632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449976937) (lf 114360215797796) (lf 7449976937) (lf 7449976937))) (node (node (lf 15944059559947) (lf 139651064529022) (lf 15944059559947) (lf 15944059559947)) (node (lf 135802102669491) (lf 1144014372453990444) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023635) (lf 6936777489418304241676) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 8560172059089269456956) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 123157516910608) (lf 10671546515) (lf 10671546515)) (node (lf 106115691372703) (lf 1117009268706312276) (lf 106115691372703) (lf 106115691372703)) (node (lf 1826975) (lf 127552879132686) (lf 1826975) (lf 1826975)) (lf 3457297)) (node (node (lf 1400995) (lf 1116987273641295900) (lf 1400995) (lf 1400995)) (node (lf 114912455598217) (lf 122607493185586) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258185) (lf 1098969579281874982) (lf 7047258185) (lf 7047258185)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 954849988058832926) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 8265060166213724373022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 8707800026287440527368) (lf 5436448841) (lf 5436448841)) (node (lf 7852679253) (lf 8781695105466144456742) (lf 7852679253) (lf 7852679253))) (node (node (lf 94567463469188) (lf 1144037461594194016) (lf 94567463469188) (lf 94567463469188)) (node (lf 106115288719529) (lf 9298167914032467279916) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 8560226075896518934540) (lf 1007709) (lf 1007709)) (node (lf 68726792364093) (lf 9002947964452679057476) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101165808402580) (lf 1135017065582231568) (lf 101165808402580) (lf 101165808402580)) (node (lf 869299194305118368) (lf 8265069198701746569292) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876163) (lf 6789140490831622602772) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 819747502366670982) (lf 123158187999260) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8634004080183119200394) (lf 950373882530496562) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1117020815994978472) (lf 846777895753318456) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3539313))) (node (node (node (lf 11208417415) (lf 1135014320024813612) (lf 11208417415) (lf 11208417415)) (node (lf 12886311080) (lf 9372080983420424912926) (lf 12886311080) (lf 12886311080)) (node (lf 123159329751240) (lf 6124985642184786214924) (lf 123159329751240) (lf 123159329751240)) (node (lf 1117027414004498644) (lf 8781695107665167712298) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 86871016292486) (lf 136347495137296) (lf 86871016292486) (lf 86871016292486)) (node (lf 12685041819) (lf 1135019268498227276) (lf 12685041819) (lf 12685041819)) (node (lf 1728715) (lf 828750301896310798) (lf 1728715) (lf 1728715)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 1135030259721961488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377247941) (lf 9372062998708729348180) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 8707691946493453205524) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 11342766245) (lf 1117005965339246620) (lf 11342766245) (lf 11342766245)) (node (lf 130305886871749) (lf 14161576004) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501005) (lf 13959954512) (lf 8389501005) (lf 8389501005)) (lf 3539325)))) (node (node (node (node (lf 1138821) (lf 123158389325840) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 819749700784979998) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 8559928836122088685576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1040495) (lf 97867541135396) (lf 1040495) (lf 1040495))) (node (node (lf 2885804043) (lf 113262785462350) (lf 2885804043) (lf 2885804043)) (node (lf 4094107669) (lf 1144019869743693864) (lf 4094107669) (lf 4094107669)) (node (lf 1098995421161226388) (lf 8707601870102859120652) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 113643491687329514818043960) (lf 104465953177656) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5704425491) (lf 100067101212688) (lf 5704425491) (lf 5704425491)) (node (lf 8389107741) (lf 927853686309896268) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 8560136005003482988558) (lf 16980386013) (lf 16980386013)) (lf 3178761)) (node (node (lf 8191210140627843072142) (lf 918826688060915740) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 1004417075643023374) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 882795697656070180) (lf 15638257863) (lf 15638257863)) (lf 3473749))) (node (node (node (lf 1409359877) (lf 136352529055772) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 918839887703670814) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 8781388844198808289288) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657385143260479568) (lf 129753378816036) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 24740957921293) (lf 1144026468625399884) (lf 24740957921293) (lf 24740957921293)) (node (lf 105015642841255) (lf 7600977387255553949740) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 8707691942095406694412) (lf 1826967) (lf 1826967)) (node (lf 17114833147) (lf 8707800054874742849596) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282159239) (lf 109964048269328) (lf 12282159239) (lf 12282159239)) (node (lf 17114325175) (lf 1135030264285593696) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 134149948997646) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 88255274378863047984037892) (lf 109963377180700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 936859236700815496) (lf 134155385176180) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 66527500509225) (lf 846770199171924010) (lf 66527500509225) (lf 66527500509225)) (lf 3309923))) (node (node (node (lf 13221798021) (lf 1116979577059827742) (lf 13221798021) (lf 13221798021)) (node (lf 4228210703) (lf 8265069173412979130398) (lf 4228210703) (lf 4228210703)) (node (lf 5436448785) (lf 8781713103371979554824) (lf 5436448785) (lf 5436448785)) (node (lf 8389566549) (lf 134151559610406) (lf 8389566549) (lf 8389566549))) (node (node (lf 918828891447050372) (lf 1144050657881211000) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614297257) (lf 9372080991117006307372) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007691) (lf 8707908114877520871436) (lf 1007691) (lf 1007691)) (node (lf 14020088513050138345532) (lf 134153572876356) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1269787) (lf 1008918473160097808) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 9371900864724097204300) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 90169885884436) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 1035927981061849222) (lf 918844280247222300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162629) (lf 950373882933149752) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 1098979474886524984) (lf 16846266603) (lf 16846266603)) (lf 3424633))) (node (node (node (lf 40134926016521) (lf 13087801526) (lf 40134926016521) (lf 40134926016521)) (node (lf 12886311080) (lf 7527046293573482151976) (lf 12886311080) (lf 12886311080)) (node (lf 1728707) (lf 81373255860236) (lf 1728707) (lf 1728707)) (node (lf 8523817079) (lf 129753781469226) (lf 8523817079) (lf 8523817079))) (node (node (lf 113260302033030) (lf 100066161573904) (lf 113260302033030) (lf 113260302033030)) (node (lf 12819259563) (lf 1117009268035223636) (lf 12819259563) (lf 12819259563)) (node (lf 1663131) (lf 1071944681774759950) (lf 1663131) (lf 1663131)) (lf 14093884494345342271550)) (node (node (lf 10478164998020038557708) (lf 1144052852273938448) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8412670172896167502018) (lf 9372081019704308629600) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 9002857866071852417044) (lf 15906709733) (lf 15906709733)) (lf 3408201)) (node (node (lf 128105521160359) (lf 1117009263874179100) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724033677) (lf 15839518828) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 1099008062188847212) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 139651063988240) (lf 1138823) (lf 1138823)) (node (lf 33538124898317) (lf 8264916051025648255006) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967755) (lf 81372987424776) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485263) (lf 9002839860469435924516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624254603) (lf 123158390112352) (lf 13624254603) (lf 13624254603)) (node (lf 7852204053) (lf 9371954888128416448552) (lf 7852204053) (lf 7852204053)) (node (lf 974937) (lf 8781397853597086302220) (lf 974937) (lf 974937)) (node (lf 136905775554745) (lf 114361557975096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 116558232961156) (lf 1008900880973791248) (lf 116558232961156) (lf 116558232961156)) (node (lf 16980091053) (lf 1135019269169315916) (lf 16980091053) (lf 16980091053)) (node (lf 1135030266232471756) (lf 104463134605326) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3326217)) (node (node (lf 123708011454623) (lf 1134999473395925020) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135754527527676485877768) (lf 1004392886789505044) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911015) (lf 1098968479770247204) (lf 16040911015) (lf 16040911015)) (lf 3359067))) (node (node (node (lf 4630618117) (lf 100066498166814) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 1116998271308333086) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 8781415865796572561416) (lf 5436465229) (lf 5436465229)) (node (lf 202317388120144) (lf 8560090982201348735014) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 80999653353768227677749252) (lf 1135020368882270286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 9371864818334892130348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568218308758) (lf 7674692288364302270476) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17114816755) (lf 9003074060844199149628) (lf 17114816755) (lf 17114816755))) (node (node (lf 10805764233) (lf 123158187999248) (lf 10805764233) (lf 10805764233)) (node (lf 12953575613) (lf 1144052856703139964) (lf 12953575613) (lf 12953575613)) (node (lf 123709958095056) (lf 801728704534691860) (lf 123709958095056) (lf 123709958095056)) (lf 3522845)) (node (node (lf 8412490009117514285188) (lf 123157516910620) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1004407181514620964) (lf 1663051) (lf 1663051)) (node (lf 128108608430249) (lf 1098971778305130538) (lf 128108608430249) (lf 128108608430249)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1135014319085289502) (lf 2617319431) (lf 2617319431)) (node (lf 7449600039) (lf 9150539910550412492830) (lf 7449600039) (lf 7449600039)) (node (lf 6510223377) (lf 720654015100207116) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 8560136020396645777450) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080514063) (lf 94560953008144) (lf 2080514063) (lf 2080514063)) (node (lf 16711688377) (lf 116561118937172) (lf 16711688377) (lf 16711688377)) (node (lf 1827037) (lf 9003074034455920082956) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 130855843250256) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10671579283) (lf 1008919572671741968) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 9298276018015710412876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 6789203541226405904404) (lf 1925283) (lf 1925283)) (lf 3244331)) (node (node (lf 57727112241189) (lf 1135017065582231580) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 1071972722408276028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1044938478381236284) (lf 16040943819) (lf 16040943819)) (lf 3187075))) (node (node (node (lf 9740205152083120300038) (lf 123158390030432) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1089971177395601554) (lf 9150359772062875484200) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 846764700271607820) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 7674674294856513683506) (lf 16712130743) (lf 16712130743))) (node (node (lf 44531361898505) (lf 1116979577059786768) (lf 44531361898505) (lf 44531361898505)) (node (lf 16845889707) (lf 1135030263614505056) (lf 16845889707) (lf 16845889707)) (node (lf 6510321749) (lf 8781388847497343172622) (lf 6510321749) (lf 6510321749)) (lf 140204310388927)) (node (node (lf 10551960982613777399822) (lf 105563719712796) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172895966150788) (lf 950363984375562252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8560226080294565445652) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 15637749925) (lf 1135030259721961500) (lf 15637749925) (lf 15637749925)) (node (lf 130306960629957) (lf 6124949611188743929864) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 16375873652) (lf 139104127590605) (lf 139104127590605)) (lf 4496523280)))) (node (node (node (node (lf 1204363) (lf 12886237212) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 105565331374110) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 828750301493657608) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344877774) (lf 9002857874867945439268) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 11476885643) (lf 138551351337084) (lf 11476885643) (lf 11476885643)) (node (lf 7852040213) (lf 954863188104085548) (lf 7852040213) (lf 7852040213)) (node (lf 581655) (lf 8560054939110678544396) (lf 581655) (lf 581655)) (node (lf 136905708437688) (lf 130854232637496) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237139) (lf 109963377180688) (lf 1237139) (lf 1237139)) (node (lf 8523341855) (lf 1117005970171428942) (lf 8523341855) (lf 8523341855)) (node (lf 778271) (lf 8781587005880947834894) (lf 778271) (lf 778271)) (lf 3293453)) (node (node (lf 319523) (lf 918828887084204060) (lf 319523) (lf 319523)) (node (lf 128107132035271) (lf 14161182740) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 828753601639153702) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 900827138461597726) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 8265042151815214858270) (lf 15906218125) (lf 15906218125)) (node (lf 6510223439) (lf 7231970428395444469768) (lf 6510223439) (lf 6510223439)) (node (lf 16577880243) (lf 103365233573926) (lf 16577880243) (lf 16577880243))) (node (node (lf 81000834017453136196747268) (lf 1135023667417153620) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653868811560468630) (lf 9150539918246993887276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 104463000387596) (lf 6510288969) (lf 6510288969)) (node (lf 2056427) (lf 127556100358206) (lf 2056427) (lf 2056427))) (node (node (lf 12416458901) (lf 918844280247222288) (lf 12416458901) (lf 12416458901)) (node (lf 12953559225) (lf 9371900862525073948744) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 1062937482922655764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 10847144904496058220550) (lf 109964048269340) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 14161313828) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 936846589766008882) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3441009))) (node (node (node (lf 13355786375) (lf 918841537910636588) (lf 13355786375) (lf 13355786375)) (node (lf 1360147564766511118) (lf 9298167906335885885470) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 123709085556937) (lf 8559928838321111941132) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664461525) (lf 107763548586026) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080497671) (lf 112155286536208) (lf 2080497671) (lf 2080497671)) (node (lf 12819341483) (lf 139650863120510) (lf 12819341483) (lf 12819341483)) (node (lf 1810587) (lf 7674512145478718750734) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 134155988795496) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1269899) (lf 1117009263874179088) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 9372081009808703979598) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 9002812830075578630164) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 31338833158153) (lf 1008918473160097820) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114897932) (lf 14161526846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 12751994942) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 139651064447102) (lf 110512261111943) (lf 110512261111943)) (node (lf 7852204083) (lf 918834390816620584) (lf 7852204083) (lf 7852204083)) (node (lf 102762974726246480931749908) (lf 1044923083876270092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 103366038880306) (lf 17114783927) (lf 17114783927))) (node (node (lf 1225023080250851336) (lf 100066832744464) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1126004373065187498) (lf 1144052856032051324) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6241820749) (lf 8560054940210190172174) (lf 6241820749) (lf 6241820749)) (lf 1148553160883421374)) (node (node (lf 105014166282395) (lf 954849988058529820) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503794375) (lf 1062965519932293132) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 9003074038853966594068) (lf 16443547813) (lf 16443547813)) (lf 3408207)) (node (node (lf 15637881001) (lf 1144052852273938460) (lf 15637881001) (lf 15637881001)) (node (lf 8117504253868195217548) (lf 8707493781512778776584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 6936741473815424745508) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 12885188624))))) (node (node (node (node (node (lf 90119) (lf 112163272884240) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 8264898036627138740254) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 6272532570977943535624) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 6936777502612443775012) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1138699) (lf 112163071557699) (lf 1138699) (lf 1138699)) (node (lf 7852154917) (lf 918839888374759464) (lf 7852154917) (lf 7852154917)) (node (lf 1098999269653364932) (lf 6272631652368769122316) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872496543863466164312) (lf 8707709980683172020280) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12013723795) (lf 1008898681950502928) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 1117002671636545608) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9002839848374808018958) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 8191075032088930599054) (lf 774711497837576220) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 122606285078542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 801730904363253796) (lf 7449927719) (lf 7449927719)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 123151745048604) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234445) (lf 1135007172259708958) (lf 11611234445) (lf 11611234445)) (node (lf 8191291231262545068174) (lf 1062937482117349384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976913) (lf 8781695104366632828964) (lf 7449976913) (lf 7449976913))) (node (node (lf 42332338626571) (lf 954875282128011340) (lf 42332338626571) (lf 42332338626571)) (node (lf 105015777091751) (lf 7527172396562072010796) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728663) (lf 8560090967907697573900) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 8707746011679214305340) (lf 8523849851) (lf 8523849851))) (node (node (lf 12282159251) (lf 136351656640528) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 1135023667215827028) (lf 140200686117047) (lf 140200686117047)) (node (lf 1843297) (lf 8781713106670514438158) (lf 1843297) (lf 1843297)) (lf 3490065)) (node (node (lf 1466531) (lf 1135001672419213340) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 122607895838776) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032777) (lf 11141382182) (lf 8121032777) (lf 8121032777)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 954870333990141982) (lf 13221601413) (lf 13221601413)) (node (lf 4228210727) (lf 9150503881753393463326) (lf 4228210727) (lf 4228210727)) (node (lf 44535388905489) (lf 114358336749576) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727597867093) (lf 127554489745446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112159649513604) (lf 1144037463741677664) (lf 112159649513604) (lf 112159649513604)) (node (lf 12953526455) (lf 9371954890327439704108) (lf 12953526455) (lf 12953526455)) (node (lf 761883) (lf 8707800028486463782924) (lf 761883) (lf 761883)) (node (lf 14020088513050675347548) (lf 114362363281476) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 101165137297544) (lf 1144024264971190288) (lf 101165137297544) (lf 101165137297544)) (node (lf 565315) (lf 8265096220299510841420) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 6936714443421567451156) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 1035927981128999074) (lf 136352327729180) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679437) (lf 14161428530) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 936849888300892216) (lf 7315742763) (lf 7315742763)) (lf 3252619))) (node (node (node (lf 13356032135) (lf 12886392867) (lf 13356032135) (lf 13356032135)) (node (lf 1409192) (lf 819749701456068648) (lf 1409192) (lf 1409192)) (node (lf 123159329734856) (lf 6936642381429482881036) (lf 123159329734856) (lf 123159329734856)) (node (lf 1135041812513980628) (lf 127554758180906) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 927828394254614662) (lf 138546786828304) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16845873331) (lf 1144026467752984652) (lf 16845873331) (lf 16845873331)) (node (lf 2056403) (lf 846764700405825550) (lf 2056403) (lf 2056403)) (lf 14093884496544902529118)) (node (node (lf 10478164998020038606868) (lf 1144037459110920208) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747289221) (lf 9372081013107238862932) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 9002839851673342902292) (lf 7315693605) (lf 7315693605)) (lf 3227973)) (node (node (lf 12416524455) (lf 1135020364117164060) (lf 12416524455) (lf 12416524455)) (node (lf 130305886871693) (lf 1062965524495695952) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389500973) (lf 1062977066146562152) (lf 8389500973) (lf 8389500973)) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 136352529055760) (lf 1204357) (lf 1204357)) (node (lf 33538124898341) (lf 7379472335485979164702) (lf 33538124898341) (lf 33538124898341)) (node (lf 100949364644900102929465358) (lf 8707502788712033533960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909391) (lf 6936804524210208047140) (lf 909391) (lf 909391))) (node (node (lf 9597722763) (lf 116561118781524) (lf 9597722763) (lf 9597722763)) (node (lf 7852236857) (lf 9371846801737359360040) (lf 7852236857) (lf 7852236857)) (node (lf 9003002017000365523092) (lf 90169349013516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872496543862660726840) (lf 107764488110136) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 5704491029) (lf 900814488306286608) (lf 5704491029) (lf 5704491029)) (node (lf 68723570745373) (lf 954875284074168396) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832804045) (lf 8781496933888400261134) (lf 14832804045) (lf 14832804045)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 954855485616750620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 1044957718626762766) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 936838893184614436) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 138551552344092) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 927847086958428190) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 90169080578056) (lf 1712209) (lf 1712209)) (node (lf 202317522370664) (lf 130852890460196) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 42333143965709) (lf 954876383787122766) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015642742935) (lf 8265060173910305767468) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 9002839847275296391180) (lf 2023623) (lf 2023623)) (node (lf 16980599027) (lf 114361826410556) (lf 16980599027) (lf 16980599027))) (node (node (lf 10805764245) (lf 112163071557648) (lf 10805764245) (lf 10805764245)) (node (lf 17114325151) (lf 1144037463540351072) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 738678309751390228) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 125905692598437) (lf 112162400469020) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044945627757707400) (lf 1728672) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 108807751456828358694338600) (lf 882798996190953514) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211625))) (node (node (node (lf 7231862348606289805445) (lf 1116979577060089886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600043) (lf 9150512888952648220702) (lf 7449600043) (lf 7449600043)) (node (lf 6510223433) (lf 129751499767816) (lf 6510223433) (lf 6510223433)) (node (lf 7852564565) (lf 8707691958588081111082) (lf 7852564565) (lf 7852564565))) (node (node (lf 112161729912964) (lf 1144052856904466556) (lf 112161729912964) (lf 112161729912964)) (node (lf 16711622839) (lf 109964049170504) (lf 16711622839) (lf 16711622839)) (node (lf 614427) (lf 8781695091172493295628) (lf 614427) (lf 614427)) (node (lf 14020088509751603462204) (lf 9003056057440805912656) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2080612379) (lf 1117004865827602448) (lf 2080612379) (lf 2080612379)) (node (lf 1613893) (lf 9150593979034708475980) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 8560036929110215540756) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 1384489) (lf 954873077803057180) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 14161477688) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 12349341752) (lf 15906726091) (lf 15906726091)) (lf 3449251))) (node (node (node (lf 9740061023700435124228) (lf 112163273752652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 7600833269868454576168) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 738678309214519308) (lf 1990867) (lf 1990867)) (node (lf 16712130803) (lf 130853293113386) (lf 16712130803) (lf 16712130803))) (node (node (lf 927828394254614662) (lf 105563719712784) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819259547) (lf 1135023666544738388) (lf 12819259547) (lf 12819259547)) (node (lf 2056347) (lf 10738581518) (lf 2056347) (lf 2056347)) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 756691601501437980) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 9372081032898448162936) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 103364025614356) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 128104447402121) (lf 1135023662652096540) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960662733) (lf 16375513171) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 15839002732) (lf 139104127639757) (lf 139104127639757)) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 107212987154460) (lf 1204359) (lf 1204359)) (node (lf 59927477723179) (lf 9150359766565317345310) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858300559) (lf 738678308946083848) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452495) (lf 101166076067876) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403045515) (lf 136352328081528) (lf 10403045515) (lf 10403045515)) (node (lf 4093943829) (lf 9298275998224501112872) (lf 4093943829) (lf 4093943829)) (node (lf 729111) (lf 91268860657676) (lf 729111) (lf 729111)) (node (lf 136905775456441) (lf 127555697705016) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1237015) (lf 1135001672419213328) (lf 1237015) (lf 1237015)) (node (lf 139101174472877) (lf 1144026468424073292) (lf 139101174472877) (lf 139101174472877)) (node (lf 794719) (lf 7674728318260832927758) (lf 794719) (lf 794719)) (lf 3178765)) (node (node (lf 15101075617) (lf 1144006672784883740) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485861384) (lf 1004403881905946644) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781927) (lf 11007164452) (lf 16577781927) (lf 16577781927)) (lf 3391835))) (node (node (node (lf 2483200005) (lf 107214598815774) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 1135012669817847838) (lf 15906218149) (lf 15906218149)) (node (lf 44535523155985) (lf 93467615510536) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000833945388945089052676) (lf 1144027568137027662) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925142) (lf 8265069181109560524844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 8707709956493916209164) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 129754989428796) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416458903) (lf 136352327729168) (lf 12416458903) (lf 12416458903)) (node (lf 12953575609) (lf 7600977402648716738632) (lf 12953575609) (lf 12953575609)) (node (lf 1013431976714698912) (lf 828750302298963988) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3359007)) (node (node (lf 1026913085091496068) (lf 136351656640540) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302231115) (lf 950373881590972452) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 11409817642) (lf 136904835899561) (lf 136904835899561)) (lf 3285391))) (node (node (node (lf 2617368583) (lf 1144021518340046878) (lf 2617368583) (lf 2617368583)) (node (lf 7449403407) (lf 9298113863140357341214) (lf 7449403407) (lf 7449403407)) (node (lf 114912858317001) (lf 6124958620587021942796) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104933028069) (lf 8707709972986590625834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 43432789811215) (lf 12214042640) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 123158188703840) (lf 16711622825) (lf 16711622825)) (node (lf 1810643) (lf 129751768203276) (lf 1810643) (lf 1810643)) (node (lf 139104664395965) (lf 134154378182736) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10671579275) (lf 1117005965339246608) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 9372062994310682837068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 6936777493816350752788) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 31338833174537) (lf 1144024264971190300) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344237589254090412032012) (lf 1071979319478042684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 1062952876890751036) (lf 16040943787) (lf 16040943787)) (lf 3219847))) (node (node (node (lf 9740205152083120300036) (lf 136352529563768) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 4094107699) (lf 9297933724652820332584) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726248130400632900) (lf 855771899526365196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783987) (lf 9002839868166017318962) (lf 17114783987) (lf 17114783987))) (node (node (lf 44531361882121) (lf 1134993975837704208) (lf 44531361882121) (lf 44531361882121)) (node (lf 12013887643) (lf 1144037462869262432) (lf 12013887643) (lf 12013887643)) (node (lf 6510321741) (lf 8560036925811680657422) (lf 6510321741) (lf 6510321741)) (lf 1148555360443678942)) (node (node (lf 10551960982613777367054) (lf 900806791724777500) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 1004407179904008204) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707800032884510294036) (lf 15906676933) (lf 15906676933)) (lf 3490125)) (node (node (lf 101716168319113) (lf 1144037459110920220) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886822541) (lf 6272523563778688778248) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 8560036937906308562980) (lf 139104127590573) (lf 139104127590573)) (lf 107212987154448)))) (node (node (node (node (lf 1335435) (lf 13087801372) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 918834390145531934) (lf 59926403915789) (lf 59926403915789)) (node (lf 113813078204559) (lf 846764700003172360) (lf 113813078204559) (lf 113813078204559)) (node (lf 139654017663182) (lf 103365099356196) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 13624500363) (lf 138551351017539) (lf 13624500363) (lf 13624500363)) (node (lf 105015777091763) (lf 1008906383632629804) (lf 105015777091763) (lf 105015777091763)) (node (lf 974871) (lf 8707628891700623392780) (lf 974871) (lf 974871)) (node (lf 1121531563521933496) (lf 134152767569976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302679) (lf 112162400469008) (lf 1302679) (lf 1302679)) (node (lf 12953575607) (lf 1135020368680943694) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 114358739402766) (lf 1843423) (lf 1843423)) (lf 3326221)) (node (node (lf 352291) (lf 927836086473162780) (lf 352291) (lf 352291)) (node (lf 114912455614601) (lf 14966489108) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032807) (lf 846768000148668454) (lf 8121032807) (lf 8121032807)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 918841536971112478) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 9150485867354883948574) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412305) (lf 7674692286165279014920) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 104464745218086) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017453136398098436) (lf 1117015865977405536) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1515577) (lf 9298113870836938735660) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 7674728317161321299980) (lf 8120967257) (lf 8120967257)) (node (lf 2072701) (lf 130854635290686) (lf 2072701) (lf 2072701))) (node (node (lf 12416360585) (lf 927851479636181008) (lf 12416360585) (lf 12416360585)) (node (lf 106115557171361) (lf 9298167929425630068808) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 1098966279941685268) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 100616656707719) (lf 112163071557660) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772278987) (lf 14966620196) (lf 15772278987) (lf 15772278987)) (node (lf 1117020816129425576) (lf 1044932980823097394) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457393))) (node (node (node (lf 10134610055) (lf 927848737165393964) (lf 10134610055) (lf 10134610055)) (node (lf 1360147564766478350) (lf 9371954882630858309662) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 1008921229322191048) (lf 8707502790911056789516) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 9298276040563618513108) (lf 8707800044979138199594) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5301854223) (lf 113254932381712) (lf 5301854223) (lf 5301854223)) (node (lf 12819341467) (lf 954875283403079756) (lf 12819341467) (lf 12819341467)) (node (lf 1827019) (lf 738678309348737038) (lf 1827019) (lf 1827019)) (node (lf 1139548160517701820) (lf 130857722298476) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 33537051025429) (lf 1135023662652096528) (lf 33537051025429) (lf 33537051025429)) (node (lf 112713432342661) (lf 9150593983432754987092) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 97866467393556) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 57728185999397) (lf 1117004865827602460) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912724082885) (lf 14966833214) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 1044942876427747396) (lf 1941613) (lf 1941613)) (lf 3441021))) (node (node (node (lf 11342520453) (lf 109964049014856) (lf 11342520453) (lf 11342520453)) (node (lf 4094058533) (lf 954863187835650088) (lf 4094058533) (lf 4094058533)) (node (lf 134705007206597) (lf 1062937482385784844) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 8560226096787239862322) (lf 16577781943) (lf 16577781943))) (node (node (lf 1225023080250834952) (lf 105564390883344) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1126004373065187482) (lf 918844288031883336) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 8389369941) (lf 8707628892800135020558) (lf 8389369941) (lf 8389369941)) (lf 9408965512754617893054)) (node (node (lf 88521357582479) (lf 1008893184392282140) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490512007) (lf 1071979316256817164) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 129752305074196) (lf 15369543845) (lf 15369543845)) (lf 3440975)) (node (node (lf 15637749897) (lf 6346436652957855711262) (lf 15637749897) (lf 15637749897)) (node (lf 8707800064226900869260) (lf 8781280757807751200776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598572) (lf 7674611236765148987428) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 12886237200))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123156241842192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 9150341752166807830558) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 7231763262812585050120) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 7674647265562168016932) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 112163273834572) (lf 1006739467) (lf 1006739467)) (node (lf 7852154901) (lf 954868685393788968) (lf 7852154901) (lf 7852154901)) (node (lf 990909030104334484) (lf 6936714439023520940044) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872496543863466164280) (lf 9002857885863061717048) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7748434236364146507923) (lf 1134999473395925008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009373) (lf 1135017070146060360) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 101164599672846) (lf 15101305045) (lf 15101305045)) (lf 3326211)) (node (node (lf 8191210140627843104918) (lf 100066832744476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 1004392886386851854) (lf 1646665) (lf 1646665)) (node (lf 16040927463) (lf 828752502127525924) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 1089541) (lf 123151745310748) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 1144014371514466334) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297806) (lf 1098966279136378888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449944145) (lf 127554355527716) (lf 7449944145) (lf 7449944145))) (node (node (lf 15944059559941) (lf 954875284275494988) (lf 15944059559941) (lf 15944059559941)) (node (lf 101717107859607) (lf 9150485875051465343020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827015) (lf 97865930522636) (lf 1827015) (lf 1827015)) (node (lf 8523833459) (lf 107764756545596) (lf 8523833459) (lf 8523833459))) (node (node (lf 10671546503) (lf 138550679928848) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 1144030866470584404) (lf 140200686117023) (lf 140200686117023)) (node (lf 12986944728738600517712) (lf 129751902421006) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522833)) (node (node (lf 1351717) (lf 1144008871808172060) (lf 1351717) (lf 1351717)) (node (lf 128107132035209) (lf 122608164274236) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032745) (lf 801734202898137130) (lf 8121032745) (lf 8121032745)) (lf 3162467))) (node (node (node (lf 11074183301) (lf 1008895937332641822) (lf 11074183301) (lf 11074183301)) (node (lf 2886000655) (lf 9298077834343338311710) (lf 2886000655) (lf 2886000655)) (node (lf 6510223437) (lf 8781695088973470040072) (lf 6510223437) (lf 6510223437)) (node (lf 8389599349) (lf 8781713119864653971494) (lf 8389599349) (lf 8389599349))) (node (node (lf 918828891447050372) (lf 1135043453861691427) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136902151184567) (lf 9298276000423524368428) (lf 136902151184567) (lf 136902151184567)) (node (lf 680011) (lf 8781587004781436207116) (lf 680011) (lf 680011)) (node (lf 14020088513050675347516) (lf 129755526299716) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101165808402568) (lf 927853678659469328) (lf 101165808402568) (lf 101165808402568)) (node (lf 1614019) (lf 9150539935839179931724) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 7674584206371291693076) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 1035920284480454790) (lf 138551351017500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 59928551710789) (lf 14966734898) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 1044936279357980728) (lf 7449960491) (lf 7449960491)) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 12886392995) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1573036) (lf 864785697729773608) (lf 1573036) (lf 1573036)) (node (lf 696403) (lf 7231790286609372577804) (lf 696403) (lf 696403)) (node (lf 1135043461982748884) (lf 8781713122063677227050) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 113259295359110) (lf 139646432673808) (lf 113259295359110) (lf 113259295359110)) (node (lf 12684976283) (lf 1135020368009855054) (lf 12684976283) (lf 12684976283)) (node (lf 1728667) (lf 882793497424855054) (lf 1728667) (lf 1728667)) (lf 14093884496544902398014)) (node (node (lf 10478164998020038606860) (lf 1135043453861691408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840311429) (lf 9298276029010826690656) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 101165002326036) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 11342766217) (lf 1144027563506122780) (lf 11342766217) (lf 11342766217)) (node (lf 121510062301381) (lf 15571083368) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 1099005863165591656) (lf 7315497005) (lf 7315497005)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 138546787147792) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 7527046288075924013086) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929432590) (lf 8781289765007005958152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8523735143) (lf 7674674287159932289060) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 116561320345684) (lf 10403029131) (lf 10403029131)) (node (lf 3825508373) (lf 8265096200508301541416) (lf 3825508373) (lf 3825508373)) (node (lf 729171) (lf 6936723446222775697420) (lf 729171) (lf 729171)) (node (lf 13872496542763149099064) (lf 8707800052675719594040) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14295408787) (lf 918828887084204048) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 1008918479602712652) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 103363622961166) (lf 16980353237) (lf 16980353237)) (lf 3227913)) (node (node (lf 12953329823) (lf 1008898681950502940) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 1071972719321268238) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1044925284241702948) (lf 16577847527) (lf 16577847527)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 139651063988252) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 954868684722700318) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 6272640657369000624136) (lf 44535523156041) (lf 44535523156041)) (node (lf 202317522370640) (lf 134151425392676) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 42334217707533) (lf 1008919579315667022) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802505322663) (lf 9150503889449974857772) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 101164465455116) (lf 1630359) (lf 1630359)) (node (lf 16980599019) (lf 8781695117560772362300) (lf 16980599019) (lf 16980599019))) (node (node (lf 10134659209) (lf 113262583201808) (lf 10134659209) (lf 10134659209)) (node (lf 140200551833759) (lf 1135043458425127032) (lf 140200551833759) (lf 140200551833759)) (node (lf 1585320401457315920) (lf 747685509006147604) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693)) (node (node (lf 774711505958748292) (lf 113261912113180) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1044949476249747592) (lf 1826976) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835915977) (lf 1044928582776586282) (lf 136904835915977) (lf 136904835915977)) (lf 3309929))) (node (node (node (lf 1105927) (lf 1116999920575774750) (lf 1105927) (lf 1105927)) (node (lf 7449436175) (lf 9298086841542593069086) (lf 7449436175) (lf 7449436175)) (node (lf 53331750363153) (lf 130851011411976) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104933028083) (lf 101166478721066) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 86863432089616) (lf 1171471) (lf 1171471)) (node (lf 12953526441) (lf 112163072426060) (lf 12953526441) (lf 12953526441)) (node (lf 1007643) (lf 127552744914956) (lf 1007643) (lf 1007643)) (node (lf 139105067245757) (lf 127557308317776) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1946378259) (lf 1135019264605519888) (lf 1946378259) (lf 1946378259)) (node (lf 46734412161093) (lf 9298167931624653324364) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 91269397528596) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 31338833174565) (lf 1008916274136809500) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162573) (lf 14966784056) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 882808891795603516) (lf 15906726059) (lf 15906726059)) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 113262785380430) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 7822194198753371848744) (lf 12282388627) (lf 12282388627)) (node (lf 1728659) (lf 747685508469276684) (lf 1728659) (lf 1728659)) (node (lf 17114800375) (lf 134151828045866) (lf 17114800375) (lf 17114800375))) (node (node (lf 9346855575561) (lf 954849988058529808) (lf 9346855575561) (lf 9346855575561)) (node (lf 16845889715) (lf 1144030865799495764) (lf 16845889715) (lf 16845889715)) (node (lf 9224371956932425629850) (lf 7674584203072756809742) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 140204578889919)) (node (node (lf 10551960965571011592206) (lf 774706000279355420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412634141899923931268) (lf 1004380791356112904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 104463537258516) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 12416524453) (lf 1144030862041055260) (lf 12416524453) (lf 12416524453)) (node (lf 121510062301325) (lf 16376291444) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127639725) (lf 1099009161700474990) (lf 139104127639725) (lf 139104127639725)) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 12215148572) (lf 1335431) (lf 1335431)) (node (lf 59926403964941) (lf 9297933719155262193694) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967751) (lf 747685508200841224) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696983758) (lf 7674692301558441803812) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476787339) (lf 136352529645688) (lf 11476787339) (lf 11476787339)) (node (lf 7852236837) (lf 9372080988917983051816) (lf 7852236837) (lf 7852236837)) (node (lf 778263) (lf 6936741460621285212172) (lf 778263) (lf 778263)) (node (lf 136905641238713) (lf 9003074058645175894072) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 2080563219) (lf 1144008871808172048) (lf 2080563219) (lf 2080563219)) (node (lf 138551351550124) (lf 954876383585796174) (lf 138551351550124) (lf 138551351550124)) (node (lf 778319) (lf 8560226076996030562318) (lf 778319) (lf 778319)) (lf 3195149)) (node (node (lf 123158188531870) (lf 100067101212700) (lf 123158188531870) (lf 123158188531870)) (node (lf 114912455614661) (lf 1004406080929234964) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 765703206855852070) (lf 15503777959) (lf 15503777959)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 105564056305694) (lf 4630814725) (lf 4630814725)) (node (lf 12684992653) (lf 1144019869072605214) (lf 12684992653) (lf 12684992653)) (node (lf 5436465225) (lf 6936804508817045258248) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 8560136018197622521894) (lf 16846332147) (lf 16846332147))) (node (node (lf 81000834017446539126980612) (lf 1008922877850550356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076626847213796245654) (lf 9298086849239174463532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973385289) (lf 9002857861673805905932) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 130854501072956) (lf 2089211) (lf 2089211))) (node (node (lf 12416376969) (lf 138551351017488) (lf 12416376969) (lf 12416376969)) (node (lf 106115691389089) (lf 8265060189303468556360) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958095008) (lf 846764700808478740) (lf 123709958095008) (lf 123709958095008)) (lf 3408159)) (node (node (lf 1026915284114751620) (lf 138550679928860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 1004417077119418404) (lf 13893214411) (lf 13893214411)) (node (lf 128108474212521) (lf 828760198708920370) (lf 128108474212521) (lf 128108474212521)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 105564391890984) (lf 9597689991) (lf 9597689991)) (node (lf 7449600015) (lf 9371900839435329765406) (lf 7449600015) (lf 7449600015)) (node (lf 123709085573325) (lf 6272532573176966791180) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104933028053) (lf 103365502009386) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5301739535) (lf 12885131280) (lf 5301739535) (lf 5301739535)) (node (lf 1116998273120780456) (lf 136352328237176) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1810635) (lf 130851279847436) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 129757942218856) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1302683) (lf 1135020364117164048) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 9371900865823608832078) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 7674647256766074994708) (lf 1990819) (lf 1990819)) (lf 3457327)) (node (node (lf 57728185999399) (lf 927853678659469340) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827885064449117683724) (lf 14161510460) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 1098981673909780540) (lf 16846250155) (lf 16846250155)) (lf 3375485))) (node (node (node (lf 11342520455) (lf 138550680248444) (lf 11342520455) (lf 11342520455)) (node (lf 3825623077) (lf 9371720700947792756776) (lf 3825623077) (lf 3825623077)) (node (lf 102762089264516544363790356) (lf 882793497290637324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 101167015591986) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224988445433233416) (lf 1144001175226662928) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16845791403) (lf 1135043457754038392) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 8707610878401625505806) (lf 8389402717) (lf 8389402717)) (lf 1148555360443547838)) (node (node (lf 88521357615255) (lf 918821190502694940) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302198343) (lf 950367282910494732) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 114359142055956) (lf 15906676901) (lf 15906676901)) (lf 3539277)) (node (node (lf 128104447385737) (lf 1135043453861691420) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629901) (lf 7674476113383164837896) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 8781397866791225835556) (lf 130307497500845) (lf 130307497500845)) (lf 12214362128)))) (node (node (node (node (lf 1597579) (lf 113262784528412) (lf 1597579) (lf 1597579)) (node (lf 59927477723149) (lf 954863187164561438) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532717199) (lf 882793497022201864) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654017630414) (lf 104464611000356) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 7453250302387237781643) (lf 138551552901244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957927) (lf 1116992774689718316) (lf 101717107957927) (lf 101717107957927)) (node (lf 103367511432038938879508502) (lf 8781415867995595816972) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905708339384) (lf 104466221613116) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1237127) (lf 113261912113168) (lf 1237127) (lf 1237127)) (node (lf 12953575583) (lf 1144027567935701070) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 8707908115977032499214) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 1351843) (lf 954857684640038940) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 116009483894820) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274537) (lf 1044926383753330726) (lf 7047274537) (lf 7047274537)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 927848736225869854) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 9298059819944828796958) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465169) (lf 8560136001704948105224) (lf 5436465169) (lf 5436465169)) (node (lf 9224480056519836713138) (lf 114360350015526) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112711552835723) (lf 1135030262339436640) (lf 112711552835723) (lf 112711552835723)) (node (lf 8120639529) (lf 9371900847131911159852) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 8707745985290935238668) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019261) (lf 134153170223166) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12416458889) (lf 1008916274136809488) (lf 12416458889) (lf 12416458889)) (node (lf 12953559201) (lf 9371954905720602493000) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 10738630676) (lf 1925349) (lf 1925349)) (lf 3522847)) (node (node (lf 127005875314855) (lf 113262583201820) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893197963) (lf 14161362986) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 1098976176351641650) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1008900885470511148) (lf 11208351879) (lf 11208351879)) (node (lf 12953428137) (lf 9298275992726942973982) (lf 12953428137) (lf 12953428137)) (node (lf 114912791199944) (lf 8781289767206029213708) (lf 114912791199944) (lf 114912791199944)) (node (lf 1135043461982863588) (lf 114360618450986) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 113810124955787) (lf 116553869918224) (lf 113810124955787) (lf 113810124955787)) (node (lf 16845889725) (lf 1008918478931624012) (lf 16845889725) (lf 16845889725)) (node (lf 2056415) (lf 747685508603494414) (lf 2056415) (lf 2056415)) (node (lf 9335178535360133824700) (lf 134156257230956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 33537050976269) (lf 1144030862041055248) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377215173) (lf 9298167936022699835476) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 6936804515414115024916) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 57727112224777) (lf 1135019264605519900) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323595) (lf 950373883738456132) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742797) (lf 1062957274937262148) (lf 7315742797) (lf 7315742797)) (lf 3473789))) (node (node (node (lf 13490004101) (lf 109964250579016) (lf 13490004101) (lf 13490004101)) (node (lf 4094058517) (lf 1008906383364194344) (lf 4094058517) (lf 4094058517)) (node (lf 121510330671253) (lf 1071944681640542220) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968363702) (lf 129754318340146) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10134659219) (lf 900812289282998288) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065121946) (lf 927851487286640712) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 6241820701) (lf 8781415869095107444750) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 105014166282383) (lf 1116979577059786780) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 14161117196) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 134150351650836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457359)) (node (node (lf 8560118005452542083208) (lf 819747501761691678) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898132620) (lf 76974940848136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 8707628904894762926116) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 12885450768))))))
set_option maxRecDepth 524288 in
private def p32195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29ae086900294d329a42918ef502522992534c32914c91cb6534865714ea405453884f70d4a1cb4320898506161b243ec87db0e6e1e6c3f48ba714d929a6533865714ea405453886a50a321904534830b130929a627b84690d921f643f087db0f461e6c398852d0a5612ec534818f130a23e44fe8449029a29ac0b281091f89405653390138a3a0654808472d8e5a29bc32b9013202a29c40ca8316a02b1cb4537865714ea0c14320851509ee0c5c7f78a770d4a1b243ec87db0f3614b422988f8a0272ebc3968a6f0cae29d41828641130a0c5c2828fef14ee1a948088a710d921f643ed87370f361fa4536c5190a5a14ac2168495092612ec37386e514d20c643038fc913fa05340b780cf080e3c4453650118a0e14da807c60b0dd1403627b8fcd1ff21f6424987db0f3614aa805c51d1fad40261bc83ae9e373c6c36450078fb61f62802c7dd0f1211e2396c3050c82299c802900714e20e544fe81930a6e136c08e831f030d0e564c2839509fe119c0a6872d08f212dc53481951e163f5c5358a7511f2032430080ad0bc631f21cac4ff08ce042416981950a6e050c0a485390a1212c4034842d14d61a7c2cd83a714d212dc1a78475072a1dae3c387db0ed5401e4c284ff08ce190425a9007021a11e2803c4b51fe229dc4c284ff0f0e1f6c3cd85190a553f9e1698fe6a00b261427f8467060a1904291851d13fa29c40a684b5200a3fa23c4c7cd0f1140160868984a00713fc7ff5001832229c27ffc4671ffb12d423c8ffb9e4e3bc27fcc5190d4a3f343738ff78fb23fd63ed87e89fe705c424e86e69fe31adc33785210dee0cac5324fef8d6e19bc7f6c52106421bda7f5c7870fb61cda7f4c4790e5b1e243e6872d02c93f9e0c7811d02853f962c386f49fc71b242958f1b9e361f627f0c12102853f7e23486590ba615627eec64f0caa156239ec7a30e793f6e339869a9fb31f6c3954fd78a1614da7eac4b10d353f4e34487d18f421e8c3e84fd1824219ec15a4fcf8a4219bc37b4fcd8d4a1b227e5c7350fce1ca27e4c11d1de93f1e0aa8186835700dc0d54fc58a1a0d642434fc3877e3c3a7e0c0910c091d2e037874b0fa61c2a2cbc5970b2a12ca7dfc5d50c313ef635b8f9d8cf61bda7c4c1a10b2e3e227c3c1a11f0e0aa425985971f393e1e0d081c505ae19c47c34fbb8aa6151c02c81c69f7301040654fb78af2120c3334fb58ad616f27d9c56d0b793ec62c98618819b15cc36d40c98192002c06644038b26175420181ca9f5f12c40a24fad8ad616340f485bc9f5715e432f4fa98b92090a7d3c58d03d23dca7d2c0e300ba12ca7d1c5870c313e8628384889f3f16e434e4f9d80ca071a7cdc09704113e660d2863904e51d9e3cb87669f2f3dc43a04f9587ca0fdc2774f938da60c5a7c8c33504d13e3e1be80249f1b022405d4f8b8092120c0894f8980ca07227c3c59709653cae0248f2a9f0b056c0ac80248e2f1f5438b4f83864a18627c0c54f0c311bfe37f80069eff060c07145d78bae13ba774c19f1dd13df61f983e309dd3dee27483fe8dc314ec3d987d30f4d1b6636c84d90dc10dce1a383729ef301942594f778b0e16fa7bac5870b7908f60cf8043047a06ba7b9c05f038d3dc63e9874a9edf067c025857d03693db61a48061084216441c24f6b8bf63da62e585cd09dd3d9e2ac802503821564012867d1ecb04ac15c4f63833e15ec31c81b7001a09ca7acc1e3033e3d840d9853d0a7e3d627b0c0090016071c2a382089ebf173c10447158ea21c527aec347009615f41b74f5b868e012c2be83708ea31f4c3a84f59838e100e009820887fb100c26b83fc9eaf0eec1ff471b8f2e1c6a7aac7190ecb1f143b24f53833e012c2be81b28e871f143a147a98e2a1d8405d810d06ad1c0e38187a90a7518162ea82088c03180429f86049ea31b4411c85fc9e9f1c7c7a6c7e70e6903ae2ba86d681d303a400980ea9e9718e43314f479e9611442218f469e973d2c7a3843312793d2e225843f16693d264ad864b12cd2806500838d1d953d167a28eda9e8f251c21b893a954f29cc2d48aa69e8b3b7c3118ee09e8716ec0f9856b0485281e04e84ee940330e43418c508b87170c50085a714791dbe3df876e8b8716a42d28a068b83170c29e85c09e83147479fc46909653cf628e85369e23147c7884f3b812208940614f39873212ca5bac5d50c352dce5b98b7509653cde2eb82089e6b174c30b4f3386023cc635d86b90ab13cbe780818d1e5b05540124f2b868e120c2bc83728ba7174c2e884ee9e530ef427785d108553c9e3cd8f258fb61e1a791c4ff08ee058c790c7890f9a1cb278fc4f902c614a478ec72b1e371f6c3cd4f19877e10aa3c0c52109661bbc27747098e121e0278bc19512e53c5628e84591e1e135c2994497893a125c3734f138a3e0de41db845508493c461bc84289e1f0de428e845908493c3635b86f89e17147422d85090a653c2635886de8c3f0edc1fc461d8c3e151c30e4f07859a051a782c6e71e071cf43d187ee85f719f42ac42f985f613b417c4f018246054c0c64eff8ada16ea77ec5ed1df717cc2ac4ef9815a03e277bc5ef0bea156277ac157030d3bce256808107593bc628a84b509e614aa777c4f508920f52776c08f012613ba775c5530a7e3ba602381b69dcf040c1394ee5833206aa771c0410189) (ReplayFast.packedGroup 6 0x6847b94fc183463f027a5c57b1e953cde0d18f369e1b14847864f198a3e3c620dbc19f036d06d60cf81b486d70d1c1b54371868e0dc231fc46d0c7d041e23781068363067c0d841b3833e06ca0d7c19f035d07260d081c8839706840e545358a3a14d2299c51d0a65071e0d081c6838b06840e241c38342070a246c4690919121e234848687870d2c1e1436d868e0db21b7c34706dd109628f84248a73147429c438586920e12104c1a30411109e28f84268847147c21144298a3e10a2215c51f08551bf629086fc8deb148437a46f98a421be2139c1a504e53b9e0d28ee69e0f0484783418b8a46062a0c2c52303093bd62918ef4830f148c0c341898a46062237bc5210ded1bee29086fa91f30ca447c50cd8d563f3a824c32520913e9e0d08fa69eb308847ac4f018a463c020c6c5230319432e1bd84b2a193111c2f18ed0a18f05bc266840aa18b1804861c5e31bd943061db83fea17f414434450bd8a9216f2242c4690cb612127f2c6791fc942ee28f8379096542e6149829b1c1942de1948129056940163259004a16b1474284845b0a6942ce0a690a78c96429a3bac7e10f461dd2802c4670a0a0c2c80250b18f1a1f82857c5710b7d42b60908144a00b1b240869004a1571dac1c850a9a0ae1a2a853c5050616416281dc11d207514ae28a852aa14b0edc851c50908ae0fe2850c1911fe1427e28e81911f91427633586a50a0a0c2c32387d90d91426e3e48684a0631134318476d833e40c2357c6af0d5a15623afc7cd0ed91cce3af8732974f1f443464a73974e12542498a72a13319cc166869e9f3b148c1978f9c88ef119c23b5097815a059a84ac7b70c61424e2e4904e8eaf0ddc1c9425d8f7e1d5c12e50918ef21c7a39ac5030e69423e34f858b09654236337869aa11704340b2505d8a42417454e4705800e1e5c382508985f2056c302c1a30c09122623484889217242c0568a98a10f04240b25085857e1a32841c4af028142067ec8720a0ff057c63d506ba0d61f3a3c6c7a30f191c9e3af87269857311c61581d318611de63f38778a0fb00e406150798a3219ac83c4f5f83463d7a83dc50b0a6f14740c88536a0f3182c31886eb20ef3ff43db5075899e130c0b24a7788d229da839c43d09f214541da906f0e3e1c8c3f387bf0ef21e7c20584910a5141c623384b9021a192427f8478a03311a480c506f815a10d407c4fc588d23f127dec52306523ef2835c6310f7b1efc3de4f058a221b5a242c35f090929de32b848894cf144436e47598ebe1d62395c7bf0ead0e561ca872b032a299a3ecc68905670acc3ec4a738a323c12532d0570d110e565338a65072a29dc538c32513fb14847de49858d4a1f9247cc5230252055c0c647e58616191c7f14395930a0e54533872b031e0c6c4fe4735815a058a1cac39514e629c428a84bd09f214ac3cc87e70e6a41ac4fe4735872a29cc3358a710a2a1f9437384cf0e6a05cc06988f8a0d7299c0c7872aa0d30edc277506189d6100281ec52120b93f4e25e8ef10c923f4a7f4c51509ee1a9481e478789fa1e1a395c72b130929d608684ff0c923fa2395c72b14ce29941ca8a731fe227f40a6906114ea141483483050c8e41ac8368a770d4a1b243f087a30e6205940848fe0a0db0c7428e8fbca0d7299c1628a6485671f6c3e442b1856212c4159506994ca417c53350678e621e8c3f047878d4a19ac23384b90c8a1e1a782cf0502e1412633d90328e571cac4c250338a424122395ca71072a29cc25e851509f214ac3cd87db0e5641848198a74a0cb136426d82fca06729947f889fd029a299c09082c502860424819506388ce191423c506194ce0c44532905f863a0b141a1505d86563ef282dc41b01d13fc609085231fe141660868fe88f0f11e43c3878d0fb61e8c3e487e90fc21a1437286230d89415e79287c8a0ab0b140a3814300763f1a7fcc66b1ff13f8e28a84bd09ee3f8a829c467069e11d2828cffd0f8d413e33a86790ab1413613e8d86a0971fb43bfc7bf0efd412635586f6a08f0324822c0ad1901410e0568c7ca083191c344503f897a13e4295503d8dce4004295503b8a460cb477a5039897e1694346500f8a320c6c807452789761134293503788da13ba81ac58d0b7d408e1889022a0670c2c0b250318ae206c2816c52320593f1e29183231f8e015c0c54fc78a460c8c7f98fc702a60092817c4bb089e14a2816c31f1de912262878488a057182c3184fa188d23e8239fc75f0e7d40a66e18dd7052236227f8c3291de90e567f883950d3619cc5325027852e382a812c6710cda1562811c6b10db53fd67fa8734a043106c30d46b38d6a1acc2ac448b88d2122a80fc5210d6e0cb437e501d88d21434244501b88d2122280cc3590909405e2b585fca02b11a424247a18f461e82808c50b0db540362c3856b0b7d400e28d80d302e93fc61668a64872b0e547f88a769fd3119c7f44ba78a322e9a7fac7e70f313fce29183230252061a5d3c52b0f321f9c39a87e51fe529be28c900c94db14748084a698f461cc40b2439594ce0e544c2472d9fea1e1a1caca6913fa1cb45378641174e29b4538851d1fae0e541858a7494db1cb4537810d14d940063cc8ffd8fce1f92536c72d14da29ba5d3c72d14de19040ca8a6b14e129b627f84670c823ff2534ca6920021cb45378641130a)) (q (ReplayFast.packedGroup 6 0x39ea917c281050a387290dce2f24363ae2916c577048206da915c34f08ed42c68588fcca17f191c35290bf0dcd48a63358aeea44f1a24912c7d10a51488e3358af4a44318ec773521f8c723b9a79bc2fd1e6e0be290ec00b041108be1178f5ea43709f47405219840e156290bc38d1bc14856229852ca42712f43df52118102483e16491a4a3e747cc1d4520d889202b43df5175a2ea103a905c2710cc948261638fdaa40f07a413250e78c82439a7f5c1711fd611e2902d0dd1de1001e05680a306a61da400352038086030a900c59b205547fe2b586d8a3fb19040868478a3f71a9418d8a72a3f3135c29951f7812208228fac449089e2a928f9c03f06e547c61a584eea3df01ac07d50038636400a8f6c4f30a5147ae7a687990f4d47a6306840ca3cf034c07d51e58b3618c28f1c5870d654786258818ca3bf176404e8208a3bb010c0db51db8cd61a228ecc5b30b6e15628ebc5730cc5475635b82fca3a73ff47b0516b81aa45ac20651d18b721a7a817c6a5205d473e06a816ea39b178c4cd47498ed21d228e5c6150c2615628e4c57506dd471e1a7810d0f8946fe37a86f70c0e0c648df840ea38b18243528ffd22ca1ba406783190315470e0a68170a3830e1425951a7821a35b282bd0570d09127e3c9875f093e1a341c98115057a469a8dfc7830e7e05ca8dec7291e9a1de48b8d17102dd46ee2a4865ea37315e41b551b7896e429a8dac3bb080146ce8cc91b19e3a14aa8d7c6370cbd46b608f8082a357023406151a9895a0eba8d3c069028d46960908146a3470de421151a18d5e1b5a856c2c9215943ce7ec900721e5467e26583d8a33b0a3c70e519b8f261d7c86b51558bc645541e95199829a05928cbc077023e45ea8cac4b10281464e022836ca32312c40a1518f89d60ffa8c6c4f3096a11041a790fca203440423c518b80be072a6e4c6831b9146267fa85288dc31b842f551878d56461633786f4a3070e34318463f84e218fa8c0c4af028945fe2da8558a2fb0edc215517b85aa05128bcc57d06e545de2588146a2eb1dfc3cf5173823a051a8b8c49b081545be21890d2a2db1824207840d093645ae266816ea2d30de423051678b3618ca8b2cffd0ef21a9430486e50932103a8b1c5c90bfd45862848f3ca2bf01a407b515d8b0e186a8adc04506dd4566204904b0dc9455e2588186a2ab132c362515389d210028a8c1bf0cfa16628a7c3d9229b1dcc397514b8d621b5a3eac0d50fa9450e2f19142a2930cb48a251478d4a40128a2c6b70ded450e0568cd4a2831bdc37a83190c0e05d4206913f8efe1cea89ec6af09dd44ee35286e4a273127434451378c121b9289ac59b075944ce01f803907f944c62858532a25f140c7ec877102c613341ea512d8082030a532d0710c922992895c4cb0dc944a635291278cd61b9217bc2f709dd44961a683a88ed71dac23a51238ef2103a890c0970c09447e2ee862ea23b19ac373511b8c221baa88cc5d3083e0f0a88bc3bb07f53fa63358fe8a22b00fc1b65113819e03ea888c5730bf9443e1dc84ee824b04ac092510d8e7a05d2885c66b1fa544260ab818ca20f13e4295814d220b1e647a6816ea20711dc880cf250f3614aa87fc40f20961ba287ec4771e4a1e6c29450ab89f60d3c85584768e131c243e050fb8246009287cc66b21ef1a9437350f582ae0612879d0750d9143c62f1862ea18f431c1d646678af20dba330c6670a821982877c4cd081543b62b08ee49e4f14a47938478a1d7048c08350e98b26072a873c5dd0db11e4635586f88e0b1c143c850e58e7a1fbc871c60b0dd5438633d86f6a1bf15bc1b750dd8f363c948384f65837a3d9286bd0d70d09436e2838532a1b3012c2be81b6a1af12641c850d58d561bd2869c3b50811431e256869ca173132c3655059895a1a7a81fc04906dd40be30586e49fff0edc21243df87be13ba7efc5090a653f1e7fe900e9ec31a948074f518ce61a727a1c37907513cbe084901c9e5300ec01f84869e4704ac02dc05b09653c7e1b190149e2f011c2454125824a00923f3c6511fbd1f6e7a185c08f530d143d447d58a2e431a3e9c4ff20b11f360948fc68f97148c79747c588ce3c8a3dfc5151e3d1ed62798ffe8f63147c79447ab853242e23d3c515205d06ae2b481aa8f47145481f44038346100a3cbc5cb1ea11e560d18f608a5f064478b41738a3605ca101c5150a5d06760ce820286a70d141a94355868a0d521abc34506ad102e28b840a88f3119c23c447588ce11d223dc46708f514b628a852c8dcf1464373416f8a3605ba0bac51b02e91ba628c86e88dcb146437246ed8a321bb2208c5170821103e28b840e8813145c204440d8a2e1032392c7a30e491cc63d187308e031f14380470f8f8a1c3a37fc7d50dfd1d8e3ea87628ee71efc3b947238f7e1c8a24fc7cd093d1e4e3e687ca8e0f1f6c38347718fb61dc2268c7e709a11d563f387548ebb1d743d847698eba1da2388c7970e211d6e3da875a8a771f4c3d3853a8f231eac29d44d18f261342383c79509a1127e3c8849e800f1c1c00347018e02001a0ddc5830337066c0dd45278a2a149a0b8c51b02e114a628a8528854318e408282a104e540662869018a1a304740c346eb8a321baa242c50f09093f962908fe4a19f0b347f04fc98a463f227ebc5211fad3e6e0d18f9a9ee7) (ReplayFast.packedGroup 6 0x147c290861ca55f164c7b952958a3e148c04b805f01d94a2e145828f1c354a1e01983531eaa02d2941c02d1dc9498e032805f084948962e782271f3540862e48593204144f60188ee4a1530e8c7ae509380de39ce3b487129aa739cc6a982951c0539ce13f827d1a85383e30886e89c0f183421d840c9ac306540a14d479a8e358470782831ce5355e01c92949a8f351c6ab828f1c0d351e13b82791a8d2cd62238b34a0a310cc21b8b36966b10ec2268b349e4317242fd4efb9a7e36541478dcc9d1f35dc711828f1d2535d66ba8e21051e3a3a72ac50f0cae405271bc511227938ce1d2856f007e0dc26ffc4791e421cd26fdc56b0ae61a626fac101012a00926b8c4bb040535a625f85a52335358e2da869c9a9b00fc2b783a506dd32962e78577045a17fa641c22b0086032a53dc66b20a100d68198675219a0c4464186d914f600d42a186ab0dba143c3314c9d844e49d2641cc8314f600d481985510046150c1888675209209cc2ff822705f1320e53d80350aa2007c2fc8209190531a625e8c690405323e3de879e990729ec01a9033004619d4824827325a131a6943879e98c7143c288837295c30e1c2dd4a7b83460c440d282f884db15d42bc86d8806b4a2c1368311206619e433a86690d5643348248c9d0ab647fc0758dfb1caa3bec6ff8ef704be1b7436c86410af215ec01a8c6315c229f44c3810d18d229ec05688fa98d332947738c6898c738cc71b8df51dce0a546a64ae18a1613c46318c8315d62b8457892c71249320e6478c83199e3ac47138add0512057c8544c8f95d20afc9574c83888e48940e78e2698c726d44d989ad057e111c912403586221b6432086ab0dba142c27884db206619d4866904905fa3b9c01a85a718c6074c6a58aeb021a26d2631cc63136a320c4ad810d1a9d320e0568b4d168e114c8494c639906318c14a8c8e806b29f44c3810d1a9600d477287470ece358c3148d771ae231ac23283d1070e0d4a6b1cd690512358c1a08d3aa12704347934efb8a2217cc36e4aa7872a169c5534dff9bfe0c4493a90929bff32743559033062214fc6ff4e558d5640cc64e86790cea1be472a92c1044a0c4435592dc9cab17d477d80c89bf7327481986790cea1aac37c820b1bf63bec06483111bf614fc2bb8e5524c349847008ca10432395a930d261042608346465261a59a387272ac6ab0622082c8198dff8cea412493092829bf7082c29f8311206619d4355904924c61b7264ec31120661aac37c92df209d325e64e8dfb192e08446434dfb842e37ea64eccb51c32083c72a4c8b9916084c10c8dfe991732741068c8aa5170c4435586f925164b7e2e485d525bb49d436e528ba066413c355903301d6412433c81c525160b3c0f38009002a40cc25892db8226051296cc179012a038a96bc01f0022032a844d0650db9319e2bb81b2806b00d401b803118cd3c9e25a8f2684db09b418890652111242e4858996a5ab1c9c3d252d3831e061a912c4bd244a1a2a844c26d06221aac36e92d3044e4222969c26d25a30c4417c52cf88ae14ca966ccb9041e395a965c19520154b262bd81b0a58f04343df52c5a3fe16f2961c0b1015624726fdc21d1bf5475e02181aea1270c4481986ab0df243348eb86dd01d6424a844c3110d561be484482fca5830c4481984a30d56433429080c90a224ab48eb5189a31205ba95fceed225903ae287865b01d6405295ec2851afd4aee6f682171b694ae613b8d94a56f489434652b580fa01dc0124ba7897a169c5d3852aa56707c40d752b18036044a957c10d21514ab6776818901854aae80a8112a5534aa49558e0905263502955c291051e356a954ce751aa60a6c7014a75897229d2953c57703614a960208112a317140c058816882d7164c8c5416182c213140b552a38b1219fa950c4bd0a554a7e20684c10a514a7627a84470a514a6e07080df00494a660648c80a52f011494ac08d01894a4e023848ca523011c0258486a51f152c2a8861aa51b14fc30d528b839619e42c986fca5130c643038f0ca50f1ef43175285861a059a941c2f905fa056c104528189ee14a293fc1a503460be2204c4cb081149f631c927b8ae6197a93ccef70db949de32f8579090d49d626c84db05fd414634490510dc949ce1bc841b075d49c62cb81ca9e5b0efc01241898082011424341278b4a3b62091c123031606240938f2ca45b010c916526f811a039a7f6c6b71fd949b627483f8a4d7055c0c452698c9237ca0a9c54f0cc5048e0a98123030d499e32587b4a20313cc88052658e920d4a875c15321d50ace34482b30d99498e26d906505fe4986139801b04113bee2e48efaa4bf1444873c5f90db91efe25a84ff089202b429487bf0f3613343b88f2507b2439c23c4007814e001a92ec7110f5d496e20d8460a4b300e40625257876a103292ac00d1f31494e1858eb894cb12e453252518d620bf2927c0d301f149360ac8272a3af40cc35586750db6475c36e524b8c7a09ca87dc12721f549263088ceaa48f19ac4dc52459e7a455e26d84d9064e455c19386f6a15312e48548478a48716946f45241869e378291fc54f0bfd48f63a18718a47717a43655239808e48de2bd81b6a0f3169483c5235898614aa919c6eb24634004294522f873612ca90dc58b0b1212ca8ffc56d23fd409e90d922f204e))) (q (q (ReplayFast.packedGroup 6 0x4f7e22193dea29f02b48a79096a4d3198493453e38cc2191c6f94ba78cd62e9a9e7c2bf279d4f8631987270f854f761a793dca7bf13ec1a785a50edd4f7625c84fb08e9432e33e90caa7b73ca40a253d98cf60cac37d53d78aea0daa3b7c4bf0edd4f560348148a7a7048404082c902894f46323864916bd1dde22580af0eee4eda86bc4590a651dbe23a878b1e4a1dbc3e490d6a79f169c34343c38bb20f0a9e6c6070df54f2e3dc90f0a793178c2f38914a78f0de422c83aa9f1f0d247c7477781f21c9c3bb53c58e3e03ea9e1c0d30e3e03e29e0c189270d4efe0578cd4a75b1abc9d651f388b20de48f99348a77b15d42b583a8a77701a49a453b98e2e1c329dbc44b015e179c1ec4f4f9e9e03e29dac6450d911bf633c86fca7670c6c87c53b18cb617d436f53af8b4a110c31853ad8dba1b6c3298ef6a75715142ab865ea753010c9b651bb8a7a46ea9d3ce87052a384a6a9cd531c1a39c41418d5ea74b150c2aa865ea6ff14f49bf467f8a96155433f8fb4a747150c2a585baa743486c2dd53278a960d242a8834b264d4e7e9768146a73b02349cb539b82420ae29ccc2270c014e5e02b80e2973b2ef45ce8283178d45e6025917884db09b41b54fe59fca4b129cac04703694e4e1d385c0a723011c9b9538f811a038a9c6c2811ced4e2e33e86771ded4e260e181c500c6165a9c3cfa10cce4c329c2c1c700c60ad291fc3351bb50f6e2a0923e87af0f5c26083daa70716947674b3b8b4a2cea9c0d3810aea13bc35d85faa1bf0e8486f50638972418a9c0c5750b9a17ea9bfc5470bf54dde29f854f0cbd102e06a840aa1c30c948705371844a4dc29b5d37726d54df633d86faa6f718e49aa53798ae615d424653778a82153c2fd537586fa0eba9b9c577036d4dc604880c6a6df081417f50bf863642fa9b6c57b036942fe33590bea6d715cc32e5369870210aa19bc3371bb14d9e35586dca6cb147c1bc8f3ea6c70c847865361852a388a9afc2951b294d7619083429c9b3934730535b9d5a397c10a8ed0a2d30eb48b483b0a6b303548df535784020bfa1e3d0071e4a140425c864508ea0f1c23353558af6197a9a9c42708560de42324a078a421adc50382fe878f0f1c36241538a7e054a9a8c4cf02e523fe2d285a711fd4d3e225860d269a1c24878534d8c1a495a9a5c0090016038a9a4c45920114d1e8cf86ca8dcf1edc3dc8ffd0ee21b9c8cfc4c3233d4d1633e837f1e814d0e32385e30d8d459e8b381fea68319ac56d4e698c8e19245924e4d9c9a1a0c7344fb5869211ac25949538bce18ba411cfb50ad62e22083c11b020d20860d281a1056d205e1be80668ed70ebc1d5856f06e51c1e22584470866254a233c46709f61c1a347c8211046009203ac819102e0092039c76b07210006039800100e91a1e34384930d1d4cfe33586090dd6412c92b4833906620d4012485190a2214c012533d8cf619d4139533b88b214d299cc92721f224a2915c4fb24554b860d092e0a5df068497750978a06425a88cc4d7223142ae25b90aa972b173c5ca505188764142793c4f31e4d4a2e149928aa33313e48cc4e298a4238a28bfc57922fd4cde2c38fb4a59f142496752d3823a4b4a641c09119054ace01e92b2835706640d552458c76153c2a4861b0c7a1bf23c3c5190f0d43f625a84f321f940b608e902c8327064c9224d61858a04846b04f2d89723aca742c10d1d0910a6214842707023cb299ac527089a4cce3cf87bd0c6540b60c7902ca36713bc88cc09922311f6633587d91f993ace85384cf20093a5e0ab85230d6214442774e8589e612d48d94e2988d60d2433784b29c2338a4742828d052e3842742ce851d660a4470c48a990b6218c2f388a89c533a5c71482891d654cc62a585430b7922ee324864711754cbe25484ee90b7178c2f2885aa1471fa480386c49c4b0d1c1a590a29bef141c80a4c2b9c4a30ac0ec81df1bed4cb61a385550a86197c80a532b825e12ca990c08126414ca69548d6504ee3522993c61908554c960f881b2a64713b436e4e25988e390c0e88e24a6430d1c1a483aca63f12740b841a7834e325c10d8c8a85e30bc4277531d8d621b727f5c4ff1fd54c6e290846b06924c6633d9314a5ff07cc97f531788d60d243399315824212ca989c2d302853fae086814d1fd52e5e09482b8972b089c2ff4b9397262e5c1448b94a62306dc12f81b4a61f3c842fd85cb0de943c622590f0a61b141c243530b815602b4507517f89060dc2366c5b122fd17462c385d10ab11b1e36384c30d994c262f2862ea60f147c28e85231426037455a52df829a4b7a7fac52d1fea05ca88dc73f0fe2446a5dccbc1041a2f625becb7d04322ee2982c0dd0c222e42981c0d301ae293a980c1a503460c02117c091045d319e0218c66a5ff15c402181b2a5fb2f041078b80a5f716340e252f98026082297bc58d054a071297ac21d17d52e362b881f7007a06ca5c4c5470bfd2e1e2c981c496df07345c48b8703ba076c5c692e916dd4bce02f81c2a5e300ec04152ef8b1a4b82976c059038d4bae02c81c2a5d30164973c58d038d2a0e541831b13fd4b9625d8b00a5c714742918196a5c3071c00c8558a5bf1a9453952dd83820ada968c1e700b2164c0e352cd8a3e148c07452c780a6066a0b1c14d09f2058a8f6c4b523d91d3e3ae874ea583) (ReplayFast.packedGroup 6 0x359c13b8d5caa2334fc1418dc0aa1f45a4232550daa1a543c6a5827f1c15543e14a827d1ab9543670e8d6d050639eaa85cc41071a3a9aa84c56d0d22197aa83c3bd0855541600a801b01cd540e0b5859301d24a3c30e861b1f3a14fc359533f88664cfaa80c60929c953fe27984f509f22762882c14d220a14b2a7ec5030a0a2d3a95bc4bd256d50ae185942aa9f713e40b194f99fb21e6c296542b8c8e50aa8c4c14d097a13e48c454f7897a441a7fac14d1fe953d622480af29e7424496ad2d501f153c635b9069076e128c1ff841b0df539ce2af838d000239cc1a954ef827a50ea3e8c4bd0b4a149c3e886849beb0b4c0a3814300ae00ec6fa54ed807a15c40da54eb88de11a408954e980a200a4077806ea9cf41c4086878f0e6605828f0c00b01cd3a1e8d991e09ceb3a1c7048e79051239d2743d4e71c3609dc74354e784ea09f470954ab833e52ac9884203897a080aa72c7791ffa44aa93bc50d24ee40722e5c5cf0b960bfaa71c423084e0e040714d439a860a1c70954e18b2e4702808c6ab2021537e08e818f028d516e3bc8f4d28b53d0e22a8f42a12313d4224852ca0df0ed421a80d7081a424483754dd9afe3a741478e2ea9b711a42368664a9b3064408e90f4a97316e48cfc081269144ae207840d093244aa825c43d22d61e64a5c919e8ddb05d40b9849b093a1334267841120961bb2a6bc0d5029a05bc39d872320dd535635b86f48f53158c1e887a8a9a700a42ae83d129a30e341a954cf845a4dca6b2d48908a22c0a6afcd5f1aca0a5c6a154cd821a0c1c63254cb85a61a7aa64c50f0cae408aa63c18f02420b140a3807f0f99531627c852aa087032482153858562152433b9384a987219ca5fc1210ce652faa60c64b1e4d52fe1668820a8bf05d40b9849528bd45ae3bc8f4d22d54a7e39d929f0efe1244207519f8a5a080c260919ea97b13dc296440ba1de1e642054f1f8cb23c7a9a6c433269944662759118a8f70564a3d5475896a51d231fc6770c7d48ae25b922a893f12fc24f4dff89fe37fa956c46925591ea601987a8a33712fc8cd51c7896e471aa5dc7e7203152d631c8664a9631e6424bc31b092d4d4632b9208a27f0c6c30594b0898b0bfc15c85931f7d125e7a69351092d102e06a843d296a080c26284c1092205cc89f840aa33f12548cf535181a64d42a5cc4c50a59467e06a919f0819097612e873aa96f07a41344d71889e35c2a5ac43d0a5a43bc3cc54b38c0a0c0aa58c799263f3d347fe86e90dd6133c98f54af8af6199224bcffd1e9a0c6c24b9002a95b192ca084bd58f3214b25becb7d17a9439e35890e6a95700442ac54a98b5e1a7aa53c5730cc952961a08e14a80f48dca0381b6a94709bc15a54a186960d1c200549f8d8a0a34365549d8d4a1b2a707c31b1c1d526e237846d04e54d869b08eac9c1f1a94707910d0fde12543d093eca21b383c3f780dd2219526635286e8a92f0dfc2125369876e4da2a2ac44d28a952562f286caa9271a94a48c31b1c1d43be3bc8f4d01aa05d40b9849b21dd523e08493d2a3e311ac8f8548d8cd20ae2a45c4530405522622684531255521e2c8861aa90b10041fe83b708c5520e7008e2b042e3232a40c077215928065008edaa8ff13dc7e6547d88da198aa3dc26f020d51e603c8144a8ef17e436f53eb8c8e4faaa3ac4f308e941a628f9068a2e310f406a87791e9a133c2659170a8e70d94243547181ba255aa37c0d522d951b618d90e2a8d73ab43608ed0a8d33c4c2dd54678ec61eb28b5c0d522d5447e1db845528c20ffc303911ea8cb034c306916ba2d6126c20754638bca18caa30c3b708aa468a81bc5591e6240daa2fc4c50a5151761da945b81aa45c294fc73b1e9a1dfc3cc929ea8b30c1c0b342fb8cee0beaa2bc5a5266946c627c91b102c5415e82b8478a8ab10ec57f545386fe12caa28c307231542162d59084a89f486c2de544da07a2b3aa25c609137d1a363468685051a0a4c0b254498aea0dcaa23c103008e044a8bfc04922fd510e2269442a88b113410154438f3235c2818c5a5206151062438667203545be1bb8d710f321de48b7543f808e06baa1ec2471b6950ee6148d9503a236921b0c11106c150e6843901aa86f323c31854358ca618fa40bc1bd102d50ce0af8c80a86340f4569542f8c8e4f3aa16c31b02e5508e3cd8fd9284550ae9e787c9200e4d0aa14d03d1351509e1859342a84b15d42b99014a8470c2c8cc5421886e0ddc06e9400a33f1e0c39f816ea29b507ca04914d233d507e282830d0bd25024a0ed0670d95506e18d8b08a833190424554178a8e17f2a0ac7eb0f261a12396d0f90e5a418aa09c5530bf9504618493fca81f015c012540d8c8a4f7a8aac50122a91f16056834f0f89502e4f689d3069e277a77fd21b1dfd502628180b102cd3d3e7a78172a80f0d8c246540581aa500e0748ceca803183438453ffa07a26b29fec5e50d8d4fee02f80e2a7f30624062436186c23ca40c4929100994fde25686f4a7eb178c28280ad0896059c9a3c72f0e661dcc3f19346a7e712f49f6506389fa418a9f8c10900d205029f7c50908ae14d20fac1f504794fb627b852aa44f12f491347098c621c2420753eb8c922bb289cc49522714fa620b84b29f57121c7d5901aa7cf140436584cb07a54f963de87dea37b03541da91bd02cd)) (q (ReplayFast.packedGroup 6 0x7340f1895d042e37946ef95c51b42160c02985ad0f5a1ebc3b1871106a602bc037495d9b6236bc6d68d9729a60e342c1895cab835704ae592bb2b9b15ec10595c91b6a084c6ec55cb8af6082c32b81b70362519c006929103de136426d95cb0d3e19cc7b18300ab970c5c199869f060619cc7cc55c98da64ddc301494d929a02ac05789dcab8f07bc35055c59bca0e346ef55c184165704287901b1dd215f480a55c18c024aea6e4c20b2b823722ae1cdaf0426374a6e4c0471dd215c42bb81af03de3722ae0c0470416085c6d98ee90ae206bc6d781ef0d0636a26e4cdeb1b923792adfd5bf1b62084c6ea55bf843e085c6d555bd9be637a43418dcc929b253405888e2ab77153c30155b988e6237c05580af13b156de10580c8ab6b3d4c245512b8e7e1fc439d877f01aa1824895500fab163c0c80751f988b247e48d151d18ce60b2c8e847498e9206aaad9c05f01cd4a4e0259292ab63065c08e9108ab5f43ec25955ad858a19ec15c55ab8cde423435591870c9e1a7c36e85c90d990f5e05785e907ad56a61bb8439081d43fe30890feab4f1844a9ad53523d9569616a81468eb31d643c155a38a0a0c3491d55a1815646f2880c6452201567e33791448eeb1dd436542f782ae13ba17ac2f505ed567600980c487f7142422b83faab3716e41d755998a1e13ba8d0c319213d437e28585330cae395453b81112ade1a6c350867121be15bc1f491a0ab2f3d348e155958a2217e4a95559381ae5392ac8c2bd2139563e1d3869eab1b01f40a2558b81a650b296ac2f925aa0bfaac4c30521154b560ac8f98a37b4b542964435829a02b421a91bca50b02ac9425587822a44e415e8142ab0b15bc34c55838236050aac0c41b0c39513e2b8944eaaff15ec9ca557d89660e7c0a3557ba67a3fb2abcc1a503420ac2a68c55f29a155de0ab86b7065a0bfa76cc4a7095e128490d81fd073e16fa604cc091a2d34566278ed9071a3b22604cc09071a345237ec1c5170e1bf2abac50d06b20fe2ab9ceb71cae55c61248e3aaadf29b409d8fa0aadb19cc16690990d3615b4a5a556ba9363b9c31e84eeaad302040a355678b4e18c2ab2c08f01890f4e1e98623072150060fe8148968f035ca0048bb8c962d1a45cc8bb1171558e04c80e6aac3558452f864b14a55586323864914a93d567aa80baaabf0e3494353198a424c62aaec5a91281016e08f805aa82f14f4a0b4f499e92556e32488de919339a4597864b164522e645c864b1191521e25985d3290d55661ce8082aaaf16f433984b2aaa3143ca9855479f96422aa9bce891c3a073c71d53a7819214447764fe59d721a0c7584d5f8d563f923d5cd5f0f564e9a701c2971c0539c61408e749c1b383413d82911c09383670682851ce1519e0f9876c80ff0c747734035864200d203cc07900fe4dbe0128f8526dd422e27f908aa81310fc8b54f97832214e27c4c2d523a13e1e0bf80e892bb519c2d6495b826a12ca4acc02d258e3e5c772494983de3e22498c231256524867c393889223159410e913c92071de47fe90d309321b923e8c66b0fa123be16386730569237ea9b895f12b624c448183050622257446f86a50c8e141436487d7205a3ff49d988ee9207257c4ad95512aae257c4ad89310a16144446f8959129212f481688ef029a53143cd8fd912420afc481825f12220c1ca044921926240b447789210636551aaabc9312aae408c4af86b10dba15cc33186390c6a248418e82c502420ad2aabc95f12b655464ae86610c8e3ae418588dea92b14141869494a3f70c6c7f44ff7888e14b24afc9312aa23fbc4af902d11de3fdc4ac88df09f205348fd895caaab433c78395538076044a905c673063a0b4c09082b5241242642b6920aaaa32484339893105a60c7409082b9205a23bc7f7895f0622482484c865503d20c6c7458e9f05120a2c70f93951add553e29e858d0cca1a72aa1c31d06853fde49881952a8624c47fb82c712413fde49888df1e7a14244a4900b12ba3fbc4af8ff7061e553c488549f8cda3b9a7fbcf3d0a12252446f830b0d4a13c42f18f611d123fdca4f554f819217a40588c7d1e7a142435e8600aa9b161c30c853f0b79552e6fa818aaa93071c004801500b24b6a71ec3251d3d2f6e5ed93891c79551e498831d058a3a2aaa2c32d21993fa625e8fe8aa8723bc7f88920aa6f54dc4af5541832240eaa9fd10f0ab154f683a9126aa7701940e355398cde4522a9bd03d12413e7e16a8f9e9f7707b47dd5535a9ca1e62a99c60b263d54c636d86a10d361624357552f823e01e40a3552d9d6a38741088e56aa571ac418986dcaa533ca4a2053878a0e3ca49c355278ad61a82a92c0bf01820092a91c66f0df55486a908d371bae0a4c6e15521aa4234d41468d3caa430a2c14c8dcaaa3f0f2c1c58352aa3b0e841b5551b8ada0a84a275519841617fa704c2a71c113e1e1538f869f1308c40d84e798112386e2e2819c9c133e240e480630965356e11c826a992f004c0058082991738246458c97052e09f46ad4e099cf2382470d82871c09382613f82991c1139e66a08d450502352264bcc8b1aaa0a146b54c8b85360a541418e78990b325c645821f042a32121d5d2971aae0eaaa8bcf8f004a01e41d55515832a3cf2a2ec7791e9a0534a2e51ad828646b40a45513aa260a3c1418e76aa27) (q (ReplayFast.packedGroup 6 0x305e16291a4956740b41334aa584ce06545524aab892e2b2a552caa513491b8631786a70d521b82552c9151e7a14248238ab0921f033c47c490b954a42d413392cb0c02242c861899a921742d406492cb12163ee48228ab3032614e45078459280a2aaa485d0b52596180448790b5121640b47bc490ba16a4b2c48582c50242051c0348c1723c62aaa60bc0d50c1210fc60b4aab8c023f2c555490ba16a242a7e5cfcb156d430e86189a4a3c7116429c50c58c1244ac06a86ec954b402c5548f3d0a12431455251c5a38a1f5a81ac60b22513f2e2f190429f731804487c90f279237b2485c0c9121632027bcc0c9261632026f3c32f26f9308e6119115029136f628495149a5f4a4491b442f9ef25382039c4b7069e10bc1bb8072921b05340698d2e888347d44878441121936ce0a691991f9605c26d7cf1d212d36ae0f692e89b3f367c0ee8d809b5304849cf4da789623bcc0408f2b0289368e28f84b29b2f36dc8268dc29a730c44aa14d31805e5342697c0ad1e9d31fe0b7879918eb12542944c278cde548c8f186f6984b0a945c34c2380920db2610c1310965306e95392c90db1305e8b593c498234b2494981ae886b140c21a4c018c2241ba2add4e301d1031e2b7915a804f30946ca802718323782015c02b00e1009e2ad8217184a082c6988027018e36540f79467047a31ea063cc25018e36523b0c2471b01031e0638069004e34c42ad82170416098463d8dc7008648dc6f387611dd2150411e81e3180209ec6de4c019dce0b648bb939a8ec3082c02192371bce371c1498d3884c3082ca3340c7804e34c42ad8217041636cc4988bf125fe308a013cd31069a156c10b8c250416009c1c3838d07121d84063826103de08f40d7803d17e1098660a833b04c11d863b08c6d182a010406191ab192e33741238c168ec348e4023893117e2308406480c307de006c95540c7804e0e346988c25018e34b44988c10818f30940638d948e17464434f40c7804e0e3469885dd0e16031c49882931835031e4988c26804f009c698855b1b66085c105823d018e31d41998262818f0914126824b18de31fc9578c52804f156c10b8c250416031c013802f182e1d8463691ab048e33723b0cc17042e07c41238c00818f031c2c1855b042e30941058da70ec207bc0f18d9b18de010c91b8da3052609ec8ee8d2f1b3215048d28ee68ec330942ad8217018e1d842c18c1700a207342b1820b18da373c1a983c501911d866ca85830416078c6378d9719bd031e6d78761039a158c2ad8217041636cc0f18da918de337c2d68043011a1eb406387631b5536ce6128d949b5f158c2ad8217184a082c1238daf0f5a1d8c1a983c51b66078c0648c6c9b6703246374daf839a158c10585ad1b2a36a60f781e31b3631bc3418043246e368a60bcda7182e078c60a4da783ce07c46c04761839a156c10b8c25048e1d8460081f11b2930061058c1517e230046cbc04323551d862f394d124ba1d82698c55b042a376260cc20b21b1156e6128d830416156c86c8dac8ab717746128d83206a34c40e681ef03e636bc2ae81e31b2e160c60c838d069a36a4105870b1b664b1c34180470ab616b463887ad0ec63ee2698cc251b06082c69894671b5d34c66128d83041650fc81a8c19184a360c1058f531b5a34c48eb8c7129a61d847b881af001a4b240d88db30a824b1c1438da704e60a7c6cb932580a6160c0ec819aa58f34c41498da89f7300bc1c6835529a211c41e2811300363ee295dc03d035d40d66128d831bd7082c959426183f209826f2c013018536ae1e283529b4307a481a4c25842236d2385c20b259215ec91b91dd039a009c025803d1b563094a3381e31bd657146f28da10b06014c038870b24bb3dc49634deb842e36b46d78d97071a534c0298dcf8ed21c4c0384dab839a082c63e8c7717e2519c0f1856318f631bc1c68d9d80a601c438687630bce0d4a4aec4731bc1159e4ae8567041636749598c25984a085c60c4d9d8ace082c2bb8c291ab700f49924d3b807e47222b3c56712bb36d41078d9492930f3407a893a90471a64339866d04e51d3e19d81fb1ab5159e10595c122f2208c340895d04262524adf8dcf0aee34ec02392390366375c0e681e303e6159c6ce874f2b8534ee4a495bf00d2082c6d5494992ba208cae091790416156c69d8577129237aca3386a09bd715dc36986031b93153c3324d3b842e1a048bc80290416377c69d946725923794ae281cd03c6157c6d0858300a616b492e80709a77085c69d91791bbe56e46f5455b8416156a4aed5c122f2082c6e4855ba4723ba42ad857712b937269ea8dc9041607bc19d82609b93082cadf95d12b8245e46d68dc91b66159cadf857710461a0410593d5008e06cc0e681e303e6365c6d7874f8b060e343a74dc9ab7e01a41058dc8904701a410592bb2b9a208c6d98dc9a47236aeae881489047573410595c12576572c6d591791b5a15dc4118da903de4e54698815f08e637244ec482384164aecae688231b5e573e341894cab9715dc03495caab9b082c95d85772b8245e403482132b9a573c6e795cb9dd2572aae8c1ef254d573e10592bb0aee570477495ce8e9f4b1c3a785acab9f573c69f482383e6208aae7c2130aee01a4adc8dd72b9725240a44dc9815e237a4aec20b28ce00a40238dc9035e) (ReplayFast.packedGroup 6 0x434c24c913a907b20f440680ed0a3a214698b886a907b5454076482b887e4312402c82b10190f4e0a6817281db0f4c07688c5100a0cac439480587a62034076959f11891fd621f912a81db0f4c34788490dc6203440f8551003e152c00c8873262e03b431093048d1f0f4c3478c8510191a3e0c8880d1166422479e8011003e142406288b1208a21b2205d4e517a90f4e347880d12be207c3fa843d0a4a0d1c1a4846108161af440280d5107a214455483d323da215441d879f0c120ea43de91e4900b14942308019003e039440f8b850fe9102e29284610032007c072881f0fea10f42a885430bf6201433780d71a3210f44d2840b20960c649e649a5907a178c42948058a8615442fd852508c2207c21e8805219226925c2c43d1a39257e406868f2a72207c3fa85250022154400f854b018a42242308617170a21b421e895f11612e16008801f018a10f4455882f015a183466349a59a8623323dfc7bf015a0c140b0495f815a184466348059a8622aa3fac801205a2014400881f08623fbc40987f510230374308831b253e1bb2347c80d0d1e0d1c5c288111caa257c45987f5103e03744008fef134a204a5c2c019003e22cc07287f50a4a207c06e8e0f102644dc67648b38a464c5c3fc468f903e203429288b3170a44dc347916b105e183463f516b8d1e207c308904a8d1f14944598b85226e207c21e88550c121a3c29695930f3144de7f78196970b006400f88b301ca207c008802301ae2e1498b9137022a20cc40f80d7087a14940088023003e0064347910500e944de40f88b301ae006400f80e50a961544714862123e922ce40f834b08d63a5c8448879226e4224459887aa26f148c08e8fb50cd21a9421e85250d1e14b43cc8ffd226d232e06e942c909f1434243482b8d6e15442a5861b2309203640f92452492213c45e880d105631fc303887527b218444654c7f89f2053421e80d5253e45ac63f5249901a49144278019003e03949248195112d492640f80d50aa2152c92e88cb0c42492292ec46b06924c6443a524590ea007c00c8858a42f19140ca8df2916f191445b521581ba34a28fac60d19d547c6322909aa2df07f499843d3887647b43ce875f0f361dc427984bb06ee0ed41a783d322dd47867158cd5041e39aa5e0c211178145b6286932ca22f191444750c3a61a48e46fb509b8d92401c84d4e0381ce06326a1c81f0aa2152c304861708c23b4a642d08910e52e4e5c992a904f60a146a14aa9a51e461a0d3c1a7190922d673a88b51c06383245ace75051a3832456c28f1b6d21461a380110046007c00c88451caa2142347c68f1052141427f88ac8d1f13dc27c84f30d1d22ce08e8e2891630044011801f003201d2457d2171bd122b61a388c11caa22da347c3470022008c00f80190d1e3954416488b8a1620fa437c673222d20fe358883e90bb19cc7da485981ce23e240fc81f111520fe291815723e1207e55488b110de22cc41f850b0a1e22bc40f9205115920fe55488b110de22cc01a88b50cd60d1c81692cb107e22bc25e881f09f248140a694c5115a1e6c3ce8fd90f264054243864102121a240b282bf060e216412f885c90df45b43cd9007103e430c45784f7155222c423583490c8e0c2c7e6886f263222d28b6c81f155222c486187a3115d440625e9100a1871af45548e1310de4216008802302263582709c50726592e4e954932904f20a0c7094aa9955221bc86182c7210a22b42a885550a96150c18894ab1725445e28e8fb49727207c0868b93262d444e1638d38955342140088aa8a1bb07dca7650c390de42142a185550cca4822844c673211142164378673211220fc1a38e551166404c84250898a4604a47da5085915e13dc7f788b5103e3fce18d92de9f97134c26a921a9f73136c9914f8f8d62422279bc60d163d3c7628790149beb0c4418786009b5f02c40558950959715b4aab4ac78af652d2561c2211ab52af6089800923c12ade3b983d495631e84a5e4aab868e3952554c02302252a9679b82090a9e09ca550d24504e5285e28890689207182448149a58876569a486c44b121924561d783b106ba3e3a204c377086e1824204912690c73c0cac5486180d61e9e96582668e6b13ac1fc418b8b4a18c2035caa104ce1cd450b811d154a2b0c03584f3122a218c430818f298e0c8c7f9818b134a2aa46fa87a721ba2b1a3abc67704e20ad239ac06b154a2b0c5558ef080d724545528ac31566285c3ab8ab1089242443cc806b156e51744d2406b954a2b0c48a8757156242443cd8fd9089213d455e806b155211a45508121217619a43398ac71596269484b873505320a2c9134acb9566285c0a689a48eaf2acc50b8abd00d62aa44d28aa5158613e47e2810f022204242868359122a218c4308daf0a5a53ec3cc80a11e9a1de43ab8455156e412c06a916d0c0e2b2c9ec8aa09b5f245455284531585368e6d790908eaf445ca8b45ab89f248521c9c0ad21223c740b0406b922a2a945618d71154201ac1ca8aab142e2a9456189150f4a1c9c227839300d2444c47c4393859204740a3818f04cd01ae5558a17023a2a9456189150f3a1d7c3c9844f097611a403585ab07261d5c24c8aa10ce6421456345ab8b3616ac563909915411d5e1c9875706ea368c55b4aab954224543cc903d15553de6aaa826f11dd))))) (q (q (q (ReplayFast.packedGroup 6 0x432432289bb08ea0de4892415d92e628dc51a87eb145e28ac28c90f90d4a1cb43f49007078e05747e64a0194022cc28b5d4b11de1280649a8a33032e27140a692cf2b162c4439d80ad0e463d3c07b844500d24d2458246f5813205fc9a58f870a3e0ce418c8197226246e486d8269259e14cc76891d506da135c26c916b0dea10844ad84b30266232433091f5140227145198935121a2c428facafd137628a4486892aa3cb0b5434f51d58102402259bcb370896111c49f4b379276114c59b516b895a1bcc2114ed185aa0bcc34f4b938f560b645c94e0d9c1a330476283cf1d8d25261c58948883b147c250841d09dd39d67498ead051a3b52706ce0d1da20f3466a4e0d87960f446644d6b812e038a6a3c17f06720cc41648f908f571eac8b5928b1a8a0a446b548b5916a383473a47dba262065a04cc17f1ce24d2c19c826903fa07ec0f9809905b20b7c16e81970fb614c4283850902264604856876b1a8e2b3c2258443123539c600a801b01c51f6e19c817f032e09a49a58f870a3e39c419890ad29d61f6c2774e71867205fc0cb8f870a3e46e427791d5077e038a45ace711169475602e80610f013ea630c8fbf1f5145c6a428464a2d71eac9458289051a35223c0c7810fb710542994099867209a40f981fb03fa099c7c3817f032e1f6c0a284a500ba4b64071808d012e0264121856b22d645c23edc33902fe065c13481f303f607f4133934b1f0e1f6c0468097012a0264121856b22d653ac8b847db867205fc09681971f0e038c030801504ce4d2c28f811329d63d04283921b05e614cc28f841508ae116417880c50fb546e627284a309aa0ce40bf81970dea416c2995171832e4b3c0cb851f22e214c4283842329c646048c3c00b256145c627786b11ed516162c28958a2d715ac82d914f0a6501b6038845100d9453e284850b1e410bce339866f06610bc617982f0a26f00a407a806ea2570e24439511982ae4752886c0d328e144161b591b92b09439e8e59186a1a713dc25e9231225140068009128a19319149ee4c43871a310a862c38d06a942f6046841b2b6538262588e089ce700bc739508989f24412842c1a12a0521ce01b887280e713ec0395057824256b2822c5632a3d2aa62888aa886af15a41ab50058cde1a627fac5c9202d07ae0f592f69ecf18d4a84495f89f253f240bc6b912bd04ae09588169e3f4c9c03a4e2589c64462701c23325fd319e1208c66878702741e14def8a1a3c7a6e4ce2500e9350eabc8f66800f0d140034ceb887e5192642c43f28dd31fe25c905697ab035c9a74b858a1a501a554c31121cd281e0ad8a06934b12eca22495f8cee50d240bc07b102d233628393c086af00dc1ab48bb8ce2163434f48b78ce216c434f48b3889253ca458c50311621334265941d212d22c628180ad07b2453c3b984cf0fbe1b2a456c14d250922ae01c91aa8c7f1ae431f487b807202440614879a59256d2439c56924ca06aa438ced71c56077c626486f90de48f4488486f80620f3c07880b690db37c46f686231bd1216614182871c5d2156286947290a714fc6e44845a57a352a091c1a30016007c04b8122907b191c45d483b8aca4a0a419ccc91da20874711481f850622b2409cdf11bc618946f647eb946a28bc3228a328cff150485e446789f23fd2219c3d11d4d049e16994de81db12d48024075886601d444f807510d6207c233807501da40f470788a281db049c03ac0ed0d0210cc9d288330cfe01d4233816d103e007c00c80e50fd6230440580d50c8e34aa3f5c7a30f321fac466881322e21f92419d28f26c520be18d910c905b22dc460477d9d9e3b443118ed28cff1554219854301da1a0433f8e130cb919fe1a38df7210a21c41a38df70866421443c921701d901d640e80ed086601d441486811c26421440c40758866207c233882d0022008c00f801900ea4c6c707882e8c2f565413344338cfe1df4093c0ed103e15442a588931062228c30b86090d0210cc43f93a3024d10ce40e8011003e3c2c44380c50866200233fc67f0efa228c418d03d10d519fe233867f103d1fae25e814d298a1e647a688ca8efb1fac23380350efa207a40ac0ab01f11fae2a8854b006a185c3f592cb11891fae40f860908ce05b400f801901ca48523bec67f10261834825467f88762042310c0d71a1d10263be87eb0811119e233862101da148c340801f0032047442c867e901b143c41f468fab6249aa310c32d02ae007c00c811d1c05119e40f8467109210ec076868f0c42215430484bd102a13e4402d4370a511a3e2d2883b0b36169c990883088cf119c41c46218022008c00f8019207a20ca233c4670c42211407686810d7a384a310c81f2596214c34786210c122152347c4710aaa03b434085430d7a197432285510a96188430b81951bdd18860088023003e0064836883288cf4b2c4294433815a335a076c68f086620340768011003e14740118019262e20ca219c43308ce20144514467886620347f780ed08ce0454437887a88cf20347f7843301da20bc40f95150a1222aca6b8812886710cc233819501d9145e139906488cf007c00c868f01ca1b8c40f8611103e119c06e8cea88cf15442a58620886703b441e8509103e221c21980ed107a141c447881d029a207c28b850b113e1a942848887076a119c3f4877b0c12) (ReplayFast.packedGroup 6 0x131e2639158a1ff0c6c06e90fe96b7182c3068b5aa98f064408e81408e931424834441d80c21284277841d2ac518f63a4835685ef148c139949b0c7a0bdaa55c6392a1952066208e1d03be3ac2a3cc1d31c755106a2092a4a5ff4bfc73b8e0b05223a027c3d47904ea3e1aa3cce7b05163572a3bcdf3053634fa97fd2ff1c2a0a1474e5473a6e648dc36c40cb8012004c06554718d620c02a37c4db06010d261a4834b084601d20d9d21d03655196356855882e713ec0b946ad8a1e1ab432986daa8bb0c4498e544586362d82a20c01b001a032aa1ac4692b315076007802102254caea75932aa81f00540048112a80f409434d4d2f8a1e43646978f1c891b143c24654059a5e40527d1c5c91f4548c6a8992311a954f7613b8e7ea7ab006c00680c2a79b53749e682910526352a9e6cd67053638529e4c57b23b94f1619f8deca0af3fbc19085bd1eea19e437d4dc788a6119a6cfc32520ad363e6c78d9f1b35363e9e28dc7039e363a9e2c1d303ae361a9e0c45323cd4eee18f8342a74b11446f153958a1214d29a6c5811f7d4d26100825aa4ab114c319415580ae03a4073815525a541be2cb92ec9ce3055c17f4dd78c1a41ba6e1c0d7269936e69a4831d066639c412f8d979a6e365c9d292552a41365e69b807f243e15049ca8d929a6f365c69b8db927760a241468d852afe36fa69bc27704f609d413c8dd71b1255fc69b4d979b8636dc6cb827f050234d4abf8dcaa09b41346db53bb9b6e36e41458d32a74b54849b690289e33037c78c53a3aafe43743504f818a923e02851c6a521463d82925c2f924960bfa814d0291b8636241478d36a05340a46c382951a6940a6144828b1a59364e8148d93052e0a346c34d939b960a246c9539f8d624e762889476a70f01a48f3537d896e3aca9b5c7e10e6205829a7ca0506362a4a6e2c4eb02b23e2c2004dbb9b1a371413b8dba836b15040da53499ce20c3c1a153318c9637ca91fd27520ca2dd41398ee708b200540068083232939c691f83350676097c1628dd9205a2a0c35b86fd1b4a09141288db519da08847388d952af609f46e0532d823e51e2994c4e90de210aa993c50d20294c8e06b90fea1a3063c08e954b21a12af6a828abca64329b408952278896178c3ba4a7b8cd612f491384c314f54ad616792b502911efe22491ed021a1e6c7ec87be98eb1c7c3918f4d0f3e31d40b7462ba27641dc315531b8d6e0c0a985c505089602b42f18775212d4c162d284510c614bfe13b827b1c5d4bde8288b18a5bf08248ef815b09dd21be10e886e9de716dc7794e8789463a1a8d9d1b303194b1e25185d320494af616886cd0d4143ce28290f29bef37dc81f8fa0a2330cb488c52b180ae106c95452ab8ac600cc1a952a9812e039a949c56103be3b92947c05303a201ba5c4c53d17113dfe66a8cc90c52333a7bed4db0d3136c60138c7d1b62083c6c846f38a1a41a20c1c50b267502562c385c90c321bcc37892c10ade12cc0c18f7f269602542778f7d18c63c82945c50d218149c62b881f30b7d3dfe02e8f7ea4d715c40f985bca4cb114c6f1525d9cba33141078e20847f15dc11f8ee8a49313e4a7c81608eeb1334267877507b1444688885fd0aee22d2922c729092a565a918ce1504f2382a90bc1bf0571485609082bb885e0aea8fac505212e178c0569346a3ab09146d24fb5858e3ed49044fd59f6a3f52490c921057546e62b7856d2029457e2298926a2a30034041512584aa38ea829c66f211a3ed62b6869e9f0f09e46b64ed18d3a051486e87aa9c7304740c881869a8f017c9384c8b8cb2358a5f2c13b1f552f86123824f1c712486164892085db0a3414587b482bb05741768be482ff05fc0cb4bdf8ade54725c9c3a322292aee2799226955f1a0c5574a0189c611a426a91791eb60e841ff415d879a0572410c46909420eb41d783eb22f11fae325864715751e062e4861a8deb0104a7542df8da60b7a377c46908de554a235c03908d611bc046940e878f0534352900e85db0f445ef42df8ae6536a157c53d0a7e18620aec3cf17c102667258edb03b2314200cc019003e038a00bcf8702ba105404c817f1ce24d2c28f8339032e14c422b845904ce09a476883c709460bc400b8331059219dc15782ed0d620b7c37781ff273a04e4121938726d62e4a377c1f11eba4d548568df702250bb61e3817f0672057404c8f87032e09a4768801706620abc33b82c90946099c22c84570a621054738934b0a3e13bc96c82dd00ee52040ff8f5d046a06b40898df70dba197a00bc17f06723e1c28f8419032e14c4251841509620bc4134826708b2115c82d809926961e0433c86750dde4b64176956505ba005c00c805f00ee1bd40ff824302763bdca20866119151bd611a81ad0bb6413a1e3c17f02ba416c19c83c729aa0cc21e3c17f067202647c3815d032e09a476882670a62106482d8e712696147c0909151059220847da84b31e8211b408990ad03e22e4c33081759dee54aa0b9c4b720a5057604c817f06723e1c18c80cf0dea0cc484c81211402065c89890db1a8e4b3c29984f102ba05d458a8b2712722ccc4e480ad097219140a68dff02e6042439d81450e46457a0bac175126e271c589814d015a562c7a7873b088a1c8c58393bb01ed05d687c87e90fde3c9439e817302ea053424a89bd1382)) (q (ReplayFast.packedGroup 6 0x2c0439c816f092a127489c82b30f8e1f242ee94091fb22c5c0b390bb014211642f184d521821f3239cc7370e7243cc3c98109279e4f4c54346878b4a114483586868a27130c5928b210a7612f494e83c50f32144c7fe87b3114e40d459347b3898628bc3d9897b898650c2206c62f0f6e1ee43bc900721721032373c41d0965130e37384c3205a25ea261c6e7098626c44f4c2d302420c7454744c38dce287c96589e909861f3427a8447006a27bc4f584bd28b214a250fc6e713621b9c4f6920b13d64f8c373920b13d640f44f789ed06361b9c0ca8fe913d1280e0ca83428dcf40b45778a1f205a2bbc26187cd0dce295446f85ab0f363f643b88b5d14220b14090831d140619cc420c8ef057209bc12f88bb1081280e81680350b561e7c3de87991ffa02b42238a5714a6182c8939567275e133c5018a39291e484a5aec503148213349db4aef89861b9c3e688df15db112405690910f4a1c9c9274a558dce40b426187cd11be02b422490910f361e947ec8727249e2954185930a951f19cc4779099057209bc2c681e910811b9e81686e72596294401a84c30f9a237ca22890c8dcf1b9c57686e7208e130c3e685e309861f3446f80ad24a637b411d8c80933f187476e46e78dce40b426187cd063a267c0ca8a5116be237c225814d061647d2373cb61151e411c57688df205a130c3e685e3208636e45ae844b0bc648a437385a715de295c305862a95df0c6c57746e788961b9a821c7cd11be18048214b63823e051a5aecb6314a51b9e91480ad0bc6169c31986e715dd2ba62f3806a951f2d8426187cd208e2ba41678a8f1e7a0b3c35b83210dee4d8c33a86790a720cec91f4a8f96be2d74a158a8e95d32d8482386b706422ba479e935d09b60c3c37b93630cea46448c38ee70c0a4c6a823c19515d12d865b0831d058a130c3e68343061e411c46f4b61a0da40b40ca8a5116c22d7a836c4c30f9a41b45af8b5d06164d0c3f087312616237a9d9c7a121214e7e0c78ff0a1a34c5c8685357a9624242365c5e30d96474e8e987d6a61f0024ace530986362432977c20725dd4b6e3378dfb261d494e3e686010192178c66a5249815a22ca8f5d35308c122c62f1844b11614396215908189ae13a436d505f8d4219b4332500181aa0ddc21c91be9a7340ac83b91288987130c69c91609fb714141858647213534e60ca84c296c70f1c5b14ab9ab163c0c9d944c3878a14ec2618ab915d20b1469c4ed18c824f3a55cc3c50a7627a48168a5116be2ae45ae8fef16c32d841e388de95730f1429d84c315d24f445af8ed115723de6187905e9da327a4282902d14a250443f08731115a237a261c3c50a7627a48168a51029a237c768803516c2403c24b84c30e5229045548ab89da3237c8168a5116be0c2c19f83c716c23fbc7688b5c90c7218c8714ed18cc24f4475c4c69856e36ac84c4b659ac2305c084806902c2420407e4b578b4a2d1e1bb8b469677114483c4a9b859a1a740a28dab057126361668fda8a771f3429d898c933f04847bc498d938226c4816897b153627ac25e88df08a6522c3cc879f092e1ef44f7803527b227b430393092ace267c12f898c95372a6c4d84add864a567a421d1eb2b1514ee3e6853b108613e45698add0c2e40f45918b25164e12f430590010a552b765698add059a19cc517956d216d2b7681e86b1059a19cc09084f9145e2c9c0ab88f90652182c06782b911be06e4229852d0f321d54133825906264d5a55fc313273d1ea63a887a8908714ec4214a7d808e42b2421cad3207a05c2420c1c725da002496d4171829a2c9c18d860b263e1e64a628495092643940b847b3964e3fcc592468d86162c9229dc7cd1da229f4346853b205a295452987e50d4a528a29dd02d14a61af4824853b14ad17ae77e945c8a77182c420884311be114c3d18c690f321e7c7fe87bd224e40acab386a90d4e16842d2859d140614ec51c87b327a617ac08480ab060e4922346ced114fa2b7434688df16760c3c81e84f9157e034c22995a0967740f43308b6316ca191c929468d95ba053427c851120922d8c25e87a30f321e6c3ce87a50f3e237c7a687791fb21e4c39387bd08a633ac069924f16ae4224050849d223e2cec3464add89f22b7446f4ed1953629f2575c1090c823b4254dc2c502420c7433982b911de4264ab68aa9240d29f6a6e946d29ba2bbc57587a30f3a1e4c3cd8035200e2bb457593eb28224f3c54d825f14f951b68168a1f0dc62bac91487a30f323ff4a3654dd9fde2bbc81694dd143d2ac655887e0a9bb537427c814d063629cc3528aeca9bb3fbc8168aa9143e2bbc188831b15360c1ca6bcdd929a70ce474f54d18f365312a51d03d14ad51663cc849711bd3fce27c8ff29d0f43948e14e75a50a133ca4a4b4b894a44225a2c0ab02c12c36335946c95bb114ca58852c948302aca2c49d9863654ca3e6cb0d0f9a237a452ce751d5a3a4c144828b1c4655fc6bb47cd914a2d2c3e68b4529fe114c2968799205a125c52048a78d6e229a3e6c9d914821f3456e4b498bca37b24eccb0d032a3cf426c89d929462d2a4ecc8df13b23a1c1e38b48a947438456e44c9829a562a263c4c9098d3a1e9658b0c914f055c291832d22923a1c78648a5a07a2b723e6c8a7114a2c340c88c170f9a00ec6b05159a94655526c7c5c11b1d) (ReplayFast.packedGroup 6 0x1ac441b88390a16147447694ff145a16ec514848508b20d8450d8121102e4d14785855914560ef422580ad286a559465945bb94660e1c2d28eb12372286c2dd8121268953fe20280d701d218746864a1196ae2c22343c68704ce28448acd02d14252846343806b04ce0654809890b205a28648ac8a10a873404c13350d182423eac80d86770c720ad27edc4bf0b4a3f6a836c64b0c922db2501c64b0dcb14147e646878d0e1b945014323858a0c8cabc852321a1280e501902d14b6297481a8a590c1650e4528810d0c96451c879906ca8730c7416281210ce60ae4234830f26fb097c5ec906a940704845958a31165a148c1948157126640d45948673059a0ae415a82711c0e2cac2828893112211a42cb93eb267e2c3a372c6e5063a0b141878a028dcb428451a8a3726fa28cc476860b0d4a1414850883710724cfc515930b145e451c6e184930fd21b92985c2cd0ce61a9428281210a3a11a479183190dd21fa47ec90071f9a190431f930b28721a72791c67302423d0423482cd0a3a0ad415c82710b2e0194791537da14228d481ac5050c8e3f343eb8ffd20691a1e9be868729fb40b4510537d8d0e2b527fcc6470a0a3fe2343d4fb1436427c18c819126fa246456c85050d4a182c99f86e9159e1fb485a93ef0efe2b343438ad0a6fb2ccc49c8505267e2c5485a8b0914da4df459354fb861e53e60ca8dd8a42f19f490b51b38a4646ca38ac7151c3553b609086ad01d653b2a79c2c9032e3f82a76d4530ab153960cb8dcca9c7484451d5095a81210fc84a51c181564702a70c0c90a1a4ab2a6fc20b04cd4856286901d20d249dc33b9214a9bb1a94a4a54d189fe140c3e654bb862654ac93f8ef6a94712e43228eb292f717944bd88ac96af10fc5ab5219a06e31ca862d21905fd25660e8895888530d242144fb58ce63ed2704c55f218921be043886e90f350fc43c44a5894a3822543c6b7150d4a4e0169292a5570f449554fd589623f52822c02f2089270626189c09c4b13747124da9858a36a203cd27f00f12f762a4954e97b72f745ed53f98cae55429a3c501268d4dde34b951aa61b15ccae448ad8a0a22b2942c6391f5540de77693f886c73f6494242bb8a0e14749868fa105760d8c8dd937710ab056c1dd90368577141c28e84691f423eac42a86770c72049415d548fa3724e827e1d0d921852336986850727f2233494b8fc2a42b11a47e28fab0c724852a3dc10f28f51d263a483811f091a1e3088686a807101406b9402a8a7147c33e9452924309c4490440b887a184420549218242248415a546d81d244346894f238a3a5162177c6730a3a0b3409081451e464c5ca5f947b1f0a00949d783bb085e13bc15b82ef057151669f594451f0940fe7c293ea8b5f143c32b8673059a1a748dc94bf1caa0d1c53b881706262afc784903f0b5e3bda797cfd9200e1b248cc86411e5d217603a851f10b951160888854a49b0be492682fe9b6746646d98fd9092a5342a0cd5051e013bbe647902a8dcf055c29186e69b4742441c98da31dde1e6c08484cf069a401ca0c86c89ddf02b48488da30f3613343b88eee8dcf19cc373406180c210849545439a4364faaa18c59727d711a46f7850d27c73cc4a9f507381ae41ca887c671204a3cc488753afa0d21aec798902528a54d0e28694baa67f02b491393f4a617136c0a59438820f043c08352dd848e395a929c2471c753c5e86c8f16a47f0d7c24547b98bc61ee2914c1bd20d53da67b485fca427081c1028559004a19f496e42db85b60b8415a51f5a0d60ae28e0c0b1129546fe10e8c72a2b312dc8a344278766109a373c6e711f144e608b8704953719cc0908a9a9e6b164479a50d58b723e2416a8da6a183053485cd5472b1541b624987e9227541ae25985972a75411e83a86e4a0871424121840107fe116c7ad4fd19ffa44ea6e1c10d1b853c6e81586690b361a7a77cc2cd024219cc8ac4eb3a16211e2734c56b1b4138e64d887b49c0f19cc09082cd2ada0ad21fcc5111dfa0d9c1fc4dc38c9643ca6b1d1791d4d1f1625b87c4992f03741bb8437237d2e5e0588a4496c3142422b90c096bf19ec1978b96951f2a3c80f4b5da1aa17bc8274b3b865a3c32577d149151f0cb42589108950f0cb40ab830294af00e464b80c487c30f841f784ee94ab04fc6ec4a53802a046c8e04a399e364fb250fc2d504d1218e2a48862936319044c6497ba0ce1b1a48ac0d71c0d218e2a7861a8f93358c2ac47b9888e18ba3d9c4b51d651ce6306868781ae56a20b8c171030b130c59141838a1214da0b8c4c3030a25ec593866b02e2237c39c86870f9a4c2451791a121c62cec3f68b010efe060c6e18b168e730644517868d829a144e18d886282e3130c4bd8b210a76111c25e929d0f4a1c9c0b88a2f15a623e40678ef911bd0ace196868e830b130c28982b3145e04740c8868d164e14dc7cb84db0a1238e40c287cd0632033c99f8b1708b2237c59d8b008d1b144c26182b32a8228ba343c509216a14d4580842d08ae16945a38b168567130c592814d11be0acc55c8b268567130c56984c30a26237c592888d02420cac9ec867b0c0e1984734868d05660af415f8fd105722a1c137868716024f4c040810921e61ce43dc90f10f991ce68c3845b296e2452343c5a5296e3b6a159c12111be034c0a685050d0e))) (q (q (ReplayFast.packedGroup 6 0x9c415c885f029a244cac584970e7e1ca43f8908b212e130c55694c90b7601aca498ab48a370bbc15d851b079116ee28f81210ce611a442e944528a648a481f451b858e0c74339812105720c3c5eb937c87930aec1778175093e2bd40a6851b29920f2228dc923078e2bca1e4c4c321161ca424b892285df0aec0ba849f07922b1454e82c5063a2b040a6891314ea130c28d831105dd146e560806b0c8e1b9450887e10a1a1cc484b8aac866f0cdc74443c98576127c0ba85bb063a0f2428d46df863605347fc89632b16125c39f87290fe2425c88e8b4f20ea143408490d08b77146c187831b066e3a242dd8af0866f0cdc74f45bb857e097c53f451b95ea0b145b4830f0a36097c549451b857e3a2228cd28520350aee0ba849f04ce146415d8b2d1642053484589d90e510aee15d85af15a914660ba849f029a2ca4a47849f02ea099c56a81210576143c234889311221ac418988172b2a1b745ec85ef1dee53b486592f708ba3ab215dcb2b05762ca45968ad50d4a263432086e5098f3f1c3eb42bba08e2cb20bac49f05764b2c35e88610a16147426381750ce60484a6182cd131a4c5c32783132a562f5c8478ef682eb1af443084c70a361af4430814d0a3205d40b88a75126905d640087fd126a205c23483130242142c28e85bb1256432c0ba4519829a146485c81708a331af443083130242142caca85190b764c245884519ab2a142c28c86df21ae4c2457e46dfa6122c2a28cc81708d20484285851d080a10d4415807515fa0c6486594ba898f131c805850b0a3a1462365caab21bd146635883130db6195c433886b206e2b4a263d00b1232131c0b8814d14ea2b5a263c4690a16147435883132b2a2b5c2638acf159a473c056844b08b21462263c50b0b76131c08d812d09123e647c3451b829a22844518adb0a3644c486f898d085a24e4593864121161f4c3948495092212dc7a687790faa2c2422c8b1e8a372b6c598814d127229d459384690242142c28e86b10626146c365831308d22cc428e8f0b157e2c242d28eff1ba5146e598814d127229d4593881706261ac4234812111462284285851d0a3616ec15f8b0915163c2c04090cb27a62c5477b84350dbe2c7c79593c68d972c5405692188a372cc449c850b098e2c247858b15089610d40568e89163e04ec22c88cd196511ee3358fda87930c3c177c31b1d3d0aee24f82ef05750e0616981210ce6305cab68c6885df404c2618195029a53ec03591b712150aee86282ef05760e0449b83c921822c921e4c14d126e11eca22867302423d0423494bf0a3a4c5c79183191056403c58e86a30e910e061c0814d078e419c46f438187921a9428283810d9624b21c0c67302423d0428384690a0a0b34a5f851d262e053428d878d26ca4d141c087f50c82196432886e51e6215643f083bd0e6213bc0b28f8502124f6a3fac5071bee46e434e478d8a0a4cfc585451b829a1fd21e4c51d262e52fc305930a8577431417782bb126e0f2423dd30916250f2659792cf1e162c745ab8b0685771a94282814d0a360aec464866102e21b945f6810d228e1f5c3f084d1294612dc398878d160a05a423d8f0b07910aee0a68a6d0576248449a42bb94da053415d892127ea2c4215dca6d029a4b3c78582bb0fea2c6a15dce130a0e3fe45088dc3063204ec43e82baa16f125c39443c987922c42490c4690a3a141c7fc8a11063204ec7d58fa10c6a24826e1ca11097e5642534c2dd05c60ad2508c5051ff2191c18c86e521a21f840848a6885df2ccc50882ef127128465998505166224e499f8b15259e3c2c5088b1e85df141445188a1029a4cfc58a85091b862c9c2348f23288a37bc18c80d307a61cdc7ec816502123f141774dc3829a42cc6e191b7092a42da862cadb218a24628e7cacf086a2b42862c3c715b1419e325908b190b419c37247f58fea18248e78c85093a1dfc3f6913aa16f1cdc584816f239e033c7898b1ea08f0c6c7fc4f15876e55d25e9cf31218929467448a13868237623e4c46928611a1e22c83791e2a0eac66444c58cee09c485b449f8d0e127c50984c522b20b4c18a8bd717b21f244238849144204843399351213226347da84b3211e294432786af021a3bdc92f8d6d1d6a290c7958ea7069e0f2c51d839b1d591f265ec8bd705a6063c7f38323024e097c6dc9389274654da262ca130d0e127c1338a31023a2b5416686730a462cb444988910d62055c18988f9065242dc17f82b9098a09c4102820700be182c0738bd328a641ac7ee87c894271a1c24f9047205a284c52e8a5929fe294408690710f0a1e3c7fe87330c1654f2a7fca2114ba143c3058817063a11a40908315109223c4a7f8a4b28a652ea823c687093e099c8238a30a91f29d459050479652411c590893329ce02b4aca8b0ea08f055c358811d0a46224c234850f15aa23e41948817083a12cc33e94ba893f1af428e88610a16127c80592cb20f620e441b90df145e40de08686b1062654ac36d8bd71ada17d42f7813b025a40948478fdc8b7711a428e83870b4a523c7584519a06e32ca263c4690a3a0e1c2d28e891d6204d4a4744098cd618242048377098d127e35e886120f64b2c51b8a330cd6182c24f8a2f021a41c43c2878f1ffa1ccc823449f862616ea204c66b0a3216942048377093d16ee9658a370c16) (ReplayFast.packedGroup 6 0x22fc06980dd125d22fe47680d71459188645f86209187093c72b48bf81d2343c06980dd11b918864bc88cf01d21882456c97f0b4a25d2451c24f1a1d21ae30689e690bf27841a789d49093083c65c4847a5a238ea405c8d701aa26fa403c9a113b6238406480af19711fd631985a71b711f8e2328eac8fa7252c2308b43087e3ab23e4c6010dbe3ad23c7cf4708be3ab23baceb527ae3a9a399c50129391b960f48e3a8dbf17ac43085e713bd17ae2f291cc8b773a2470e953703b64b4462044c189822ba45a7451b93e6178c4ed44c18bca178c556447b8a82153c2fe44458cd61a948f8416989fe418c3c787890e661f740b484cf276910266ea91bf1b110f260588cb4857750947b44175a57606bc023814882c31504add40f782c203dc43582bb06220c6ca6b416181ee21ac0b0840902ea082ca6484c3021a40b447880ab062211ea177cca7195e09dc646416181ee21ac20481750416058406491c1118505864358409098205849cf88f082c321ac26080f708120aec0ba820b015640b452c866b05de144418886b102c2130c27f810d0c92299463f82bf0b4a538c5024161858a0c744248847024211a4a22947b182e058415f8a0503ce01dc15c80251f0a1f4a177c40902ea02ac090886b058a03dc288820b29ce130c28c851b140a21244238511102e0c7490b85ea82c32f24a708ca881ef21ac20482bb02ea058407b91c105de0f243728962879305348e086a507921b944a589232b46433c3f081090e6251421e4c6a5029a1b7c4a595a30fc2248c39882c51fc204248c542ef881221ac177902d14b50bbe20480f712be05d48e0816110d60aec35282ef09820c8c86788f114860424ad187e10e62489c8c542ef85761a9420480f712be05d48e0820b0192058443584c1205a23c4162820b14b2290c32385e92b460bbc3f082bf0e6228149088a3b1fc2111408483c885df32b4654930d195503de0b0886b08120aec0ba82ef01ee258a177c2bb02ea16ec435840905de40b447842ef85de05844358409057653f41698323024252fc78390cf00760c7477c88490ce60c7447782b904e201647c287c90a3e292c28f861101ae03a49688b90867b09dc65142ef88120aec19e896112c63fe418d886b08120cf4405880711e20bbc260433d82c221ac20482bb02ea0cf407bd02d14b62bcc09080f6867b05d415d833d10d6102415d902d206a2962260c409144240b4435416190d6102415d817502c2053426091c112be059c39987e30dca258c4a586a524751b964af814d10bd1b7e0a686a5283e1dd45a644c182ea0aec204886b02c213044b185bb8d4a1fd2260c4c102ea0aec204886b02c216ec36f920b15e51b7e15d814d10d6419c26145bb82ea21ac26082bb08121b7c0b08af302420c74477827105a619cc15c88bf031e16ec18d946c8dbf05d443582bb08120cf40b044c182ea0aec204886b02c20534260896112c6248c53a82c50986143450844c182ea0aec204886b02c2053405584c10986419ca738b66898305d415d840910d605842608b6715e60b1418e86de8a3706a415f94a48a334364a0244c182ea0aec19ed0b7115905860c788f114b602ac28284c10986058499f8a4282c3063c4788a5b041602ac19e8def05a621244238519024219cc18e9099131a0ae42c686410ca2156437287e10e6205840848fbb028914660c78a20867b063c52d850514b23fe432394e706321b9426187e1288a1434398816702c2052c08485191f562e1435c82fd067a48c2260c10d26d6280a07bc0ab092e034c38f872901ee4fc40b0449f8636446c465447b997213046b64409857605d443592cb114606542048a6d070206548b0851b04160324300847b129e02c42f38cd488f7082c06485e525863352204c1950812404c261810d04160324a6886610a363d2466c80b1129a528c4a74409832a142429a842d27de42d423d849f12ce255c2048942893f06542848535085a4fbc055849f16ca2b9a23dc195216a053428286a5292a1f8439888ad08f6421c6b0447b8d4a249423d891a8eeb191c3ba48a3a596228a461c3111971228e6de90130986082c0868601114640b452380b10bce3354a208d7c9147082c30084c3021a13fc0ca864b0bca528c45182d3070235f476f8e992472487c9ee8e2a9147082c3308d7b288240b45cb8cd290d7537c0ba485fa16e059a3fad49513b21f5a3eac10325491dd664288ac8e9302ac058892c857705d415d87490eea1f5459682d3118a230c0ba820b062225940558cb901924f543fa84c3254a469a3facdef27f11f565b58b2d02ea259445687330fc61fd45a887d5295a130a3fac14d27e91f565b5817512ca22b43978723015625ec3209019167e1144927477582ea2cb44b28b690eea082c0a68a750986143c055831117b232e435892ac8fa70eec997477596d22dac323817512f625923a4d4df032a458428d819522c24b2c1058601041625ac6d78951019217a466a451b841602ac94c44c1a7aa4a9224fc14d01aa205438f872128b63f642608a40857705d415d8a5d205a2cb2177c18f023a415215dc2bb25960bbc2829013098604340ca902d1b7a14e4524842d016217a49a383c98eea462a177d02d14c50aee51b90a115b50ad6069892882eb127c0ba82bb05de146c56283c9024219cc169831d056a)) (q (ReplayFast.packedGroup 6 0x89472b925b1d6e092471d8fa71483188c75849db8866343a49dca551d112486647929c91df0a9474f476b80724dc472b84a51d621e9c3c744a5874e1192221c45308850aa63d884ef26521862063ce1d18822f5c5ec81cd290207440ed8e3b1d121184232858d094a0de415484b2809f38746208bd717b210b44778ea7008a013c0e6948103a2076c06383991c763a243b5858d094a3cfc154c2a92711013e2168c41005a20ec3a3871108a6013c2b786291d61013e620915b070e01bc027805100a6343c71d8fa7201249ba477ce1d18822f5c5ec838b079621cc0e6948103a2076c71d8e890b1a129497d81c7053e01945659026816702cc22480ba907b387465c8c41005215d41a38387114e20f407a8ead014a0e842b08eb0914f38741078b951cad20f665c859f1c3a00a405987190e861c3c9498eb1107a343c7d3928f1c7520f65ca8e571c3a32e4a74824f039a07440ed8eb71c763a247ba858722c606846128c271f51209e70e821d188200a40368525104e3ab41d08eb125261d1c38d8a651a1e496c3c748279c3a08742b28c4100522f5c5ec80f5079e189405e8eb70e321d0c77281cd290207442dd856f1eea161c71d84a50d2a3ce2412c577046a356a403c56300da14941a98623010e3adc92d8d0e8fa7088489047c981e2171a156cbd717b2092471d824d03ce3dcc9798e9f055a165a3d3d25b25a2290a1a9c0331eaa0d4a3c7c6231d6d1dd611a834d28ce0ec2052c06d0a4a1dd475892930e8e1c6c5328d0f24b648946ec8eb71cae005c05247758b3e01b42928bd717b215ac5ca8e570eea02cc38c8743250607340e881db1c763a247d6858d094a1a54917477581de1184687841b1f4e1dd238ec0f5079a4a1a381ce1d188200cc1e892ab043a21cc3b4948103a21c7471d8a651f4e343a0fbc58703ee42ba221c4470885171e1c483cd0abe4a1a2aec55d07a2557a2cfc089010e290472b451b8a4a119475680f5079e110e226893a8867093c75b4355849a395a054c3cf07a23ab41d18ea6814b093474f406d97ae110c41289db104e238440387d30896082c7568465070e01b44c7843307460e9c7538eb10abe167c2d389f10a36089c11d82351cae32e470e80a50152074c0ee8e3b1d124b4475b85c7033a1d4c3b2870306aa190c75c8693026e42ea28dc98f13b63ad428d83d10c461b6465c8eb727524b44a3c8e1c8867263c4ed844b1d5a3104219823b046a32e470e948101de07446878fa71c7510ce620898f13b62f5c5ec8eb50a361ac436c8fb92a56143c21983010f1e32e41198e1d2902076c9bb8e888f1f3ad405083d11ac6090a219c221044a520465c83a1086501b622189db11c2112c75684650102110c403825f039a238410587d317ae2f64620806d044e08ec11a8e5719723874077883d1bb2343c753819702fe038493a8a4680db110c403825f13b6082c3e98eb50a361b640368cb9044a08cc477406d87a2376475381971e56047403681448887110c3d387c88eeb55c475b475198823874a4081d10ad6368471d462184d23e4419c95371b71110e22194f904d1110e10581cd04be110c113823b046a395c65c8e1d01121dd4453850b0a0e49d49bf80810ea251242ba8009229e3adc8fc82490c4238ec19481ca8ea33a9c9e381ab0f021d0475b87510b8e06723bace57039a2f5c5ec878f0eea310441e8ea723924f5c0048a6d1242141c6878a47802e4b6417f86b12701248607788d6907b00c404481ab0e821d1c3a8871b033a299405d85c71a1e0f3475b841b1d591dd60188e57011207340fe81e71d6238ec2b0913d0e8e091c38d8d0f017655cc20d90db0eea3ab2221ceb50886248455588a709b2136c28585070602291c0f781f3046645e45638e89218e32e47538eb91fca27dc1e8883c948f2aac6208e571d6a07341058e1d048620ec3a087511c36021404580c51a1e002402293c724dd248622183871d6a073411082251c3a32e448887470ece4aac7538a471882229c57383cf1495229e86b8621114e2482523c1fd07463ac43f1c6291d59110e75a878f0fc6291c47785070fc638740e6820b044a32e401889110e8e1c6c3b38ab51882110c573cead0a62376255ac1fd222a3ac475383d125560e2405d86231d5a021c75b92b11a1d291e75a87e30f1e291c47747e384663d7465c8ea70fc60f444e548ef9556310472b8eb504be07341058e1d048620ec47787410e8e3adc3a887671c36021404580c51a1e011420d8aad9d4e41147564aab9cae07c40f382431c76355c53ac2471a1d291e0e6820b044208141128e1d197200c448887470e3614dc79e8533148e31045328d0f20b64fec00b8eb71c76094c74f4a4782724e5ca948d0f222a021c5238ea694cb021c07780b28887110c525c0f511b5292614f9026948f0f4405d4a43a4a6343a4a8d41b14511f8e0f881f312a101b60e681f903de07ec0f28c411c3a3ac471d8053005a4a4c3a3871100e201b41c387e28eeb0f3c1e68774948348946874a3b88362dd2508c0171bb1280e5878b21069e2c0a4bdd44b139109ae105826a92eb38ec4afc2551d6d255e06b89be92a3542c758494f8a164d9a221c44b08862362490c61d1d6e21ae305886a91df08ec75a86231d6252dcab848cda0a22ce42218b42918b110c4a547d388c23ab438387d2917f) (q (ReplayFast.packedGroup 6 0x83c65c83f1079b189c7564357855a38741e682a5244a343c1178cb90166079c13240b39d6201b41e28c41290203bc059838f2a160fa475642ad9c3a0f34152806d055a55cc03682a51c3a0f341568e3b1d6e48940fb42ad8ad63adc7d38da11a1e518403a88c31f5a16340f481a10ad6173c80b92e125f63f7431f41999c3a0a9403683c503323ac42b083571cae0f6c71d81d3055a32e4252c3a7247a44f2156c3c507e20fd41568eac87b70a941ed8c411d6e0f340f3839503ba3a241278d0f049a23bc97943db80da0f1494987470e361d9c1d38d3107b50d5e70e8199079a0a9475b92251a1e0d5c89243db9d4e0fd465c43579c3a3ac42b0806d078a2f5c5ec822f1ebe32e40098085006202ec38c87431dca07340ee81c703863a24153c595054e41aa0ccc1991cae55cc1a98eb683330a9475b92251a1e0f6c6d5912482171d940cc834506ae1c04085813d1ad90f6e03682a51c3a0f342e790170a22489468781a30ad63adc5ec8c4107b607443a88e3b28c2163403a88551ebd0f6e1ca82550dc90f361528eb700da0f14105823b044e32e472b83a70e321d0c1279573049a343c74f8fa71d62158489e81cd03ba3e4474442a59d6e3ad4152820b079a0f6c72b8211256638721edc20b07b6356c7ac853f1c763e6c0fb43db9d6a387410e839d19710f36152820b1d6e0f3475a946714810f366208eb71d6a38741e68e3b14823adc0e880531d6a0a941088e57043a32e410581f700da00ac0fd826480572f645eb84a501220f6c01544a5808a46aa015cead1d6a3a9c822838b0ed244b4389802b1ad90f6e7cd85510a9e151c29f91df034602441f7826705e24f8c1a180c300124b621e6ceb51c3a3adc52082a504163ad41088e57043a32e404882090aa2151c29f81a317ae2f640f492fb0f2a071c09280652aad0a9675b8eb5054a29021d3c0311f190e6e11291f6854b0a9475b839b03e608843b642a59d6e0e6c0368eb71d6a0a946208dab1c7607dc0fe8057012e4e5c954946125e2020c89993931fce09a21cec0391e750a9670e8eb7054a32e41d3839d1c750e9e12a82531a1e0e7e5088e9e873b38740168bd717b23e9c0f4858d1a1e071c97d8a6500ca018c38c87431222076caab8e890ada2922152ceb7054a0e6e72b957306a73e9c45142a580da2f5c5ec8225054a38ec31282531d5a3a7c8ef83ef05e10a961128fa703d2343c1ca92fb03b63a24152834984ae3a7a156d12b1d4d07de12a8d0e816b0e9c0fb40b38052021ca7493b9016902a6789861a814b0bc474f406d8152029441280a90a3632e42cf8e1d055a3ab41cd80b306923ac4036820f1cae489468780f10f923a9c2ba91631d6e3c4420388dc80db02cc1568ead00da111c4cd4349855a3ab41cd83871c3a02a4052851b1972167c2b58d4d172a3a9c72b820f069102ce1568ead07360e1c70e80a9014a146c65c80310b3e01b45eb8bd90416089c0598e570e321d0c1a48ea71a9a3ac42b0913d039a074c0ee8e3b1d124b4475b824f1a1e3dcc09b8596869315a41e68352855b387405480a50a3632e40368525085a1194230839d0692180415688db11a6083c72b9225172a15cc24288df23da1e7c3de89530c0e4392156c0a91c3a0d2430080a500da149423283a31d4e146c65c82ad041e02bc72b8b950ae6121475c87cd1bb211cc09c8d6c855b0d24052806d0a4a02a4232839d08c210b42ee899b055a181c31793b30f810ab63008eb7055a10aca8384d709d203342ff42ada44a0ab472b4349814a01b429280a9044e395c3d38eb7055a228a052c0a9188202942bb823522c63adc1ed8cb90bd63ab41a484a50eea3a9c8bc8f5303e6078c1d78e3b06f609241cf85cf1cad17ae05480a5046a436405480a5046a01b4292870328ce45a21edc577046a458c641804318ce395c8d581e317c2343a052cc41015201b470e80a51d5a0f6c65c859f08860e1c41e8ea70ad21c721edc51b015102966208e1d005a02a428d8cb90e060e1c41e8ea70ad20294105820f114e0f6c72b85730ad6489475c8eb12902343ca74870d0e261d8c3ae82910536382432490271d1235b42d68ee7053e160c71d451b84760322252cf5d1d4e0f341c589ca873f15dc0cf94650c050e6e036839b089a01b21cdc4471395031e7b78ea68153031c75a8cb901523ab41e7806d08a6236a054c0c719723ad403685250736129475880a91c3a07c401e90a91d4e0f444c5839f070e201c1058d5b0af61b642f589de873f020c02c8e3b03ae24ea054c06d0a4a0e6c2528eb1018e32e475a821d0a360e1c05483a3100e3a9a1cdc39f018e32e46208eb50e060e1c1cd8d0f01de236c1e88ea70e2e07347b74717805253a438687170bce29921cdc39b00da149492d876b9d6e3ac43118eb48e0701b428dc52508c90e6e1cf8c41018e32e475a806d17ae2f640f98fa70a3638ec1d0839b1d4e0f444c581d51bb23a244ad81350d2a513a1cfc0c71972310475a806d0a36031c65c8eb5070e209c3818ea6818f3ad40368525019208941198e571c3a013c6ab80391556031452b80930ed63ab4063839f1d62074c42389da873f3ab40368d4d073e3a9c21283cb13ae10f446d40c791a211244c5404f819208cc70e820b0a4a3104027802d1d5a031c41d87470e22290c687805108ca0e1c0384a438192) (ReplayFast.packedGroup 6 0x55465c84131d623ad405e81cd1c3a099c12186e50c52343c75681b30f1d05562098eb51d6238ec31186291d6e3ab41ed810b24b60552209ce3b1d6a02f40e681f303fa387462080530bd632e448882670e8e090c38886e51a1e1c4c75684131d6e094c74f817f1bb11c4e07a9137089a24ca372c9110e8e1c4438d821d005a21bc2e38eac8bd717ac72b822504cd17ae71d85eb1a1e1b944af470f812208ac9014621846647722e3c08701de53a405b8387078a11922cac6ab24bd105e1c384648827161c51d42a998e603bc6724071a582065c0bd8071070e118c2328413082e0fbc154403d807a4db22c0c20b01850b0626d8734817b02f42ca8cb91c763ad401b85c70b021a0405e859519723ad470e821d12220e543a2875b04d236e41a082c11d11160605e85950b0232e471d8eb5006e171e2e382211cae09a438b8db88b8f0e547a980ab016224042f2869514ce241a2dec05300dd160671d80bd0b2a32e475a8e1d043a0e5412189110e823dc43a387670b02310413486211b723a7c1288d0f00ae025c96c92d301c516061ca8e1d0aca38ec02986211d3e094c75b8959037609442c08eb11a1e16f451d856f155902f671d80bd0b8e1c4c38a8c410e1e088472b8dd904d21c5e12294d28e2b075474487139bb2162e1a08268817b38ec2c58c4104d2171c05e8eb103ae294205ec571017a1c4a2e3c5c704d1162e5ec8bd703a207640ea8e1d1d623a24935858b0b12256c6ec4713958655ca387cd5b171a15ec350470d8856118a201d1df0c3a3efc89084028e0706c40d7853f24391bc626c8f7a8d2b13648a945e989b6463a0c6c11d03190f262f483c88b2b165411282648b2b38ec72b8265046618842ca45c7942654da031c0632aad157681e8b868807164421243f381723e921d3c451166d0e961db926287174164acd436f86de3a8c1c78c3a86df0e241c58c3e864f0ab470282791a890ab613b828f1aa906660cc8eaa83a73abc729824f1a15066672882111c2d04de328869a817b15c47ba40b98a4656ba059d03d0805000e05c8003017901be014806e815345e41d090da810b0e1c22f406d870e0dba01bc06d033200dc04282350aee17242fe82ad1c762f645eb85110302395c12294d704cd02160cc803700da2f5c5ec8e1d010a07342dd80a918824b4471d81d31d6215ac76c93370d2a04dc25940a99c3a172403481d129021d4471d85871f4e02a2042ce1d006e066403683c5016631041938ead010a395c1f98cb90062083c1d387190e863b940d585611d4e3ac40fe83a520190fce9688e3b14ea08ec4554085806e06640368bd717b2089c912822f1ebe06046878cb9010a14441f980f11fea3a9c2e38eb0864f00dc0cc806d078a2f5c5ec83e907e20fb47538cb90302395c10783a7247a06aa0c0c5c9044e4b7c35886b7055e17f2059c069030238ec0598e57054b091c2f58d0e816700dc0cc806d17ae2f640d18227244a08bc7af91df1a1e32e400f809b016615ac2c38e371fe906060348199006e172403685930f0218641db818124c640f40e54181806e06642c9878100da0fc481084551972343c73480b282ab4b7468740a59cae022e1258e9e806f0a940cc8eb5006e3ac40458c410fc64b4471d81f1014a343c96e80c784420992052c41b20b65604134832702a9022e75a80371d621f8c01b8eb1011638ec03681991d6a042c65c8bd717b2031c687808701de157475383dd07ce091c12880a51cad031e0cc806d1d6a00dc758810b197200a415283c517ae2f6482d95810fa6395c38687190eca34c41228ea71d3e0f741f381810de213ba045c06d03323ad401b8eb1021632e415281e3255e3d646878e57011603bc2ae80c6854b00dc75881991c3a0a94a4081d3108d0a9603681991d6a00dc758810b197200c410e83c512221d043a38f710e360e9c05d80bd1cae00140438d0f03663ab407a8c4125a206ec71d41b3a0b628ecac0858f2291042e0858e1d0466010c1568e3b07b6395c12391ab1a1d042e1ed8e57042202d462092d11c760f6c72b82471a1e015c937841b0fc502d61e292930e8e1d9c6988ea70c520fac75640379d6a06640368587054a38ec3728cb9021600dc93880b5033207342b881b31cae085c044806d078a00a438a870c806f042c0e68199054a38ec37280370486099201bc2a51c76042c70e81d1188201b40cc86e5197200c475a821d0b7607342c383c516ea1c0c6878f1300aa021c2df80bb0ade1c6401b8ea68e072dd41db8fbf00ae28ec04b826901c60ffc1a09156821701b40cc82a51c761b9465c85871d6a042c70e857103e649c40d98e570e0602d662080b5074a0ff2381c06d078a014c01487030e321c320d9c2210baa06ca386c089042e02ea381c3870eca1c3c95591371d4e0e84756410b80da06641528e3b0dca32e42c38eb5078a087401889110e8e1c6c1d380bd0176395c0438b751a1e106c9458ead07fa03d47198c40806f00dc08546e587b6395c53a83db1cae17ae6ec80170b2b091474f43db8baa0e6a152c1990b0e2f5c5ec81e9170e071c03280632aae0abc33d906a83333adc15281991c76095468792252ae50666152819906af08d4156c1e304c906661528eb700da38740cc82ad1d620d5c687922507b50d5e4ba8eb7055a3ac470e8199054a01b41ab83db9cae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4240a28121135102ce28087cc812b12e432284fd1d6502364de90c9137501be1278255185d014627e864509721f6201bc03718be03d468d403781e603bc663402d805a32640798c56805b03bc07a8cf8805300a405282688057111c4964029814a31040158029005a343c02880371d5a359407a83b119720fd494b403780a23ac40158c41005200b468792251cae029401b819b197202ac05682671bb208d400b8e1d1d3e4a4c3a387671a623a9c1f4925b049a3ada028cc41005200b468780a5005607ec0288ead01ea376465c819702fa08ec046912d02890146620802d1a1e3e9c71d802b244a395c12481811d6d00b60fb802a80530294620802b00a2489472b802903d2078c7588e1d005a24cc133820b04764a4c65c87470b3e1c6c05b84471d5a408475b824d073d00a60158051244a38ecab980b31d5a31040298051039a029401580951d620e3c4998267088e082c11d8cb90b3e00a405b93b900dd025601585c9039a2f5c2b581f30b0e3e8c70e861b0842107c40087fd1266099c82786b3089a111c10586f710e6025475340b3805601449128e57014a00dc49984f90166092475b40b3885a033c2ee86070836496c133892f0bf2103449b4051816a38ec0f48eb101663adc1e680b3016a38ec0f48eb103c638742b08c41005a343c0e6802b017a395c1138050816702d471d81e31c3a07947448d0f00560d240598e570522092c14782771d723a7c6b68e7b0556487a059c227016502f60e6810b188102d668780a50056091c72b822704cd029605e8bd917ae00ac05a816b1cae02949578fa706ae3adca40871704c902960158bd717b202f405a816b014a395a0b5c5cf044e0a945ca85fd0a220332052cd0f086602d405e802b0b92104c15380a4816b02f401580b5244a395c0b58eb70e2a37620b5c02b02d60d2419289fc816b31040158d0f016a07de07980ef1d5a066c65c40b5988202f40f18e1d005a07a4758825f039a094475b83cd00a331046878051005602d41e283e91d4e542c0fb42519a1e02f40f48eb103c638742b0825f039a310401585c90b260d2430d80b31cae042c16883a5049638f40e5410b805a00ac0cd8cb9041e44f43a3871b0e22171a05ece3b021600ac1289225017a395a128c02b1a1e091c72b822704c9066e1f8851a8217042c01592250336395a0c0c5c908364572085ce3b1a1e097c085818104a2091c74f8e570642100a168cead188200ac8b180c90aea32e475383b1129106064af8d0e8217343c71d810b12bd02d605a8600821738ec12f810b05a2343c5ec8bd700560d541f6818125b90d5612f91630aee0b3c0ff42d19a1e00ac4af856b22c6161ca3487808217343c71d8c4105a2042c75680f306aa3ac41c59059071e24fc59b843b1ffe24f21aacd0f0056257c7f78fa2821700ac168807104be343c0e68e3b06aa257c7588c410056458c08583c507d232e475380ef1ce50d56015895f04be3e8c01a8ff486a708d495343258b92164c30c832502d5071e1b781c6869317247d842a78b263e0c5c341f7a12634c20f5cfdd280d071e7548c3d071a3a820aacb351199042e1f8950f0aea458a066c5cf0d624b7a065cc65196211cc65b40b5a3d602d426b84e9019902d62ff85cd23d501c62b9952680c717d45ae404f88962d42015c02b009e3d6470e80631d6a013c03883db197200ac2c981e7188207347df855d0dca343a038c02b03d21daa031c02b009e104c70e8eb51d6e01c41a98a410056013c75a8bd917ae3e9c6d592fb1a1e3104031853f07361b9465c408b843a32e2038ceb700563ad403886230c163ac4545903d25f501c60158e1d0bd63a2475b8bd917ae01c4a4092ed054e4baa038cfa703d60d24687404f809e395c75a8bd917ae00ac0f180711d6e164c96892af18821c640e38d0f1d62022c06580b5072a36e412594d2816b0784528408b83c609a2038c1e317b22f5c31187191d61013e70e8eb50056022c0e681e903ce3ac462086230c523adc756804f04be055465c86e51a1e106c842404f9c3a00ac04581e71882395c75a821103d23ac494987470e22188c75b85930c523ab401681cd17ae099c12180b5217a013c687893301a2092c74f80711bb1022e72b8eb51c3a0844015826901160e546dc824329a60d5475b859303ee071c758810b261d0d4e70e87130055022e72b802b06a63adc95785bb0116343a1a9ce571d6a00ac31183531d61032e10582171972042c06547198ae2018c97d47179b721c5612694d28e2729442f5c1db03ba3ac49748c408117309404545658c6a4d522aed03d02d50aa61548c1c80cb503c8cb40638b1a4b9c03280628827164c2ae8fbe854b14f429f92f9038d07de0f48fa7170e4b9c9878a71055e18747898f76836700246f2405584160822015c0551c763ad40158eb10336395c31186291d6e3ab40d98d0f04a2535a0cdc0bd1c75055608580c8817b0914a6b402b80aa02f412f8e3b1d6a07340f981fd03f638746208565054a395c0158cb9043a1b9468791210b0a3ada015c0531f82032475b802b03ed015675a84131d6238ec2c180bd039a055465c85eb03e2387448882670e82090c7b886230c523adc75692b11a1e01540cd45eb9c76104c7588eb5188217ac31186291d6e3ab43898e57048e343c82d95772b011c4e11082668bd7) (ReplayFast.packedGroup 6 0xae42b68e0706c607b445d94db22f63cc424085ba89f740b4400893712721a94185860b01da237c48c84690d4a055c08e8523059a263484c84c509f619042cd93eb06de24b401584930c57178c3154765a05a2b6456d85ab08a6182c3cc879f1ffa1ef478d913a8ebb4c5c44b475b81ae03ea015c453005516a6293844d0b5250da3acd2b91b811d466e68da5175a075c6f485c10cfe4a8cabe474591fe557239ad4331a7d1cce5ff8caf03c2333a0c5c45303151c76102924a8e330c1c5a246f388d21bca370d419154116763d1879f0f7a1e9439387991ffa114c40a92490b3916861b182b88b3b40ac30585a10b3a1b848934717954a492a38ac44715611c4e6678caf0d063362373cfe51d111b169f9879d0f261e6c80384bd09f2191436286230d091b961228db48dbf128c7be42ad85120ab2054c0a91eb91ace028935c86d3196c1b4462d832245ca2ffc4c3145d04de33681368beb014480845eb8346484a2e3c51f275d16ee09486e68b3f128c88743f98a7a0fe226dc4db1b8906060c090428b0b11bc529455d80764caa28dc4a9258d13ee338908e898f19c45ee449188a22d1a20ec4a7083911d60e8858488e722dc8dd438b8b720e2a1b4c3690919096e12d8759081d10d67458bdb039e387a219cca1043a3802209c4db20c10f5e89f87a2879b27e4564808d12d10ed625a92e4870306940d18a8686df13dc51c436388d241aa058c5e50162111c8a643578bca18b216ec44f08922bf2046c505011905ce2f2945681ab14149f983630f3502560138dec811b16ac3cd8fd9200e39d2028c051061e0232028c051011a3fb433a936306420654538951509b61364809833b2322461c77394b2811b0254046805103020c14a26903d15b222c448c40c9a07a2b62059c1f90d3d023602886b701664384046830f132d02cea148050811b014435b94df21c202340c0820b019223540288181041600d416e408d83024ffc028c35700a2239c046849114da130c02880b313f6192c0c089e101aa27540b9878b0ee6217c29c842d07ae10ca06ac08d061e104c028898311ce12448f189e701aa06044f083b5016627ec2808777134d01461ab805081670c440464051816602340c0830500a2124453684c311b623641b7900b11c901460598051011a0c142488a6d2016130c1e6843506de0e044d54435879a0234028849114da402c059818128160b4c611830f0192180443086df08690f36028808d092229b48058181070226b2059c357016602340289013259606541c088d481670d5c028808d060a11cc35e86a50166124429c8a6d23c610b405e87d712060e044d740b388e6104c0468181060a25dc8098195098602cc29c91e3085a275c06a91650fae0f32239c413011a060423a84910a723cf480591e3085a13c44c089e5076a035430492570ef61dc49db8472892306540464475a596277a239c30f00d510d60578cbe88670c3c4d34413a05a0232206c78b099a2ada046c35701190b4630086df1bd9023604a88d713920b440468305138e1a942068973098e02f2206c51d060a3e5c84f94d9023a14dc18c841909aa12cc33490f70fd2401c05e42d1811a103416889fa881b023418289c7081a25ec4df8973017a50243eb440d811a271c182816d137e14bc08e844b238a02f21e6c64b1f990dbe280836e811b06044de405186ae023402888e286df0d3c25b864b216211d2028c36f06220dbc809836f011a130c33088e700a223921b7c8d7011b0234809836f0d7a02340ca84c30cc24cc21d2cd3f12ba37ca1b7c36f011a060418283a509864b2c0ca8b530a720f348168a5e879b02b421a814d238e2d6422c8b40874b0c444fb4051aa2a13c40ca830500a2528c15e810902920c3c95993cc86df02340ca84c3259649a2046c525060a0e940468525060a0dba153c1392a51023604680958626099a046c181060a023486d866b0a4a03dc4de89c70d4a14043238fcd0fae3ff48948095137612fc2d2909a812b11644bd408d83020c1404a8525119203dc4de89c7138213ec858808c812b149418280f7138e27040288095057e0a9a16ec6df05b90e9607b89c485bb18049df4181879a0e940c092cf0a1214dc6de8f0b0d6e0b7449588ed125e24d40a6866f192d0b761e6903d259e36f45688f0b1b7a142429b92cf074a0f3435b8533085a1474206866f2b3e22fc16e8413029a40049ac826709361244aca9141160e0ecc85984ef08d22c02209c3cd0a1214dc6de903d143510366de8181079a100e81e8ad6879b0d5c1d2cdbd28520e942848533085a4b3c6de8f0b137626fc40589c912f60ddc20787830e7e0c6c37643a58a1214dc6de8972830306046de86168303060420183cd0a1214cc21692cf1b7a3c2c35b903d123240f4568903d074a1f1c0a68acd097e1694800866915b2191c34244038a1214dc6de8f0b14524b3c5168b5711d90f361ab81819b7a235c78589bb259e06021d2d0ef251250221cfc6611da90dbe07b89c886af14941aac30501ed02ce27e80b2869304841648142864b17747ab42d197aa279a15dc17113810a9e0408988854b159c63e4251960a1ce458d424b8c163cda0fbd55b1269066e23482ba83032d5c4df416ba3a65272085c771200e4f9a05ec5e30e6502de21f9500816b1eec319409581ee27040288095057a)) (q (ReplayFast.packedGroup 6 0x1bcc15387a30f3e1ef4292902d22920acc06781f705f60e0459d8613209e106c30384ad08a6559c0c587c906be3bcc9de83ab1c1a2a121a2c02b04a3452433c8b3b207a0cb40ab8b750dc24c6a030d02d0056149415981f708a601840b884b509f214a43d2872704ce1e6c7928251068a41c401581f7205a149415980cf065a055c15380f90a2217e405094f0868b0d1420d8b3a84a340b401585250566099c196825106c60c4c55e91190dc24f4c134436380c205c40fb8453205a23243ca4251a05a07dc229806102e212d427c85290f363c943cc877920e209421a2c8c9073d0bee9248886854f07dc816802b0a4a0acc067806124922c420fbc02b205a037e81e8918805700ac81685231142037c0ab86b103ee16ac3cc8779054e2c9ca1a83b307262c543798915163d0a9e816802b00c207dc2d5879b1e4a41c459841f7a05a00ac49c406182ae07dc08e902d0a46149415382fb1c52551433782b30702407c79f80cf0c0e0dd47b684210b220184abb83052686114c2d587990ef2103c3c68b1c85f70a9c234815703ee00ac8168523114213ec28786570d6213bc1d983930d1e2c52153c1f7054e40b429282b30cde407c30380cf2a8a047429184530b561e943cf87270f7a0bec210841f083612cc26a80f901f6492431780a100d214ec2ee826907fe45ec589810924cd0bee816852503ee0a9c15980cf08a616ac3d287270f363f643cc8779065a551408e8abd01f64924034853b028a1d9416689150dc21334ac49118854f07dc015902d11422c9c27d84530d62043479390fd04ce1904189939d162a0d3c8398b09163e1d7456d41f7805640b40fb9545127107dea9c834480570a9c0fb8157023a40b429184f900560d8c358880d090a50d41d983930816185c4418b0b26ca0ef417d8ace8727143c27c9091089202b43cd877107aa0f641a685dd090e1b74084830507250d8e01582a703ee1b8c08e902d01be226c2d5878b0f324d947fe8669205d00ae153846902ae0474816852309f214943bd86b10a1e50d41b183c5077e24d4015860b097a19ac3ba8319221246cc769841508c10efe28786b108d216ea1b1c61712590d16816876a854f1ddc1a282a7205a1f4c4878ad2854f0d8c15387bf0eed0d8e8168345110a22041b182a70d7a1ddc0fb8acf11f2033c2ce810d0eba2c421b1c777205a13e43b382a7068a1ddc81684f908161efc58542a78dc640b406f82a711190d1681683c50a76185c15342dd821a1c62153c4b50dc640b406f9147113507de0ab811d205a148c27c81f70f1e0d1423486b905ba14b43cd87710ed21ac4406850f286a0ecc1de83bf06c602b435183d50cb6194c1a684870212043c0888393060a4c042ac802525360dfc2cb90f5054e019a1b1c3450ed2203437181f70f1e1ae481682dd0ee613e4441852d0f3e1ef48158acf0b4a0d8c58847698dc607dc3c783450d7240b406f889b11061da44338305065249fa3b9c4f9205a0b74296879b08d2055c08e852310fe21f457e80df015a1a8c358865b0ca650d41de855928a62b3235cc46902ae1b8c81683b70de6143474b86b901be06940d0886729863fc41948be505610ed61468684868b1e9c0fb8773205a14946b28465068a23e4566826706262b4c1368ec5069e2b3a1a2c5250f4e07dc232902d1aca1dcc35e80cf04ce0c4c3e483b502e209b47628345069e2c44440859c876b40b40fb87a7019e1f2427c83b50a5614946b2879f0f7a1f4c3ca86410fb204348c647d9a05610c456747d3a4921f323e4d24915f91e9e0fb8773205a185a3b9d02d0dc6037c44d94c30ee51e560868f268f1f1494231902d28aa1b8c30e860b1da51e2e27c86e3205a037c205888883ef055c371902d0a4614943c587fd2912182c06f81f70d622464379943511f211947128ed28f171ddc3bd850f0d6211a481694550a4a1e2c2ddc5bb12311e2e3588469023a148c075892b08c624d49d093828ef740b4371876b8ffa1daa3bbc6e3205a1ff40fb46a389123c74084834d225d10c62cd82cd1ea107de218902d11be07dc535443181be40b421888df021a1a8c3ae89188eeb00ac30592328ebb047447c82cd0ce60ca415c80e10f6a19047cf92e70d391a8e086902d12564634816892d021a1ed4320868f957e099a218c0df205a24bc46f86110d1e24b42189535121e2462347d02d125e184446f810d0a22246435888f90b762af430e8b9881bf40b429184fb0ed6037c5998b3102ae4fcc3cd8fd90d1e11a418587e515b641d43b486a30652042490a8b148d1f40b406f8b3309f62cc47968b2681bf1dac81684fb01be2cbc816868f019e23e456c468f913a22642ce40df8d1e1dac27d8985205a13e42058b1b112e2b5c47c947b01c2037c012944516221b1618587688d1f13ec3b5902d0d1e2cbc9028b248d1f40b429286a50eba19ac9f98fe90f320c647fe868f0d8a44a23aed02d0eba2c8a3b9c4f90a4a40b41da852b0f323ff435287730cd63fa489483190d1e1b1606786c5249214ea3b9d02d076a451c591476ba05a24e481684fb126a261449b476989f2368a3b3c40b162d1d963d98b1c86c7047429188f9059a19cc194947b01c2037c15c802506c60444ac6475d896a451a205c0d7081513ee81684fb0eba287c3b2475d8d020474291875d059a19cc4c690990652) (ReplayFast.packedGroup 6 0x40b419b80c1038625fc479800714b242d451e85c327de124452641c3898640b40e184ff000e1dec4758a270cd6288485a85c327de46b40848c7f0c8a28fc2488a4e8ef740b43598a20838740b44b8415984660c3c19b81c302b206949d588b483870cdc0e14777866e1dd20e1d30f038608cc6dc87759b4a36540e78dcc8ee70c3c19086b708411dae7719259029105666de81590b7516762ce89b316ce25841e38b6882b302fc11284c3205a0cdc187815906860c643b5872d021205249cb92eb1b4a50f4676476b9372001c57a4159846608946dc902d066e0c3c19086b70dfa0bfc0ac876b1b1e54bc9c78f128ed701d4a92952f1b1d1da6571890d124d1d9e25781468e5b1cb425c8af305f713cc17d47658cd61914a0a90f88ebb429c922908a8e3b169c402471988a6201219bc2c5066d1c164b688d1131626549ab898e866f0cdc19a8715061e1ac496a82270dba142c1a082bd05a61c543588035061e1b747c7850f24ea487c26182250e0a034439a80f68e0b1c144da4715861e408c64e86d88e0b491c7e989b2866f40b416283368cff14943454337866e065416983350cfd1b8602d955909651a8e82791448cff0cdc28e82cf061e1a8c3708db9202654546de84c309aa135c832927527124e6411094ef0cc214e438290830282047c08d80e304e619fc7c08c2b0856520443880990d822d6a382cb930cc20e92370c15b0dc11be64f085e313f51b8600d871c8d73150413946a3859e0c3c35b8f3d228a1be429c84d720ca49d42588679267a488482d8141002a00345ba8f0f010507160e281c30a92005413944cd99aa1b0466c448b92524ce418d88ea86c71ae407b4337a05a0d8c1628337099a26ca19bc2bd061e0b3c1b182d3058a1a8c2458a8313fe0cdc3708ff315011b861858a9689170af41b182d3058a1a8c3708a27144a1b842458a228dc313e43708ff3174e2bda370c2b515f11a8e4b889b90d4626da35cc30b16d51a8e4da84bd217d1a3e0a68ab912451a2e18580f68c870c2c4b142b58f461e743c987991e9a13e425e82fb0c861274a7b82b52385190e25e904085f70bec493453ba7e626da1b1c3631fde0b3c1878643152a14ec4c84643861e0b3c1908fef06c640f435b86fd228a19d492682070c8606d41a0839b136a53bc1d94643a07a0d8c7f785ba8bbf238c4bf904b13c516ee2ce8af08843007c2dd41b5884206d22ddc0130016006c1cf459d81a226d21b1d02d06c6130c25c82cf207a16ec2ce8a05131e42cc54845bb859e0d8c15e8321207a1adc18791450cea49341038fef0cc2130c25c85bb27a2177c2d38eda8bbf0c848a286690d6e1be4303903d1fde166c82b856f266e1a2c3e787bd1d963b7c318842d07960e6c1fe8ade8b7719a47e984c28b4310ec22988dc8b3b03444c34363a07a0c3c16783630b3a169c1a08de886c73fbc190867f06c6415c7739065237116764c38a810a770c2c50944fb863e288215ac31b0569133607b830b15e5122e25e909c890b4d7c69f44219ede55fc9b68487001a3e6483241b59ede40542459065022206d4773441f861e0344234802b0a4a0484a3d84150032107c1a182710842149426c850d0902051403c844308ca2292210c42121a109c6138812124fe0f64339865909c20ae445d8bd28033006478f441f81a20c3c20f830f068614943d5842182720c2c052441f9ede088493a9014882b0484290867b20d6367a207c27107b219cc26984df09c21a7415c82ff23724bba138c27127090f6633985a087ab3fcc57c43bf861a4ff21b1c5c120ae14f41b143b38e6a37621cfd27f26dd0d8e82b8fb3247d0d467f98aa285bb4fcc3cd9007284d07de38a80bc82a3361413c8d86829f03bc62240d181a200d400340d1898612d427c852b0f363c948388007098607dc1b183110d6212d427c852b0f363f643cc80d1029a043416e87b5241a190424b8ac9273a2d52068c007098607dc1b183110d62114c25a84f90a561e7c3de879b1e4a3f6401585251446212c4268a61021a0b7418e860b081640ac3da8477142a18bc526855f0c82190c9ce85dd148a3c24906924906a2177c26b927502a2053c06780d10e0a4d349a94393802a45421b1c2d3000e130c1888035005627a41d9839f230e503ca0e80e31e3e04343da83630c823b9c2a783928767001c01a802b073e461ca07941d01c63c7c1698007098607dc3df810d062212d401584f90a561ed43cd86411fb2408c36c839305ba14442f78a0e873f0b4c00384c3021a0c443da8d67051a35b21c9c69b0d4247fc8124363821a3a143da82ed2719001e261810d096a0d8c8d881f709f214ac3d9879b1e4a11dc3cf87bd0f4a1c9c3da864d0c9219043cc8393118e034c24b8453220e03ec8368af70232045c9ec80070c0e460a1c9c4c3096a3fbc4c682fa86c7130c27c810d096a07dc29587b30f3e1ef43da8641005655847f78a6308a6289481582c70ce6166c34e4345805613e451282fb8a561e6424b8afa854f289c3059129144507de26181f7054e0bec01a8ef1240a1e644ec896885f700ac90288f2854f07dc2618f4914d50a06169831d0ce6048442041f783ee130c0868e850f6a0bb4320828105a638e434d8d67293e39da0fbc4c30056043471c88ea831755fc01e814880c3087c317402b80560d1403081570d6e))) (q (q (ReplayFast.packedGroup 6 0x1e7c3de95671b71103e20582a7022a114c207904914c2260c06885ab0f3a1e7c3c987bd0a1e0c5420a8db8881f0a9c08a840f006a2982207c2a7022a0c545138db904be169c6af8de88817045418a833706860a9c7bc831f11d50a9e205811507aa0a9ca64840f061e0cdc18a900b06860c6455491131366243456f440f862a0cdc1a194c90632402c20789f5121a2aa45a8440f89860d0c18c94d705da3732205c115054e402c20591131245102e08a82a72992034408a911311a90a9e7bc811525960a9c6dc41c38632070a153c40b07aa04542078af915e20a9c4da440f881e053420f8435a446144c57a441f862a114c06887a30a1e1e743cf87930f7a10563fa85dd1da23c22207c9b90aba26ca205c11525960f541ecc92511aa248c1eb892887ab00d408a43b381a60c6c68943639d120a5470a43458c161ee2187d16b09850bee82f869e80f701ec9ba425d80ee2d8a0e1c0d31b8d062e0a6875c82b3233c47391fb11c5045612f8115032a05640e189071326097454880d103162a5c4c98a9100560a9c50441c3822a06540e1830f04ba056417d831d068a0d8c50283c715250d8e18e8337083d0d1619b841f12090c3e0e1815912da263c4688453297a1e647fe82fb1ec2265217dd03d04bb05645408115032a045412e818f02b227fc0ac88fb061e053428280d314fe114c63a91e700d209c6185802884bb261c0acc30f02b106d60a6866b0a25056608a8195205a05620afc671295105660af8159036a09c456e867302420cdc18e82b906c603dc0dc86430616296c0a6831b01a6182c12e958a84e306d40af81591fde248c5798af5078e28820dac15f02b20cdc06881b502420c74207885d04e106d60af81591fde034408a833705f60ce40da8a25086a0c6c57d42fb822a0564068833706160ce40da953725d600a20e8ce952a9a3a6a0afc15f0387063c08a415f838605640af81d1066e045419c815f038605641b180f706160ad452d415fa07a057a0e1c15f02b203440c584f9066e070c17d8a6111e6297c229860b08161b1445285a9149a291422a8a3c85f70c7419b841f12ce2db4153c0d308a60eca0e1c7a30f3a1e4c15382fb130a23d42d3860b03850beea178a62854f0c7419b841f054e0ad615f831b1d150a9e27c896b0b4e114c15f80d3256e12748c4418b88d210520afc15f02b2062c0af815905f61e8c25e87991ffa122c1a282a7057e0ad20c5c18b15e10bee51183d515ed07464b08b6914b20f1c5b341c389f212f438c415f86421adc37e811502b20cdc7f68675249a0894110953702be0afc1858af682bf38d470a8caf03a2057c61c81391acd056608a8195066e045417d81c3031e11141ec812100320ce40ac8673213226347da82b91b424b9c0048015265a09c408941598a7625f44bf845302b114ee29d84fd13ee157630589d908a61edcab3453b8c1627c418d85a71d7a553475d44fd892e1e64263c45329790f6609088cf11ca238418e831b1c1e3fa446e88e30a3e19cc1ec82b9098e5522222c11503860bec19b88e7031e260c06989f513f6048422994bd0f321e943cf8f4d0ef21c9c3de8ceb23de279c4ea831d0a3e11144fc83d92415111622995670b4e181c92a94610df1070e0e181950229070e08a818f05f626e446a8971038626da17dd03d05f5076e7138e9503b6312217dc115032a04540c789b71fde23544da897113664fcc27b84bd08a6169c06987a50f3e201439387bd0c0e18348f78633135e26ac2f1946113590756305902b20ee44ea0c5caf509fa288208acdb9066e07540288343063a04540ea83371e7a135428e938903161dda0eac30f03aa0cdcaa141d585f6075408a8af3205a3fbc5128afb124e457c06983b38636119a17dc30f05f604540ea8fef205a2bd451083c712450bee0ea80d1066e365c0da8d372052487c6c941d583aa26da0c5c18b0d421a6c86e917683ab04547f7902d137223544b881c38636034c7b087ef0f421cf44d9845328bd045619b830f2a8604520acc98105f6260a08ad02d022a288c81681c3022a056453681d485f7169c3058d3883ab25c45128a21130a289a08acdb90386056419b830f022a07544da4115866e0c3c0ac81c3022a07562348baf1b9a4e243ba8da50ea208cc0ea84af09620ecc2ae8c28822b0cdc0ac81c308d2235453689b3175e14ec9c487990ea23d344dc81152005070e19b830f26b9056619b830f2a8640b40e18a2303860564261902d066e36e42ce897105f6289c4758a25088a42d431544458b82170c33584ff09721914222907f18fd167635982fb92e2001c51041c3866e0bec0e185bb136a2be42ce896726122d4a2cec3c71249070e17d84c31b72070c3478db90e3a0c6c2ce87688e3b2beca158ae48d1f26e418d89b70b3b12e42d3876489fb1a3c57942fba05a0cdc17d8db90b76167428e90b50b824fbc07484fd01a633a46718b8303ae4e2466f45bb8d6616ea27ec94112aa1d14a1042fb82b20cdc1878db90386130c17d80071b7a0d0c18c83b302121cb457a42fb9b7a12e44d9834305f60c647f489b88387130c25c833706421acc0e1800721662bca0e1c8d5136e13f425c89b3220204248c886fb08a6181c38e4159a05a0cdc6dc815903861dac3b98a27144640b4475862b8cd6289450e85a70c16112c31541c382b2) (ReplayFast.packedGroup 6 0x73e058830e82d702c42618ef10f36401ca564159897a191c1ea40b1a05a02c205ec61d0bb502c653880bd009e02c41f9896e816302c429282c70102484419f8270816302c435e80bd02420b1402781cf02b20c743ab816a839f13dc4d189a71332191c3e8416b8a4a146486c93551e2e4dcc0db857109a6136428694e1088211947498ecf1c1a2abc76a4159809e02f4162831d0a4a02c435e815902d60cfc1858029027204843ab852524ee11042328e8e82d70c7416291a50686376c0f382b11b4a0b84372415982420b14234804f0b8221e41ca8aa71c4e3a545f381db039e41bc72240bd8a4a02f418482c7010200a419f921081ab0a446f940bd94e202c405e852502d6035419f8159098e1e943cf87270f7a114ca3188ad270e0c8a06ac2c5009e46946e692b301a905ae05880bd02d605621b7c2c502420c743ab8469009e050c8d28baf068637cc0f392b324f61204158817305ca4afa191c309005105ae263879b200e504205ec2c7017a0204908830d0a4a05aa05eca710162149402782c5017a190419185191e2e134c26c850d036e538422184650ae23b3c74995cf19910c8e02780b1017a0b141868323067e38741488e8886470b1406a8dcc858f013c13241739b2a37b410e8c8082d70cfc01440d58522365205ec0bd09ee133c35283cd01aa05cc4a240bd861a0dbc7f184bb011a2502058c32315ba05ac05e831d01620b1c3208a9b02123fcca118414858f02c409082c7009e3fcc20a830b0f361e9487987270212051403493c1122d0d5e2498fd08163053418e8673058e0c3405883bf0c821a7454d859b021236cc8cc87290e5e3f647a687bd0f36531424a816f04ae0d5a058c14d061a02c4046831d058e19cc09082b908d213dc3f087a10e62149ca5e9199087604240a280590816514c1d340bd95ba05ac56e8673058e013c1d98a19083e0c2c3cc879b0f3a3ff4803875f205e02f4a3f84930932283c320932720321a741a68a0d0b3611341c843b395ba19cc163808d084e190434e859b11ee537430583b2884f02341df87d70fc23ff43d088f7205e124c9f6441f809e16ac474441982224f6a20ac04f0b56245a1d3c14d061a02c404682c7063a04843ab885d2af213dc28a87d70fc23d343d08731298a149ca5e919902ce12542478493085a10ec084816f019e102c28f83a728b236ba205c93d1f8a251a1d3cffd0d4a44ec2688607084d05ae27b804f02d625bc4c185e50612182ca4e87df0f7a18bc22988ce82d70484339846909ee0fcc2f2840b0c820c24a08816b0fc21e8429389d521760e9a205c3f30bca19cc16384f7009e1a742cd830902d64cd44ea8f9f04c90fce02789a709fa234a1eac6a506dd0ece9f2835682d713dc0b543a7a8221f843d085a129790cde1858ff8862b056c1029470856b194431f42ad93b2510a153c9d90f09097e1d38443118a24fa103cd53055a0a2c13a8d4083d7034c06b8978831f143c9d6411589ca137c90d86ae809f013c08a825f009e04547f782a7031e006419c86b1062a0cdc93f871525aa19541038227204a07aca2e8f8f0d3e3f2c140c11b1f31097ea648280809f0454965804e83a31abc93c404f809e063c15341c39ede4a449b69014809f070c090811520920c5419b86b1063a108400c804f036a07440688a5916d225841d9868d01c6017ca4641d1863a045418a927f0d62048419b83f2836b25fc4f889f911c64d5c30580d3092e114c4ee85df0e3e1e643db851101f235c4050911f13a1013e19b811503860c74824801907aa013c205825f056a06d4502860b0b4e0afc0e842b591e20ad4482440b863a045418a927f0d62048419b80d107e711a4287825f0dba4e2c11382b905fe1384835404f87aa0cdc08a81c3063a412400c83150d62108493f840b14ba2594069825f152656542d382bf009e2f347498d07179e3a54230841926960fcc2c492c488170454824801908161e8c3cf87bd01a251ec28784f9066e048418e8757062a1ac4210904904be03ac36e85dd0bde4954a2b8d430b4e0d84546440b8f461e743c98115063a412412f89091da21c521eac11503860c74358831507aa19ac205897d11c2182c18d80d30a261bac0a587ed05fe1cac9a4440b822a070c18e83d5081612f4335904929161e743c9825f2b2a1c5438286410b4e1a12205c4bd022a233c4ec87991de2080c94e92a1134a130c21685a111b613c446c83590bf2187a1eac1152092239c4fa84bd29161e743c9811520920f54320825f279e26521eac115063a1c520e1c1c307aa0a9c0c7841487b312e4324810d1bfd0f561ec814d0386045496583d5124610d457843d98386045496589b283870a9c0c7811503860f541ec88eb01a2143c51183150d5a1ac4a9585ab083e1e6451383191ffa19ac87143d983860a9c0c789708387045496583d508160f6418a80d10d5a143c358952b0386107e113924c88170f5408a88d52b2a26e49ab89ac854f04542059113066e045418a900b0686107c15384fa883f045420f8337062a4eea20fc1150816444c15394c901a225c2205d02d1ef2102c1538415822a4b2c510440f88aa3c52205d02d066e045420786e30032102c153831508a6107c20a897f0b561e7c3de902b0d620c7412f85c31a6e09bc03c91a4883f103c20582a714461056229860b0406)) (q (ReplayFast.packedGroup 6 0x64104806100ea12f4027806b236202ac3fc42098022006401a804f00d6007e18380f68033001c008850f003220fc41c4019906205b400c401184122004008801f048603142a185510bf6227c44391431039090e162916d000d08260278007058a08248b692d68413013c00385510a86082428682b88413013c00885510a86180c0db804f055605a6027806b067e05ca03ac2c502d201d445e416986d2013c0b48007068e00442a8801f0a86014486180c304860b720b4c2c500ea22f4965836880eb0b141b4806110e9001e03a8209113e013c00385510a8617f46e488a902d101d603a804f00d617942a88543041217f40b4407580ea0b1488b889680eb0dbc03a8555058a150c104865d0aa2221c2fd839086df001c2a182090aa23724121823b0bf901d62a183c5000e0b1403a8347072a0dbc9e3916f23e50e562a182090aa217ec2aa82c50cba0e46027885b1dbd0dbe1628897111e503443f402392421ee2003c023000e0da440e9205111d0da616288968047224c003c007004620a20b4c555058a150c104865d11723b7a011c351000f013c0358209000e230418682c5117a20b426185550a8619740088023022606dc838810d0f1235240b487dd043a1b1a1a8c061103108261a8801906d2013c00f855106221ac4104436986d2222c4494369805620721a8c03510610d2e28590d68413082418f8e7086470cfc6d842dd8c060aaa162c2dd205a0b1216ec0750a3e2142162cfef00310ae62fe94a08557154400f82090325099e7d7869e848701d41a3834b07f5069e6cd8d9904ee36020c9c243034e01aa0bad5111b2901ae03582c50326099c16e94c902e901ae15c8267005601ac0308a0a80d70ae4133819301a253240358fef00c20d420bac17505560ae413380d115390b76035868b05710b4669586c11a4d0b161338fef03250aae0c982671fde0ae433f886083270ae4162819300d61a2c0c982d1287201ac15586610fd637ca168c2c520b9064e1338035058a1af443082b912262b04562866b0d1a0b1413381930d7a21848ac4193858a0ae4035868b04ce1adc0c990e11415064e1628267032629c454e42c58572099c015806114160b1415c826700c20b44035898515463fb415c826700c20b14168806b130a2a8c25e94c50f363f6418587e520ea0424068867524ee0b7454c42d184ce12f4a6287991ffa00d45868aa2858b099c0308a9e8573099c16282b913410b1615582c5259e218435e82d0858b0b144d3903d132d0b164ce88d30c220c8c4d0904b05890c8e469832308720aac4854361a9223c0c376432390c21a94191890b032225bc87f849b105d0c8e1bb90ff058b2acc4b742b980c2265a155c19504cd098ea9682631c5608547004263841a086c73542578a1e4ec20e0c89102d700ac40d407f8242143c234807f2196137c270816b03820b24131831304ae089ca95425785fe0a74a3841c182d601fc0e08d2f04c606fc04085b303fd07060da807f08d2048486584df28f605ac0e084e106f619f42a585490a7a0da415592c10b3216cc13441c18cfa152c0909217057207041318313073d05ae234812100fe432c27084df0a421474291837b0cfa151c29e81b5009e0b149888061063a0c4490b82ff05720e6c94a859306c22df40b5934f04ae2dba0b5c4e109be13740b58bd080ff0c8c03f826886d30c4c2f594708647013c132807f8cfa152409082c9037e485c15b8323067201fc7f0432382420e441649217037e0da41b781f1032e0c8c6ec8d95051237321c8c2c902420ca490b436f8592469400b88f9032d0da6133812108d2514c287952b0bf2117c8984361872a4c1c5b743238cfa0bb615c82d9056d06d6090850f08d20444a2283611e524a440da832305da514c898802902aa388c1b1c2951aed0bb6007811106d21224329801105da143c0da81d086470bb40da81110912194c1b4850f0022003c0e884690242143c1b0944528a6117a187cc871c320f3c70b42ed8a1e048420c82c504cd06d6287812108320b14189903d00a206d41aa89c2856300ac07b427193920c6c4b94203a5fa2ef20edcbbd25ea2e020dac06104cd06a632b898c82d750d45b98219176502c6058821b043231f2058cc6d043e3642030ca71058e0184188804f01624acc53e9472816340b416382c300c20c440b5831d0a4a00640ba81b50352076c10184c30c921ed4058836284070c7416181210eae485c188927f0d62143c20c80eb28ba15642ee85cb08a63e141018077037a1e7c3de916683b7239c18d88ce8353535c74582891c3d05d6a6489e881630bb48ce406182d605d405888e508a6013c03589fb205a2604305849701a60c6c38f87b701f20184a6b417582d602c44728175067e02c4816898113f648444e994b1134905d602780b100d6264c0d482c5067e05d46ca41cf87a218f20b5c0d109f200ac18e804f058a0484abc875702d60c443588d2f0a1e10641639217003203aca2e85590bba172c2e485cd02b63e1403b8f65037a12b403381ff0ab6166c21693330a5905ae162831d0162013c292806b02d6073c1a18307014a3a2409c92b3233a35b20e7c33f0162013c03580d1058a46946e692b31b2a0b1c148836e82d7013c18e82c5024219cc15c9207213102c6816804f0d7a02c4003816b12de234c0e7903d134d) (q (ReplayFast.packedGroup 6 0x1d663ac8dcc8ebb14842e991848eaf19cc8f24751809e01440cb474585aa1a7239ec13f0e391cc646f892b069e24b2397c42729a91cb67138d7905363b6a150ce011aa20a6c737418785420b8c16c818687db147c9f443df87da0f7a395cdf11b6a09246d2404d8222013238cc13b0509090e1218e0b0e323a02394cebf1c3e0a6c6b7471da8ee365238cc29b1ab91c5e223844b12651c5602887078e0e2c6421f89328e0f114c21d892e8e0b17f47a5470380a22b5237ec10f00491be660c84008deb15dc2c945598ab2271a2edc2af0bb51bb627d8f3e8ab300ac5954287994e31ac1438cd883a33feca3a406b83a201aa105c20b0ab1030e10580c282c3082c0b043cf84160f3a18ac31500d51b961058c1084af095c035418f831e01aa2a5c54b00d51086210806a809f013c03546cd84161c5a362c20b282d1ace105907c8d5f082c38141b3841606ca066c20b019916562ca806a88f7082c23d46ad84163ba228cc20b0a311a8e10591d68d1f082c896467d84163f0a2d7c5af00d506060c0806a80c7018c035465d84163d7a321d25f00d518fe10594728c7b082c5c4462b84164e9a30fc20b257d181610593c88c07082c901460184164b7a2fec20b1a5d17e610593d48bef082c88845f1841621ea2f7c20b287d17ae105876c8bcf082c7c945e58416458a2efc20b2591176e10591dc80f301e403545d18416477a2e5c20b246d171e10593908b87082c30245c1841646aa2ddc20b1f81169e1058f628813102403545a18be201aa2cfc20b1dd50906120806a846b08d403541b7841606da11cc23900d508c6118806a86270c4c035422b845601aa119c23300d508de11b806a847708ec03540c1818201aa116c22d00d508a6114806a844308840354227844e01aa112c22500d5088e111806a817f02fc03541b1841606c20d7c20b035d099610582648b3b082c30045998bee01aa0d6c1ad00d5164e10585fc862f082c18b4205840a01aa2c4c5f900d51576aca806a83a30b3484c898d02be15b432781d08ab707440354559a25a1bd48c3850d1dd9030e0d980c30886024417f4169833605a22abc4fb0d3915560b889eb0b4a27322a9cc41186a084c5ff4551809e0c4460d41158baa0fea003c0070229063e003818e83a3001c0e8454b800e54922a1c007253514ee00386a28173001c05c451b800e516228ac007207d0fe600383f88a27001c2cf44fd800e171a031c00700c513ee003902489bf001c95e44d3800e4ad2268c0070a35131e00390e68983001cad5448f800e43ea03cc00700f1049600381248917001c2e84445800e1b32221c0071f09110600391d88873001c8e54435800e3f72219c0070fcd109e003904e883f001c7984419800e1f2a20ac0071e65102e0038efc8813001c77b43fb800e1562012c00700490fce19d819a87ab4784a41821108650f3e2a29412879b0e6c13143bf861a2cf21d9c31103350e9e8bb8149028e1a6c1cfc11b1f150e5677393cc87230afc56b436f95b2178c5674369a8aa2c0c21b8b1886a3097c747415186a2207c0a843519a6634d413b8d2c868f52246b2893286472f3c5de8277178d08fe0cd8239062d080e71182911da903566e680d51b29066e027847b067e066ca53820321b208fc1914337a3aa376a191c3a50985080e027847b0336529c1998051060a4bfc9e681091dce018453884c301ee27d470389f30f0e27c20cdc04f04aa1434191819b26f2213c2fe90d90b9e0cda0cdc32304aa1434027806b047e0d1ca12819b0bfa173c1014347847e0c8c1738337867e013c162806a864f3b9c97f432384aa0fd4027847b064649ec993432384aa0fd42868469067e013c03884870f2e2ebc28692be85bb0b74106884885bb38741098c8c8117022c70e8c8d043e38aa045c2dd01163ad216ec21b05b90bbe6ca820d1b6902c602780b100d50b7610c8cd4816302c420442ab850e372a12acdf5278a0c440278051098201ac03085e70bca2b8a0d3c04f064601aa0d0cbb5176e13ba0b5c33b25fd00863838021087610fc4a540218e0e251c2298b428033006401094c31129008600c802102d6006441b82dd113600840cf81a5103648143d1888d0f363f640d38641055606820d3c4890212466418290268343006441b80210a4a2284433866b10361e8c3ce87930f323d3425e819f034206948ed8685057a0afc2cd957910ae0c64a7981ff07a64c7c09c8255034d0b7600c802110360aac4c288a0858b36d46ca820f19010a166ca8dc1050a37ca010c02100320aae81e886680430084028819f034a543401080190572206c15582c5112a0cdc44d850b1e7a04ec00c82c5112a008415c881b05560cdc44d850b0ffa067c0d280f7060e01aca9595950476220c05682ee858b0064a6142b980322282155c1a3034a0084028831905f1090e42c8844840f081c19340219122006600c8311000e0064027806b0aae154c0cf8021001e00742a281a506660cec6a188770bfa179473f8e9904ee38aa00cd27f0346067c0d283350486006413ac28904ea382a121c19f034a387473d8277066a3a22104cabf00d502ae29e928c80eb13649364019809e01ac70a8e89041a393a008c0070db201c42859530800f001c00c801125960d444144007800e00442878347090e042403a820900560064030883480eb) (ReplayFast.packedGroup 6 0x14429090530d3e10e40d294db0b3652dc2dc8137220a05c429c814b09660adc1ba8191022a461c7718207022a04240c589bb137a270422590aa83172b64185877304ea28ac0c587cc84eb02b419e830e82e319bc00c82690d6e46140209053087204dc967869f0b7244140f686130c2a0b7417f94db034a019c059805107da106c0a58051022a461c7838ee302e20aa4103c35511a905c613a904c829704b408ac2071aa5019e0f781708083006402882690082142c16a84c0808319bc0f6826900321adc8c280ab10c60f247e7801729be01442909539117e0b547c4869f116e16140f981150f02064c020811f0a96117c7a38d1c8083014400c82690d6e4614a9c82d5116e1e04337869f03e6218c055811503260284a5b8f89117e40f47e780170c0e0c6405981ed22f6487c02084150ef61bbc0a5853300ce10b41ba83cb01f23d3c38f912314590f2e497892b192e23b21e4ca6d0cc902ce0fe80b286ab2b6449687310bc60c2c75242ff80a2253a16ec66f1bf607b400c92cf25b6193c26342538efe10420f6d08d200a07ec0f684d90b163cf20f6cf911f9d06a63cc84f481db094c16e80ed035207b4188892683db094c16e80ed123206a601584f900320144182806111da065c49b814d1d0a0c4c46f807f0bfa205c0d489350f461e6c7ec816701421d24205817281db094c16e802b0d7a03b4030831703da0562076c91905ba1a9412980ed11be00ac182804f11d60534a0f891d0d2e1cdc3cd87e9298a52f424a8493097605bc89d891b080e181ca30891e85bb094c46b806111a9094e02886e306aa2382035c50b00a201ac8e8826a845b19cc166812109e612d4778879b1e4a51d45758476845708ac3ff80610fed08ae3ff880900a24b2c4078dbd0fe6013c18680212b6e0f24401415d82ba2ddc5bd83cb16f1060630282328257094c0958c19046104ae23482530afa11b409584e70cca094c234917909ca190a095c12b04a607bc7b7412b89ce04ac1108180825708b416e84d509ce11a41299179033e138c23783a307fe11ac2a5812b1edd060611582dd09ce11a4129917909c620845e6818100520a345f742dd894208ac129846922f20fa41d780811ede094a115c253074211a48bc8c19009e08ac16e8fdf032e2eb2116d49b05fd08ae115822d1401139e60c825285ff094c60c84e509ce0884180409f813e009216ec4e709ca11b423782ff06020ca413942538942094c1d6824d84c207cc126425383e237ac126c04f04d105c60f9869e804305c40ca804f0b3a05c419c824d009e1ecc010833f05ba084c9308e590aee15442f281e31cda094c71842dd809e02944129260849b05c419c804f05ba179401087b31942335c1268cba85bb013c2bb802102e21ecc19f82dc8acf2dfc0664021804206540b8402182e20cfc010403597762ef427740218b9e013c2ce80352a3215cc2b58ca50c7a05c43d98341244a17342b38713129a3efc8f5802119911c4e373871304321e9e70a8e2f0d06389a0b8c04f02e216722b3c2d300e105c68058255009e17342b38035194a1ecc91287a7004247ac0b84567809e1ecc2b38c808f6756dc02741618ae649ec8d78f9502c11eae35880c2877f33fc67d862719f1085610a845308a20efc4e74215842a11344b1830d11c11e9e15785e48f2f35ac2154795a606443447a46f9871a34c40178dce891f17443ae86f882473bd4091848e804310b40108f1104bd08564a1830d11b106660cc8795042a086c6fe47959cba083471045cd8b3a173484085732a31170e78686f70b86128c503478f80a2142c98e478d8ba20bc23c5c6e70f16087c1098e4c8f17328435cc21519a90b7616e8ca0835f06bc0d8800d0d711e2601c804102911e1e35685411dcd1d7632e800b299d0bbe1778dd88eb737646f6821b1b2913d627a8ff68d6b1ad43ae44a5841e12922abc0190aad075e21f875a8377075c0dd41a7834e064a007c541001d1b2e2f38238822b068c08a431586260c52289c0190d950a8e1519220834b069431c83fa87f312a4289400f801e0fe21b0c0dd0c220d821e1c3c305e91dee26c946e8eef06cc20c477596661a2c4e4477399523a0c07a8c368edb310462886c118991dae4dd830b160d1d963b288d68ed326ec3458b068ecb1a2c49b475f80562622377c4430601149e4e2802b165104562c38114881f0484166867323e90b6e10595b685032b5401589a883ef24cc01588d682e3374463c82191b19056611c804f02b240f44d482810056286c069891882b313dc182815900561ecc0b882db166228cc35281f716221a5c3cd852d0a4e10ec582840f16351a5e27b8f2e85b700ac0288305130a4fcc3238adb0f361e74879879302124f3ca798a8a82b30c144e2815913910a06027802b143601441828ad70f46191ca7b879b0f3a43cc3c98109032e561a0f6c98d00b3050c166812103da19cc1768751234a433c02c803b29d60a0483541edaafe00f40a2405985ca09bc31c8673059a048453482ed05b600648d290cf2aaa016401d84810dde196401281ed09ba08dc2cbd2cd013d07b6277859707820fea0a1c75102860b540f6909906933e6490f958285032e845d28277174507b611887510eb1050e3a885b10d2e16e493887590d2e1a440a1921f024246940f682ec82871a5c0a183490501))))) (q (q (q (ReplayFast.packedGroup 6 0x160416d80930c6e107c155807502be1c32041c31102d100e601c804f007b01341344039809a09ac02683110296005401e8151002a09540268311033600e401e83110296066c0b94039802a013400c80390bf206cc35984430106024c9528659090255d41fc958e802b0054027804d05a61a842f5869b0cda26341ca804f0d4217ac97f40158132005407d81018e324bfa04cc01501f6090a00ac04d131a049c34c8671104600540e486a105460b6407d80510e5a04047e4813f04ea07b404c829b03be304a093c0ed131a526c18b8239009a049c77385410a92153c33685bf0d3604ec09890bb0c36204c5d7922e824f03ec16c872905c20a844c6804d038a09146a78df90536392a080c051032e1c7207dc0ed062e08c2076c04d017b0c441358312809b02f4026805100fa03b48bd811d032d03b6026807d017a0b54028806903fa02040598931032e4264251866d0cde062c918815705ca09cc16c8f0128321c0c067845301f63a3c39184650f3e41a4278852c80fb0b5403e40bd809a0b5419f807da8021c2a026c101017a08ac16a8019060a013484c90590d3e487c25884a3095219bc03e8317046208dc0a182b102ae03640ff81cb1a8e005403280db1f16120421983ad0f6203b206cc1390eb101f616a804d0d3e19b425484b10202426490f80bd047e08ac00c804f067e0ccc12a825d2b4a55a428d807d22fe461c429844301b2015434a8302809b0b5408080bd047e08ac00c80510b7207f42da917f083e01340278fef067e0ccc093825504ba3c1cad28767069212ac16d84db07fa5214181846309ae3efc3cb404d820202f400c822b0b6a107c34881e90c82042416a8305062e050c1118157023a0fb4176818b0562487c381830308a63c9c18c804d13da29bc4f7404d83fa0b5408080bd062e050c8b98223003208ac2da841f02ae07a4348811d05da487c1818017060a0fb402882b10a4608dc2dc917f03e608fc026810f090210cc8b8842901d9040616a898d0d361a8433681f3064d02f602886570daa1b4c10e80bd09d604041718f8b0226100402390d504aa05748b8815482bb1b5436980bd09d6195c10e81011f16100486a805104bd055616a815704d902f636a86570d9e0874369822b003210d405e83b9080245fc0248f8929d64cba05ec6d505aa195c367821d281e1954369822b003210d4320810900a23cac86a848b03e61a4412a815d070a11740aa80bd02e206847e786b505b22f0c13b8bca82bb147c1de84ef22e2057458787cd04be3c9a05ed0d5045601441c2845d02aa05c44198223017905c627184dd0bb212cc0b8811d0285122e86a86d505aa195c367821d0caa1b4c1158019086a014434f84a3095213bc2ec83bd08ba055418981718d5a05c2155c56d09150a4e993918684f709740884279855609ec69e82791b7d09ee13d82931a65128618b8228826f157c09b446b80a20aca20ac1d900a61be21aac35513890aae6db82ab1a69101e2038054882340543ea440d805e0e34029874b2649101e2fe918687db0c4c7b39148813b056c77684ef013a0f521e5c46928f90c8e1918beb177a0b845e043c980a209d2088c1110df90f0608182d9267a1bda1c8c2a323290d5602889c106aa27221b4c523072103b6076805106d2118c435803718890e46028819717562e841488ba486eb28c42238a2a86c3118c50b846486ab442c4e1415982b2271a1a7c05116520564597426d80a2065c6dd421da30e1a3c11b4171a4ba09b410e8170826f0e342c181370b5909b66448cc504223262076c0ed11cd08ae16a88b683ef02b428187c524560d3c20641638c86162434a40118a16014445b80110c9e156a06dc0190ca21964376838307f5036625886b30d1e0512039c43f08a22bfa035c5c9084d001e03588df000e24cc49c818b0ffa235c0fb819709f223b40398935254212f43cd879d12323f643c9947b130a24dc28786b1036a01fc40b86db0c82196c8ed83fb057a0afc7f088fd021209748cc8163004a110c18380a1040a0f042cb943480e72464003893311ae24e40fb88ed032e01ac46f818b00e63fcc49b4073859a395432b85af1832364a035c00712663bc43cd8f25096a13cc49c87fb0456235c0fb810d11da46c43da8477006619340a68ef10f323d34279831b285a29cc98f91c301b6036435486a70c1e44e2003c5250eca001c1aa88de800f1ff41b08007125601ac48c400786c209b449788d70a4a062c3fe8919131a426409086410caa166c003801f00e6190c4964361927224d40fb88ed11ae0a9c838426d86aa142c46b851d0a4a062c3fe90d7259e09b43988be31232263484c81210c9e195490d801f0ab50d5629288d706aa007c0c586b104ae1ff40c7807f12310d562928764867b0c6c1b041f783ee428448c430f8e92235c05789bc85bb2f5c5dd821b17d10ade74c821f195d0a961c88a7884eb1d7c54442178562270ca7a89bc840f19ac55d41ed9c4e37e40ec8c2c804f009c152418b81da24e20b8cdfd042e32220a5c33f062d04de1c687ad0f5e1d8c3888d31015e16f208acfed0cf619d402780510d6e0c849b181150baa01542e1801b0a2d045602883210d6e3fb433d86752499019e76f86831dad01067f7826905aa19bc13480670032010435b91850c2607b430a8fcf06320b7417f92cf0166) (ReplayFast.packedGroup 6 0x498432e809b0ba21444358803504322e042b3402f815e013c0178f59009900be2a8804f005e17bc1a0873500762d244c9403b8076087c6678bff03b2325201dcc4d1dae0764724402f809e0adc0178733043e023c626402f809e00bc10f85df007502be02781cd03e6078c093802f043e31347638ed71c92014c37c80af081900be6608cd5199e2ffc64a8563071a00bc6ce4127809e00842bb83c502a2049c0234151802a154c72d8e31082a050a0a5ccc10426396a0a1ce650426333a052c015014904f600a8c40826f005470e4131884e407a08ac03121d904061c3917e81b3005475a40d5802a388c756820d1cbd022e00a82630b76022a02dc11f00b60512063c0150db1027600a875a81270c1c18489f280cf005413140559c5a086c76e4051802a022a026ce6b043e328201ec2130d7100ee6268ec71dae33547248067026d005602a833f00aa00f40268051060a065c971801500760ac4049831702ae1ac404e83550bfa50d41ea86d309123c7409d83e3061e32ba04ec05500a2065c00a852701260c5c3588157060a00ec158818b023a00f402682bd13520afc19488f9098a0f2418180cf242e085c00a804d0032144420583d50e0a1b5a049c313060a0154028819700760ac44e1830500aa01440cb803b056200540ac403b80aa01440cb8fbd0d6e047401d804d08d60cb4543914916760f0499e81452832040420d81fb235226a402a8051002a065c0158527068e4e0c581408f83c23b5a041c3c50df1015601e803b009a32046da8c2900aa023c0778ced01060b146ca82391bda39e43a9874312224a4ca1d8fa71bd1020e0418230811f037c0c5408380aa013418b80951832098413586d30b8e07bc350848d074a56f40c24055809a013c18883f3012900f611b94df009e00f4188814a807b013cadb803b007a181411e8c190c060b3c1498148807b013cadb85f9002a00ec01e868f254a024c047850d182e0cec0a384ab2ad64bfc04e80c6807b013c0268095245a0cec77d403b807608dc498803b00aa00f406c8083062e1accadb832302b61ac4049862b0a22082c01a828f1735020e498803b00aa00f406a831701061b4c1b440d59262015401e80d481b324c401d8055007a01345e78e4f1c2a084474c808301ab1b2c9e64083862e1b4416d403b926200ec01e8caf191a0a3c63581391901015601e803b009a020c6578931191a069c148805519b1020e4988083018f0134027833f0129020e01e802107ee0fd404193cd08224bfa041c03d00ab1b4c0cd403d867600540fc82d7007a04fc0fa813d009a36d40ba829f053a0cda01ec03b027e320201dc03b027a00f40268055126200ec0fc804f00a2065c6da817505b200546ed82d7053e475201ec03b027a00ec063813f030e24c40ba403b926200ec06c923080770154189805500a200ec06380150c7204e43a889310cbe19842bc9277007a020c040846506a100f611c804d1d32393c7468d670b8a00f2041c04f07920afc1a7403b818e015411c804f022a24c402880831df600ec0818f8b022653942388de91bc237b46ca81dd039d020e0638ff10105031e49880c7027a1cf2063c931279a04e406a40559262013405083d500aa07e409886cb018e4f3410781391b2904c60508931009a0f5402a81f90765015602a826a822b24c4050804d022a0f540fe874f076609aa08ac04f03fa09a2080c01505ad031e0268e011cde0a84148813d1c9d027636982df02c10136111804d013a179c080409d809a015619d83b2809b0b840268101022a05aa026c04d0b9615ec00580550a9e005432f86630daa1462026c04d0daa005404e839b02a6062479d409d809a005436a85d105d20b9c17081db286a054c02a9187173a031c04e404d862e0954188833f06760b843ac8181091e172c286800b00990456080833b02020b8419f82790202013c60c859f04aa0a4c02a4101820208a408a859f080e0c5a08ac10104520454187810104520c5c08a80a1020208a4093c511091d045608082e905c2049c08a8f05245a0a1a093c4a10201045608082e119060a1a080c2e101ff040412140fb8baa14ea076c4ad09f615e41d640cb894e164421940c7978a2eec1418b9a80230144165875723fe004205ec21b1c4502c604886cc813315cc023402780a206548b08027009e56dc01080b0804f013c0ca802700321ab40db81b100160034269408984c6013a02cc8b7086901364298054808f173c2c94027832a013c02680270bde0b3c023932101fe37ac0a34027822a0164028804d0af615dc2b8804f183219f429e81951b7a130cadb8089059e031c01340898db20224324878b1f7e3d12044c94d0196533418489f680b30144026857b0ae2013c2a0853f0032482426f86a1035e0d0419a90651e7901360268dbd0041013629f804f00a20f340278051011500e60f995c6802b013400a8089007219cc84c82cd024203b402c82ed062e163419f8da88073013405e801500723e6408d921f0132013c0a593128133005401c8f9902360034a4d921f01120134028819706920504349839321762ebc38a86e11bc50226026902d04d1020e0c38348807300e402682d304d100f604487a9033900e601c803d009a013c188814b22ee051c255869f1faa1d9c0a480150bbe066c12a801900a20e9c04187890b82)) (q (ReplayFast.packedGroup 6 0x2c04069814d00b21cdc39d8fd9200e1dfc0b3909702ca028457e81091f42190436486c7099617745b0808300e647a2031c02100b20244580850702da21f42898b0501262c247eb85f5041a537c3ed85730ca6018c2c4843908bd0246010816d00b20254582804112a22c244dd8091004212742498acd131a19047f54095812a008425c89bb029a429c58340958042024c58489bb029a02541ec8afc812b0084a6f820e812719ac048c0210d1a26ea02cc021159a008481e8b090042024402c8a29137613e44ec8799068e14b2048c0211605023e4ec93c281170084a6f4089a7360484217408380422bfa038c02104d1019e378841c80c300842ac40598042054202ac05503390146028804e80ab0a6c0b0405380421daa023c021008d014614b82951afd013e71781370532352a023c19702b9010e0108ad8807b048408d8272807700844de802b161d00d60108ad4805f2cec19680fb0099009e1ca92fe8043009c1a08035004200f4013802f009e05cc132865d08f60264161801b04e60a1201ac03d005e013c117809c8043013c01e8043005e011c0108511006a00ec0d04047809e00f4021802f02e5010e358822f046256da01ec02f004e05540274027805e013c0218067008600bc02780270642022c7864027808e014c0138043005e013c028809107b61a3c3599181014a01540d985d1271e10ac041803c80a7011c0138043005e013c18f815700a202442fc86b3014a014c0584047808600bc02786b10129010e0138042806b01c401a4043808e0084017804f008605c402c80350a2200ec0cd81a10f1901660218171008e00bc027808f0b9e0bac114404380b2010c044927d005e013c23d93cd1dce04e403080930149022602c8339009e06042e7822880b3010c010802f0be617b4288902300b20f2c3588511006a013c19c819509c2180202cc0210a2201648114071819a00ec0cd4059808600842f985ed034a00bc01a804f0c72198c03f827300361972023c047045e016419c818080b3009c0218021005e08bc01a83f507ee013c93e85f9202a4a949e64047809e00bc11781528087010c010804f058e01640388047005e02240fe85b9014a02bc1f8821501a902be017808f009d022602786c5079e01c420f8047004200bc36f94cb0952023c1fb861f1dda1acc1334043805e013c05780bd0112010c29181570ba2014412a839b07de175a021c2c7015e030c02c80890086013c05e802f011601441cd8091036617c42a3868f271e072c0ff85b908c646048be40bd858e030c02c802f009e02f4033805101221acc1c58214818700bc02780a500ce0e7402840bd82d2013c01788330332024434780bd1ae902be02795b7015d0226017808880b30b1c017804f0d62016404ac2310129016601085ed006a14440d18059204502be027802f00a10256adb80508087014c027402f804e00bc02786a3015e0c7402780c30e1e180c0ad8043030e169c19c81ef0f0e07d2021c0af0186013c021870f06721aec37a80948087010c115804e8187009c01740af804e00bc02780c31c0602bcadb40c38086067c061823f0d761bd2057c70f015e013c2fc80430b82067c0e780c303e207bc068917d2302146495240d18d6e176c02740af809e067c021870f018613a40e78181015e0564a0c82f6815f010c0cf804f018608fc35d86b70c3a009c0f880a5030203a402780af01a24dec7a29019007a130ca238645061a4f4c4da40d183e2067c01c80ed1f1102be231821503b5020e186886a807b1e545ad8d28805f013c6f580a5005e00f4041804f035e014e0308092807b013c6f580a504c23064029402f805e013c6f580a504c2306401e804f0dca1abc11e4083809e37ac0528261183200f2017c04f1bd602941308c19005e014e2a8803d83c6073402780af0402084c01e821f0296050c64a802100a6020a017c4c3009e37ac0528c1901260184068802f158e06bc0578213136e192c66c402f809e00bc2e3835303de1d7437a818110a60ce40fa402f809e37ac0528261183200f40174015802a071a058c0150161095600a82dc845b00541164163802a058a122c0150ed908fe00a87aa833300540cc423d802a1dea11cc0150ddd08de00a864284630054533422b802a18fa114c0150bed088e00a9250843f00542a940c3802a030a10ec01504ad063e00a818e843700542ad4219802a108210bc0150dcd074e00a81d284230054154420f802a1652106c01526cd082e00a911883eb0054a904079802a01e20f6c0152a19078600a936083bf0054a3541dd802a49fa0edc01526b5076600a8e10839f005493a41c9802a47fa0e2c0150db506de00a86dc8363005468441a7802a34320c9c0150325068600a8bd8833b00546b6419b802a2f5a0cac01505f9062e00a8ea8830f00541804181802a0be20b8c015068505ae00a8cb882d300547564161802a3ae20afc0151a1d057600a8dd8811300540444159809e1704094877682ab0d040a9c01505dd0546581802b1375049e0158b1881370edca4b40358c2e0054288855d0d62026c93083e5006a408c2f9812707963bb40a8868f07ea121a0a8c0150cc61a3ca5541278136157428890230bda006421a822b04c9026e00a82630ab900d600a84e1177200d2014c0150051023e00a9260809b0054abb403b802a) (q (ReplayFast.packedGroup 6 0x1e7c05180a70632479c24a8119022e1d543de86ff0e023c343a687530c0e201431793251cf20962063c467063606cc27c852d0f3a1e4c3cd8f252112125418c90cd018e019a04ac43b0c1a037404a40c7863240cc33d86750cf219a4355808b046e1a0400c8409036e031c28786410cc61a2434281c9057a08f46d390710aa90546045818e807b45e47ae804b0afa318c0cf815b0116070c0a8901b0ca607bc0a2932d023600f418a802482cb148433c84b282a3012c2be8c631e5605420adc03f02ca056c3334165818e34ec0adc08100e105660f88f6e82a31ac40e2407b82ee01ea064c3e92891024e767838d1d89023e1f58372811301cc033407b82f205ec20c406182a611240aa4055997a2fdc66183b104ad010e064822b00aa059403081d700860ab4029404382a201540b2806103ae03241158043227e5312021c15100aa059403081d7019208ac0218121030619cc0a68493096a127c135815a80ab054402a8159011e076c6eb800680ab02240c1851d019208c4284845b272a024c0eb807b28c23c4c157817902fa134402a846f0a860d747a18fa3214901ee003808908b614240c180c90456076c304843f01ae187403895011a3616e403d87b701ce49bc192862e812703241158151029a023c0ed86090125023e0448183297201c2044c089019208ac02189d92142075a044c007019208ac305805308a202240ed818302a21c7c3db862f00e21774047826d01fa01a416a862c84db02840568b6102b1023e064822b02a2075c984808f02b202845b0408980a614740c180c904561014136815b08d2001c03880430ce60b2c850808903ae0c64415426d800e12dc0a884ff086e03240c1822b0922035c2cd950100e21e1402182cb23fa3d420c1c0070192054411580670cd6060c34681d6830703241158151000e09b40b2806704e2076c0c18159089602b413a868700a509d622591a120f109c66008b57015e0562136c0c90456019c0a8802b09f2075c89f92a084d74d940ed426988b2014a02ac4b321763cd2027c04f00a20152132c8af1851098e6218ec084c30ec40298c09071e0e24603425f89e6440a12ec3ad00a500561d8801500a5095e1c6805284ab0ebc0294253846a0ff210ac37900a5001e10a8006849701040334215a07a06520c6c2150332114c0c6406b85fe17d42b9903300d61e4211fc1910a690086010837481930084064423d80420a92003c021000d08c6010889a845f00844ab422b80422cca114c0210ee9087e0108a2a842b008438b421380421c1a106c02106dd082e01092e283c7008413841df804228da0edc0211639075e0108a34839f008412541cb8042280a0bfc02102fd071e01082f2838300849a041978042065a0dcc021106d06ce0108ada835f008443441a5804221920d0c02110cd06760108b1483370084567419980422c3a0cac02112310636010892c830b00844df418180422c7a0b9c021145905c60108ad082df008458c416d80422c9a0b3c021164105960108b2a82b70084592415980422c4a0aac0211385054e01089bc82a300844e3414b804227220a1c02112e504de0108a308263008450d412780420cc2087c021165903ee0ef8ed481db043c28681110a963d5a06fc4830cc90356234812b1eb503460108280819b00840e040c3804227240158b2c817b0ec402940b18102014a052c6eb0dd2124c91a409d867a133c0494099a16a014a033c02100ce24d204ac14d09f24a7c0b78495093645d4294409381ba0cf4465849f09961cec24c825280cf019c04a84530042019c2938a33138a053404a84f90126014c42180bc8127008404c80670a4e065c04e809308aa378a04ec021138a019c2938a33029a025427c80d318ea02b492740998042026403385271466025421e88110179019e01089c5013a02c4052809901ae18346eb809301862cc430e80b70e3e1edc0eb80f9205618bc03480a10b36177403380532b521e0c0c8873f099228ca033c50908b60ebc68d85e900cd030e0108402814b00844e280a514664b3c0499309017b100c59840b18896114404980af9e16014a052c191013b029404e8098814b02949f78092814b00844e280ad078a112c052933b08b20de426b8c7907561092052c021138a02b402983c514da32040c291932481027604e9161012502760108dd7138902660108b1a812b0084594409380422c42048c3b72346014a041c6b1036d01660109428801f008406f80210702016402986b702ae0cb4aa0818d00c255141a3852701061bec2518361001e2d5c0108127137d003e010832d0df619e433a84ad2a825514293804d0d6e003c211803b09ae17642e88131081208748a5864127be0aea041c0212a8a149c2d280cf0c0e2d5c31887c10f421c946b880f913862c64056800f0075018e01089a880b30164aa0806280e711449c14063a29219ec01a40598042149427b8053097600ac290832d009a082c78682b30402181c7b680cf29124a042d487990f3e09d43aa87bd04b240c40dc89c5023a0b5433784b316be526a007c021065a055c35b8a17076e0acc251846f08da1bec2a184390836003a029c02112560084031805314520164292907b0ed1018e01080531452550402c40538042034c4dd816d00a60f4c566903d12a1014e010806300a626ec58385050122) (ReplayFast.packedGroup 6 0x1894313824f1cc106766258629188d01be0f4806f1866091c618419b805a066c312862701e2347a0cdc02d1a4218a40788d24806f00b401b817d00e2022c0f380f1044a066c3148e43048e398a0cdce47048e399a01bc02d0c4a189c01b80f1811608ea01bc0710116079c0fe82251c82091c730402d805a066c01b80f1033a189431381a102fa332a0d0c0710116079c11381fd1922091c64d419d81e201c404581e703fa324c6668629048e33441138c9e806f10b4007802d0336112c01b8c5f00e2022c0f881cd03fa33cc69086290ac234942528227077d00de3128d270c4e10b4016819b00e2022c0f3822703fa0efc1248cf4805b10b407a80f3006e01c404586250c4e317462d822703d200b41248c54833706743128627034203c45fd8bf900e2022c11381e90336091c5f941a18c4e18946068c0b00e2022c11381e903360924601419d97fa03c4607419b97ea03c46024195a30209520c7c02b04a90636228801083070e3463d418187d201b20bec1fd00e105ee29c817724ca001a0bbc00f02a905b60ae856b0ada05b20b9c00f0949054e007815282db37b43608df282c7003c0f14129876e04a20adc03f0092531a0a6c59b022e113c7778d70826f044485641318af202da095c21504a904a610a84248247302405e4119899a05aa087c4b504bd04362cd826081f3068c09140f783ba14ea047c045011d03ae1c8917681bb022c0b140d781161622066c38708c5031e1c3836a816f0e1c1b840ad870e0db2029c3a900a5029e22a8052814b0e84029409d8746014a04ac35900a5024e1cc805281030e5c029407f8b66014a035c35f00a5011e1ad8052807716dc029403586fa014a015c37b00a5008606c829504fa356200fc01907f500460498c44801f00d4010801f001e01ac15a8673008e010c1858469007605cc28f81b9002204dc09082cd2176014c25d807f065600ac645840e80ff010c9f6879b200e077c4d8947e80d7007c00780470086004409b803500ce40f44c281de808f008400f800f037201e401a4021803e003c2ff804701160082023c01f001e17fc0868011026e499c02140218042007c007810d002204dc3da86410411008600f800f021a004409b84b509f200d43da86410c92019c81e802103be182c2188804805710e49ec401f802200d4023810f003e124c24a831b1d0d007e01a807f059a19cc3718047024200ac00880f7003e0c2c02185af054e059c08684ff01ee0c2c021801f08f211dc320806b052e08240e590bb02562ec203fc0670cd61a34003406b851a03da023c04700d60f5c033404780fe010c008800f0616011a03fc06b00fe019a03cc08b0d6201e203fc7a30f363c9404e82b9011600d4358907102da01e603f80eb031d01ae27c814d0022003c01a8007032e034c2298f0718ea4e1a015c03b002205bc27c809d03020c6c01591c3092a44fc295402b9e9a1cfc3cc87f1039e0292008c035207a037401d8011030200ac0b6810d000e44c41a592cf085a014c0fb819c805700d404586b1043a205c00c850b00fe086a008c01101ba00d400384970d1a1edc335806722624264216920080230374292800f03be03dc007803b02e6142c86b80070c16022c01a80530056019c0088070805719ac98284bf0b4a1eec3c983b52071003e053802b006a00ec0b780cd00d619ec007832f06f21bec3098071263202042368b4b088249ca035c0c300d6022c066803b005605bc01a88f90652055c35882190446033c070826f004a06d40b3810d011a001c01d816f0332063405681f701f2014c390872706f201e489787c3069a44d4815408d81161572035c03500563ef404a403b806a101408c820b011a065c063808d0232065c0038dd7007600ac202821301ae030c05b871f102a03dc185806a823304647f880348233500c00341178b72014a087d03d021d037604e867f0085031e094867b1bce3e7426c84e509da521a008c019002102360038dd7000e00d40468f0b00a62d5c24880670b364262046c035207a0674053808d043d029e8508034813b40f401a40958d16010a046c611013901ae2ae8042806b029c0d9806b006a034404a8131033627640d4406b80d63c2c003806b011a066c6eb834b02e1029e035808d0116029c107819b0696001c6eb8170814f00d40688131012a066c5768006812b00d40688131012a05c4035808d1e26001c0678453018d01ae0468053014e04c400380d308a201ac063803480d7001c06e80a70262023404581a1041e01ac0cd831912190376053813103660c6c029808d000e4c2441582ad033605c401a84572261029e046907b01a102360468043000e029c03380dd022e066c225811900a6003c2d281b30382075208cc0d1000e066c0568686822f037404680d10a12115c11f40dd8086029c0338007011a03440b88b5717aa037402940a7811a00ac068804300821a2a051c45b00a5023602181310146001c1e3808d0366010401a40a3814e04c40518035022e065408c890d02e24b3c0cd40a3814604c2053c0a702620c6c0d98041022e065408c8171259e066c10680ad08964f8492741198c1a425208bc0670b3616940298071233e05c40ca8dd701bb3c2c0cd40a7826200d4051c007011b010c7f981b3034a06bc27c814d01a6114c2d5808d237a119c63a90890f32)))) (q (q (ReplayFast.packedGroup 6 0x196003800b00a6016c0018001082e0fac0c9809700e201f40be806480fb01f4037d24300cd01966768c2901de320202dc05b00920f9c23f80ac80b7000c20b81010092014c001800107d60f7402d80cc80c3058c6ed405b8a3e064c1428bad05e9014e2ba81808013333c69180ef1891000e001842d069a00242ee857501ae01b4063804914ee3e8403386410041012e2bc808d00d900e6305807480131e3c001c003008600241f483eb000e115c000819300721afc3608201085a012c033804101360ddc0e780cb00ea43fc12d91a100b9012e1a685a51ad21eec3188607039e4f645ab8170807300e42d280670082073c4cf403d812e015c0734039885a18cc3db80378ef21ce404d4009800e01c401b8045008614742168001069a00e43208579018e11a42838009032617747b5802100ce01040ab815300ea017428090a2804316946b480b48013010c0009399009200fc006800b0012054c2f1815b215a01740718f9901a600846784039806e012400680011f42031c5ef8541279a090c39682730b4a0b2c033403780da15e40568575008600040a9956f0bc60762001c007008610b41a6800308ae054c2f180d90aea17ec790822700da01c401b85a500ce010403a810b0c164f2a01bc049007e002c004815b01c6541c0e981fb2301000e0038001010a0fa41f581930402026c1bb842d0196183412d800300822d5c03340038632058c0018fc8803f00c400ad23d0171000e0c880bd01d2057a000c06100b600040018015003e00547b7800305aa05640a3839f0291007e7b782d507ce15f4025803d01aa007c0808483022e0bea00fc197023a067c8cb917b00f602c427e80cc802b3dbc01c8003800210b402d8061007a010c1a680670c8e05dc25e92810f361e747928d6928ea025403f400180b600f400a801f00063dbc0f98f6f0162000400a803d04aa12b40818042803f00547b7801f0162045c01b84ad04a9007e0008015007a001c021845101f5000600a805b00c20f142be803d1ede067c12085a10002000c16a84fb0d35000e02180670c8e3b5422681768003010c0e680b1003e019c323805318a2336400093b90005007e27d8036802b08d401e8f6f002a3edc0ac80ec802b018400a805b1ede012c2be819f05aa019405b81010a1a19448cb801f0a96560c0cb85230a2901967b78061007a025403294af158e18dc025819f01e1016e030804b007a3dbc06a819f0a3a016c16a80a9012a02c404c80a3022e019412a806f032a12b4a238093295e18dc078c2210471007e00a801f07fd02a6030857d009602dc01e805b1ede0b5428e819f0072120c328919708e6145202dc0610a12147401e80430afa012c06a80670c8e02a405b85a5021a0f7402d901d22c204b40788eda80b715f4025803d0a3a3dbc06a819f1f6e46bc2b284ef088614740f7805a821b001c228857d009602dc01e80d5021a3edc9bd91bb15c235cc0c5827f1cf904369ca800708a2147480e8ecd025a03c690d8ae0815302bc030401f8772007a030cf6f03de01840548f6f0afa012c03680f11e5604343508066821b00f402186471ede15f4025917900da01840788f2b01aa436c10b8e9d04d20204031811326321872078c0b101db42b403140619ede15f4025806d01620184033811705aa1a84795826680c300f4021864702ee4fcc3cd8771200e054c01e8043069a001c0309154807b023401e40df8ba6163c1fd40938d3a024c259405988a610fc0b7400f801e0162030c00f00c1032e007822e817b003c0f540bb801e14ba05cc00f0175000e00780028137003c0c24063801e018a03fc00f138101d6007814a80bb003c0a1405399b2314407a8ed48057323461680f51c45009e0c680bc802b152429e808d002a199428691bb0ce201c42d894db0032022c003807f031202fc01580b900ba009c04a8052804f003c00c8671017207ac228802680bb151c29e851f01361bb402e80e2804f006433880b90a8e14f40aa80e90dda009c68b8101025e0432015c00f07060dfc2c8802b01ce114403a407f801e01c404680070a9214f400a86650a1a46ec2d894db003217a41fe83ff25160d9404a848309ba0eec22880270706032c0738075845e04ca013c00f0ce2151c29e80190dda02e407880e903d634040d8827f19b5005606f83fd011a022c00380c1008601fc160807500e2152429e8621044a009c0c781f9017a00540c380ed0e5a11446228263071a1b04761418fa5fe03b49e6407f8a9201c400c8547088a01fc046804300ce191c00384511da9037e03885490a8e023400c80df00fe11140c7804300ce191c0fd800708a2080c748418f849a037a089c00f00c60a349ec886b1dc1037e03885470a7a023406f804303de07c40038557031e114403385a50c8e3b32081c69900ce191c07d8edb0c523b7a06fc08d00e2022c0138549009e037c02480ed80323b9c0818113059203b403b81fe804f15240df81e5004d037e2a4853d03da037c07f419b832e378a0aac00f0a4603a40f58b8a8267346c68b86231a310496058818e820b003c0aa89c1040e052a078c019020a04947cc406f895e04cc12a4037822e1d12016c02d00e2022c0788225046600dc0cd81e903f601bc0d38cf30512340a037c62519fa092467b4037805a022c11280f100e203cc01b806f033a) (ReplayFast.packedGroup 6 0x121c08e801322f601a40bb84f70a5a1e9439380fc8027006402180670cc2191c0278d7f02c206b4145802f0209002e004808b046612140ae40038116000a004c00b011600242cc853d00e207340d681931476004c05180a701d22cec03640138012004c2b6800b0116166403881ad032614f451d8003002a00f40748d151676073a00ac009002615b4005808b0b3201c40d681930a7a28ec00180dd00861a540038457002a3c348c2817f00dd0056216808110d9004e004800b0116166403881ad032614f451d800301ba010c21680070afe05f401d816d002e3c3400984570101004e03b80cc8017022c00180090b32001c00580a308ae037402180130ada05f402280208027032c032400b811600242cc800700060374021800b0ada05f402280288017022c00485990016000c03881cd0d2a004c05380b1015601b49fb825c8027022c001800b001216642bf80dd082601c434a80cd076e1bcc33082d520b21a7c215866f055d002e004808b035a01c2004c00700d6014400480a70025002600d800b00a20214021806b0012022c00a841b01c6015c02f801d003e37b42f08d951be230a423a8da4803f089c0124015803601ac045800300e2007400a8227003e00cc6298c71048e31bc0f381e903062fc2019c1cd000e0f140198d8319ba014c0f38760806700cc2b481ab02e61d1c670871b00b5007e0e68007078a339c63b8d8b1b5a03bc0b98c1f0b4607f46ee40158036007403881cd00d6022c00183c5190200546738ddf1b16021c00f8910802b01c40e6806b01160f140198d9519da00540d5401d8116000c11a82210d2a104c047401b80a201ac003801381d202f4676400b80a2022c009800b003600741dd806101d200fa030c01d0016004c035808b00060f14221820500e207340478695046a37846408d9500c236d2047c51f00e20734042806b0de6061c047819303de2b1ca2381f4811f01ac0458003078a08d41ef8b7117522efc0308b9e80a30144047800700e2029c035808b000637846408265185207cc0f480ef1b2a36946768569083611d46f84051811e01c40e680a700d6022c00183c503e207f46f08c8100a237a46ca8033044e04546f687470c461c6c6f880b90836021c676408f810a01ac0048071023a010c21680cd016245ccad282bd00ce40ec3238177007229ec06140858116000c06e406b8116000c06e8043000e01ac004842d00e202060cb8177018600e4869806701a2053484c406d8116000c1e281cf019a187476488731c5901ae004819700d605fc0ee802e80d7002457781968013001c051845700d601b403b804100ce1694040800915c2151c2a685870e5d0206003845700d601b403b807b84a203a203bc1cf0c3a335c62780ef1a520644074406d80e201ac907806280d701c403680d70116168428480031e7a04e409f8487003201ac11a8661279901b6038808b000614248da84570146001c0fe80770a6e039405e806480d713ec05940659a4601942d2824b0c3901966938d230c4634a200ac087002901862b4817280b7021c05c4021804204f2029cc1519ba03bc63640519bd236546da8c810b4605ca025c00104a500fe102803e80930664048816e807f110c04f402182be03bc0b5400d8c1a026a001c0710042000c0038269014614740528081013a0004025805305920034024813b1e5653ac61080eb0509003600c800704d2028c28e8081013a531c07480bd007e050400685790796256c31a86630cbe05440b2858f00b50036298851d1f42090ca4d895b0c7609cc00d800d018a03241e18192807f046c02885410af200fa028c13504d2001c04e94c701d229b4805808f0cc20144108405380ce18b40ff80e9017a014c2588121023e43a4a6a805b839e34a2029c1451e561e9c10b8289052e3412025c51d00820b540e7861d0c5a03a405e81631a222e3c09381c726290086001800100e2018c0bb8019014a020404e834d215a0b249078121021201240ff8197021e06f4291807f026e01ec234806b012a008425984610cee037c78c4045848a046407782d0807f09cc1214025832e1caa010c47d08fe4f32001c007008a000c000803f004a00840cb80b70a8a02b42b78131019a01c4025841b15de0aba025c0cd00a60fac0c983dd07ce065c291804b0a8611bc17a80fe809745f4256874500ce16940044021800202141f383e90092009401f8003008a065c08e842d069a01c48bd8067009e1904010808300c10096001802506ca105a012c003082e014c022800300020fac1f383dd032611a40cb811d004a148c1789108804b068c23481970a46025c0bc84ef05ea1adc083958100fa009201fc03f0002011409c813f279a15e40368001007e014c1f5819307ba0f9c0018045027e04e40cb8523279a48c4098846905e90116032804500b6000c000817700ce1694216804f097e0d34320804b2336010c3ce928080cb0114033805b000610b4000834d007e02141b2804f0c820084046806180ce16948cd879d097e010c01492810d861dbc0b3404580ca0004030804500a6064c1f580c4808b01840018001008a064c1f4841680c3016c0008061010a0d9c1b2804f011a52d40f640858006105a030c00100b601840f690cf1f321c72030c08502ea0bacacf8060810b03e417590ea80fb105c06680e126d1)) (q (ReplayFast.packedGroup 5 0x10c004800b29321fb43de90f1000d002602181770002182c1a2802306ae1eda002d00b0085000e00780748003054c03881cd000a000c000800d0121000600981cd0006000407480090a1208fa004c1cd0026000403d800700b200140018008800300140018007005a00040cd8a8f0013073c76940018006001c002802d002a022c00483c50a1208fc00e8011017a000462c8d1719de089c2b08173077d004e0e68005001a02c2008c005002a2d8400d400d800e114400a808b0012000c1e2877d19923b3c02582270b46388c0b98e5e800b000c00880091d9e0054664800d01160f14025807125a207e471181cd1c7e3a4c01881150e821d1c7b8871b017200140dd4011800e114400680b100e1003600a808b0012000c00383c5002200ac010800d17fe31242b08629189a01c41138c35039a05ca006c021000e000c0098009004e00440068029002a00ac00f8047011603d4079817b1efe318403885a1002e03dc092861880430044006800303c235da00fc003000e11441b14011802a022c001804a801b004400480030256004c00682510c39004600384510012000c00f802102020042010c0090d420b54038401f800e00240018088803b00540048003000e048c0a7805480370024001800701d202f40168132802b000c7ef808d00860024001800700e20054228801b00e6019c16a869f0cde020200dc003000e4e9400ac00700e2005402c82150012000c0588254802b01c4045823b0012000c0588255006a08549378003033600243be8aef0c39002603881fb0011004e0018fde801b000c00a4009800e00242288003001a04a40578058801b004c006801b0c3a0134074401b800e002422992cf02ed00560cb817a802700240038451078a114c21f800300250036003800908a210fc2298003078a0034009c0af00910036004858701162dd4006800708a6089c5b08176801b022c1124009811600341198008801b000c02580098006388c0b482891d25000e03880030146115c0468007001201042928043085a026c11483770d4a4c8c005c0632142058a004c0030146115c0468043085a001c03384bf0b4a191c00486850932026c065800d0e11002600180070146115c01b87c68007023400180090116019c0058043017e006432380131be6198413d82c900c5004e004808b00160304a75808d008610b400381970a46055c04086b707c1000e001801500324c9c234800b0012022c1f780bf05aa044413d8139023e065c009852300fa036c0ab85d2802b002c084808d008610b40bb94c100fd004e08b803504b9002e004808b011a010c1f780a1000610b4003800b032e) (q (ReplayFast.packedGroup 1 0x1e447c862f00fe033c45983d1045a07443248066800b001c00086e3001600e4004850b0d7a112c00280bb01064c7c2ee87b70c5d002600086e30072) (ReplayFast.packedGroup 0 0xc0038001000a05dc22386e300720064004935700ba13d43cf80d10f7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32195 : (runProg 6 (evenMask 217) (s32195,get4 s32195 0) p32195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h24 h26 h27 h32 h56 h64 h72 h76 h78 h87 h88 h90 h93 h108 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32195 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4012 u32 32) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,Z5199,Z1042,Z1042⟩,⟨Z1994,(R Z6732 u16 16),Z1994,Z1994⟩,⟨(R Z2784 u120 120),(R (R Z7422 u64 64) u128 128),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),(R Z4557 u32 32),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u26 Z1314 26),(R Z5361 u27 27),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2200,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2200,Z2200⟩,⟨Z3052,(R (R Z7732 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z437 65),(R Z4791 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1517 93),(R Z5755 u32 32),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2337 45),Z7122,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3321⟩,⟨⟨Z764,(R Z5071 u78 78),Z764,Z764⟩,⟨(R u107 Z1828 107),(R (R Z6100 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z7293 u16 16),Z2575,Z2575⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4166 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1122 88),(R Z5253 u27 27),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2041,(R Z6773 u16 16),Z2041,Z2041⟩,⟨(R Z2839 u87 87),Z7475,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z247,(R Z4586 u32 32),Z247,Z247⟩,⟨Z1389,(R Z5452 u27 27),Z1389,Z1389⟩,⟨(R u107 Z2232 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7776,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4843 u27 27) u72 72),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u93 Z1602 93),(R Z5774 u32 32),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7164,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3393⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1875,(R Z6236 u16 16),Z1875,Z1875⟩,⟨(R u56 Z2639 56),(R Z7316 u16 16),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4229,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,Z5286,Z1140,Z1140⟩,⟨Z2060,(R (R Z6855 u64 64) u128 128),Z2060,Z2060⟩,⟨Z2946,Z7557,Z2946,Z2946⟩⟩,⟨⟨Z292,Z4704,Z292,Z292⟩,⟨(R (R (R Z1438 u12 12) u27 27) u32 32),Z5500,(R (R (R Z1438 u12 12) u27 27) u32 32),(R (R (R Z1438 u12 12) u27 27) u32 32)⟩,⟨(R u45 Z2299 45),(R (R Z7021 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3176,Z7819,Z3176,Z3176⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4873 u72 72),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R u88 Z1668 88),Z5814,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2508 113),Z7191,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3488⟩,⟨⟨Z982,(R (R Z5151 u32 32) u78 78),Z982,Z982⟩,⟨(R u109 Z1936 109),(R (R Z6448 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2679 u120 120),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4362,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u87 87) 88),Z5311,(R u88 (R (R Z1248 u72 72) u87 87) 88),(R u88 (R (R Z1248 u72 72) u87 87) 88)⟩,⟨(R (R Z2099 u72 72) u120 120),(R (R Z6900 u64 64) u128 128),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R Z2995 u90 90),Z7623,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨Z344,(R (R Z4763 u72 72) u78 78),Z344,Z344⟩,⟨(R u93 Z1497 93),(R Z5684 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),(R Z7055 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3210 u128 128),(R (R Z7852 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4895 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1772,Z5856,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z7251,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3632⟩,⟨⟨Z1009,(R Z5171 u78 78),Z1009,Z1009⟩,⟨Z1973,Z6638,Z1973,Z1973⟩,⟨(R u56 Z2745 56),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1091 u87 87),Z5206,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2017,Z6742,Z2017,Z2017⟩,⟨(R u56 Z2795 56),Z7442,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4562 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1318 26),(R Z5377 u32 32),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2204 u108 108),Z6940,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R Z3075 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z459,(R Z4798 u72 72),Z459,Z459⟩,⟨(R u26 Z1537 26),(R Z5760 u32 32),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2357 109),Z7139,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3337⟩,⟨⟨Z774,(R (R Z5078 u32 32) u78 78),Z774,Z774⟩,⟨Z1849,Z6132,Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7298 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4172 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,(R Z5268 u32 32),Z1126,Z1126⟩,⟨Z2047,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2047,Z2047⟩,⟨(R u56 Z2852 56),Z7484,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z260,Z4644,Z260,Z260⟩,⟨Z1395,Z5479,Z1395,Z1395⟩,⟨(R u107 Z2236 107),Z6992,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3119 45),Z7782,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4848 u27 27) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1610 93),(R Z5780 u32 32),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R Z2457 u16 16),(R (R Z7171 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨(R u26 Z894 26),(R (R (R Z5128 u27 27) u32 32) u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1884 u108 108),(R Z6266 u16 16),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u56 Z2647 56),(R Z7322 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1161 23),Z5291,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2064,(R (R Z6877 u64 64) u128 128),Z2064,Z2064⟩,⟨(R u26 Z2962 26),(R (R Z7563 u64 64) u128 128),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4724,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u76 Z1447 76),Z5507,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u45 Z2307 45),(R (R Z7026 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3181 u64 64),(R (R Z7831 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R Z4877 u72 72),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5826,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),Z7200,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨Z986,(R (R Z5156 u32 32) u78 78),Z986,Z986⟩,⟨Z1950,Z6536,Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R Z7358 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3859⟩⟩,⟨⟨⟨Z141,(R (R Z4475 u27 27) u32 32),Z141,Z141⟩,⟨(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u120 120),Z5318,(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u120 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6912,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2999,Z7628,Z2999,Z2999⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4769 u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u93 Z1501 93),(R Z5693 u27 27),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),(R Z7063 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z696,(R Z4902 u72 72),Z696,Z696⟩,⟨Z1777,Z5867,Z1777,Z1777⟩,⟨(R u49 Z2532 49),Z7261,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩,⟨⟨(R u88 Z1022 88),(R Z5178 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1981,(R (R Z6698 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2754,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2754,Z2754⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,Z5216,Z1102,Z1102⟩,⟨Z2022,(R Z6748 u16 16),Z2022,Z2022⟩,⟨(R u23 Z2807 23),Z7449,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4570 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1322 26),Z5410,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2212 43),Z6954,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3080,Z7757,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z500 76),(R Z4807 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1549 93),(R Z5765 u32 32),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2363 109),Z7149,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3357⟩,⟨⟨(R u76 Z810 76),(R Z5085 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1858,Z6160,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R Z7303 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1132 88),(R Z5272 u32 32),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2051,Z6803,Z2051,Z2051⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z7500 u64 64) u128 128),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z267,Z4664,Z267,Z267⟩,⟨Z1407,Z5486,Z1407,Z1407⟩,⟨(R u107 Z2240 107),Z7002,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7790 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4862 u32 32) u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1623 u87 87),(R Z5787 u32 32),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2476,(R Z7175 u16 16),Z2476,Z2476⟩,Z3456⟩,⟨⟨(R Z931 u90 90),(R (R Z5132 u27 27) u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1889 u108 108),Z6310,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2663,(R Z7328 u16 16),Z2663,Z2663⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4246,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1165 23),Z5298,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u56 Z2068 56),(R (R Z6883 u64 64) u128 128),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2975,Z7599,Z2975,Z2975⟩⟩,⟨⟨(R u23 Z306 23),(R (R Z4752 u72 72) u78 78),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1457,(R (R Z5665 u27 27) u32 32),Z1457,Z1457⟩,⟨(R u45 Z2312 45),Z7031,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3193,(R (R Z7839 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R u45 Z627 45),(R Z4882 u72 72),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1749,Z5831,Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨Z992,(R Z5162 u78 78),Z992,Z992⟩,⟨Z1962,Z6572,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z7364 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3863⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4492 u27 27),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1293 93),Z5322,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2155,(R Z6919 u16 16),Z2155,Z2155⟩,⟨(R u107 Z3033 107),Z7688,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z357,(R Z4779 u72 72),Z357,Z357⟩,⟨(R u93 Z1506 93),(R Z5699 u27 27),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2329,Z7078,Z2329,Z2329⟩,Z3252⟩,⟨⟨(R Z747 u16 16),(R (R Z5061 u27 27) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1781,(R Z6038 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩,⟨⟨(R u88 Z1027 88),(R Z5184 u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1985,(R Z6715 u16 16),Z1985,Z1985⟩,⟨Z2770,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2770,Z2770⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4144 u27 27) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,Z5221,Z1112,Z1112⟩,⟨Z2029,(R Z6766 u16 16),Z2029,Z2029⟩,⟨(R (R Z2835 u87 87) u120 120),Z7457,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4581 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1326 26),(R Z5446 u27 27),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2222 43),Z6965,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7765 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4839 u27 27) u32 32) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1572,(R Z5769 u32 32),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7159,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3375⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5093 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,Z6222,Z1866,Z1866⟩,⟨Z2626,(R Z7309 u16 16),Z2626,Z2626⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1136 88),Z5279,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2056,(R (R Z6847 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u113 Z2928 113),Z7536,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z271,Z4684,Z271,Z271⟩,⟨Z1411,Z5494,Z1411,Z1411⟩,⟨(R u43 Z2245 43),(R (R Z7008 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7796 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4867 u32 32) u72 72),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u88 Z1659 88),Z5797,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R (R Z2486 u108 108) u128 128),(R Z7183 u16 16),(R (R Z2486 u108 108) u128 128),(R (R Z2486 u108 108) u128 128)⟩,Z3463⟩,⟨⟨Z936,(R (R Z5137 u27 27) u78 78),Z936,Z936⟩,⟨(R u109 Z1924 109),Z6340,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,(R Z7344 u16 16),Z2674,Z2674⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4288,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u23 Z1171 23) u24 24),Z5304,(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨Z2080,Z6895,Z2080,Z2080⟩,⟨Z2986,(R (R Z7611 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z4759 u72 72) u78 78),(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u93 Z1493 93),(R (R Z5670 u27 27) u32 32),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4889 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1768,Z5850,Z1768,Z1768⟩,⟨(R u113 Z2521 113),Z7244,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3543⟩,⟨⟨Z999,(R Z5166 u78 78),Z999,Z999⟩,⟨Z1967,(R (R Z6600 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u113 Z2726 113),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4508 u27 27),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u26 Z1310 26),(R (R Z5353 u27 27) u32 32),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2178,(R Z6926 u16 16),Z2178,Z2178⟩,⟨(R u107 Z3042 107),Z7703,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4784 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1513 93),(R Z5706 u27 27),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2333 45),Z7101,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z752,(R Z5066 u78 78),Z752,Z752⟩,⟨(R u107 Z1815 107),Z6078,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨(R u88 Z1032 88),(R Z5191 u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1990,Z6726,Z1990,Z1990⟩,⟨Z2780,(R (R Z7410 u64 64) u128 128),Z2780,Z2780⟩,(R (R Z4004 u27 27) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4019 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1067 u29 29),Z5202,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1995,Z6734,Z1995,Z1995⟩,⟨Z2785,Z7434,Z2785,Z2785⟩⟩,⟨⟨(R Z190 u72 72),(R Z4558 u32 32),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1315 26),(R Z5362 u27 27),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2201,Z6932,Z2201,Z2201⟩,⟨Z3067,Z7735,Z3067,Z3067⟩⟩,⟨⟨(R u65 Z440 65),(R Z4793 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1518 93),(R Z5756 u32 32),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2338 45),Z7134,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3322⟩,⟨⟨Z767,(R Z5072 u78 78),Z767,Z767⟩,⟨(R u107 Z1830 107),(R Z6106 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2579 49),(R Z7294 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4168 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1123 88),(R Z5255 u27 27),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2043,(R Z6774 u16 16),Z2043,Z2043⟩,⟨(R u56 Z2841 56),(R (R Z7478 u64 64) u128 128),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z249,(R Z4588 u32 32),Z249,Z249⟩,⟨Z1390,(R Z5453 u27 27),Z1390,Z1390⟩,⟨(R u107 Z2233 107),Z6983,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,Z7777,Z3105,Z3105⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4844 u27 27) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1604,(R Z5776 u32 32),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7166 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5099 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1876,(R Z6252 u16 16),Z1876,Z1876⟩,⟨(R u56 Z2640 56),(R Z7318 u16 16),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z5287,Z1146,Z1146⟩,⟨(R u56 Z2061 56),Z6870,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u26 Z2956 26),Z7558,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4706,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1444,Z5501,Z1444,Z1444⟩,⟨(R u45 Z2300 45),Z7022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3178,Z7821,Z3178,Z3178⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4874 u72 72),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1674 u128 128),Z5818,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2509 113),Z7192,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3491⟩,⟨⟨(R Z983 u87 87),(R (R Z5152 u32 32) u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1939,Z6510,Z1939,Z1939⟩,⟨(R Z2680 u120 120),(R Z7353 u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4364,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u120 120),Z5312,(R (R u88 (R Z1249 u87 87) 88) u120 120),(R (R u88 (R Z1249 u87 87) 88) u120 120)⟩,⟨(R (R Z2100 u72 72) u120 120),Z6903,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R Z2996 u90 90),Z7624,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4765 u72 72) u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1498 93),(R Z5685 u27 27),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R Z7058 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),(R Z4896 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1774,Z5861,Z1774,Z1774⟩,⟨(R u49 Z2528 49),Z7253,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R u88 Z1016 88),(R Z5175 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1975,(R (R Z6650 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u56 Z2748 56),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4032 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,(R Z5210 u27 27),Z1095,Z1095⟩,⟨Z2018,Z6743,Z2018,Z2018⟩,⟨(R u56 (R u23 Z2796 23) 56),(R (R Z7443 u64 64) u128 128),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4564 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1319 26),(R Z5381 u32 32),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2205 u108 108),Z6942,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3076,(R (R Z7747 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4801 u27 27) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1538 26),(R Z5761 u32 32),(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u109 Z2358 109),Z7140,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3351⟩,⟨⟨Z775,(R Z5080 u78 78),Z775,Z775⟩,⟨Z1850,Z6148,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z7300 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4180 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z5269 u32 32),Z1127,Z1127⟩,⟨Z2048,Z6790,Z2048,Z2048⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7485 u64 64) u128 128),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z261,Z4648,Z261,Z261⟩,⟨Z1397,Z5481,Z1397,Z1397⟩,⟨(R u107 Z2237 107),Z6997,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3134 109),Z7783,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4859 u32 32) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1611 93),(R Z5781 u32 32),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7172 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z906,(R (R Z5129 u27 27) u78 78),Z906,Z906⟩,⟨(R Z1885 u108 108),(R Z6288 u16 16),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2648,(R Z7323 u16 16),Z2648,Z2648⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4241,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1162 23),Z5293,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u56 Z2065 56),Z6878,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u26 Z2965 26),(R (R Z7566 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R Z298 u78 78),Z4728,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1448,Z5508,Z1448,Z1448⟩,⟨(R u45 Z2309 45),Z7027,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3182 u64 64),(R (R Z7832 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z618,(R Z4878 u72 72),Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5827,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨(R Z988 u87 87),(R Z5157 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1955,Z6546,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z7360 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3860⟩⟩,⟨⟨⟨Z160,(R (R Z4476 u27 27) u32 32),Z160,Z160⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5319,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3005 43),(R (R Z7629 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4772 u27 27) u72 72),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u93 Z1503 93),(R Z5695 u27 27),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2326 109),(R Z7065 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z697 u16 16),(R Z4903 u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1778,Z5868,Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z7263,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩,⟨⟨Z1024,(R Z5180 u78 78),Z1024,Z1024⟩,⟨Z1982,(R (R Z6700 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2759,(R Z7393 u16 16),Z2759,Z2759⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4048 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨Z2025,(R (R Z6763 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2827,Z7451,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z227 65),(R Z4572 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1323 26),Z5411,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2213 43),Z6956,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3082,(R (R Z7758 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4808 u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u93 Z1554 93),(R Z5766 u32 32),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R Z2381 u78 78),(R (R Z7151 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3359⟩,⟨⟨Z813,(R Z5086 u78 78),Z813,Z813⟩,⟨Z1862,Z6176,Z1862,Z1862⟩,⟨(R u113 Z2614 113),(R Z7305 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4206 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1133 88),(R Z5274 u32 32),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u56 Z2052 56),Z6815,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7517,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z268,Z4668,Z268,Z268⟩,⟨Z1408,Z5487,Z1408,Z1408⟩,⟨(R (R u107 Z2241 107) u108 108),Z7003,(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨(R u109 Z3143 109),Z7792,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4863 u32 32) u72 72),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u88 Z1653 88),(R Z5788 u32 32),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R (R Z2482 u108 108) u128 128),(R Z7177 u16 16),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3458⟩,⟨⟨Z932,(R (R Z5133 u27 27) u78 78),Z932,Z932⟩,⟨Z1890,Z6320,Z1890,Z1890⟩,⟨Z2664,(R Z7330 u16 16),Z2664,Z2664⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4248,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1166 23),Z5300,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u56 Z2069 56),(R Z6885 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2978,Z7600,Z2978,Z2978⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4753 u72 72) u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u76 Z1458 76),(R (R Z5666 u27 27) u32 32),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2313 109),Z7032,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R (R Z7841 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u109 Z657 109),(R Z4884 u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,Z5835,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z7238,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3521⟩,⟨⟨Z993,(R Z5163 u78 78),Z993,Z993⟩,⟨Z1964,Z6590,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z7365 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3866⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4496 u27 27),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1304 u90 90),Z5324,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2175,(R Z6923 u16 16),Z2175,Z2175⟩,⟨(R u107 Z3035 107),Z7691,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z360,(R Z4781 u72 72),Z360,Z360⟩,⟨(R u93 Z1507 93),(R Z5700 u27 27),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2330 45),Z7079,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3255⟩,⟨⟨(R Z748 u16 16),(R (R Z5063 u32 32) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z7278,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨(R u88 Z1028 88),(R Z5185 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1986,Z6717,Z1986,Z1986⟩,⟨Z2777,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2777,Z2777⟩,(R (R Z3979 u72 72) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4150 u32 32) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R (R Z5248 u27 27) u32 32),Z1113,Z1113⟩,⟨Z2032,(R Z6769 u16 16),Z2032,Z2032⟩,⟨(R (R Z2836 u87 87) u120 120),Z7459,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4582 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1327 26),(R Z5448 u27 27),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2223 43),Z6966,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7767 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4840 u27 27) u72 72),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u23 Z1592 23),(R Z5771 u32 32),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7160,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1869,(R (R Z6230 u64 64) u128 128),Z1869,Z1869⟩,⟨Z2628,(R Z7310 u16 16),Z2628,Z2628⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4220,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1137 88),Z5280,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u56 Z2057 56),Z6849,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u113 Z2934 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z272,Z4688,Z272,Z272⟩,⟨Z1412,Z5496,Z1412,Z1412⟩,⟨(R u43 Z2247 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7811 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4868 u72 72),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u88 Z1662 88),Z5806,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2505 49),(R Z7184 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3464⟩,⟨⟨(R Z960 u27 27),(R (R Z5148 u32 32) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1925 109),(R (R Z6346 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2675 u120 120),(R Z7347 u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4340,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u23 Z1172 23) u24 24),Z5305,(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2086,Z6896,Z2086,Z2086⟩,⟨Z2989,(R (R Z7617 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u23 Z317 23),(R (R Z4760 u72 72) u78 78),(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u93 Z1494 93),(R (R Z5671 u27 27) u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z7047,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4891 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1769,Z5852,Z1769,Z1769⟩,⟨Z2522,Z7246,Z2522,Z2522⟩,Z3585⟩,⟨⟨Z1003,(R Z5167 u78 78),Z1003,Z1003⟩,⟨Z1969,(R (R Z6626 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2731,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2731,Z2731⟩,Z3875⟩⟩,⟨⟨⟨Z177,(R Z4512 u27 27),Z177,Z177⟩,⟨(R u26 Z1311 26),(R Z5355 u27 27),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2180,(R Z6927 u16 16),Z2180,Z2180⟩,⟨(R u107 Z3044 107),(R (R Z7704 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4787 u27 27) u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1514 93),(R Z5707 u27 27),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2334 45),Z7102,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3262 u128 128)⟩,⟨⟨Z753,(R Z5067 u78 78),Z753,Z753⟩,⟨(R u107 Z1818 107),Z6086,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z7288,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩,⟨⟨(R u88 Z1033 88),(R Z5192 u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1991,Z6727,Z1991,Z1991⟩,⟨(R Z2781 u120 120),Z7414,(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R (R Z4009 u32 32) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4020 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z5203,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1996,Z6735,Z1996,Z1996⟩,⟨(R Z2786 u120 120),Z7435,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z194,(R Z4559 u32 32),Z194,Z194⟩,⟨(R u26 Z1316 26),(R Z5374 u32 32),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2202 u108 108),Z6933,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z3073 u64 64),Z7737,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4794 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1519,(R Z5758 u32 32),Z1519,Z1519⟩,⟨(R u45 Z2339 45),Z7135,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3325⟩,⟨⟨Z772,(R Z5073 u78 78),Z772,Z772⟩,⟨Z1833,(R Z6108 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z7296 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4169 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1124 88),(R Z5256 u27 27),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2044,(R Z6775 u16 16),Z2044,Z2044⟩,⟨(R u56 Z2843 56),Z7480,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z251,Z4626,Z251,Z251⟩,⟨Z1391,Z5473,Z1391,Z1391⟩,⟨(R u107 Z2234 107),Z6987,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),Z7778,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4846 u27 27) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1605,(R Z5777 u32 32),Z1605,Z1605⟩,⟨Z2435,Z7167,Z2435,Z2435⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5100 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1879,(R Z6256 u16 16),Z1879,Z1879⟩,⟨(R u56 Z2645 56),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4232,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1159 23),Z5289,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2062,(R (R Z6873 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2958,(R (R Z7560 u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4708,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u76 Z1445 76),Z5502,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2301 45),Z7023,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3179 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4875 u72 72),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5823,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z7193,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3493⟩,⟨⟨(R Z984 u87 87),(R (R Z5154 u32 32) u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,(R (R Z6530 u64 64) u128 128),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7356 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4473 u27 27) u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u88 (R (R Z1250 u72 72) u87 87) 88) u120 120),(R Z5315 u27 27),(R (R u88 (R (R Z1250 u72 72) u87 87) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u87 87) 88) u120 120)⟩,⟨(R (R Z2101 u72 72) u120 120),Z6908,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R Z2997 u90 90),(R (R Z7626 u64 64) u128 128),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4766 u72 72) u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u93 Z1499 93),(R Z5686 u27 27),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R Z7059 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z694 u16 16),(R Z4897 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1775,Z5862,Z1775,Z1775⟩,⟨(R u49 Z2529 49),Z7255,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩,⟨⟨(R u88 Z1020 88),(R Z5176 u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1979,Z6658,Z1979,Z1979⟩,⟨(R u56 Z2749 56),(R Z7388 u16 16),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4040 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5213,Z1100,Z1100⟩,⟨Z2020,Z6744,Z2020,Z2020⟩,⟨(R u56 (R u23 Z2797 23) 56),Z7444,(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4566 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1320 26),Z5389,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2206,(R (R Z6945 u64 64) u128 128),Z2206,Z2206⟩,⟨(R Z3077 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4804 u72 72),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1539,(R Z5762 u32 32),Z1539,Z1539⟩,⟨(R u109 Z2360 109),Z7142,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3352⟩,⟨⟨Z776,(R Z5082 u78 78),Z776,Z776⟩,⟨Z1853,Z6152,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z7301 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4184 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5270 u32 32),Z1128,Z1128⟩,⟨Z2049,(R (R Z6792 u64 64) u128 128),Z2049,Z2049⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7487 u64 64) u128 128),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨Z262,Z4652,Z262,Z262⟩,⟨Z1403,Z5483,Z1403,Z1403⟩,⟨(R u107 Z2238 107),Z6999,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3137 109),(R (R Z7786 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4860 u32 32) u72 72),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1614 93),(R Z5782 u32 32),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7173 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z922,(R (R Z5130 u27 27) u78 78),Z922,Z922⟩,⟨(R Z1887 u108 108),(R (R (R Z6290 u16 16) u64 64) u128 128),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2652,(R Z7325 u16 16),Z2652,Z2652⟩,Z3794⟩⟩,⟨⟨⟨Z87,Z4243,Z87,Z87⟩,⟨(R u23 Z1163 23),Z5295,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u56 Z2066 56),(R (R Z6880 u64 64) u128 128),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u26 Z2966 26),Z7593,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4732,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u76 Z1449 76),(R (R Z5663 u27 27) u32 32),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u45 Z2310 45),Z7028,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3184 u64 64),Z7835,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4880 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1731,Z5829,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z7210,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨Z989,(R Z5159 u78 78),Z989,Z989⟩,⟨Z1956,(R (R Z6566 u64 64) u128 128),Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3861⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4484 u27 27),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1254,Z5320,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3028 107),(R (R Z7631 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4774 u32 32) u72 72),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1504 93),(R Z5696 u27 27),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2327 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3237⟩,⟨⟨Z724,(R Z5057 u78 78),Z724,Z724⟩,⟨Z1779,Z5872,Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R (R Z7264 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩,⟨⟨Z1025,(R Z5181 u78 78),Z1025,Z1025⟩,⟨Z1983,(R (R Z6709 u64 64) u128 128),Z1983,Z1983⟩,⟨Z2768,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2768,Z2768⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4124 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1104,Z5219,Z1104,Z1104⟩,⟨Z2026,(R Z6764 u16 16),Z2026,Z2026⟩,⟨Z2830,(R (R Z7452 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z231 65),(R Z4578 u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1324 26),Z5415,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2214 43),(R (R Z6958 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3087,(R (R Z7762 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z512,(R Z4811 u72 72),Z512,Z512⟩,⟨Z1560,(R Z5767 u32 32),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7152,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3372⟩,⟨⟨(R u76 Z822 76),(R Z5087 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1863,Z6196,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4208 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1134 88),(R Z5275 u32 32),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2053,(R (R Z6817 u64 64) u128 128),Z2053,Z2053⟩,⟨(R u113 Z2921 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z269,Z4672,Z269,Z269⟩,⟨Z1409,Z5489,Z1409,Z1409⟩,⟨(R u43 Z2243 43),Z7005,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),(R (R Z7793 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z4865 u32 32) u72 72),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u88 Z1656 88),Z5789,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R Z2483 u108 108),(R Z7178 u16 16),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3460⟩,⟨⟨(R Z933 u90 90),(R (R Z5135 u27 27) u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u45 Z1892 45),Z6326,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2669,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2669,Z2669⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4252,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1167 23),Z5301,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2076,Z6887,Z2076,Z2076⟩,⟨Z2983,Z7601,Z2983,Z2983⟩⟩,⟨⟨Z309,(R (R (R Z4756 u27 27) u72 72) u78 78),Z309,Z309⟩,⟨(R u76 Z1459 76),(R (R Z5667 u27 27) u32 32),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2314 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3203,(R (R Z7842 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u109 Z659 109),(R Z4886 u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z5836,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z7239,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3536⟩,⟨⟨Z997,(R Z5164 u78 78),Z997,Z997⟩,⟨Z1965,Z6592,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z7366 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3868⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4504 u27 27),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u26 Z1308 26),Z5325,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2176,(R Z6924 u16 16),Z2176,Z2176⟩,⟨(R u107 Z3037 107),Z7695,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z366,(R Z4782 u72 72),Z366,Z366⟩,⟨(R u93 Z1509 93),(R Z5701 u27 27),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2331 45),Z7090,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5064 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,Z6072,Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z7279,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩,⟨⟨Z1029,(R Z5186 u78 78),Z1029,Z1029⟩,⟨Z1988,Z6718,Z1988,Z1988⟩,⟨Z2778,Z7406,Z2778,Z2778⟩,(R Z3984 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4152 u32 32) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,(R Z5250 u27 27),Z1114,Z1114⟩,⟨Z2035,(R Z6770 u16 16),Z2035,Z2035⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7460 u64 64) u128 128),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4583 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1387,(R Z5449 u27 27),Z1387,Z1387⟩,⟨(R u43 Z2224 43),Z6967,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3102 u108 108),(R (R Z7768 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4841 u27 27) u72 72),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u93 Z1599 93),(R Z5772 u32 32),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7162 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5095 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1870,(R (R Z6232 u64 64) u128 128),Z1870,Z1870⟩,⟨(R u56 Z2633 56),(R Z7311 u16 16),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z5282,Z1138,Z1138⟩,⟨Z2058,Z6850,Z2058,Z2058⟩,⟨(R u113 Z2937 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z273,Z4700,Z273,Z273⟩,⟨Z1413,Z5497,Z1413,Z1413⟩,⟨(R u43 Z2248 43),Z7016,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3158,(R (R Z7816 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u76 Z605 76),(R Z4869 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1663,Z5809,Z1663,Z1663⟩,⟨(R u113 Z2506 113),(R Z7186 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3465⟩,⟨⟨Z970,(R (R Z5149 u32 32) u78 78),Z970,Z970⟩,⟨(R u109 Z1930 109),(R (R Z6348 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2676 u120 120),(R Z7348 u16 16),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4344,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z5306,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R Z2096 u120 120),Z6897,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2993,Z7619,Z2993,Z2993⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4761 u72 72) u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u93 Z1495 93),(R Z5681 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2319 109),(R Z7053 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3208 u128 128),(R (R Z7850 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z677,(R Z4892 u72 72),Z677,Z677⟩,⟨Z1770,Z5854,Z1770,Z1770⟩,⟨(R u49 Z2523 49),(R (R Z7247 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3613⟩,⟨⟨Z1004,(R Z5169 u78 78),Z1004,Z1004⟩,⟨Z1970,(R (R Z6628 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2734,(R Z7378 u16 16),Z2734,Z2734⟩,Z3876⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4554 u32 32),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u26 Z1312 26),(R Z5357 u27 27),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2198,(R Z6928 u16 16),Z2198,Z2198⟩,⟨(R u107 Z3045 107),Z7718,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4789 u32 32) u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1515 93),(R Z5753 u32 32),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2335 45),Z7103,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3263⟩,⟨⟨Z755,(R Z5068 u78 78),Z755,Z755⟩,⟨(R u107 Z1819 107),Z6092,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩,⟨⟨(R u88 Z1034 88),Z5193,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1992,Z6728,Z1992,Z1992⟩,⟨(R Z2782 u120 120),Z7417,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R (R Z4010 u32 32) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4030 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z5205,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2006,Z6741,Z2006,Z2006⟩,⟨Z2787,Z7438,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z195 1),(R Z4560 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1317 26),(R Z5376 u32 32),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2203 u108 108),Z6937,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z3074 u64 64),Z7739,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z455,(R Z4797 u72 72),Z455,Z455⟩,⟨(R u26 Z1536 26),(R Z5759 u32 32),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2356 109),(R (R Z7136 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3327⟩,⟨⟨Z773,(R (R Z5076 u27 27) u78 78),Z773,Z773⟩,⟨Z1837,Z6112,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z7297 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4171 u78 78),Z35,Z35⟩,⟨(R u88 Z1125 88),(R Z5257 u27 27),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2046,(R Z6777 u16 16),Z2046,Z2046⟩,⟨(R u56 Z2846 56),(R (R Z7482 u64 64) u128 128),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z258,Z4628,Z258,Z258⟩,⟨Z1394,Z5478,Z1394,Z1394⟩,⟨(R u107 Z2235 107),(R (R Z6991 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3117 45),(R (R Z7781 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4847 u27 27) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,(R Z5778 u32 32),Z1608,Z1608⟩,⟨(R Z2456 u64 64),(R (R Z7169 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3399⟩,⟨⟨Z883,(R Z5101 u78 78),Z883,Z883⟩,⟨Z1882,(R Z6260 u16 16),Z1882,Z1882⟩,⟨(R u56 Z2646 56),(R Z7321 u16 16),(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4234,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1160 23),Z5290,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u56 Z2063 56),Z6875,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u26 Z2959 26),Z7561,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R Z296 u72 72),Z4721,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1446,Z5506,Z1446,Z1446⟩,⟨(R u45 Z2306 45),Z7024,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3180 u64 64),(R (R Z7829 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4876 u72 72),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5825,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z7196,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R Z985 u87 87),(R (R Z5155 u32 32) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1949,(R (R Z6532 u64 64) u128 128),Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z7357 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3858⟩⟩,⟨⟨⟨Z139,(R (R Z4474 u27 27) u32 32),Z139,Z139⟩,⟨(R (R u88 (R (R Z1251 u72 72) u87 87) 88) u120 120),(R Z5317 u32 32),(R (R u88 (R (R Z1251 u72 72) u87 87) 88) u120 120),(R (R u88 (R (R Z1251 u72 72) u87 87) 88) u120 120)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6910,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2998 u90 90),Z7627,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4767 u72 72) u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u93 Z1500 93),(R Z5691 u27 27),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2324 109),(R Z7061 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z695 u16 16),(R Z4901 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1776,Z5866,Z1776,Z1776⟩,⟨(R u49 Z2530 49),(R (R Z7256 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨(R u88 Z1021 88),(R Z5177 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1980,(R (R Z6688 u64 64) u128 128),Z1980,Z1980⟩,⟨(R u56 Z2750 56),(R Z7390 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4043 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,Z5214,Z1101,Z1101⟩,⟨Z2021,Z6745,Z2021,Z2021⟩,⟨(R u23 Z2805 23),Z7447,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4568 u32 32),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1321 26),Z5403,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2210 43),Z6950,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3078 u64 64),Z7755,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4805 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1547 93),(R Z5763 u32 32),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2361 109),(R (R Z7144 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3353⟩,⟨⟨(R u76 Z809 76),(R Z5083 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1856,Z6158,Z1856,Z1856⟩,⟨(R u113 Z2612 113),(R Z7302 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4188 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1131,(R Z5271 u32 32),Z1131,Z1131⟩,⟨Z2050,Z6793,Z2050,Z2050⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7488 u64 64) u128 128),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z263,Z4656,Z263,Z263⟩,⟨Z1404,Z5485,Z1404,Z1404⟩,⟨(R u107 Z2239 107),(R (R Z7000 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3139 109),Z7788,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4861 u32 32) u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1617,(R Z5786 u32 32),Z1617,Z1617⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7174 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3455⟩,⟨⟨(R Z930 u90 90),(R (R Z5131 u27 27) u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R Z1888 u108 108),(R (R (R Z6292 u16 16) u64 64) u128 128),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2662,(R Z7327 u16 16),Z2662,Z2662⟩,Z3799⟩⟩,⟨⟨⟨Z88,Z4244,Z88,Z88⟩,⟨(R u23 Z1164 23),Z5296,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2067,(R (R Z6882 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2973,(R (R Z7596 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z300,(R (R Z4751 u72 72) u78 78),Z300,Z300⟩,⟨(R u76 Z1456 76),(R (R Z5664 u27 27) u32 32),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2311 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3191,(R (R Z7836 u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R u45 Z625 45),(R Z4881 u72 72),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1742,Z5830,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R (R Z7214 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z991,(R Z5160 u78 78),Z991,Z991⟩,⟨Z1959,(R (R Z6568 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R Z7363 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3862⟩⟩,⟨⟨⟨Z164,(R Z4488 u27 27),Z164,Z164⟩,⟨(R u93 Z1292 93),Z5321,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6918 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3031 107),(R (R Z7632 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z354,(R Z4778 u72 72),Z354,Z354⟩,⟨(R u93 Z1505 93),(R Z5697 u27 27),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2328 109),Z7076,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3250⟩,⟨⟨(R Z746 u16 16),(R Z5058 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1780,Z5960,Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨(R u88 Z1026 88),(R Z5182 u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1984,(R (R Z6710 u64 64) u128 128),Z1984,Z1984⟩,⟨Z2769,(R Z7395 u16 16),Z2769,Z2769⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4142 u27 27) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z5220,Z1105,Z1105⟩,⟨Z2028,(R Z6765 u16 16),Z2028,Z2028⟩,⟨(R Z2834 u120 120),Z7455,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4580 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1325 26),Z5417,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2221 43),Z6962,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3093,Z7764,Z3093,Z3093⟩⟩,⟨⟨(R u43 Z525 43),(R Z4812 u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5768 u32 32),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7158,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3373⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z5090 u27 27) u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1864,Z6200,Z1864,Z1864⟩,⟨(R u113 Z2617 113),(R Z7307 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4214 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1135 88),(R Z5276 u32 32),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u56 Z2055 56),Z6839,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u113 Z2924 113),Z7534,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z270,Z4676,Z270,Z270⟩,⟨Z1410,Z5492,Z1410,Z1410⟩,⟨(R u43 Z2244 43),Z7007,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7795 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4866 u32 32) u72 72),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1657,Z5791,Z1657,Z1657⟩,⟨(R (R Z2484 u108 108) u128 128),(R Z7179 u16 16),(R (R Z2484 u108 108) u128 128),(R (R Z2484 u108 108) u128 128)⟩,Z3462⟩,⟨⟨(R Z934 u90 90),(R (R Z5136 u27 27) u78 78),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1918 109),Z6328,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2670,(R Z7343 u16 16),Z2670,Z2670⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4274 u32 32),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1168 23),Z5302,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2077,Z6888,Z2077,Z2077⟩,⟨Z2984,(R (R Z7604 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4758 u32 32) u72 72) u78 78),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1461 u90 90),(R (R Z5669 u27 27) u32 32),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u109 Z2315 109),(R (R Z7035 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4887 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1756,Z5842,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z7242,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3540⟩,⟨⟨Z998,(R Z5165 u78 78),Z998,Z998⟩,⟨Z1966,(R (R Z6598 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z7368 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4506 u27 27),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u26 Z1309 26),Z5326,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2177,(R Z6925 u16 16),Z2177,Z2177⟩,⟨(R u107 Z3041 107),(R (R Z7696 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4783 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1510 93),(R Z5705 u27 27),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),Z7091,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3260 u128 128)⟩,⟨⟨Z751,(R Z5065 u78 78),Z751,Z751⟩,⟨(R u43 Z1789 43),Z6074,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩,⟨⟨Z1031,(R Z5190 u78 78),Z1031,Z1031⟩,⟨Z1989,Z6725,Z1989,Z1989⟩,⟨Z2779,Z7408,Z2779,Z2779⟩,(R (R Z4003 u27 27) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4164 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1115,(R Z5252 u27 27),Z1115,Z1115⟩,⟨Z2038,(R Z6772 u16 16),Z2038,Z2038⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7467 u64 64) u128 128),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z244,(R Z4584 u32 32),Z244,Z244⟩,⟨Z1388,(R Z5451 u27 27),Z1388,Z1388⟩,⟨(R u43 Z2225 43),Z6968,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z7775 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4842 u27 27) u72 72),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u93 Z1601 93),(R Z5773 u32 32),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7163,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R Z6234 u16 16),Z1873,Z1873⟩,⟨(R u56 Z2635 56),(R Z7315 u16 16),(R u56 Z2635 56),(R u56 Z2635 56)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4228,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,Z5283,Z1139,Z1139⟩,⟨(R u56 Z2059 56),Z6851,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2942,(R (R Z7556 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z283,Z4702,Z283,Z283⟩,⟨(R u26 Z1428 26),Z5498,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2250 43),Z7018,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3167,(R (R Z7817 u64 64) u128 128),Z3167,Z3167⟩⟩,⟨⟨(R u76 Z608 76),(R Z4871 u72 72),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u88 Z1665 88),Z5810,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2507 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3467⟩,⟨⟨Z971,(R (R Z5150 u32 32) u78 78),Z971,Z971⟩,⟨(R u109 Z1931 109),(R (R Z6446 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2677 u120 120),(R Z7351 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4350,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1238 88),Z5310,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R (R Z2098 u72 72) u120 120),Z6898,(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R Z2994 u90 90),(R (R Z7622 u64 64) u128 128),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z341,(R (R Z4762 u72 72) u78 78),Z341,Z341⟩,⟨(R u93 Z1496 93),(R Z5682 u27 27),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),(R Z7054 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3209,(R (R Z7851 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z688,(R Z4893 u72 72),Z688,Z688⟩,⟨Z1771,Z5855,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z7248,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨Z1005,(R Z5170 u78 78),Z1005,Z1005⟩,⟨Z1972,Z6630,Z1972,Z1972⟩,⟨(R u56 Z2737 56),(R Z7379 u16 16),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4556 u32 32),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u26 Z1313 26),(R Z5358 u27 27),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2199,(R Z6929 u16 16),Z2199,Z2199⟩,⟨Z3047,(R (R Z7729 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u65 Z434 65),(R Z4790 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1516 93),(R Z5754 u32 32),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2336 45),Z7104,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩,⟨⟨Z758,(R Z5070 u78 78),Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R (R Z7292 u64 64) u128 128),Z2574,Z2574⟩,Z3684⟩,⟨⟨Z1039,(R Z5196 u27 27),Z1039,Z1039⟩,⟨Z1993,(R (R Z6730 u64 64) u128 128),Z1993,Z1993⟩,⟨(R Z2783 u120 120),Z7419,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4011 u32 32) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32195 ok32195)
