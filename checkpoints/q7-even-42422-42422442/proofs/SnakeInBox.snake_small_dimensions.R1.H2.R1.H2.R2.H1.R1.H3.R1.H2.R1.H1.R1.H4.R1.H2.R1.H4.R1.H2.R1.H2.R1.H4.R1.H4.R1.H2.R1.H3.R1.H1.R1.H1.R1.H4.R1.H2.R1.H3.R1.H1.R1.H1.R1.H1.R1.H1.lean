import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s18668 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 6641602572536254922782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 368681) (lf 614427) (lf 3309929)) (node (node (lf 352267) (lf 138550008840236) (lf 352267) (lf 352267)) (lf 105565331554456) (lf 16577798375) (lf 1008898681950724136)) (node (node (lf 954862087250813074) (lf 9298059838636526469184) (lf 954862087250813074) (lf 954862087250813074)) (lf 1646665) (lf 68727329169461) (lf 86871082516496)) (node (node (lf 99517145063557) (lf 93469628776486) (lf 99517145063557) (lf 99517145063557)) (lf 44535388905489) (lf 3424537) (lf 9298113859841822457880))) (node (node (node (lf 1409359877) (lf 7084387480700872769566) (lf 1409359877) (lf 1409359877)) (lf 133602945179827) (lf 8389369941) (lf 3416479)) (node (node (lf 87420906365063) (lf 8265006135112823734324) (lf 87420906365063) (lf 87420906365063)) (lf 4362592315) (lf 7315742763) (lf 13087719478)) (node (node (lf 10671546503) (lf 113263388508236) (lf 10671546503) (lf 10671546503)) (lf 128107132035209) (lf 16577880247) (lf 105562780467216)) (node (node (lf 2751782921) (lf 114362363281476) (lf 2751782921) (lf 2751782921)) (lf 123709085556881) (lf 3309875) (lf 837761893560287260))) (node (node (node (lf 11208302727) (lf 9297969753449839362088) (lf 11208302727) (lf 11208302727)) (lf 16443154611) (lf 193520556802128) (lf 954870333587488792)) (node (node (lf 663569) (lf 7379535399074901999670) (lf 663569) (lf 663569)) (lf 1581121) (lf 15906676909) (lf 1008918479804039244)) (node (node (lf 2080595987) (lf 8560027915313891016712) (lf 2080595987) (lf 2080595987)) (lf 8634004080183119200394) (lf 16846315707) (lf 6198817661073102192664)) (node (node (lf 129205167038635) (lf 130853293113386) (lf 129205167038635) (lf 129205167038635)) (lf 729159) (lf 3547567) (lf 837769590141796380))) (node (node (node (lf 84122371432583) (lf 113260972589096) (lf 84122371432583) (lf 84122371432583)) (lf 12819292327) (lf 8929278100447367282850) (lf 138551552344092)) (node (node (lf 46731190542357) (lf 7822347328837284118582) (lf 46731190542357) (lf 46731190542357)) (lf 117111747289221) (lf 130857723298000) (lf 16912769148)) (node (node (lf 104464276209814) (lf 1163278) (lf 104464276209814) (lf 104464276209814)) (lf 12322785372643846045710) (lf 16913268928) (lf 7084369463003828371480)) (node (node (lf 11611226276) (lf 8781695121958818873412) (lf 11611226276) (lf 11611226276)) (lf 6510288969) (lf 3424599) (lf 1135017065582231580)))) (node (node (node (node (lf 1335429) (lf 6715425577628246376478) (lf 1335429) (lf 1335429)) (lf 335889) (lf 2056413) (lf 3482023)) (node (node (lf 11476885643) (lf 7527091336166825705524) (lf 11476885643) (lf 11476885643)) (lf 1531963) (lf 16040911015) (lf 13087637548)) (node (node (lf 1677910035) (lf 8265069192104676802624) (lf 1677910035) (lf 1677910035)) (lf 44535120437257) (lf 139104664461525) (lf 94567664025616)) (node (node (lf 8412490009117514285188) (lf 130853024677926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14027448525) (lf 3375389) (lf 756691601501437980))) (node (node (node (lf 4630683653) (lf 7822284265248361283614) (lf 4630683653) (lf 4630683653)) (lf 133603213631667) (lf 8389369885) (lf 3383707)) (node (node (lf 113810124955783) (lf 109963242962996) (lf 113810124955783) (lf 113810124955783)) (lf 4362592287) (lf 16040943787) (lf 918839888039215168)) (node (node (lf 10330573011789929414664) (lf 116562057658446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8560226109437932765320) (lf 206716105818216) (lf 116557896908816)) (node (node (lf 7046766629) (lf 134156257230956) (lf 7046766629) (lf 7046766629)) (lf 14027399313) (lf 3408183) (lf 11274616860))) (node (node (node (lf 13355835527) (lf 9297978760649094119464) (lf 13355835527) (lf 13355835527)) (lf 16443154597) (lf 1892581) (lf 10201096216)) (node (node (lf 114358941237384) (lf 102266795671606) (lf 114358941237384) (lf 114358941237384)) (lf 565315) (lf 139104127590573) (lf 13690830915)) (node (node (lf 10671579275) (lf 107761266884616) (lf 10671579275) (lf 10671579275)) (lf 7315529805) (lf 68727732084845) (lf 9297870665461944008728)) (node (node (lf 8633913990596238000266) (lf 114361155321906) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 581655) (lf 3424585) (lf 1135007169977434140))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 9076653868811560468630) (lf 7852630117) (lf 756691603313459230)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 8412670170696942895236) (lf 16443662515) (lf 6862873421732043227152)) (node (node (lf 303139) (lf 134149948997646) (lf 303139) (lf 303139)) (lf 936862535504150670) (lf 3293443) (lf 100065759117336)) (node (lf 129753983303844) (lf 5973286937) (lf 3318163) (lf 1008922871206674460)))) (node (node (node (node (lf 1335431) (lf 98966650126366) (lf 1335431) (lf 1335431)) (lf 1466419) (lf 2056347) (lf 3449251)) (node (node (lf 5167620113) (lf 9297978767246163886132) (lf 5167620113) (lf 5167620113)) (lf 855786745484361882) (lf 1908841) (lf 12080021539)) (node (node (lf 2080563207) (lf 9298113881832055013440) (lf 2080563207) (lf 2080563207)) (lf 99135164195684672269221896) (lf 1135041812513980596) (lf 6863008529720864587792)) (node (node (lf 3691323431) (lf 1458226) (lf 3691323431) (lf 3691323431)) (lf 114912858284177) (lf 3359007) (lf 900806791724777500))) (node (node (node (lf 11074183301) (lf 109961766567966) (lf 11074183301) (lf 11074183301)) (lf 1482805) (lf 14832804045) (lf 878288798419763216)) (node (node (lf 927828394321764490) (lf 113261777895476) (lf 927828394321764490) (lf 927828394321764490)) (lf 4228309023) (lf 1941613) (lf 1008913531800387648)) (node (node (lf 10268893321) (lf 138552693194836) (lf 10268893321) (lf 10268893321)) (lf 1663051) (lf 206715971502168) (lf 810731499300290584)) (node (node (lf 11342749833) (lf 129753378816036) (lf 11342749833) (lf 11342749833)) (lf 12544308438262711230532) (lf 3391803) (lf 11543085084))) (node (node (node (lf 1122313) (lf 9297996775047603634216) (lf 1122313) (lf 1122313)) (lf 1499191) (lf 1925351) (lf 98959536447516)) (node (node (lf 3422724115) (lf 8265006136212335362102) (lf 3422724115) (lf 3422724115)) (lf 1663171) (lf 16040911055) (lf 14227767331)) (node (node (lf 837756402512576650) (lf 7231979435594699227144) (lf 837756402512576650) (lf 837756402512576650)) (lf 8707854109071898132676) (lf 1711436586065690716) (lf 92369177608216)) (node (node (lf 7315234859) (lf 130855037943876) (lf 7315234859) (lf 7315234859)) (lf 2023641) (lf 3359055) (lf 927843783054671900))) (node (node (node (lf 110511187435657) (lf 7822239236948668891180) (lf 110511187435657) (lf 110511187435657)) (lf 12953510057) (lf 16443613413) (lf 954870333990141982)) (node (node (lf 99516071190675) (lf 109963645616186) (lf 99516071190675) (lf 99516071190675)) (lf 98531217785703672605851654) (lf 8389566579) (lf 837748699420655632)) (node (node (lf 1368227) (lf 1212436) (lf 1368227) (lf 1368227)) (lf 1712209) (lf 3178761) (lf 8265006119719660945432)) (node (lf 352271) (lf 14564368537) (lf 3473761) (lf 16912449564)))) (node (node (node (node (lf 1335443) (lf 7822239229252087496734) (lf 1335443) (lf 1335443)) (lf 92484965266054652776169490) (lf 6510321741) (lf 3187075)) (node (node (lf 43432789811215) (lf 7379562419573154644020) (lf 43432789811215) (lf 43432789811215)) (lf 1126002723126591642) (lf 13282128667113555558440) (lf 864791194952532022)) (node (node (lf 10268893319) (lf 112163608428616) (lf 10268893319) (lf 10268893319)) (lf 128106595147913) (lf 2023543) (lf 9297996761853464100880)) (node (node (lf 1035920284480454790) (lf 1900648) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 123709085556937) (lf 3490079) (lf 1134993975837704220))) (node (node (node (lf 4764803079) (lf 123155906297886) (lf 4764803079) (lf 4764803079)) (lf 1387137825643986964) (lf 1843297) (lf 13087408144)) (node (node (lf 139279) (lf 9298167918430513791028) (lf 139279) (lf 139279)) (lf 105015911309471) (lf 15906726093) (lf 13087801408)) (node (node (lf 1269787) (lf 1114120) (lf 1269787) (lf 1269787)) (lf 15772262603) (lf 8255266875) (lf 954846689523630104)) (node (node (lf 1400875) (lf 107763280150566) (lf 1400875) (lf 1400875)) (lf 990910679573102740) (lf 3408193) (lf 954862082686615580))) (node (node (node (lf 40133852274697) (lf 9298023796645367906344) (lf 40133852274697) (lf 40133852274697)) (lf 11437512780695877238806) (lf 1990891) (lf 107215269134364)) (node (node (lf 15944596496403) (lf 109963377180726) (lf 15944596496403) (lf 15944596496403)) (lf 117111747322053) (lf 1958097) (lf 15033172003)) (node (node (lf 1288063580369010710) (lf 7674728314962298044424) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 1062970472097464516) (lf 1139548161054703836) (lf 7822230218754297856024)) (node (node (lf 7315234853) (lf 7674728344649111994430) (lf 7315234853) (lf 7315234853)) (lf 6510288981) (lf 3391829) (lf 954868679756480540))) (node (node (node (lf 7379382255801213173892) (lf 109962706092076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12953493657) (lf 16443547813) (lf 864783498371137576)) (node (node (lf 117108257235077) (lf 123157785346106) (lf 117108257235077) (lf 117108257235077)) (lf 15503843527) (lf 8389566549) (lf 6715326490739862650896)) (node (node (lf 29140078370853) (lf 129752305074196) (lf 29140078370853) (lf 29140078370853)) (lf 53331750412361) (lf 3277077) (lf 109961363914776)) (node (lf 516111) (lf 761931) (lf 3162467) (lf 7084306415907579953182))))) (node (node (node (node (node (lf 1106053) (lf 6715389548831227346974) (lf 1106053) (lf 1106053)) (lf 532525) (lf 1007643) (lf 3178861)) (node (node (lf 5033517067) (lf 6863008549512073887796) (lf 5033517067) (lf 5033517067)) (lf 100067639099544) (lf 15638257863) (lf 13087604776)) (node (node (lf 954862087049461892) (lf 109964048269376) (lf 954862087049461892) (lf 954862087049461892)) (lf 40136939708425) (lf 139104664576213) (lf 8264898028930557345808)) (node (node (lf 99517413499013) (lf 1359910) (lf 99517413499013) (lf 99517413499013)) (lf 53331750395921) (lf 3473689) (lf 116558433779736))) (node (node (node (lf 4630585349) (lf 102265185058846) (lf 4630585349) (lf 4630585349)) (lf 102816485367955) (lf 6241820701) (lf 3441021)) (node (node (lf 113809185431687) (lf 9298023803242437673012) (lf 113809185431687) (lf 113809185431687)) (lf 35738356244511) (lf 16846266603) (lf 12483584058)) (node (node (lf 12282224791) (lf 116561923440716) (lf 12282224791) (lf 12282224791)) (lf 128107668906121) (lf 16577781943) (lf 109960827043856)) (node (node (lf 7046766631) (lf 134153572876356) (lf 7046766631) (lf 7046766631)) (lf 14027432081) (lf 3326259) (lf 864783491727163420))) (node (node (node (lf 13355786375) (lf 98967321215016) (lf 13355786375) (lf 13355786375)) (lf 134702322573477) (lf 193520556769360) (lf 1135014318682636312)) (node (node (lf 5435957257) (lf 7527109351664846848054) (lf 5435957257) (lf 5435957257)) (lf 21475369022) (lf 16980484301) (lf 1135019269370642508)) (node (node (lf 2080595979) (lf 91268592222216) (lf 2080595979) (lf 2080595979)) (lf 1679437) (lf 16846250171) (lf 6715326495137909162008)) (node (node (lf 837764100167843978) (lf 9002866885365735079978) (lf 837764100167843978) (lf 837764100167843978)) (lf 974937) (lf 3195205) (lf 864791188308672540))) (node (node (node (lf 92918464454791) (lf 116559507521576) (lf 92918464454791) (lf 92918464454791)) (lf 16577454263) (lf 7315726437) (lf 1335324)) (node (node (lf 46730922074117) (lf 9298113876334496874550) (lf 46730922074117) (lf 46730922074117)) (lf 8412670172896167502018) (lf 7852679219) (lf 16913031292)) (node (node (lf 104464276209806) (lf 104463134605326) (lf 104464276209806) (lf 104464276209806)) (lf 12322920481182758518798) (lf 3162371) (lf 7379517368183718068248)) (node (lf 129753983303844) (lf 794713) (lf 3359067) (lf 13422362652)))) (node (node (node (node (lf 1597573) (lf 7379508364282998194206) (lf 1597573) (lf 1597573)) (lf 532497) (lf 1810587) (lf 3375481)) (node (node (lf 13624500363) (lf 7600878312461798129716) (lf 13624500363) (lf 13624500363)) (lf 34638576115755) (lf 16577781927) (lf 819754091852234787)) (node (node (lf 2080579607) (lf 9298086860234290741312) (lf 2080579607) (lf 2080579607)) (lf 57729259970569) (lf 139104664330421) (lf 8264952072126085890064)) (node (node (lf 8412526037914533249156) (lf 1392682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 114912858316945) (lf 3391773) (lf 810734797835190300))) (node (node (node (lf 10000343173) (lf 8265006123018195828766) (lf 10000343173) (lf 10000343173)) (lf 8929043885775664726162) (lf 15101305045) (lf 1597475)) (node (node (lf 711647915559436422) (lf 9298077846437966217268) (lf 711647915559436422) (lf 711647915559436422)) (lf 4228341815) (lf 16846250155) (lf 918841539252813888)) (node (node (lf 1261056275853262868) (lf 138552290541646) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 8560262138234951729288) (lf 206716105818200) (lf 123154966773776)) (node (node (lf 7046766601) (lf 8560036937906308562980) (lf 7046766601) (lf 7046766601)) (lf 15101206673) (lf 3424567) (lf 810742494416699420))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 16443154581) (lf 1990885) (lf 13087473688)) (node (node (lf 13959831694) (lf 7379562420672666271798) (lf 13959831694) (lf 13959831694)) (lf 614467) (lf 139104127393965) (lf 13691805772)) (node (node (lf 12550660251) (lf 114358336749576) (lf 12550660251) (lf 12550660251)) (lf 100344827939109294114947140) (lf 14020088513050675347548) (lf 86871619387416)) (node (node (lf 1053944578863022218) (lf 127556100358206) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 974871) (lf 3457353) (lf 12214255644))) (node (node (node (lf 110510650499205) (lf 6715425585324827770924) (lf 110510650499205) (lf 110510650499205)) (lf 12953510069) (lf 6778560549) (lf 878307491057238046)) (node (node (lf 83417800140907063963435012) (lf 138550679928886) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8412670172895966150788) (lf 16846315699) (lf 9297843639466133225488)) (node (node (lf 319523) (lf 93468018163726) (lf 319523) (lf 319523)) (lf 1071971074416656526) (lf 3318163) (lf 7084387477402337886232)) (node (lf 15839109284) (lf 729113) (lf 3375457) (lf 1135023662652096540)))) (node (node (node (node (lf 1597575) (lf 7084369466302363254814) (lf 1597575) (lf 1597575)) (lf 32439284441139) (lf 137453719077018) (lf 3473785)) (node (node (lf 5167751197) (lf 100067638165556) (lf 5167751197) (lf 5167751197)) (lf 1126004372998078634) (lf 7047274569) (lf 12080930868)) (node (node (lf 3691241495) (lf 116561118134336) (lf 3691241495) (lf 3691241495)) (lf 99135754527523827993837576) (lf 1135041812513849524) (lf 7822239221555506102288)) (node (node (lf 127005875314855) (lf 1556542) (lf 127005875314855) (lf 127005875314855)) (lf 15101206735) (lf 3408159) (lf 918821190502694940))) (node (node (node (lf 13221666949) (lf 112160789856286) (lf 13221666949) (lf 13221666949)) (lf 29140480991253) (lf 16980353237) (lf 864780748316999696)) (node (node (lf 927828394321764486) (lf 8265096207105371308084) (lf 927828394321764486) (lf 927828394321764486)) (lf 106115691405495) (lf 68726792478797) (lf 1135012670153392192)) (node (node (lf 10268876937) (lf 138553498501216) (lf 10268876937) (lf 10268876937)) (lf 5302231115) (lf 2056315) (lf 819738698689249304)) (node (node (lf 15637749925) (lf 7674728330355460833316) (lf 15637749925) (lf 15637749925)) (lf 12544200349672429617172) (lf 3440955) (lf 819754091852234780))) (node (node (node (lf 13745036271623) (lf 102265856147496) (lf 13745036271623) (lf 13745036271623)) (lf 11437260579116744491030) (lf 1990887) (lf 98966985670684)) (node (node (lf 12013707411) (lf 9298023804341949300790) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 131407344877774) (lf 14228414548)) (node (node (lf 1279072873654468628) (lf 7674701293364533772296) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 990906280989769924) (lf 1711436585663037532) (lf 7527046284777389129752)) (node (node (lf 3020251173) (lf 127557308317776) (lf 3020251173) (lf 3020251173)) (lf 1777815) (lf 3408207) (lf 1008908577555300380))) (node (node (node (lf 110512261177481) (lf 100067101294636) (lf 110512261177481) (lf 110512261177481)) (lf 12953510041) (lf 15906676933) (lf 1134996726899245086)) (node (node (lf 117108257235091) (lf 112162668904506) (lf 117108257235091) (lf 117108257235091)) (lf 13893181639) (lf 7852679253) (lf 1134986279256293392)) (node (node (lf 1400995) (lf 134150351650836) (lf 1400995) (lf 1400995)) (lf 44535523156041) (lf 3211529) (lf 105563317338136)) (node (lf 909355) (lf 15101272265) (lf 3490145) (lf 6641584558137745408030)))) (node (node (node (node (lf 1597587) (lf 8264961087021922041886) (lf 1597587) (lf 1597587)) (lf 92487031301390908245950482) (lf 8389402717) (lf 3219847)) (node (node (lf 5301739535) (lf 7527136372163099492404) (lf 5301739535) (lf 5301739535)) (lf 9224227823600260169882) (lf 15638012073) (lf 954870335600754742)) (node (node (lf 12282175639) (lf 116561655005256) (lf 12282175639) (lf 12282175639)) (lf 114912455598217) (lf 974963) (lf 102264245534736)) (node (node (lf 1035927981061849222) (lf 1933420) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14027432137) (lf 3522847) (lf 10603446300))) (node (node (node (lf 4764852231) (lf 138549069316126) (lf 4764852231) (lf 4764852231)) (lf 1387172460461588500) (lf 1585320401323098192) (lf 878294296514854936)) (node (node (lf 1140973577) (lf 123157382692916) (lf 1140973577) (lf 1140973577)) (lf 105565935583414) (lf 15906726061) (lf 918844288233209928)) (node (node (lf 2080612379) (lf 127552476479496) (lf 2080612379) (lf 2080612379)) (lf 13758980235) (lf 16980599027) (lf 1008889885857382424)) (node (node (lf 3959791659) (lf 127554489745446) (lf 3959791659) (lf 3959791659)) (lf 1098999269854716052) (lf 3440961) (lf 1008905279020367900))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 11437512784544503480342) (lf 1925315) (lf 112163272884252)) (node (node (lf 46731190509587) (lf 7822338321638029361206) (lf 46731190509587) (lf 46731190509587)) (lf 125908377215173) (lf 1941737) (lf 15033720928)) (node (node (lf 1288063580369010702) (lf 8560172030501967134728) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1062970472298815684) (lf 2072801) (lf 8264952076524132401176)) (node (node (lf 892973) (lf 8560172060188781084734) (lf 892973) (lf 892973)) (lf 5973385289) (lf 3424597) (lf 1008911876090232860))) (node (node (node (lf 7379454313395251101828) (lf 112161729380396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12148088985) (lf 15369543845) (lf 918841537642201128)) (node (node (lf 117110136316053) (lf 138550948364346) (lf 117110136316053) (lf 117110136316053)) (lf 13893165191) (lf 8389566517) (lf 6862900443329807499280)) (node (node (lf 88255274378863047984037892) (lf 134150351650836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 44535523123217) (lf 3293461) (lf 112160387203096)) (node (lf 909375) (lf 1007709) (lf 3309923) (lf 8264898036627138740254))))) (node (node (node (node (node (lf 1138821) (lf 7527046288075924013086) (lf 1138821) (lf 1138821)) (lf 368657) (lf 1558312547454107674) (lf 3342701)) (node (node (lf 11476787339) (lf 7084369478396991160372) (lf 11476787339) (lf 11476787339)) (lf 105565331456152) (lf 15638257831) (lf 954870334929666092)) (node (node (lf 954862087250813060) (lf 7822338327135587500096) (lf 954862087250813060) (lf 954862087250813060)) (lf 57729259986953) (lf 139104664576181) (lf 92368640737296)) (node (node (lf 6641602578041397330052) (lf 104464745218086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 53331750363153) (lf 3490073) (lf 123155503644696))) (node (node (node (lf 172037) (lf 7527136360068471586846) (lf 172037) (lf 172037)) (lf 133602810945683) (lf 8389369933) (lf 3506557)) (node (node (lf 113810124972175) (lf 105565196386356) (lf 113810124972175) (lf 113810124972175)) (lf 4362592311) (lf 15906726091) (lf 13087752250)) (node (node (lf 1253401) (lf 123158993305676) (lf 1253401) (lf 1253401)) (lf 8560262142083443769540) (lf 135805928259766) (lf 112159850332176)) (node (node (lf 57727112241161) (lf 134154378182736) (lf 57727112241161) (lf 57727112241161)) (lf 15101206729) (lf 3391797) (lf 1008898681950502940))) (node (node (node (lf 10134610055) (lf 7084369471799921393704) (lf 10134610055) (lf 10134610055)) (lf 134702322573461) (lf 123709823844560) (lf 10200834072)) (node (node (lf 9731948680) (lf 7822257256844736544822) (lf 9731948680) (lf 9731948680)) (lf 1581247) (lf 16980484269) (lf 13690830883)) (node (node (lf 3959676955) (lf 8560036922513145774088) (lf 3959676955) (lf 3959676955)) (lf 7315497035) (lf 1135045111048913082) (lf 7084261376612771282968)) (node (node (lf 1053944578930204834) (lf 9003083058147849257002) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 729111) (lf 3293511) (lf 954863182198259740))) (node (node (node (lf 110511187370119) (lf 9298167911833444024360) (lf 110511187370119) (lf 110511187370119)) (lf 12282290327) (lf 7852597349) (lf 1597468)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 7822338331541218279556) (lf 16577896691) (lf 6346364587667236257808)) (node (node (lf 104464276177038) (lf 114358739402766) (lf 104464276177038) (lf 104464276177038)) (lf 12322920480632667160590) (lf 3195139) (lf 7822239225953552613400)) (node (lf 129753983303844) (lf 6510288921) (lf 3391835) (lf 13690830876)))) (node (node (node (node (lf 1138823) (lf 7822230222052832739358) (lf 1138823) (lf 1138823)) (lf 4362412049) (lf 2056395) (lf 3408249)) (node (node (lf 5167620107) (lf 7822239241346715402292) (lf 5167620107) (lf 5167620107)) (lf 11585104751532957909018) (lf 15503777959) (lf 819754092724666420)) (node (node (lf 1677910023) (lf 113262583201856) (lf 1677910023) (lf 1677910023)) (lf 57729796874249) (lf 134705544077493) (lf 9297969740255699828752)) (node (node (lf 8412526040113556504708) (lf 129753781469226) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 123709085573321) (lf 3440925) (lf 819741997224149020))) (node (node (node (lf 11074084997) (lf 9298023791147809767454) (lf 11074084997) (lf 11074084997)) (lf 8929061900174174208146) (lf 15101305037) (lf 878285499884830736)) (node (node (lf 7600770206283894702214) (lf 112162266251316) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 34638576148511) (lf 15772246187) (lf 927847087293972544)) (node (node (lf 1261056275853262856) (lf 9298167936022699835476) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 8560262142083443769480) (lf 1693418338862825560) (lf 138548129792016)) (node (node (lf 11342766245) (lf 93469494558756) (lf 11342766245) (lf 11342766245)) (lf 8265082710607389065360) (lf 3506487) (lf 837764092583575580))) (node (node (node (lf 13356032135) (lf 7084387486198430908456) (lf 13356032135) (lf 13356032135)) (lf 134702322458773) (lf 1876163) (lf 107212987154460)) (node (node (lf 114358941237384) (lf 7527136373262611120182) (lf 114358941237384) (lf 114358941237384)) (lf 1614019) (lf 9298226494919463764140) (lf 13826023502)) (node (node (lf 12550627475) (lf 127552476479496) (lf 12550627475) (lf 12550627475)) (lf 130305886871749) (lf 1711436586065756268) (lf 8264898033328603856920)) (node (node (lf 1417261) (lf 114362363281476) (lf 1417261) (lf 1417261)) (lf 1540295949652901910) (lf 3539273) (lf 864793387331960860))) (node (node (node (lf 92919001325701) (lf 7527082324569524437036) (lf 92919001325701) (lf 92919001325701)) (lf 12282405033) (lf 15638241477) (lf 918821190502735902)) (node (node (lf 83418980840614172431630340) (lf 8265006138411358617658) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1630279) (lf 1126035163149394098) (lf 83572547584016)) (node (node (lf 417827) (lf 114358739402766) (lf 417827) (lf 417827)) (lf 1071971074416623758) (lf 3350935) (lf 7379535382582227583000)) (node (lf 352295) (lf 15101272277) (lf 3408225) (lf 14227767324)))) (node (node (node (node (lf 1204363) (lf 7379517371482252951582) (lf 1204363) (lf 1204363)) (lf 32439284424723) (lf 1810525) (lf 3506553)) (node (node (lf 1171471) (lf 7527109350565335220276) (lf 1171471) (lf 1171471)) (lf 1126004372998078618) (lf 7047258185) (lf 12080144436)) (node (node (lf 10268893331) (lf 123158187999296) (lf 10268893331) (lf 10268893331)) (lf 99135754527527676485877768) (lf 1103514964915290292) (lf 9297978747454954586128)) (node (node (lf 819747502366670982) (lf 1605700) (lf 819747502366670982) (lf 819747502366670982)) (lf 123709085573265) (lf 3440927) (lf 927828389891653660))) (node (node (node (lf 13221798021) (lf 9298113863140357341214) (lf 13221798021) (lf 13221798021)) (lf 64324987412517) (lf 16980353229) (lf 878307490117713936)) (node (node (lf 927828394254614662) (lf 9298113875234985246772) (lf 927828394254614662) (lf 927828394254614662)) (lf 106115691405471) (lf 13429788191944845590572) (lf 1135014321366990912)) (node (node (lf 14563877001) (lf 78074452492296) (lf 14563877001) (lf 14563877001)) (lf 7181279307) (lf 8389615723) (lf 837753097467166744)) (node (node (lf 128104447385737) (lf 8560226089090658467876) (lf 128104447385737) (lf 128104447385737)) (lf 12544308438262711230484) (lf 3522875) (lf 900818886352863260))) (node (node (node (lf 13745036271621) (lf 7600923341861002149928) (lf 13745036271621) (lf 13745036271621)) (lf 11437512784544503578662) (lf 1892547) (lf 98960543219740)) (node (node (lf 801725406134829203) (lf 105565330604086) (lf 801725406134829203) (lf 801725406134829203)) (lf 46734412161093) (lf 1958125) (lf 14227767363)) (node (node (lf 1302559) (lf 8560145008904202862600) (lf 1302559) (lf 1302559)) (lf 1062963875027697860) (lf 16980549869) (lf 94568200896536)) (node (node (lf 7315234859) (lf 134154378182736) (lf 7315234859) (lf 7315234859)) (lf 1630359) (lf 3440975) (lf 12482723868))) (node (node (node (lf 110512261243017) (lf 102266124582956) (lf 110512261243017) (lf 110512261243017)) (lf 12282306713) (lf 15906676901) (lf 1135014319085289502)) (node (node (lf 117110136283283) (lf 113262180548666) (lf 117110136283283) (lf 117110136283283)) (lf 15503794375) (lf 7852679221) (lf 9663905808)) (node (node (lf 1466531) (lf 90169885884436) (lf 1466531) (lf 1466531)) (lf 53331750412365) (lf 3293449) (lf 7822320290746845429784)) (node (lf 516135) (lf 15101272217) (lf 3514795) (lf 6715371534432717832222)))) (node (node (node (node (lf 7158066364012550996100) (lf 9297978755151535980574) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 102816619602099) (lf 6510321693) (lf 3375485)) (node (node (lf 5301854223) (lf 7600923348458071916596) (lf 5301854223) (lf 5301854223)) (lf 1564735) (lf 1049465172316979368) (lf 1135014320695902262)) (node (node (lf 10671546515) (lf 123158724870216) (lf 10671546515) (lf 10671546515)) (lf 128106595131529) (lf 974951) (lf 7527136352371890192400)) (node (node (lf 1384489) (lf 1949806) (lf 1384489) (lf 1384489)) (lf 114912724066449) (lf 3195173) (lf 810740295393411100))) (node (node (node (lf 9597689991) (lf 94569274638376) (lf 9597689991) (lf 9597689991)) (lf 12148170917) (lf 1585320401323098192) (lf 878301993096364056)) (node (node (lf 5435957263) (lf 138550545711156) (lf 5435957263) (lf 5435957263)) (lf 105565935583390) (lf 139104127639725) (lf 13423370312)) (node (node (lf 1946378251) (lf 6125057697579801018376) (lf 1946378251) (lf 1946378251)) (lf 15772278987) (lf 16980599019) (lf 1134990677302804504)) (node (node (lf 3959775243) (lf 8560172046994641551398) (lf 3959775243) (lf 3959775243)) (lf 1098997070629994644) (lf 3506497) (lf 1135006070465789980))) (node (node (node (lf 40134926082057) (lf 109962437656616) (lf 40134926082057) (lf 40134926082057)) (lf 12819292339) (lf 1925283) (lf 116561319460892)) (node (node (lf 15944596496389) (lf 9298077847537477845046) (lf 15944596496389) (lf 15944596496389)) (lf 117111478853765) (lf 1941713) (lf 15033172035)) (node (node (lf 1288063580368977934) (lf 91268994875406) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1695823) (lf 2072769) (lf 9297969744653746339864)) (node (node (lf 7315234853) (lf 8560226103384309628990) (lf 7315234853) (lf 7315234853)) (lf 729173) (lf 3490133) (lf 12885426204))) (node (node (node (lf 7379454317793297612932) (lf 116559775957036) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12953395353) (lf 7449944167) (lf 954870334661230632)) (node (node (lf 117110136283269) (lf 7600959383852160712768) (lf 117110136283269) (lf 117110136283269)) (lf 15503777927) (lf 7852564533) (lf 7084261372214724771856)) (node (node (lf 99517413531813) (lf 1343524) (lf 99517413531813) (lf 99517413531813)) (lf 53331750412305) (lf 3375385) (lf 113259898847256)) (node (lf 909327) (lf 761883) (lf 3178857) (lf 9297915704756752678942))))) (node (node (node (node (node (lf 1204357) (lf 94568603549726) (lf 1204357) (lf 1204357)) (lf 532521) (lf 1810635) (lf 3285391)) (node (node (lf 13624270987) (lf 7379517383576880857140) (lf 13624270987) (lf 13624270987)) (lf 105565197238424) (lf 16040911047) (lf 11544059948)) (node (node (lf 1237015) (lf 112163071557696) (lf 1237015) (lf 1237015)) (lf 57729796874309) (lf 134706483601589) (lf 6641602564839673528336)) (node (node (lf 8412526040113757855906) (lf 127554489745446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 123709085573325) (lf 3522841) (lf 138548666662936))) (node (node (node (lf 303109) (lf 7600923336363444011038) (lf 303109) (lf 303109)) (lf 102816619585683) (lf 6241755165) (lf 3539325)) (node (node (lf 113810124955787) (lf 9298059832039456702516) (lf 113810124955787) (lf 113810124955787)) (lf 35738356211743) (lf 15906726059) (lf 900825489529700416)) (node (node (lf 1261021641035644936) (lf 138552156323916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 7969930299079227113608) (lf 1693418338862825560) (lf 113259361976336)) (node (node (lf 2751766537) (lf 134155988795496) (lf 2751766537) (lf 2751766537)) (lf 123709085524113) (lf 3359031) (lf 1134999473395925020))) (node (node (node (lf 11208351879) (lf 7822239234749645635624) (lf 11208351879) (lf 11208351879)) (lf 12148056213) (lf 106994141370981130044981282) (lf 10939990040)) (node (node (lf 114358941237384) (lf 9297996782744185028662) (lf 114358941237384) (lf 114358941237384)) (lf 1597507) (lf 15906480301) (lf 13691543628)) (node (node (lf 10671579283) (lf 104462731952136) (lf 10671579283) (lf 10671579283)) (lf 59928820162629) (lf 2072701) (lf 7526983234382605828120)) (node (node (lf 1053936882281627786) (lf 104465550524466) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 974919) (lf 3375433) (lf 1008906378532012060))) (node (node (node (lf 84122371432581) (lf 123156577386536) (lf 84122371432581) (lf 84122371432581)) (lf 16577388711) (lf 7047258181) (lf 756691601501478942)) (node (node (lf 46731190509573) (lf 9298167919530025418806) (lf 46731190509573) (lf 46731190509573)) (lf 8412634141899923931268) (lf 16846332147) (lf 6715299469142098378768)) (node (node (lf 855771350710796430) (lf 130851414065166) (lf 855771350710796430) (lf 855771350710796430)) (lf 1071971074416656582) (lf 3260675) (lf 9297978751853001097240)) (node (lf 15839109290) (lf 729161) (lf 3490139) (lf 13825064988)))) (node (node (node (node (lf 1204359) (lf 9297969747952281223198) (lf 1204359) (lf 1204359)) (lf 1369129474045837328) (lf 1663131) (lf 3424633)) (node (node (lf 3020136465) (lf 8264961099116549947444) (lf 3020136465) (lf 3020136465)) (lf 11585104751532957843482) (lf 9076870068535266164902) (lf 864790095440904244)) (node (node (lf 3691192343) (lf 8265096213702441074752) (lf 3691192343) (lf 3691192343)) (lf 99135754527527676485877828) (lf 1135041812513980628) (lf 98965710602256)) (node (node (lf 1368103) (lf 130853293113386) (lf 1368103) (lf 1368103)) (lf 14027448521) (lf 3490077) (lf 864777994168942620))) (node (node (node (lf 13221568645) (lf 105563719991326) (lf 13221568645) (lf 13221568645)) (lf 8929061901273685835922) (lf 16980386013) (lf 107212047613968)) (node (node (lf 927820697673220230) (lf 9298086853637220974644) (lf 927820697673220230) (lf 927820697673220230)) (lf 4228341791) (lf 9224444023324234301610) (lf 954870336271843392)) (node (node (lf 1261056275853246472) (lf 123159530176596) (lf 1261056275853246472) (lf 1261056275853246472)) (lf 8560262142083443753096) (lf 206716105719896) (lf 756688302966538264)) (node (node (lf 92919941079177) (lf 104464611000356) (lf 92919941079177) (lf 92919941079177)) (lf 1744981) (lf 3359035) (lf 900814488306286620))) (node (node (node (lf 7305658333200028598407) (lf 8264979106917989695528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1098977826827436180) (lf 1876131) (lf 107213658325020)) (node (node (lf 13959831688) (lf 7822284278442500816950) (lf 13959831688) (lf 13959831688)) (lf 1630403) (lf 16040943823) (lf 1135023667417153620)) (node (node (lf 12550627467) (lf 130851011411976) (lf 12550627467) (lf 12550627467)) (lf 130306960629957) (lf 1711436586065756252) (lf 9297915701458217795608)) (node (node (lf 368683) (lf 127556503011396) (lf 368683) (lf 368683)) (lf 1777863) (lf 3391821) (lf 900822184887795740))) (node (node (node (lf 92919001391241) (lf 98967589650476) (lf 92919001391241) (lf 92919001391241)) (lf 12282405017) (lf 15638241445) (lf 918841536971112478)) (node (node (lf 83418980840616371454885892) (lf 105565599039546) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 5302198343) (lf 2007157) (lf 810727101253779472)) (node (node (lf 1351843) (lf 130851414065166) (lf 1351843) (lf 1351843)) (lf 1071970524325265550) (lf 3547567) (lf 102264782405656)) (node (lf 516139) (lf 14564368585) (lf 3440993) (lf 15033171996)))) (node (node (node (node (lf 1597579) (lf 7527091324072197799966) (lf 1597579) (lf 1597579)) (lf 63225878470707) (lf 6510321749) (lf 3539321)) (node (node (lf 2080514063) (lf 102266661453876) (lf 2080514063) (lf 2080514063)) (lf 1126004372998013082) (lf 7047028777) (lf 13087703092)) (node (node (lf 10671562903) (lf 138551351017536) (lf 10671562903) (lf 10671562903)) (lf 114912455614601) (lf 1135041811574325428) (lf 100065222246416)) (node (node (lf 1035927981128999074) (lf 1704016) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 14027448465) (lf 3473695) (lf 1008893184392282140))) (node (node (node (lf 2617319431) (lf 116558836432926) (lf 2617319431) (lf 2617319431)) (lf 64324987412501) (lf 1135030266232471756) (lf 1008913528579162128)) (node (node (lf 1187857) (lf 116560312827956) (lf 1187857) (lf 1187857)) (lf 106115691372703) (lf 13429720636300764741676) (lf 12886237248)) (node (node (lf 972861642219094152) (lf 90169080578056) (lf 972861642219094152) (lf 972861642219094152)) (lf 13893214411) (lf 8389615675) (lf 918817891967795224)) (node (node (lf 1044928033423917192) (lf 104464745218086) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1098999269854716100) (lf 3375425) (lf 918833285130780700))) (node (node (node (lf 22541666230281) (lf 8265006128515753967656) (lf 22541666230281) (lf 22541666230281)) (lf 11437512784544503578646) (lf 1892515) (lf 107214597963804)) (node (node (lf 1220629) (lf 9298059833138968330294) (lf 1220629) (lf 1220629)) (lf 97926681079912863791333380) (lf 1958121) (lf 14228676692)) (node (node (lf 1288046537603203086) (lf 9002866866674037407752) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1062970472298815690) (lf 16980484317) (lf 6715425574329711493144)) (node (node (lf 368677) (lf 130857453863016) (lf 368677) (lf 368677)) (lf 135254427353238) (lf 3457359) (lf 918839882200645660))) (node (node (node (lf 6198790635083801870468) (lf 105564659515436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12953493673) (lf 16443547845) (lf 13087522846)) (node (node (lf 99516071190661) (lf 116560715481146) (lf 99516071190661) (lf 99516071190661)) (lf 13490512007) (lf 8389566565) (lf 6641539514444890226704)) (node (node (lf 1351717) (lf 104463537258516) (lf 1351717) (lf 1351717)) (lf 44535523155985) (lf 3178773) (lf 8265042148516679974936)) (node (lf 909351) (lf 14564270233) (lf 3539297) (lf 6862945487022662680606)))) (node (node (node (node (lf 73733) (lf 100066161770526) (lf 73733) (lf 73733)) (lf 100617462112403) (lf 6241820749) (lf 3391869)) (node (node (lf 87420906365067) (lf 7822284277342989189172) (lf 87420906365067) (lf 87420906365067)) (lf 35738356244535) (lf 7449976939) (lf 12215148598)) (node (node (lf 12282159251) (lf 138551887888456) (lf 12282159251) (lf 12282159251)) (lf 119311039013001) (lf 974903) (lf 7600923328666862616592)) (node (node (lf 2751782949) (lf 1998964) (lf 2751782949) (lf 2751782949)) (lf 15101206733) (lf 3211569) (lf 819747494782369820))) (node (node (node (lf 10134560903) (lf 7084360464600666636328) (lf 10134560903) (lf 10134560903)) (lf 12148170901) (lf 193520556802136) (lf 918841536568459288)) (node (node (lf 139273) (lf 7084387493895012302902) (lf 139273) (lf 139273)) (lf 105565935550622) (lf 15906676941) (lf 954875284275494988)) (node (node (lf 3959660571) (lf 7231862342004387381256) (lf 3959660571) (lf 3959660571)) (lf 13893197963) (lf 16980598971) (lf 10200776728)) (node (node (lf 7181131819) (lf 129753781469226) (lf 7181131819) (lf 7181131819)) (lf 1098999269653250196) (lf 3522881) (lf 12080021532))) (node (node (node (lf 79791760605864921497911300) (lf 112161460944936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12282388647) (lf 1990851) (lf 123158389325852)) (node (node (lf 29139004497941) (lf 112162400469046) (lf 29139004497941) (lf 29139004497941)) (lf 125908377247941) (lf 1908945) (lf 15033983072)) (node (node (lf 87421510402190) (lf 93468018163726) (lf 87421510402190) (lf 87421510402190)) (lf 12322920481182758551622) (lf 1843393) (lf 98966247473176)) (node (node (lf 130303739125925) (lf 9003083069142965534782) (lf 130303739125925) (lf 130303739125925)) (lf 5973385241) (lf 3359063) (lf 1008916274136809500))) (node (node (node (lf 1138699) (lf 123156845821996) (lf 1138699) (lf 1138699)) (lf 105565331554472) (lf 7047274535) (lf 1008898681950502947)) (node (node (lf 810731505810817156) (lf 8265042170506912530496) (lf 810731505810817156) (lf 810731505810817156)) (lf 8486430125394151096454) (lf 7852433461) (lf 9297870661063897497616)) (node (node (lf 95119098552453) (lf 127554355527716) (lf 95119098552453) (lf 95119098552453)) (lf 53331750395977) (lf 3408153) (lf 8265096191712208519192)) (node (lf 7449436199) (lf 1007691) (lf 3211625) (lf 92369580261406))))))
set_option maxRecDepth 524288 in
private def p18668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x184c1e583c7025a160c2c286090bea172c30a83130a622d1e16984ef076d14b655d852c968b027c050801c95b70fac2148ada96530fac02e849716512d0e2148b16968304ec5514b3f875201c409b83d506592cf628f852a967714dc521461387d6125c59d852f0792184c30a86090bea172c2c28313024e0b4c06b83b896770fac02e8497025a28cc297461f8c42187c2a74b398872158259bc10b02b12cd621180e114e92a460b78a909667035c1dd4b3187ce174624b852e8adf15bc2e84b2f8a7a14ec2304b2d881610442ac45c98c221722502c0e114ea28141d94b2b950a049a2e6c5810c2216ec16145878b0e0c442e085cc94e3108c070812714e229d2594cb1b02592c9e08b8b2580e204da53eca3f0a5d0e46179839114f92c8e28f852e95eb0fc457a45c7960a171a590c0df08462c7e27f8a46963b03845234b1b879614ba58cc58b0b7116ae2ca86110b562bc2522c42314892c5e0748a44962b08dc0a94b138b4215a600085e90ad12c4620e813b15192bd62858af4943f05cc50f4b0f821604aa55ac43315692c361d480cc9617015c0964b0980e2033a583c3d5026d17762fa85dc960b18a42e8457b8a7e29a2097c1730af5049e09783c5024d2c0e20183fb02a52c061cd835495ff2a0c2dd4afd87ba03a427f842307692bee52f8a9e95f3043c5434af785b60eda1a7c4330a160d3a554c3df15512bd62198a9695e720f4103887695e3064412d41a5821e09640d2812c95df042c5404aed81c2054a575c10b15d30aa45404ae78a562b1e563861e95cb0b0c5628ae394a616e2570c42901be2a4c538812a95930fac5644adf876a2b7655d852a95b7038456040f581fa03d400e4ad982462b5e0a5816695ab13ec5214ad3827e2a4a568c4330ab12b3e19b8412959b103c1ac4acb81e60072520c3e313ca13fc5204ac9825628cc2954ac78c4218322c7c58f0bea1892562c537152b13ec2a74527952a149a561c40908160a52560c4f907692afe15082c2957b130c1ac4a638816298a55dca070c192ae603380610039290e1f1841b14852ade12b828d0b5216c631085b08b4f18a42d34a518c1a14aa2efc6290bbe0f3251dc2a71476294255ac3f107752ace277852a8b7f17042df45d78c12175a558c4c307460d5a557c0e109f2291a556c05902592aae15282c2954b04ec5524aa981c204aa553c13b07c62a9620e843f0b2317ac314859115470ac44f14aa189f614aa4f6c51f13d92a7e1f18a9d883a10fa54dc29f05852a661d58a1c952f03ec1dd4a95878e0c52549c0df02a5268616a89a0952311bc0c349ef856a27ba547c41d14b129b62db85bd0c5217d42c885f314da0562546ca590216166e2fb81590b82166a545c42d07421112544c6110b552a1e20e83e514b204ac542c5ef150718442c04a819476056253fc5b70b7a18a42fa85910be605641fe843e94cf299c2c84a7d814a0da253dc431077529e616c83b694a3044c5284a778bea17ca53ac13f02a529ce0a98a718b1615fa51cc13b021628e40ac49f793ee04aa537c09702b929b61e2843e94d714dc2a74a69843a0a52533c6290bd5299615b8a6382460582530c149013e057a523c3df148d297e1618a5d8be617d42de4a4d81d2293252dc2b9024627ba52cc3e5087d295e29b811304260ab414685b10c42164c0ac4a5585e60cb2529c6210c3d2946151814502b1293e31183b50bb718442ed4a4d8846292e1ec8a49876a28244f24a47876a04ac2ecc5d90c4215fa522c3b50bb618442c681529487153c21f8a019402187a2ccc5f50b31162e310858a948314ac51fc5f30bea185251ec2a713e228ee16185910c5216da51cc1530b1316443148588946f045c4f7448d88620b641dc448b87d604b2133c48d09160f5a026c17104fe099c1eb848d009928d622e845100820662519c6150b3f17d42c2459d8b3e1672518c089082528be25381c4848b05d41224a2388ee1442122c0d3048a288a516c42b077501360268198945702140e34a2982ea0904274822a85ef0bdc00e4a2789761182301c14f029a00722b7c6290c15158e2b180008acb1594000434f87de0eea1a6c34f069a104a25ac12d0ade161a24fc40d06ad11f624f847d096a111c30186190bf10bae16682ea944b01341eb4605808e06622cfc61b0b3d00360ca8197001a11440e5456d8ada1812252c16f006a11ec0c544a389461294209457b894e071a10cc0d1043115ae166803508f60b9a1adc2cd006a11ec17440ed81da15ac2bd435586b6101c1aa4a2389d208b2510c16f006a11ec0c44a1f8952071a50ec42b07da1112059c6290b2102c6058800d0165286e04284a70395286630786110b75285e30986090b9528561f983a70889284e009800308ee0ba24a0c1a3033e2502508c387141f0cdc1b44a0d8956071a505c5430a821182197c14900390ca619783cf065128262f68a078c421762502c5db0c221632501c58b140318842f649ff85e60db24fec53f0ab127ee25481ca93f304b44fbc5910c5215f24fac52308c127ce09f828c852712b420942918526104414849f1827627a225ec4bd099211824f7c14b02c127b61098256865701d419549eb87d614aa4f4c2a713c5279e09b806f04fd27961ec8417087d278e089815888770f9421d417b81a608aa0b4c16902f5009e013801f127d) (ReplayFast.packedGroup 6 0x1cca60cc073183130ce4c88971046625f2617c55d04fa157c2418b810c0209c461784fb083610fc2f785e30a56147c3e24c318a3e2b9a617c6010fd530b60a3811d02c117a628085e89493105c5244c2b8752033a5acc14716b1295e0a28a56970318042af827d0e7618042af82710fd22e0408787c697032fec5c04c1f82162f8a300cc1f0c0209c413e855f0f06120c27f842301d22ff456f460181be25c22bac49900be15d43004c29821e2f8a564c4ef15912e0e1ee8b8293db27b42cc8b9a96cb04845b24c2780b2049a3bac3dd07ce1dd2612c51f0f952b7627c8adc984714dc2a84c2187d601645bb4add95ba0ec24f6c11313d916662cc85ac983f09f413b8100983b13ec59d49ed855a27b260dc41b15cd306624d83a90651305e28f88ea95cf13ec5734c1589f613e44594c13898a07aa608c1d7039e26b2607c031181b11e40c64c0b85620aac411448387c6120a4fbc10b13ee2cda241c3dd07d61dfa240c48309020f5a11ac235133d302628f8716980f043c0954c0589fe107c56f4c0385aa0eca600c51f11c92ffe2958a3f08792ff628f876897f7147c4744bf987d6178c541852f079604aa506c295141a0a4211ac991046a25f25fbc1c108c12fd61ee84f908422b7a5f9c10f15912b9e5738ac497e302fc49a438f85e60e3c1964bd9854e044c53fca7f0585168e20e8a9f14062eba2b6cbd9064912de2d1856d096d2fbe06f812a94df044c5374a0994122bf25f6c057024d041621a84c306a10406082800702012fae0708a8697d313e4295454f89f2153a5f3c3a301912f9659f8a530b252f8e06f8a8697c3021400e459d81c216725efc9e50bda281c56d4bdd94062a3a5edc5a70af92f6601782ea97af0b442094bd5813a055a5e9ca2f17a328fc4f24bcf85a60d4a5e6c4f916f929be1588a6e979712b404581c697930abc0ad457b829615ea5e3c145055e2cda5a5c05716952f1623982e697872d843064bc1827605625dfc39f14392ef617f83d68a5b14b41d84bbb885a0e7c2224bb9973a055a5dbc09702b52ed622985108b6b0a342da86269767139c2884bb1813225925b0c58b14a62d825d7c13b02a52eb619985c486bf0bbc1af4bab85d211cc1ab4ba9808e066a5d3c49716452e9604d8360971f2e3c2ac452780b6125c2934ba394ce10f25d0c22909d92e7e08381569483147c52045f18bae17c25cec3c906c12e6e156814513c52e660878aa88c370b6430d45d5950617525cbc3cb16912e562e48310972713bc1d84b918842039428083b496f70fa427783bf05a62dec1884b8f881a0d625c6c02f00f12e2e2eb8596971304ac5c3c3cb0a552e162ec812697072bf427f8adc8443148411084ec970313fc0728ac896ff052c10e8ad9052a0a442a18a2a969f005407f421f823e087a50fc085143d17562ca85d5169d2df65bb8a3316a52dee1e4812c96f30f241884b3389de2cca5bbc10f02592dd6177836085cb00bc1724b7380e6033a5b8c10b0276055a5b7c0b30bd610fa5b6ca0907612dae20e843f027617ac059815696d3169c4f64b5b882e13fc5ad4b678bda10f25b2c11d00392d8e0af814b05752d86581854e843f087c06a4b5f88ee0b9a528cabb0761145e19b83668a27145c22585128b3b0f7c27c842106070ed45238a0707962942107c51f07be13e42108b530c1618342ef8a0706060ec20b4c1690b3a083a5aec33306c12d6e21e8a0907692d6608e80d48ae7109c0708aa905aa15ca2b4c5690bc12d5e18285de96372a0c2f183eb16362aa259fc42914d52c5e1f580e115b604a62ec8128949702540644a2f89f22d4a4a0c03508f60632314c0b30bd6110a1afc33306bd188601982e68ae717641d9456580be15942b9461b85e60c9230cca85151d184606b8a7a805700ac01783b88c1f13bc303c0d7077917ee01883bc8bf3108c58b45f587ee2cfa2f4c4171495179e2148a92801b05cc00645e582e628ba2e0c1a1128108660b68218843705b410d42d785920b5a2dac5c10b6910162fa84048acb186c2b245c38c36170a1e6c6110799178e308860e8acf18842b345cf8c42173a2d2c6210b49171631485c48b5f18a42d742f18bd20bc22bac5e90ae915e63038578888f186422345638c32158a223c5f9088d17862fd8446880b179c20245c58bc610122b3c5e508090f362f083cc85e3171417840018ace000253cc3ef086229e25aac11702c12d4e28f89ea95ef10cc57b4b2787ee2c9a515c173145518160b88604943705cc50d4a0d82e628324fdc17313f506360b7818c831705bc0c542e3859a0b8a174c2cd05d1061e0b78186831305bc0c4418582de06120cdc1710335070e0b981c2833305c40cc419782e2065a0cac17103290d06168834085cb0b3417242e7859a0b9a17fc2cf05fd072e0b981ca838b05cc0e241c982e607220e3c173038d08b60ba822c845f05d4117422b82ea08aa0bdc17502f50e661f9839895b30ae456c4b51822a04da17ac2f507ad2d3e0ab8b4d88020d825a5c10f16930f940968a8508752d0e19b8356896b12d42fb4b1f821e096a57bc50915ed293e0728b1e8b07125c2c1461389620d522c2c5010b090e662168399088918262148a748be714045a14585885216122e5c5dd0c4916162a780e9149d160652c85f30bde17d430886150b022ca22c1c05d07d6)) (q (ReplayFast.packedGroup 6 0x315625881e698a711e40c54c51855e23e2627c497083e0b545284c4d87c6106427f8b6c989728045354c4987c610fc2f785e315062e225b6c37f05aa2db421e4c4788f214425bcc10b16f108a65d9851104520a52622c4ff0769310e0dd828e9883106452c4c3f805604da61ecac7078530ee15382a3119111b6236882298730b0c54085b90806294c54a4bef95c60fea527cbef0796293a52ac3f3071a295261bcb8b06c130d6108824e949f107c5274c0f87d614ba488c51f11a9228e45184fb09f2227a451c8a309fe2442602c2cf07ad2d461f880f316a129461ee8a509807088c5c8c11501a92c1e1e78b0688db0a8c5c8432d865a0c9c23682ea8a530e9422243c38a520f0c2984a5194a214c2339c6730cea00725f9c42505aa2b725f7c3eb01ca30125eec3a9185d2ebe1ca8445079e0f4c1b4840f02bd2e5e20f8c0297230a7c40f4b7d821e2fba5bcc3eb16152dde1f58b7c96b70f8c5ad4571879e15c25b3c3eb16452d261f58b76968b10745d7477587d61dd2599c085038515ee15c857a963b0f7c5c84af7822e27ba2a6c3ed0a992af61268c0e955f0fbc57b4a8b8372079a2f9c429155d14761b6836b05f614722c2c5f30806161253ec14b0a7e10d42094a2f8296057a4fdc3ed08560eda4e2c2cd05a210b41d0835093570b3422f844d07e20ee41db80fb0a2125162e583fa8b831514209438f875227120eec1dd0b8226ac0d38944820b0e8c08241e3871e078a195c3f7059a0b3c24d832a93bf14fc2094105859a0b4408249c5859a0b3c03883f7064d232e16682d1086a2af22a9c6cb0d7a0b5436b454d88560ee21fdc54d07f6154a422c845092e232a4e1c17502e60a624dfc261057d26b60d481d7107924f60a28b36912311bc0da888f805a0622445c4c50ab1122624481969113011c0ca419980820662443c04103291ede020848503311ed63ff82b110951a562ac85608d1b0abc417465585521ffa329c0b70161194604289fa84ab09544ef81f3138509560f781fb1389094e12a83cb04a518a62ae84cc8c370fd4545460f81320df4314815a8bfb0bbc1bc83608b3713a411544d189a20be41b3457788620cdc1c484bf05be0d4218ec31d08da00bc174457187aa0c6409b456387c20de421e447d87c2110a231c46308f914561e083c90b3610f2259c123056e059224cc3f100ce03e409b4465883a297c21f438f83d607120eec1a9034606ac49e41d588f2092428a41d383a607540ee41d39362074c4df418788f2061a0eec1dd13590cd6071828285e300e414142d79746055a077c58b16cd02a65ee8ad280ff0aac0c8898480ab11d40c3403984fa09dc01c875e80a70fe421e404589360e3a01cc46505a60b34054855f066a0f9416b80e3075e09dc138819d00721e2c32986550ca21bbc3d986910a3e043c2b887b50bd617b42f783ef02da0b742d385e3150612343db8b5316462ddc095840b082a10cc1c1805500a61ef427882f104b2096c068829d01de30b40b181610aee01142b1807f00391196054855f066a0f94071827704e2119405b87b30d22043c2b887b50bde0fbc2f18a8316a6183c095446581521a32223c419087902a601c8277088e1c3a053c0a9014e0072223c55f066a111c08783e5151e17bc54180bf0259111e2af833501c609dc1388465088e02444444447951e17bc54185c90bc610741f2844688cb0dc41c1838506fa2224443861b1115111e2188465088e035c3ad812707960164295888709de29e2232c3e505a60b64443805916f22d22223c3e507720efc1f784ef110e14ac02c8b9685e3173c232847f05e212641a585fd0966111a348c3e5070a01642218a8516ed1a3613b80390ddd15c61f28a8f087e110c3778419070a1edc0b687b4879b00c41df4305806200d41dc408d94fa10f202fc4ef0c0100e613b82711126147c087855f066a0f940718277033a1efc5438a8f01b203742f785e3150614bc09683cd0d221a5405b8039060a22a402f816d0ae222b404685628d170b6460c448d8bc62a0c346416d87de29e424684ef01ae1a2a0b5c16b02da096216bc55f066a038c13e827704e2224c3af855d117a044c28f83e3083610fc2f585ef0166178c5418b23025a124402887bf0276055c04a888f0e1e03341d183a9115a0b5c454488f80a2016404c88a911620fbc1c7461b89360fbc30d47bb8b2a0bbc1e6475b87d604aa346c3eb16a62ccc095468b8a3e2fca2ffc4710a21178621883be8b87102420582968a97099c0cd4535898e079a28ec33f0039146e1f7848c88cf07b4147433584ee22ea197cc2d168a0c0e616816502c6048419740e38606157c13b80e30eb622cc138888f0aba22e421084f9021e2c743dd42f186660cd42ef85e100720bc2071c2770606038c45b42d786fe106c1f28b571691038e3ad83e504ee0c0c138819d082e27942f685ef140e294c2f1889109f228bc29583b1076a14c4345868d0796146c28e80e305ae0c1c1858b4885af119c24c85fd0bfe111c2e1853505ae12cc2a548918eb61574181827704e222440878beb0f7930be03980cc8eb709dc2ae83030abe09f4138875b0eb21d5c3ae84830a3e13e45e8852a9703052c0b1460196a628fc54740a385f6028c1b44303970209f42af8483185e180427f841701ca0c0a300cb81185e09f430082711482) (q (ReplayFast.packedGroup 6 0x86000803b05ca28f401084f904de23242148ae28043000451e803b05ca09bc0148141073e00820a0ca1d068d008651e803b05ca0e4c01080eb81d6236a014c3ab143a2392010c42907ea0494118842b01f615341dd847709de141c1738b51045e2b8c01040018076049417282310282083c000826f0f95000627c842107ba147c1538113167a2b745fa860b059200a405985a70bbe27a40ae816b0001083e01d83f517760b9401d83f502820f7427c813b148a035c1378a3d0842083c46f82190693024438b421984de09ec4258c4f11b217d403884910ae20c9c1698a50841f09bc1d5827b0e2e0834425414182821fb401d83f51776083a0a0ca1d073e0502107c14100760b9451e826f11c90506144803b07ea04941728231143a10ac07d826f0a9a0eec23b82e716a228a40108a990a521f8c3e586f507261eec3f34021947a264449c89710432034401080ed81da168201dc03b073e0e6450e87750a62042c0a083470be61f8c10787ca868f239451e87ec8283042c172834709f217cc3f1834900ba125c0a0434782160d1c3f6453185ca00ec1cf8399143a1dd43c187790e7e28f43b48531092e09b43a8453189f21084528853105a61834529861307f5050e525815c807700ec3bd810b0286287454c837107260e945c34143924617cc3f2403b85ca00ec0a188b50a920e943de89a584161bd23decb730bb7081c3d445498fda13e43f187bd189e0d2613687a8868f04ec57441438e7e050c1d287830e7e04ec27c83dd084a0aa44cb83471501050e3c184f907ba109462f83b10bb6188c1fd809106921bb41d589968077287454c837107260e942a4803b0dea1f9c0a187e28a931cfc04886ec86bf0dcc1af403b943a0dc4154813b15020b0c2db85b90b76294c01d85e3134e15244d242e593520b9445e4b9587c628ca560c42115810b964d482e504161c3a172c2c10ac20b944d488ad0c362efc3af88b7021617cc3df49a9858226a42b04b5d892e0f0a4d4cb5d177e26a25c3c7251232050c49049a9935224c42fc87f096bb26a4172892696a710845354b2581ae168a575cb950bdd29ce5f98b3c88e3144c206840917660b7c23883509467106c21f4a2d8836288e1f18bfe8f7702641f3851f054e044c3dd815c8287042c0a149a9855213ec16185bb0bc6269c61c83fd1501269e1e28b86918b231454049a5884a17141a2855093470ee451183ba8e1706a44cc44c984161c2a172c2e509921efc048870e85cb0b0417285859532158201dc5cf14a6161401d83fa92e70aa40ad4585884a15441ff834a8993161415484fb09920b0c462c5bb11730f14519473985522bea2c2c8c505ca24cc3f88a9901221cb22b9c13b05520562172c8c505ca22dc289873905ca16143f68a3d09f623942b981010f061d7606f89728ae7246c13a8863092e15cc4d384db069226a22c2c2e5126115ce4d284df134d0b9639c851305ca04041ee857309f225cc3ae8585185d1d7645c87be8ae70f743f88b53114e1d7408585728f7b0f743e58a2d0fc50b961ee87390a262d7427c87bd0276161451e8a4501ae2f641fa83431152224c16a811b13460b9409b47bd96ba1ce43df84f9179a1f2c3f18275189e1ea22fcc3dd09fe17e239ccb250f7a1ce43dc8759116b04ec5754739964a1ef445a81010a2613ec4b9873901be1e0a39cc4250e720aa463848b58f0222d43f5810b01be04ec2138a4f94e61d6a3decb2502021ef427c851312e6293c636c7bf185f03843af4a4f87ba161445cca4f0e7d1ef61608b530f7a22e43ae80e10276042c3ad857d050e02cc0ab8091012a1c341d38c2e96a70f7452784ff0bf21cf2592cb25116e2d4c28984fb133d2d4e4988b2596ba2d4c59287bf147a224a592c11b09f20f741fb87bf0276291410580d7164a1c3a5a9cb5d0a262f6427c83a5134a0aa427c841f07ba13241a3cb5307960d1c56e4bd9858215825aecb5d09fe22f25aec8bd07ba1fc42fcc13b0bf123861ba8b5c918b0b0459c471387c62f62075c8e311c21c4c07588c4982b0b541ee841f07612fce30b85bf0585011603a8044925b24b460a88b885eb148c17a42e388e60b8a5e6c2a702261322496c231182a13fc496452d87ba14b2571c2a314d62b8c1614b479416104a075c099066610940a282a30a6e03ac0ad4a338bc62e1a516c51f17e5083e1078bcc8bab0fb4516456d82fa0a1217bc2cf05ed0e3627d8c6c85e70e3417983f30ada29522bcc5e30b9214c45a3830e8287016404c82ef0baa122a0a0c5311466122a075c5670b2500ee16984ef13f5000601d8141028600042bc80ea98eb0a9c4744bef82fa304a5a9cbef058513262128c38846f142426485588257147c1f585b70b76169c2f18a8304ae2d4c11b812a98e701740964bb588922ed2638c10b187116d62da8a6a98df13740674511889a117c2884c0588aa117c2928c048b83117c22d82d10b8131b627c88b695bf0f7456f436f86de13641b44c2b80e230aa635c24718d300c40c5422d8062315a069c0d3045913962b589fa8637139428884490a49012e0ca81970096099a173c31b00560b9a045c08b0395319e0b7817303c131960be81ea98c7034c11f822a95830f745604c6181320d8262fc78305aa1de2623c4e9188d317627d8c4898b701440664c5986ea111a62bc4750319) (ReplayFast.packedGroup 6 0xee427782df0ba310d455842df85a60f9c19b82df0626125c3d18855083a16f61bc8aeb0ac50c4e1f383c3142e0c4a16fc339066e0b3417682ef0d5a0b7a0abc30f0f7a186c0148157122916462c8843c82af0c3c3de83a30be614b418784c3074629441f38435005216f409d841d087e17ac2f780b3160a178c0638357012a0cc419b81570bfa0f2c2e8885485bf046c1f882df07ae14844fa40b594a20f9c3de830f0c3600a43eb80b500de29fc46888570a3e125c4b840b580521ef4187861b122a1f5c29687bd061e2bd45288301086a00a40aa83a30986031c1aa8357066e0cec05a8a1313fa29b42de47d784de1ef23e8c2f907ad0c3e2968029061e0f1e2ad8914861f00a41e3830f0fa21f5c4668a4112091f5e3e8830f078e2944014837f0832313446783e3087a17ac0598b410fb11f46187843914a20c0454083e30f7a00a444d888506fe1064089851f087a17ac2f785df0bc60bbc3e8889d00de0e5c067430f878e10e45288a810f7a00a4187883f120a1f5c44cca0913c920fe01487bd08722a0452883c7061e3134489430f87c6226c44f837f08320b5421e85ef04ea178c2e4883f092e2a3418743c78052241c1e38a5107c600a41bf8419087a17b42f7858b0bc61f7429680290f7a0fc41f1889909de2cf446a4899886622621e3c029120e00a43de8a510a5a10cc13a83e308320dfc21e85ef0bc6216c24b852f078e0f8c1bf8419087a17bc1f8857894a3294461587bc913322641dd4a8d878e14ba540c029122a29fe2de813b07c6107421f85eb01662a8c01487bd04de2352536c3e3083a10fc2f580b311aa2e6c4774a518052240a525c11501e204da522c10b164128ee15788be941f0abc58847bd8a5a156c01487730b7a00a448a813b02162a3c2f580b302ae02542f78a8307d60314028812c8edb01cc3b6473987760efc1f7856a8e6f0b841df45f9882e039427f8c488bb711cc17545bd80521f722d1c375121900a639c87370052176c2968a0f0ab601bc2d182c30b7a29dc54f87748b4728f409d8c7511262a7c2d185f90bd6035c47280b307e204dc3de80c4941f176c13a87368e73176c13d87378a5a156c014873905521e1409d8aee8e2710d439b40298a5a156c3f780290bb609d438940298a5a156c01487ef05520f9c39f810b14fd27c606b8a748bb7176c296855b040e219a2edc7390bb51f7e1dc8b5f077500c601881848e6f130c4fe40298a5a156c0148c2b0e6d1dd651e88e8829b03c40a647138e261f2a39bc91d0e721f8a0a1ca6d058500a6296855b005100ee27785d4805300ec3c2803b00520fac0a1803b00520aa41f5810b0a5a081c4338bdd012a05742ca8a83161e035c1a787ef155224ba345c5031741050e08588bb0fde037c09d8b0f0afa15fc059858b02ae054c04a8427124a0e74065403b805200ec154820702862bec397414387c601cc5ee8095028617ac54f843f08321db439b41438166056c09d873e80770f8c014803b028631043ba82070fca1a2c3d441438552042c2f585ef01662a0c09680510752050a3bbc17502e60a423baca9f13ca1fb23b6c39d019d08662858ad080531db401482190eee1f7c09d80e10ecf0aa44fb42198ef227942f78a8302162aa43f14029805224743f1877902162f8c4544029923a246c3b6852d00521d8c3f1821911e11d8e219850b09ba27f2014c76d0ece1f8c54f85eb0bde02cc54189f1027600a413687628053042c014476d87c60fac3bb47679236247429684330a161d9c26189fd0fc6086401d876c8ecf14b43f18219153e17ac0598b250866142c1df856b050a1d9c3b68573821615ca3b3c21d049d16162c283468a5b1dd42968a0f0ecd187e29b84210c3d283e30d856093f30f8c2c88a329353131c0f540a38146180a296c0010a5a241a4b8cb230b0b182c2d388c48a5b15843b384250b0a00041d589a91222244c27c897112060b5429684970be6216a4b8c3f5084a01c44b849e995fa22924b8c3dd09f2244446a8b3d0226182c4b88adc93531d9c2c2800104ea26a461589031226313c42d431185de0dcc18849a98b0a000427c89128ecf00043b3877292e30b4c2ef82ed064d236e5a8801c918b044c1588af09133035c5a247d1913220fc1a388848f9f13ec59e45ab82260ac42d58aa28f7b02545cf47678ece1dd600089168ecf1d9c08580010eea0eac50e8913162e1eee02880ce8eeb000459c89148ecf00043ee46f18716283a309ca2b019517d615685308b43168430a45f380de033a2d0ca77172915c608589f902ad152627c8b3a8a0f141c110453188362a32294c3dd17d10d1e1f38ba685cf0e8c06742e58216044c3b3414d829a300a164cbab06a5083e58c82c28003000410782c9147a23aa164c2e504de083c09d8bd900020aa43c3810b07d62cdc4fb859501c22a0c498848b07da10ac54c85290e5a016448f42a78742287210cc2a308c9083e00087f082d7108427c8a6a82830e8c1aa40ed918a0b0a075c0d101d900ee1548b108053055c096809518b500861d180ca80032f6400080210052083c3ea402980760b941378141073e00ec1728001004209bc0a08393075605ac0a282a3147600a4075416b8f820eac1c983a502d5083e27c842115c505ae3e886f10f761f3a014c3f5085603ec2a683bb08ee0b9c09b81071501)))) (q (q (ReplayFast.packedGroup 6 0x157443b439182be103c1c842218a0a08824c5c55b1101248655888769233043c28f8b6716ae2d22479c3f51775231604b8b6a90f7157c43b43a790f2231443d83a7161121ee43c8709073221ec04887b091bf045c15d8160918b21e43d8855b074a28743aa88810b3a21f2392c2a90e491f5e1828c0c8b132894575415982762d142c4815885270a4c14d4591883a04ec2c8472582760f7c52e46c987ca2df2363c3e50d8b043c58542e988620ba22ccc8c50b3229ba181c1971112065422a80030605054600b801b02a22f5a1c1c3831695039607287d68c4f04ec0858ae08b0f04ec4fb456587e20eda0e8c1d113150f0e37784fb0de50a360e7898a827b11642664079860201e203ac2c100ea20cc0148ba080eb0b0436286c907861dec1f587e5051a24945d7841d153e17b4313858b00ea2a1c45c81530b0e0424086801f027a159203ac2c107861dec5d7885f00ea1f9406f88ad04da2eca2c3c2c107861dec14689250fca2a7c31387250bde2a0c2f6858b0bd62c1420e83eb150e22e45fc8a7502a6301c1e4830d11e6100446f8ad9012a02941b0892080eb01d449385870ab624922c3c3c30ef620d43f2412b821e04aa1e1c7e517420f0c456827b040e217a1e1c28d124a2a7c2f68a07022e01d449386cb0d8e2bec57e829d12460cbc2198b16851b01d42ad892680eb1f942a382c100ea1dec2ce89230ac201d43bd83eb143a0dc41d583a507261c9448c892100b20bbc14684ef0baa161c4fd428d80ea1dec2a3800110662ddc46f8a5b051901d62a38075115a13ec539828d851a23ca03ac5470582158413788df078601d25dbc5bb15550f0e27784f90786248a539c92709f601d40008a7297670a9446f4baf840e241a5d5c57b0ac129ce46f8a5b1065189e1058906851b2cfc31385bf157d01d62a3800110660944103885f051a01d4479892514bf28dc54f829d14bd01d646f851f0a8e0004419828d11e628dc14e807512320f9c539407587ea151c0008833022e10a403a813701ae2b7c5d58922851b0a7c146827b11592eae50e83ab1743082c392458f8b1e18221e1c42b1742175406b87e508522f0c2158ba1078628741d2891907ce125c59e885f04ea237a5d3c54700012e8627784fb14d622b2246c10f09190f3601a83cc86c70bbc1bd8362844314ec11043b381c20eca5cfc4f914912e5e21480df18b9161e06b82d30b0d2e3e1bd8b748b0f161c0934b7b96f6035c0934b538866104a202c53709f210143128b5296d30aa45db4b2b886a132c5c74b0f88f22c3a011c023004d22e6595843e906b297c547480d906a203220fc41f15bd1be608b815e8b67000437c428d8a6e13ec109851f051a0ff454a8ae70c3a0f145b4428d8a3e0a3455b88b90b652036406880e906b13ec27f8834901b13e44064317862e010c17f4b8b814a12ca2e5c4f9167e172c5604b898292057a030c06100e204c45de404d809a012a517c117145d2e1e24b837901192e1629b8c4293e714dc4f94b6f8a3e29b22dac5370b69226e1f2889b058512fe25f84608b7b0f8417785bc805700ac3ef444786ea111c57185ea890b1214302428b93260a2c4c5404d84ca01325b1c4c706a92d7e09d85aa96a307dc4ae4b4d83be2242271c97d033e260a10dc4e304352ab61f48aac80cb0fdc17b801d00ca0c9a019c03306a52c760a3815e951b03945c28b1c872b0e545464515813a0aa40ad8515186d046608c80a102bd2d1e0078015015d2cde248808d87c6023216bc13b07c6107416b4b2589f628b2077c3e3083a03bc5a24b2187c62daa501ca030c112c66016846f03152c5e1f880f9187d2c3e1268c68960302140e54af1807a01e454bc005015d26c60eb89b0862b0f141e4831494d70fc454b41c9895607224e4c213139100ee214858b14a6182453580d700752bbe1248c529363076c4d84aeb84ce2ef2574c4ab0389110620c838308812b8e20c8bac95a3317c3bd4ac9822e2d8c5404abb858200a2558c2a108c90bc61788280951b02945d7840708160da41ea815e9503045c0b24a7f894e28aa536c3e31835297607089f694a32e6c520ca6717290b7e0ae815b078a0b7a1fcc37d113e17ac1fc4335866a0a02236cc3b08d912b61ed8b96811712b4045452787ce149a50bc3eb1711284e20d8c4b14650fe604c837d1426110c1fe83f90782056c5c58c6086b3131c1ac4a1386fa110444f85ea9413137c4fac4db06a925c655e822d0ab124162f88360913f2c14059809902ba056c1e48b4c913b042c0ae47d787c61f5a44dca5d0885221620c8b6f016921562638356907f130c58047db899615623ebc417188915de50085508a5b0cdc1c483568937126c19242e9866e0e2426882e888ef0b841dc431381ae2b22187c339038d02d60a280b480a7165c05985d70bd6014c1b0415786fa106421e85eb01662c140ab42e98aee2d1a16fc3fd0879055e1998099177102d604b8bc8805314b401487bd061e186c52880b502ae014403782df114204cc30d8857092e1f6c174890f09fe2bf455d83c285d3186c42b8497086a0fc453d83b909de0b4c18982ef12120cdc2e842df85be1ef40ab8a51060214b41878067086a0e8c26185d106aa103417484770ab10b7e3de815700de02d413f87bd02ae04cc29680290f7a0c3c528815700de0fc4028843514f6) (ReplayFast.packedGroup 6 0x19dc08b841503360fd452d8c0483371b7c33b82c700a6066c57b86a48337014c0cd86a481ff03fc1df419b856a005c0098b81015e296c1928335047e004c005827700fa113422a849d064a157452d819b13de041c166832b161606240ee864f0cfa2fac31d432b88720cac366432593de0f4c52d82b5059a006c1a58437082d08fe20a82b5064a13bc4f783d307d208fc22143e98aba0fa2221c34b07de105a192c415064a0d2c1f7841707de0ad4166801b14b610de11f824b077228a4561423f859a0ef41db823f1585105e166800b003603fc28883bc864b1054366843714b60c9434d86010cb90c964f783d314b60f8c16682cf082e0d7c32b851f14460dc41ba83251412196a21bc415059a0b3c23189ef07a610dc316839d13ea0c9221bc3e30d9a0df421b844288c70f8c366863f18b210de2f785e307c6296c59e863c882b014c352435f81c22922163c67700a61a9421c82c70ac20d2e2198920858f0b1c4908b38858f10e42b08437082a1b341688a7d0a8e0f8c163862b0dae1b2c332833306ea31642f585ed0bde2c142e78a070bc62a0c57e86970af61a8428f8b3d173214bc279864b07ee154c35e834b06be024c231443787c610e4366849b0dae1b2c62c85ed0bde281c54184370cca2bf434b857b180a1a8408b8b990c9514d636b86e30cca1674325449b85a229f459c44478bee0fce2df8aaa875b08ac561437785a210bc4ef43598276056a12ac13b0bcd07fe085813b17a905061528834816b1074576407781ae13bc2c74053938a1b7c02980770d9a199405a855d0282190c20e813f07c60b342a48b3b172a190427785ed0b1607fc0a9863f01ae17820a0ca8f0bda10740a0825506b1050616682d1074605041a984b10862294c2c5813f02a6038461186ce86b310742f6858b15a60b343618b3b0a92182427786bf01ae0ef41f786bb0b0200e433d42558bd604fc4fb8ae283ff04fc29b8446816b18e43328053138a01dc36680b50c9610741f1837d087a17b450382cd05a2023c0ff855d0dc62b6c048868506b21afa0ffc1ff086a024436541ff883a023c1f1843d0bda281c144845b002e1b8c21b8adb0d0a072c29a40b5883a0f8c1be843d0bda162c166855d0dc62cec048860909de035c1df84310d95014e33281ff016a1b3412a838f027e0f8c33b86bd05de0de4157809d00a6056a12ac0770512116c22f801708aa11340e584d306ee0adc531855d1356143c1f4825486ef02d403b8117071e301400984550336002c226827d04f204d424e818b03ba1a0a0ffc9c50dbd02d64e286df06ee01dc366863903fe0fcc05a82af0c9902d61be83e3083a10f42f580b3016a15741d643f386fa0f8c1f9841d087a17ac44f867687e728941f1860f0c990eb633786751612152433841ff8c72297403b82890d9a116c00b845500260adc04d819b039602bc269895d12be07fc4b34377938a1b341bb8145075a0f8c0ab8638875b197c048863686ef0ddc1fb83ad140a18c21d6c0910cc90dde3668077138a0ddc1ee855d13ee0eb43178637027e111a1d6c9f7075e0d0c21b83dd0512170409c84470122197a1bbc343138a0eb403b8a1507e20ddc2ae89ab0816126c1f943778d9a005c0098155015a18e41bb8bb0942b19740488728940b01dc08b8c05056e29724e2c55f00ed126e5328aea87e71934048863087d31b5c27c86e286571b8c35086df0d961b5c28f837509f228b2106c1b318d501de1f486b9041a01dc332832787c62ac203bc665059a002c16780130dbe0fcc24d83a500ee0ea416682cf07e60c9c325805114e21b5c2158a14841b0cac1c78639041a1a0a4cac17d036d163e2c78b3e880b082c39443e98d9a2c6435e866516960fa41d582cd0d96271426d899513320c1c4cb43e996960eac20283e9143a2812202c55b084e0ccc09f864b0f5e1b5c20286e2940b1b5c21382d514092d2e54b86cb012218e254bc2cd05a22a5a58cc6bd0d721b7c33283e115612c2e1d18b62961310c44d54aff86e60ccc1778ba4958f0fc421983b886c30dcc19982ef06be07f41b0407780ee0c9a294c4f90a522b1c59f4aeb822e3012570c0e10b952af62a68abd13f52a5e216839f06a5126e16682cf07e60e9424d4a7387b22db252ec0170026045c0578164944f2e8c5e04a25828a04fc32649f78a6e1b8a4c2c3eb15362bfc60349218a7e248230fc52909f2187c306492182962f5a43cc3e3173d1ebe21589aa8ec706d458c468980d6033a343c2a111f1171e1f586268b5310cc1db43a78982289a001c10300062a5a188c2ef05aa0ccc18885c706c1094e343883d04a206441d38303130a0aac129810f107a0e9c34381910d1221d4197814b000a2834108855f0a3e21fc12c85ad0f6229dc547425384a61d521d3c29d107a06441298755021e147c12d85ad0b4e29dc3058347074e21fc54787b084a730ac3b18279107a2bdc43a8191055621bc10982530b52169c2d8860b13e60d1c3d747638f62262c440887f0ec61d5443c88730aba21dc54f85f70b7e2a6c52f887490f31d8c3aa82750aba2bca3b1c3e50ec621cc52d88750aba24823b1ca8f0bde2a0c1f2810f0d9221bc3b1883d15f2035c070812d10fa01741a788788ec72a3c2f78a830d9221bc08785f70b7e0f9401c887715362fac096887510fa01443b180ce8a0b)) (q (ReplayFast.packedGroup 6 0x290c13c838c83870d6c0f241bb8376070a25bc0590b79120e54f8469855e03462f585ed0b5e162c52980d088cb14dc49840eb81d6017c31d846488cf11a429b813f170a27cc147821b037e12da232c4390906119c23289128c7709ac31d44678542244a0dcc1b90c7903ae02f846711ca1e0c075891288cf119c02f463b916e02a43c1446791ca157409f8783151e043c2f589310b4e16bc155851f0a6e119c12d4447888e1e0a02fc7ed11ee017c31d86410c8512fe25c84be8c87190c52d88368c87244c57d829d054a28dc40c46418c76017c491813b12260aa454f82070bd6218c0598b6906b21ca404a806f17cd18fe58584a5135118ee02f82730c7518f65298c550aa118ee57b8837154e239212ac35b1351017e3f688f700be296c12a4637951e17b42c5841d0c6e22dc2008a928c6f2a3c2f58b05116e24a457d8be3079218da12ac2550f062a3c2f580b3122615cc41b463783f60d9212ac25511ed18d62f68a9c84ab017c52d8254888f22dc5cb893084ab017c13587830aba2a3c2f6858b01c724c441b8255116d017e02f86350f06038c4918447119e080c10388710c6e211a223c63b0fd61f641f28447146518ee0a0891281c723943f6878301c62a3c2f78a830bc62d9c5a481ab10c518de0be89a88c6b017c31a87b90fd615343e246358c6e017c31a88e3172e223231bc05f0eb21e042a6876480bf248c3f6878311ca23dc21a84c300be27f231aca8f0bde2a0c36488b68c632a143634609888e2a7a068c13f13e610a459f8609162a0342317c2b7065d16262c482670a4918b61fa8117026d18ae60881e1107911f61bf847c8c4702941cb80ca8aeb0f9445c402b87e204cc0154061826a01820a8c0010c1602940a8447f806e11fc2ba41fd938207f44b542998a7e0a62305c2d10c15183e16782d106ce0002254c4a909a5182e167801900010da6628883886270dfc18941cf839e070a081c2ab11d100661cb83688013002400c810283a30fc430541c383a22632044c1c3166602240af460b886625043eb85a88c0f10cc1df45f5805a06122edc2670331173e29f85c1886a1f6a2dac3e3167916c6225818a8b4304fc2da459390861ffc3a885c710d10c9621989fc8547214c155884a842b08543fd87f70f121fd42a383250e82168415182790ff10c96087813f083614dc33386690a3e2e5459d85eb0bda17bc27884f7150e169c2d78a530bc62a0c06c80dd0aa22d9c5a482ab051e096c04084a10bcd08564258215109e1e8409d89f8842b212c2a381550b821e942d08a3d10ae10a415682151472173a10ac6810cfe28f442b851f08520ab40a2853702260c9427884f70bb6182c2be861d0aa22e6c2c985950b622a244f9828f042a128413c874d16922d9c06e825b0102179e01b85e188fe15a22edc0b3127a173e13c874c8b83294442545a190861684429884b14ae1ffa2d0c8510ffa27b44244357898e2c2c1d189a903ce0d6c045835680072d1c00141c58852293a0a7c1c7179607140a7841288db11b42d082ab056220822d0ca3b10250a8e14f8afa828705141518142818710a45b040bd93f618842ea40bb817a252c05d8964817b02f4061893489db0894276458f85560abc404428b851626422c6cc3d167d00160028b4e84d3099c1344579813617f22a9caa3110515361f184fb0b422cf22a5c2710e5d14d60a285f481531074054452f800e01ea075c3e5053e1192068c0d1004a03ac10d4521957204da28ac4fb152a1894311859f0bc6285a288c3f11345143e023854a833f26dc0cf81a3034226bc4e58763128d13ce1c38b42893703040b4402f805e176a1abc43106ad0ede2b58b0f076d11de03a89068157004c00b80aa88c70214055445f8bc62a0c594445589f230521f4c42107d10d7e1ec835e88870fac603439d873a1a221c1c41907050ece1ef83b2886f1064539402380a2008a195c5410655105e3028451145510561f3857887d30f7456e437787d62a82195c5210d150c965f28b9a8627107451342d7822e0b1e24c832e847f06cc57741ed886211da0cdc19b131207cc4c0419b83ee07b44c74105930607dc4ce4099905a13e44144053856a02945c040018d9a014c332819b00022a7c2f580b30d7204ec04e89728003014c0828665033604ec04c8001047e1ad432182c70e4a1b3a163c64307d60b342a680d70ecd08fe08280990a6a014c3328429020a066c04c800102760b342a689fb01ae13bc0a9858d0bc62a0c50b864a8003000435840998dbe1b3402981050cca066c0aa845f002e113400987af0a1e00a4056823f0d6a1abc31a84f9013225a211fc0290c72024454b807483371994082855f03360b1c37186df0a221a5c54f85ed0b160b3444c8ad5160608fc36b42c784f2066a11fc3f10c0d066e36680530cca157c325823f0dbd055e089819a820b0b1c189855b058e014c36681570aba041435886ab07c60ccc1ba8c590bd62c1404e8b9d05ad055e029813b0ab60b1c366855d11961ac4355863507c6055a189c55d0cb10b1e2ad80530d9a1b7c1f1866502762a742f580b3058e01d40828b690c710b1e20e813b06660dd428a423f8216066e04e8b2080a7014c352819b0cee296c33b823f058e041c0a583770c960b3429a86a10a9a27ec28f8312858f19dc60283ed047e052c1bb8534847f) (q (ReplayFast.packedGroup 6 0x2f3a1f4c4f908460edc160847f05760fd41f4851f15be187c13480d710461a8c3528c2d0a410fa638b881f11261a7c5648c2d094100ee228820b0a0e0edc1ee84f90b3a00ec1f483f309d10fa63768bfd0406081c1f487550ea20b4c60c8b0b15a1141e1db850714b6143613788108a0f114452d845c89d31c5c40f88930d3e28bc25ec14d094112360708a4707962b7a23fc59d17fa187c3b7445d8e96167441d4451876e00ec160803707ea114439483ab00521b4c41b88b7088a102c1378b5502320aec0a6847e88a300ec01b88f30122248a1dbc55b00760edc11884418a26267a1dbc4ff09f624c218bc45108ba116429283d700920c5c46d421d965e12f201dc55b007507161618a1913d5016e02c805b0ea100ee2468441007610ac50e83a5038a046c58b83ed17761f7c26e83ab043a082c13a83ed08560edc0f5808903a61c2201dca1d07560874105803a8807183c28e42438486311a1d9c42307650f9e07187d8878b0fc41e2430387d624620b8c1710605071650e83ab038a082c2d98a3d08821bfa0e2ca1d07560874105842b038a045c58b8a1d07da2eec1d287df01f61cb4391842918120f9c38d8ae70e1d071650e83ab043a082c2f0821d041613a421583ed038a100a274c6e90bf61b9a01dc03b0dd9087650e83ab091a087452d820b174e1c0210ec21d091b082c50e83ab0e5911065d3820b143a0eac380421d943a082c10e83ab0bd108761058a1d08560fb410e8117145e2c5c04a8bbb07560e941c987df181203ec38780750e461c9c1f385510ade2a8210ec20b177e28741d5860d043a1bb21a4c0b917e10b6e2748510807700ec55f826984161c6a01dc5b90b7600ec2f18a830e36024403a826909de175453c80d7184e23c2134c0c3134e035c556851b11e10876160847708560fb413480910c72087428689fb05b61c8c2c1826d0e0909a61a4842b07da12342dd82c30122110210ec14b08560fb410e812305721ddc13485410a0d184615488108c1b1bb4040870e85270a8447d42698526148c13445e18dd61c542f087188807100c38845fb807616e454d43f3967a0fcc30b45e98e0228f438b45e188560fb424685bb1535100e01d85b9157d07162468bb6810313ec04080df0806030c0e2860d134d088e1118b58899f2d6429041c187e203ec535852104822d620a1c4cf0382050a079c5230fa1019619d851b05b20e6c07980648aa30ccc2a84521822e298429045df822e279a25ec4bd0431168621485a08527282c14984608b9b173439445d989de18422e6c09100bd16f61d188548aa30dcc5ba43c581f207b20accb4502b2162c1e286348a2f02a445e42dd85ba0ef228ac9410bf512be16082bb088e264a03bc51b00ee29e21edc897167e22f2188c3db06e60c4212acb0b07320952256c26f05751286050847f822e29841ca80011572007407b862c88cf102c208888a863b14fc0a589c3071a000418e404587ee011218ec14d0296045c5308119063a0072232c4ad1239111e15282a1119111061528716880b23a40c88866871b0294517438785520a9440f4383870e145a1adc2bb065d0cd621684f285df03841ef82a501b90a7e2118aa90bb20eca129c21510c9085e10a87fc81d303a42f441b9814a1bc206ec5cd180d00de3c181bb006e22d441b40378f0606e40dd803701ba101410b892f11ca2b642bd8095014a18da10bc141125d07960be8c34837306ec01b80dd01c6158206ec55b080a02dc1ca8a5b18022394498810f054a0fac0dc82c3060216dc2dd85a70bc62a0c12d8c0f0a56301c5a4819109ee037423f41b9821e0fac1618929123616dc17785de806f06ec3c18161006e20d449740378ab605844988037058610a42db85b90b5e024c43e88f7027e11940dc828e82c30a8447b4037926210a401b8251058616dc2dc85af0b16294c47b8465167e2b9453a81610aa106ee071891282c3036423340818852037c28a403791ca1b4436a88f7006e24c2027c0a1009d00de28f810f085204fc29b8a9b053e261455b85b70b7216ec06e80d9042e169c2d78a530bc62a0c12d828f167e15445b38b49006e020427b84a10bc1050e19e84ae81c7038c3f640eb83562c8a071c0e302c22bdc41b80eb1246038c0b0814303761ca41398af703ca11020ddc0e301d6248c0a182731856246c1f0837f0b2223920b0c8f70aba050c0b080e304f224c44728b6f116d058613980e28287157c49740e38abe1fb42ae80e302860cd2071c78301d6248c4978a8f012617bc54183e50286038c0dd81610e5223941c1827710c5058615a8777029609dc0298b8102c2000404f810716ca04b402882530306033c26e81ea84a7094c438414384d6111c135814281c71e0c071892f151e07962f580b3106e2d0447240e3925e2a3c2f6858b04d6038a0ddc1bb0aba24c20ddc7ed11ee24bc07587830a6e04fc4918425151e17b45298551068a159a075c55f068603ac49741438fd21dfc0808513125a1d7445940eb8fda017e075814303ca017c491835b1672130c08b8289011206ec43e435b80be0d6c491828901d6050c0e1840486b7079448941c38746033c09981c2863b060c60941c3898e0e8c5858b270385050e02f81e50285070e18e81c2828710744898143106d0c7606780cb063a194427041e580be03ac2ae84651262) (ReplayFast.packedGroup 6 0x4ec00f80810eb6245c2be857f085e02cc2c58153084e241c26584f303fe24320b0c55d1101011e023800302c2081c0e2421d858a264a107c3f1041d081e139813b040d083e16d83ba840f0fcc13e8866838b05843c24047808e0586001855f003e1dcc00f816111e6241a0dfc4970b19058600f802902930244390408787262872001c0030aba007c1e38003810e157c45d8003010e157c093c0811265021e0018049803e229404089168007000c2ae80030ab6011a001c00300921e1413980468093021c02481270283157c095c01f1149049e2af801f11de007c48b83b111e618743128907160a177457e8913143a0e9454c839312061c8457f890c810f157c52d81048093157c01d40038006012449988f9117623a410982ab09f61682024c04900061e1457b88388093000c023c01f1229000e043855f003e00ec41782bb15022d541fa840b088a052408b88f307560e941c984df015e011c024803d04fe0f5c31681b706361394001410d91461102043c55f0076021c082c01f105d03b600f8720810f045c51788f30296007c488808701ba2e0c45240dd803e244a043c3f5143a021c1c983a509b215042c48104810f0fd4602842b143a2c5c2098393010e0c5c1a0403b8ee6007e0b088b5037e007c0768203007603740b083eb156221d201dc20300760b045d580dd02c2050443940ed840603b200fc01f024e06fc0e2812b024604320e2c16117c6041c0864127803e049c0dfc0dd0406201a093c0dd024e080c437412b840603740b0814110d5049e0a58a9f0bda16942f7841d01ba058409285f915f6037c01b829d0aea2fe40288491024e083c29f8b5317960a6c108823902ee26b412f81b6824f058409282c1050103b606e803b10fd007e01d883902c2049401d801f006e03b427f88ba803f04ac00f820f0a7e0ae40a580dd16a62f2c14b4109955e0fbc17a821c81bb06fc54f85eb016605842b98127021203741368292837f06fc160803b0052049c06e826d076d06fe084803b1071049e1608109037e00a44088127058205840928109037e00a420e820f0bf2037c0548c49006e13bc21983e9104506fe09381bf024e04240b086111622082c37b41bf883a04241078161024a17e460f80df0152312401b857509de10cc05f83e90df5049e01d82c10212049c0148838824f00ec084812702c20fac26480df0b0e20e2093c2a910710426093816107d62ac4107810901ba15ec5f7820710a5049e10780dd021215ec01d8687041e13140b08125007623e409f82c30b6e16e42d7858b166a00dc10c853315160a3a084c0dd0246296c084810d82c20fac558810d02c220d414e8a9f0bda162c2f58b05083a225c5f180df03f607e41e48153027210040b38365014a23d2086c32704d1042606e8a5b003f00ec3438161024a0b0c2db85b90b7616bc2c585e3150623e445d86d90dba04fc59a80df15a61d6c50b803717f2049c58184270212043427784fd09ea007c1478925037a06fc53c85690926247206ec161038a0fac558803b11d20584160851f01ba049414041e58a160c920e2c20f07ba07141c388c90a7e0e1c0b08a9f0bda281c2f7841d024a131410c803701c22c6c1d9857505a60c2c103820b0e2e236460c884a838b083c1ee803b11d200ec47c853f02c2043c092803b098a082c10c803701c22e64076829f0afe13bc103872b05a6281c2e788671832119449240dd87d60494160810f15560a942db81c501ba169c27780d704ae079414243dd82c20494107812b153e20d40a085ef088e224c2f18a830bf2037c50b803709de0c92095c161007623a455582a5025622ea1c3c2a502c22a7c2f78a83169201441f585e316461244087851f0bd6169c09282c104b6063c4ca82848527081c3ff416187ba2bec0b083870526081c13a8654870f0f7454f85f70b7e05841c382c287e723a45fd85aa87bb0a4c1ee83f30076058441c43f380761dd21f4c4c513f90c7600080a50c150b1e24c88da82c3080c1f4831d095e082c149826f064e2a7c2f68a07022e1a9435188970e362bec57e829d058e05821f4c31d14be0a4a18ec31d05260f7601d820704ea219a18ec31d095d0f6e29c81bf051d0ec62148ac4863b0a4c01d83b110fe0e34000814b023200ec16083db063a15821edc03b0db62fec08b8a61058222ec5c1892f07e2126456585de876f082c1038702876300ec105872a87430e8c26184e0864b1314192429385260e8454f85eb01660b04014813b16d21bb2149c3a105260c9c3b7429387421d2c52d8292874300ec3c242ef81fa10c439b42938c121da2107c03b17b105ae2a6874281db108c246403b8ab6082c01d816b041e03b401d820b076e0b041fa872d0756111441d88bd081612b45aa420f81da00ec228878711f60a4c1078b3481db082c01d80ed02d72aec39640ed807605ac076803b04160edc160872d10761b8445e84bd159103b6076803b08a21c943c340ed807603b40b5ca5b107503b601d84510f0e0bbc475403b80761144154813b09f203b201dc20b08a20edc01d83e902d60e84286861b00ea11441db83b10c4a1774560845501ae09bc59388a8876313e413783da874309bc387416b807611442ce84f90416108c1ee86ed08ba1dbc1ca813f0a6e05ac3be861d0c4a2eb42e285dd00ea0cc41d8842d0742))))) (q (q (q (ReplayFast.packedGroup 6 0x2df446a40fd803e229405488ee816b2a3c2f78a8307ca2df40548b97118d016e05a816100b6040c0f2803701fa15ec1204103816a016c00f810902061dac45f83e5151e043c28f86010bd617bc57c84ef0b4e178c54180d716ce2d242488051025a084412c81a5031e2654426412d8ada093a081c161021202d402d82bb01fa13140818299185a00dc285821908ce14ec29e8163045e2c04145410382c202d402d810901fa131415d8297006e142c219821904ae119c29e81e30e72035c0f3810302ce041c5434123803e23ba084c161016a1314091805b003e03f454785ef025a0a6401b86b70d720424481845f18ca216a14cca8f0bda281c00f835f076613bc1698b2b0293052423b412d82c203f405a84c50246016c20e801f063a0a5c01b82190a7a078c0b7817d021204b214bca8f0bde131420e801f01c207ac0be885b163606ac2ba425796160b641ab41ed803e245a05ac0b50296007c02d81ed01fa2a3c2f585a7167214fc1208037086608640a78299052e084414e88d5021e244412b4241951e17bc541801f173223520f6c2b916fd02d60b080fd00b6007c54788ef0bda162c00f8877012602d4285843308ee0646261855915d2073a0b0c05b167104b642d8581120503f600f877300b709dc2ae80fd00b605841358787025a07b20b0c05b0f0e058414e82b710d223ac0c8824107621cb2120c10f083a0dcc2d68a770b3e10ec5cc8b4908860f741b880e300a2035c48f851b019a249c0528375125507b654788690e5a18c4475416184d605c4475886900fe23ea07ec05b02c2016c2ae820110d1016e13b82a304d60d1c1f28b950bda17bc50385e315062b6c07180fd025a06e45a480eb0e0a016c0b6809110bd06e642582090e2d03f62f68a0715b6038c2f78a830bc617ac582826b01fa06e4075883d040a1c120dcc717011e21ca07ec2b504d60fcc3bb814b00a60c744f78b81065e0f4c04a809f01fa07b450682410372104c430885d0aa2217a096c3e50c320ad43bb831d065e27bc0c18107025a07ac0288c6e868f09dc151841d04d6192c3b48751068e108610486ec868f0f8c15a877700a60cbc3be828f0bde178c1a3821b0ef1104e0dc83bd0ad6138a151c26b046200e420982a307ca2a3c2f78a830bc6214c07588c885472a3c2f78a830bc617b452983e504d608c401c80e701b62cfc10e80e301ae13bc14e82a308be03ac350869f11b208240dc832f0e2d03ae0758b4888271dbc135823100720b140b8876900fe1d42200c2ab04390036006814087630dcc5ed86c6874b10a41d2438388360ec219dc42d07050c3e19d830e80cb0b4403241438a86050a12ac55f0051074657a81d080cb0f140324221854e0952084c22102110fce444819502422b5a05ac09301690f9e3cc80e10e910f761f58c7287b7197c00f86b08777234400f87c6820b04143cd439d803e1f521a0c4d309c10bbe62c85630fca0e743f1428f98b2158c3bd839d0ef1086e1d4868881cf0f6407341bd9056007c3cb415988162b32088c341122d039e07080db940628ca06cc0d90379020e09f853702b22a7450985eb0bda034405985af05de039c06d8bc1051e27cc041821b02222c4a05ac05f027e02d20dec2ab0bd617bc2d385af0bc62a0c1ed828f037a0eea1e3c05916f50eee5b38b490bce0dca165c2cb07490bbe210856685bb13bc27c82ef01c506e61f782dc82cb02940dc83d502c90ede5288468876315dc5ca43a58a6e04fc2e2415382a621da1c5c8ad0ef6171c4194145828a1f321c3cb8d06a5010e0218a10870713cc26a8382870313e41c0407580ea1aaa192c13b1041001600283248703251456d43738a3e2c7a1b4c4d50c1d0d961c089a08683007c3f84327806e0f9a192c4210a9d0c5e00f873e86270e043f142c385860db216dc01f0de90b0e1b583cf080e1112152c01f0fc50a7e00f87b08527007c014879a80b7016c42e4287803e1ea2134c3010939092608583e516d507ce0f98248847708ec1bf837511f909264e9894b0616273208ec11d1639053e253814f0bc9030606080b912d9053e29f814e847723fc1b9890882832224244814083932bbc01a8249161e072211cc1cd038d08b61f08312840f016449c41fd8812127a0f9c1f3139e0c344a441f3860e0c244a641f1817e07120eac2150f4d07260ea8ac7050d0716060894a828307f40f981f112dd04be0ce8484824f049c3e682ab0f85049e15082a50f81040e2558b008203040c47c408b8116025c04e871e81171bf404d8826808f129c0458a310395001627c8c3c800705040938003039a011c080822d024a001409741018092011c0928101086600140e48002824f000c023804901be071406f8125024e00da0ebc1d712f907260e681cf136225c429f81c8838b07340ed89790aaa181c4a081d712e9049e0ed89790aaa13fc4bd4049808e012445d80470092049a097c12f182101262af804882ef061c28a8184827b112c09e40a387160cdc0518ace82a7007c04780930e3905060a088ba8007000c023815310fe21bc2e3898a82a707140a9855f1175054e0018047038a157c06f810b027605540408a450eb6081c49980e30afe10cc2c585a502a6109c49284cb03d605dc11d84ef13fa0da2103c3eb0b0d07fe15880970e2d07160238003003e245445280df0216) (ReplayFast.packedGroup 6 0xfc408b86b90d6e023417483e3153e14fc5a985ef067a02242f184ef0a12140c59e846101e62352004c0090186052c01d800500b6007c35b808d121a2a7c29f8b530bd60cc458285791206019402f40098002030c01d800500b6007c35b804e800b001402d801f122622644524005811a002402d801f000a23bc2bd88d5153e17bc2f183e3167a02442778713120d0026046801f083a00ec02d80050d721adc4778721002215ec019890d1222002448140c3800a016c09140898866007c1f48152809f1c840a5811714c2296c24c8119058e0074037814d04fd00261bc8008802323bc1c68720800b016c20e801f000a004402780890c662a7c04885ed0d52162c4f8851a8113013c008805b00760194044809108ed01961cd843105b201941a9408d80b62ce2027c04f000a039202fc091120d013e00f805b0112107454f85ed011e21dc503804f07c600441a1805f0736131441f81fd05a62e4c2e0404f800a016c2e6854903d9004601d808d003e016c20e8a9f0bda162c2f785e3009e0f8c0088911114a307453a81ed01ae2acc55a404f803e016c044841d153e17b42c585ef0b92178c01d808d01860e140278c1d14ea035c0f68ab509de149c13a885a8187007c02d8902811b00140278a9f0bda281c57e85cc809f016c095801180b6001401d841d003e013c48880ed00220e140044089803e016c00287208023007c481400984f6023424b885a800b00ec61583e300b6007c3118009000a1a9c35486ad18b217ac5828360800b00ec002862300020b5c004828900b6107400f82bb00020b5c08b8a6107e20f8c21c827504ba098c26783d702660bb416381190816241c11d843d0bde240c42d84970829002601d80090c4600141f8805b022e107400f83a3011200440ba84570d1e1a9c35682ff0ac60de41eb85ef0a32178c598867904ea272434c408980760014311800105ae0e8c08b8a6107e20a2402d82bb04ba133c09982c70142031a004c03b022e001424c83f10512016c13780fb00121f7c20588de801303ec57a827b07e2007c2188b0914f6070427786a70cf206fc35940058076016c08b8005164e030c06b80dd0012007c489801f011222942d18b5a8113007c4834009800a00ec06e805b08720a241d48b27022e070c044801f10ee0e3c2b08009098609d401881d281bb00ec0028117018601c459383f70752298402d841d003e09bc52580f701ba0cb417b844f0d5a1a6435482eb0a3e0dd459b832881bb00ec0028b27049609bc06b828900b6007c1a1805f0b96006435984c3165a237a00cc38f0065001600c800500b60374311805b003e241c1f1841d0872007c11d843d0bda281c4f44019851200ec08b81c30112016c00f88770746001421c85610be610d42618191030e074a002c05b000a007c35b400581ce013c01d811714c20a2402d88df081610440a381511572001407b835a800b00ec02d8289009e237c207801f04f62c1c00c8907122610e400f823b1222107451184ef000a119c04988768033029400c40e7809e00ec144805b01cd001620e801f000a234c48088591216147c5c34005803e14dc29480050a3e2112073c43911be103c2e88560809f09bc01d403380e22c9c1fb811714c209ec07b80f104de013a004c00911be0aec205840f00660cba027c04b009d039602d801f0291013e00e82f7009d030e052839080b7016c01d8af70aba09e4072805b0aba00ec13c84010185039644b88c90a9a23ea061c893183a23aa02dc2730077016c01d828100b600ec0618a5b01f9030e00f8773007715740618a8f0bde2a0c1f2805b01ca00ec45e80df16fa2fb4475827110d100ee072803b0e5903960618b9701ce016c0728091115903960618a8f0bda281c02d80e501ce2b6c07186930d2e0ad40a585ef00760ba4458808f06fa21bc07481030c02224a081c5ef0d2e1a4c0a582e911620df407484c715b2040c114847903d5040e458809b0bd62c1453c88a915e201641b181fb12ad03a62188a830b9213bc53c83c71151039e061803b00b62e5c38740e58186016c072851711f50396061803b00b603945cb8a8f0bda294c1f2841d112e2f7c04880db011e2cfc07188ad01ae21bc277843100ee0efc263852d11520b4c25b88b081cb1c6c054870e8187157408480c30f0e15343b440c3821203940a5803b15b20254376878701d22a7c56a84fb01c617ac2f683ff0a66030c582809101ae1dec218851b159e1de45c7877c81cb1dbc2ae8109183a1e1a05ac89901c500ee07280b500b600ec1f28a8f0bde2a0c08140e5816a016c20e801f00762a3c2f585ed160a281c073814b15b20254052812b01be04e429f890d17c6039462483c9122613bc4708b53120e0cc453c85fd120504e600f8b97122d039e01d80b500b603f201dc03b016b016c0b08139016a27bc0838be2816b039c2ae80b48273016c0b082f101cf2a3c2f6858b083a299409c8a930966025415b8a6314b62a3c2f68a530bd62c141f286230002157445e889711621a4c07380db167e18bc07180d709de086c1df88a905c2154445641618212188c2ae841d063a05840b182b50f0e1da4323877d065e0f8c3e78a3f051d058e2ae87870ede2dbc3b44161863a04242ae841d14b62e2c3c3876f0c8e1df431783e3158a2804147410980b61d7a081c01f114a)) (q (ReplayFast.packedGroup 6 0x1fbc13580db0f9614d43cd40db84f21cfa06cc0c30fde1fc4068cc1d0f7d03365b787be8187012c3ea408d811a09dc13c872e811b0234061873d0e761cc439a8b6f0e65030e13e87a10f4e1e743d28b6f0f3d0236139854a8107309453640818f8e0aac3e9407781b224dc0d5897e809715742af804a80cb0f7c1da400f832e0654229800f0455012e04080770096000c1358af7056a019414183f300ca219c36f82b50eee020c197818309c5020e43382090e5502063f780778096001403287a900ee09ac00287cb15ee1cfc1f287f1011a2e5203bcaf714b60a0a02fc7cb0a9a1efa025c0650096219c3f7804904d6037202bc74b103e30a4408404b80be012c03280570ffe020c01d886880af017c025805700ee0204135874b103e0f8c54f808d8bde178c54180ea8103015c025805f00ee020441d4077883a01dc135803b05ca2c843c3809500660144062407781c2107403b85c7049200cc2c0809500a22c344544077953e17bc2f1875f09f6030c10e405f80ca1ea43f8805700961e6c20d873f0b021f8c1d4841b0e7e1eec019404b80ae0b140328279185618fc025827301b5012e13c80d104e609e403b800907e2017c02584e280ef02343c587990f221e4c6128076811b02343e48c170b0a1f82046c7cb0f7e1f8c3f2851f00ef0dfc592405780ca015c433805700ca01dc3d483e3010609ac04687fe8107033443487510b8e210a02bc06500ee020c13580570fde037641c8bfb16be23a202bc06500ee020c02b826b00ca0f8c046874b153e17bc54183e303721b14380408d883a00ec046408381a2015c54f85ef1506037404086ff0e92203c06f808281031d2c040881081c322f460f878681bb2a7c2f78a8301ba1d7c5bc870e81bb307c21040578f361fc420d873f00ae1bd203bc27904e601dc06dc7b5043901de03b80d180921fba03bc3e300ee2a7c2f785e301a220ec06d8b3d103d036e27d881081a32a7c2f785e30bd602cc20e83e3011a03441e58b2103fe2f02068c3e30a5613ec068408d811a1cb2068c70f0b32224a03bcc2501a21e6c61283e300ee17bc2f1852b078613ec2cc87c880ef2e543f8405f87e201dc02f40d98352069c49d40d18f661e2c2cc86ee819b1e243fe87f30e822e5c3fd405780ae00ca061c9a703f22c8205ac1a1130d02264d78233138d01962af855d00ca00e413887ef0f9615343f840658aba019413b804880cb157413e803904e2022413e803904e20192044c00501120f94002841d087e17bc2f1808901be2f8c57c83cb06ee2072044c16b0e9101961f1813b153a17ac0598c1f00c901de2528b0f18a60ee4003859b1585017e1f884a50aca0ef456180f90b6205ea027c2b1112500ee13c8025807609ac09d8024807709ac13b813b000a10742988a59006617ac059804f00761ed2027c277083a00cc0288249012a04ec29880050f6a017406683a90562236201dc05700bd00ce1f2810b096a2962012ca4100c900460088089004a004403b8033009e030c1f180d101b200ec4f680b50e19036603b8011004a013c061803301a230ac06c82ad13da044c07040d9806601dc6158011004a013c06180d1001210741f183f111ae0abc1bf822d01de10f408380d70bde09f409b85c91092014424b831481a322ac4f688dc818709cc019404f84f200ca01dc8850e2900ce012801101b9009647d8011804a00cc0088005183a2042012c033002201dc135827907c6036c5ca8025083a17ac1658b3b09e213dc29b838300760d141d2403b827e0014336874701b2205a019c03b00230044092804f018600241d7800500662e5460e8a510b1e0342019c009024a0ebc12884828023004402780c3000a00ca008c251009e0f8c60e82af0021013e07280c3027601dc00280e9172a039c2f585ef0bc6013c2a680f101221c42078c4fb087230ac4608b5d04fa0852074c27301cb030c07240e7912a153446140c384f2030c157821c81870014135876f01862c42070c22d114d00ce60e8a510b1e00ca054c3e50216231203bc0a911f60384054807707c62a742f785e30bd604ec13c8273009e1f3c46440e1807602a6004807707e20f8c0548a9d01c217ac0598b9b04e623aa054c0051076002403b83f107c6038203bc0a900ee00ec5888a9f0bd602cc0fc8b7081531dbc03bc0e7151e17ac0598bc70112039c54785eb01662f1c00480e7151e107403b85ef1506178c0548005087203a4078858100720852078c80b102a2d245b382770356085a074c26b1021039e3c383e300120ebc07383b71539039e002874a81cb1dbc5cb889681c3036c2ec8a1281bb283c3c340c7801e14ba061cc0b119102d62c8838506fa229c457804504122102046c43f0bd602cc53788ea8113001441d408397da1d22004c0b501c6020c4f285eb016604ec00480891546224a044c55d01c600241398c6d10f222f2041c00901c600142ae880d149a0014408400984f200242ae80e313ca17bc54185ed140e17ac059813b04d601940708adb088623aa032caa30ed100262ae80e3000a0024139883b000a207c27c83d917a22cf2004c0e3000a09ac00484f906be1d2a004c0050011017e5518716809f02cc2a9403b800a208a019cb110ead004658887870c8a1924041400987ce1d2457c881c800b007c01d805b000a030c004838d0296) (q (ReplayFast.packedGroup 6 0x20e04180b48003000405a41158b7a02d2006c00d0169043e09680b4821707340a74109839a223a081c1cd061d04060a180b481ff0fa405a40fd844202d207cc1cd082d013e02780b481eb073453f40f3961602d2075c1cd128103960e68c5681c7073444840e1839a287a06fc1cd144103660bf80b4818707340c640ab83be02d2053c17d0169028e0e68188811b12ec05a4081898e02d203fc1cd0999019e0f580b480c3130405a405f83c202d202ec4cb0169016e5c480168003000402e40578002029a029c001097d013e00083a680970004301403b80022cba012c0011571007600080f480370004230401780020072008c017001300242af89330fe20014005801101bd00262af80090fde003405a804904ee080443340098abe002c004873f01b200443a58769004a15343af40098022006c01d8009151e00142f585ef103e178c541816d060620c201dc03b0f360b140008011184a198c20d832f02ca0b743f38a2306f2086c3f1403b8002002c008841b07c601d402b879b0f961efc04687cf056a014c30a832f0fce29dc177401b8016004420d8a590bd602cc00d805f172e013c070401b883629642f78a83002200ec3e5844317a6035c071851b0fc6160413b87a8802f157c005877b124a1f944938b97000a22b401d8832801709f42af801b00fe030c000800b08620f141f883a30abe157400d82e704f209cc0998a7b041e0c6c2388bb5099e020405180608017002c2ae80e31856157c00d804b0f4e03943d2400b8002003461583f10abe157400d827904e601d402d800b178a0b1409e82d70bfe02041de85650266318c204840b002e0a6a005c00100b60fc413c807504e6157c2ae801b000e019c07c852101020fc4075800b0a21016e1f8800d04f205dc07e401b84f2006c02d80aa8037016c0ce800d0035016e0ce800d016a016c00680f3016903f64d880b481e726c425384dd0c2503ae22c844b001a18a206dc825003e1e4a069c4c5016901d60b9816f18ce01d2061c17302de02ae0068075982202d202ac00102e62f8200dc05501e1005e53f80c48027091406984eb0ab1002e09b8115058a0eb2000c017000204ec33240018002156c005855d07b60f8c0098419002e10fc2f580b30c1602540ad82a90d71005e005831d0002157407e40138002157446580748017002c06d800108b6005c0e5834b0155002e06180f0800303fc35c80010016003405a845b089a1334009865f01261b02009c0db059a2af4075400b87c6002c00d80170026004407986610d3a0014552867281e70404332400181b6000416682d101e5040606d8001059a0b4408080f3886203ca080c005001a02d4005845b089a1334080818d0076024c3374101801a03aa06dc0ff01b6157c35c40db81b61ae407fc01f0cc903f6335801f0c9903ee183895481e70e241a940eb88b6005c0e380ea81e3073c077c1e7016903ae0f481d3016903a619c84a306a1039e41182a911dd02d607487b1016a012405a87b1003e21dc00280e7100215743d8801f10ee004400288030a9a2202073c7b1003e21dc0088873154e1ec205ac0b510fe1ec400280e7100e007c43b803b110103a63d880e7803e141205ac29f10f5020e219823680bb05cc5fb402b82360fc4133827501060744291805d02360fc421982f509020f5c24382fd016a26c441e81dd00f60e8401540b5810609d41f8811b090215540e88433156a04cc0ee883d1362053c3154083889213140418ab504ea31ac0f54083898a00342298275039207aa02ec3f108660c1460980f908660fc413a8ab504e60c142aa89b115e500c60028002802315741388011001a2204135803100b70154019c1db133500c6008826b04e600c40068881117a05e44be40318f4e001442087fd183e1d3a008c00d002200243d8826b0022038c00489e50bda294c0ed80ea802309ac2a3800d006600c400887ad183a1eaa018c2710066016c006883d010625040bb8031030e0efc1f884310f6203a4073800d02ee0fc454885f512820acc2a380c500ba24e420b81ab0169039e04880e680b7003402d87b0810700cc006883d0f6200cc0068a9f0bda162c27180ef04be035c619886e8067151c0418a5b04e200ca075c3fb09f61efa02ec2910b86089c075403384e603c43d4873f001a00cc0bb85f507de24e402e87e2806726c426d841b0f521cfc03b805100661e6a078c00d01e206140c383cd0862024c1c540f192fa07644cd80f109b61c2a078c5470b2503ae12180ea81df2d145818ad5100103ae1e680fe81d3201443685c70ea5039e3728b970e0d039627c87e3086e1f92041c0110105015e002805681c304ec58889e30ead037e475883b05621e1c588883a819b033452c40dd812e026c3ca40db8cca002436f40d98f0a016c39f40d18dea002439540cd94ce2272061c4dd06d102ae16782d1000202ac1b7408d8f9603343ea408381a21f52040c2530022075203fc7a90097002443340398a3e16aa006c04b001a0674138827700721574061855d0abe02341f587d50fe20204041807e810314dc2af83fd08361f1c28f810f0426020455b407f98621f1a006c55f0aba012c03f801101b209ac0808405001a0b144db40d9809601fc061c011000501fe3d480d904d61f2c06c826b0186036c162817100fd036e06c80c30fe2) (ReplayFast.packedGroup 6 0x3864a789d10616275a05ec94313720c2c4dd408d875203ea02dc11d00b5013e02780a701c1021e3f3801f017900a63168a4b01ee005a001c0290006010a014c029000602340438033014e082406c405382060402004c00900a50016004800481db002407640fd801203f2086c00902210086004802081b7002406d4109801206f2082c00907750406004810481eb00243de40f3801220ba045c00901150266004809881cf002423b404d80120132070c0090501037e00488d4818f002446640bd80122432051c009121d0226004877080ff00243b0407b80121dca03bc0090fb901b600488a080c3002435b405f80120af202cc0091025015e0048744809f0024142404780120afa017c0091149009e004891480470024477400389b600741c9800314aa03ec0808022800f0024635800703162bbc11e821f1722043a011c087000600d4013840700b21034023833f003a0e4c52a80570472038426a80fb005e0be41b6804f111209ec02f83ed05c60c9c01182d50229017e1c98444809f0e4c2068109019e039a01ac1dd036e0362017c027080e0e4c00184d5088a0e4c1e7836d005e06dc1368ba8804f01d40018a5501f60e4c00e84d100be0184027802709ce02f417181f2804f0e4c0018a5501f60074080800909aa0e4c1b5805f00c20d9c1ea83cf09a2156c0018a5501f6007421c8059143600d406c81b70a1e097c130826d052a00440a5806d00461884044804901bd008e0708a5501f60e4c011802680db0b4c0f94035833a18140ee4027804e256c4ac893f092e125424d402381c2295407d8393004601b401a8497092a0c344d980bf02d100d6004839314aa03ec070802300da278405f81f7011a26f41ca89bf03f600d2036c309061626d405f846b01e9017e00e83930006295402b855b00fe11cc086405781f6129c0808058805f01dc06c400387262874004802f005a01d426a80f300c2034c014808d072600741798057014e00442898003003e028c088805f0fd9000e1c98075005a015c053800280af01ec01e80c68007002421c80030fb900be03a84d501e60184014808d0726007402c80e1143a0b0c179803d1436118c52d8087005e0fd408b814d00ae143c03684e301b100be07d802f064e0d9408ac009120d03ce1c984d50586045423a80f2822b156c00e807f094e003402c4029801200a40048395020903ae00480ea81cb002407287dc80e301c407d410d83e60ca407d410982960ae45344103801200a2080c56b03e503ee15280091205036600480d9003e216a06cc009050e1e8a068c0090ac1030e00488e710362e9c46840a3803e0c4c00f801d0fc901960948064811302244bb4025829a0092046c55f01d5017e28089d4806317c423e400588da049c00f80050062036201ac03512a6276418589dc806b00d44a8830d13b500d618480fa801b06c40844009801a0a3400680090066075c23a80c3011a157c26e80350862017c04280c101a100d61a980350145002600680330012030a07ec0fd027e0c9207ec1450f1d03d60d3816881db1f0c3e689ed0f1d030e00680f5094e157403f847501d9028e00680c304ee028a004c55d0011017e253805e81eb0a3400640ed83ae0032008c0ed001a0814076870f0aba1efc008800c81270ccc1ba82a9013a024c0ae82df0792241206fc0e90fb9002e00588de811b040c0064067811a040202fc23900190166608805e808726c4033401d803a156c2af8110803b03d4021801d001a03f4390401d81ea010c00e855f0e41007607a855f0fba037c07a8059024a0a9c00e8327070212c44d840f58406010c07e82da80b3157c02c801f008603d430d86f481eb157c18b805980861dcc30d87208087157c47980f50ee603d41cc839f0abe23cc4818399016e01644cb893906f6010c48640f591e60e7c07a8399016e0a940868207062d04360218af081eb0e7c06040f381ea3042021c337085a010a024c231009103b609587be81d703b437a40878ab60384043855f0219039e07380eb05f60cea075c393066e118c1b584d50669039e2af80e10e42157c07089070abe03840734055807a0152073c0910fb9031e4ff80c7080503862ad80e701c20b0414940e1803e03841058ba70de503a616082a90209039e1ca801f13490386160810481bf095408240d991a200143e14043870e00f40214093816617ac2cb85d718b20f04470407d860201f2029c0e705421a32007c25f001d0046049801080630aac47640218446087c15d401d8042007421a842d0686046a00ec01d0062001c02980d9001a0454079840d067212940788b010446093407e869481b30074018800700a6051c05283a301be028c074844908de0d02029c47501460202018c3a302de028404f8053002d007600e83a3006213840da82e68063007401880a701c203c2018c01d013e02840b780eb01b2005c616800d014a0e8c14e80fd0be61db401887dd0fde1cfc3f187e706f2226a075c3a301d60d52072c0051229007604083a3003a0394029c02d019d007626d83a316e6048c0b784c3013e02840c0801700a60e8c00e81af019d014e126824316b1007604f80a1002e051c25c84c300a600745ac8223077e08942a2834c80a70f441e783a30592103426a848f09da014a091c4c306862eec08dc0110ac102d6123823d16b1)))) (q (q (ReplayFast.packedGroup 5 0x34400c80010016001400f806104de09d401780d9113206ec1f8801b009a002402f819e803700ac085853f0656020c033801a8033007c07a80eb003202a403d40198076004e00180018002021a005c001010e000c01a40018016007c0728001053a0062000c00101d6026c1ae8005004a258c009820903de07d406c895f12ba064c25440258016007c000835d01ca02c200cc00101d6002c00f803901e5004e04d896703f6258a000c00b003e0394013810107c6027407a8a9d0bd602cc00083588017002c012801301f60eac00c809501950066005855b021a007c2a885d3140e115454c81ba8027156c0868439009200440098053003e01840028a5b1532008c0dd801915c201ea009c0250017007c00e8114800b004c00e801f022a004c002800b004b0244075400b87ea10e41d5855b088a102420580490022014c1fa81170232002c53089c3004a00a2009c013008d00ee00f80268027007c01d802702ae004a01dc01f01bd00e61fc80268027004c07d803b010e001400f80470276037c022803901b1011e01a81008027004c01dc003010d00de03780ea802700d400f802701be04041f08aa4800b001400e801301d6007c04881148027007c2ad807b00260432002c005006b007c07240139532167401b4005803e004c01a810101ea03ac04b800500fe0924082400581ea03ac04b801f02262d04590859501122a0c0028c2101f500d62ad801380a603ac00f8035003a000c058808b008e258c0098091018d00d602980eb003e00ec04b803500fe0924061403580a603ac01d80970276043400f851f02260ac45a080391642165406c80890bc62a241f586270ae2023c5b3825b002201440538491031e00d201dc0eb003e016408480570c021a44277809901f629e404880da80270ac40804005803e0fac2218b9916fa035c051834f00d9000600f8439000209bc15880de80030044068800100ee00140858a9f113217bc0dd85e3086603fc27785b501bd00160aa80fd000a03b454f85eb0166278c06f40018022000403b889903750006068810b01a600ac009853f0656020c00080ee8027034401583f10866042c069801100ea046c08884ef0b522ad42ac8013007611ec11a411b8c2a29dc54f8076822301dc0aa8a9f0bd602cc4d38009178102ee05d80c9819203aa085c0330222042c14641118aae00ca02cc78d003e0162032c3df00c9043e49c81ab1331040e0ed84dd133503861cd80fa817b040c26e84d9008602f4075810f017e07dc4a740bd87460ea42b580fb017a07dc070410f817e250a081c0cf03e203aa060c0cb018203aa062c0c5069203aa07bc70b12f9) (q (ReplayFast.packedGroup 4 0x1c00784df038a017a007c007001602fc26f805e800f001c00684e2800f002c3b180e3005a0674237800f00320054011801b018200f402a8085016a013c0038057029a103c031865106cd00560168015026200fc03e401981c604d4027401588de1204134400f8016137c005876304de08f4015802d047e2d340ce80c1007a015403e811f01aa007c2058b2d088a0342006c00b001a003c26f80ba801f04bc005400d833a1edc005c0f7033a003c035801508ea002c14680f9001a0312005c19d0156002c1308140802b043c019806b033a03c4443819908920104016816f04ca006400a802f0096001a017ca3503950066020802d00aa258405c802f00ba04d403e8018801f08f40ce800f00d7260c0d1899880170a2c148800a80d30dfc4cb4067816e01e2031c0b70159018605b80ae80bf033c075405d819603aa013c02701d5016604680ea804b0094075405780e203aa029c3a301d501361cb80ea80930eac075404780d203aa022c06301d500ee05080ea807302940754035813e03aa017c1af0bb500860a38020805711bc106402982160172013c06b01f5009603980fa80470c6407d401f864603ea00dc32101f5006618f80fa80270c5c03d400b873a008a004c10b01a100160d881ad036602f2000c00b0202004c00f80270026) (ReplayFast.packedGroup 3 0x16400ac05700bd003e00c80c4801b01644cb400b80621542004c04d0019001600081010126039a000c01d01a2042c0008029000900061c4800b020600243298001010213640218007002a259c06c81af16a1002e1c48103001e0024070808102b2010c0788015001600b437c815f0242019a004c053003a00240174033807a00d46168016805f0204002c355000a010a007c005001d002e042803d00c1001600580050949002e053800a8003000406e402b80021fb2011c0010fdd007e0008076803700940054019806e002a00ac0bf1271003e26e8042801b00e4064400b81b2001e00680070016135c0cd40078016))) (q (ReplayFast.packedGroup 2 0x40738005009a00240648007132e03641bf80248013001402680090832007c04a80e90202265c1bf8015019a004a004c005009a01a400d8008800b021c007800b012a01d402e80c500b2014423e85ef15060014009800701b2011c022805b020e122a002c005003d002e1ba800b0019003e00780950016) (q (ReplayFast.packedGroup 1 0x39c0868087005601d427c8425174e040401a803b00be01441888057004e004c0198017151a004401080d700ca0f2c20f4007800a008c024805c800b) (ReplayFast.packedGroup 0 0x7c1058005004600040038095003e01242ad8003143a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18668 : (runProg 6 (evenMask 217) (s18668,get4 s18668 0) p18668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h60 h63 h64 h70 h78 h80 h87 h88 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u41 := (R (R (R (R Z6257 u16 16) u30 30) u80 80) u94 94)
  have u105 := (R (R (R (R Z6258 u16 16) u30 30) u80 80) u94 94)
  have u47 := (R (R (R (R Z6259 u16 16) u30 30) u80 80) u94 94)
  have u111 := (R (R (R (R Z6260 u16 16) u30 30) u80 80) u94 94)
  have u6 := (R (R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80) u94 94)
  have u24 := (R (R (R (R (R Z7334 u16 16) u30 30) u80 80) u88 88) u94 94)
  have u92 := (R (R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80) u94 94)
  have good : Claims4 f s18668 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5209,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u24 (R u23 Z1202 23) 24),(R u45 Z2310 45),Z3799⟩,⟨⟨(R u6 (R u1 Z200 1) 6),(R (R Z5508 u63 63) u127 127),(R u6 (R u1 Z200 1) 6),(R u6 (R u1 Z200 1) 6)⟩,(R (R u92 Z1462 92) u124 124),(R u113 Z2603 113),Z4295⟩,⟨⟨(R Z508 u78 78),Z5759,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1837,Z2965,(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z923,(R (R Z7307 u16 16) u80 80),Z923,Z923⟩,Z2062,Z3434,Z5045⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5258,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1284,(R u45 Z2335 45),Z3875⟩,⟨⟨Z331,Z5612,Z331,Z331⟩,(R u23 Z1574 23),(R u49 Z2688 49),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R u107 Z556 107),(R (R Z5822 u63 63) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1882,(R u107 Z3041 107),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨(R u24 Z995 24),(R (R Z7377 u16 16) u80 80),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2090,Z3560,(R Z5077 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5350,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1337 92),(R (R (R Z2459 u16 16) u47 47) u64 64),Z4100⟩,⟨⟨(R u24 (R u6 Z369 6) 24),Z5654,(R u24 (R u6 Z369 6) 24),(R u24 (R u6 Z369 6) 24)⟩,Z1625,(R u120 Z2773 120),Z4632⟩,⟨⟨(R u45 Z631 45),Z6788,(R u45 Z631 45),(R u45 Z631 45)⟩,Z1939,(R u109 Z3150 109),Z4921⟩,⟨⟨Z1077,(R (R Z7602 u30 30) u94 94),Z1077,Z1077⟩,(R u43 Z2212 43),Z3620,(R Z5127 u78 78)⟩⟩,⟨⟨⟨Z172,(R (R Z5402 u63 63) u127 127),Z172,Z172⟩,(R u92 Z1391 92),(R u113 Z2521 113),(R Z4184 u78 78)⟩,⟨⟨Z472,Z5687,Z472,Z472⟩,Z1775,(R u120 (R Z2889 u88 88) 120),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R (R Z7059 u16 16) u30 30) u80 80) u94 94),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R Z2018 u47 47),(R u128 (R (R Z3313 u124 124) u127 127) 128),Z4992⟩,⟨⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z7824,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,(R u43 Z2247 43),Z3719,(R Z5163 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5235,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u24 (R u23 Z1207 23) 24),(R u109 Z2316 109),Z3830⟩,⟨⟨(R u65 Z237 65),Z5590,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1466,(R u113 Z2614 113),(R (R Z4368 u63 63) u127 127)⟩,⟨⟨(R u43 Z516 43),Z5769,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1850,Z2989,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z932,(R (R Z7317 u16 16) u80 80),Z932,Z932⟩,(R u120 Z2078 120),Z3451,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5271,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1293,(R u45 Z2339 45),Z3881⟩,⟨⟨Z344,(R (R Z5624 u63 63) u127 127),Z344,Z344⟩,(R u23 Z1580 23),(R u113 Z2720 113),Z4558⟩,⟨⟨(R Z587 u16 16),(R (R Z5842 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1886,(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨(R u24 Z1002 24),(R (R Z7393 u16 16) u80 80),(R u24 Z1002 24),(R u24 Z1002 24)⟩,(R u120 Z2094 120),Z3574,(R (R (R Z5087 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5361,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1348 92),(R u113 Z2506 113),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5662 u63 63) u127 127),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,(R u49 (R u1 Z1688 1) 49),Z2778,(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u109 Z659 109),(R (R Z6849 u30 30) u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u6 Z1959 6),Z3163,Z4935⟩,⟨⟨Z1093,(R (R Z7699 u30 30) u94 94),Z1093,Z1093⟩,(R u43 Z2223 43),Z3654,(R Z5136 u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z5417 u63 63) u127 127),Z179,Z179⟩,Z1412,(R u49 Z2527 49),Z4191⟩,⟨⟨Z478,(R (R Z5701 u63 63) u127 127),Z478,Z478⟩,Z1781,(R u113 Z2928 113),Z4740⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7066 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2044 u111 111),Z3325,(R (R Z5001 u63 63) u127 127)⟩,⟨(R (R Z1146 u70 70) u94 94),(R u43 Z2251 43),Z3756,(R Z5178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5246 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1254,(R u109 Z2327 109),Z3861⟩,⟨⟨(R u6 Z262 6),Z5596,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1513 u94 94),Z2628,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨(R u43 Z530 43),Z5777,(R u43 Z530 43),(R u43 Z530 43)⟩,Z1859,(R Z2994 u124 124),Z4838⟩,⟨⟨(R u23 Z941 23),(R (R (R (R Z7344 u16 16) u30 30) u80 80) u94 94),(R u23 Z941 23),(R u23 Z941 23)⟩,Z2082,Z3460,(R Z5064 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5284 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1307,(R u109 Z2360 109),Z3984⟩,⟨⟨(R Z350 u87 87),(R (R Z5637 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,(R u23 Z1589 23),Z2734,Z4572⟩,⟨⟨(R u92 Z599 92),(R (R Z5862 u63 63) u127 127),(R u92 Z599 92),(R u92 Z599 92)⟩,Z1890,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4908 u78 78)⟩,⟨⟨(R u92 Z1029 92),(R (R Z7457 u30 30) u94 94),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R Z2176 u41 41),Z3591,(R (R (R Z5101 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z141,Z5371,Z141,Z141⟩,Z1360,(R u113 Z2511 113),(R Z4137 u78 78)⟩,⟨⟨(R u1 Z414 1),Z5667,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u113 (R u65 Z1723 65) 113),(R u120 Z2819 120),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R Z665 u78 78),Z6856,(R Z665 u78 78),(R Z665 u78 78)⟩,Z1990,(R (R Z3182 u30 30) u64 64),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u24 Z1099 24),(R (R Z7779 u30 30) u94 94),(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R u107 Z2229 107),Z3680,(R Z5141 u78 78)⟩⟩,⟨⟨⟨Z185,Z5448,Z185,Z185⟩,(R u92 Z1444 92),(R u113 Z2553 113),Z4232⟩,⟨⟨Z488,(R (R Z5724 u63 63) u127 127),Z488,Z488⟩,Z1807,(R u60 Z2947 60),(R Z4757 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z7179 u16 16) u30 30) u80 80) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2049,Z3351,Z5016⟩,⟨(R u24 (R u23 Z1151 23) 24),(R u107 Z2272 107),Z3761,(R (R (R Z5192 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5252,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1275,(R u45 Z2331 45),Z3866⟩,⟨⟨Z309,Z5608,Z309,Z309⟩,(R Z1517 u94 94),(R Z2651 u56 56),Z4474⟩,⟨⟨(R u107 Z547 107),(R (R Z5795 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1873,Z2999,Z4857⟩,⟨⟨(R Z985 u87 87),(R (R (R (R Z7365 u16 16) u30 30) u80 80) u94 94),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2086,Z3465,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5306 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1328 u28 28) u30 30),Z2435,(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R u24 (R u6 Z356 6) 24),Z5645,(R u24 (R u6 Z356 6) 24),(R u24 (R u6 Z356 6) 24)⟩,Z1610,(R u120 Z2763 120),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z618,(R (R (R (R Z6770 u16 16) u30 30) u80 80) u94 94),Z618,Z618⟩,(R u109 Z1924 109),(R u45 Z3125 45),(R Z4915 u78 78)⟩,⟨⟨Z1042,(R (R Z7532 u30 30) u94 94),Z1042,Z1042⟩,(R Z2203 u105 105),Z3615,(R Z5121 u78 78)⟩⟩,⟨⟨⟨Z159,Z5380,Z159,Z159⟩,(R Z1384 u28 28),(R u113 Z2515 113),(R Z4152 u78 78)⟩,⟨⟨Z460,(R (R Z5679 u63 63) u127 127),Z460,Z460⟩,Z1768,(R u128 (R u120 Z2874 120) 128),(R (R Z4705 u63 63) u127 127)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z6863,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R Z1994 u70 70),(R Z3209 u94 94),Z4985⟩,⟨⟨(R u24 Z1108 24),Z7797,(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R u43 Z2243 43),Z3708,(R Z5151 u78 78)⟩⟩,⟨⟨⟨Z189,(R (R Z5480 u63 63) u127 127),Z189,Z189⟩,(R u92 Z1451 92),(R u113 Z2557 113),Z4274⟩,⟨⟨Z500,(R (R Z5746 u63 63) u127 127),Z500,Z500⟩,(R u107 Z1827 107),(R u60 Z2958 60),Z4772⟩,⟨⟨Z894,(R (R Z7261 u30 30) u94 94),Z894,Z894⟩,Z2054,Z3417,(R (R Z5028 u63 63) u127 127)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R u45 Z2299 45),Z3765,Z5198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5210,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u24 (R u23 Z1203 23) 24),(R u45 Z2311 45),Z3810⟩,⟨⟨(R u1 Z213 1),Z5587,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R u92 Z1463 92) u124 124),(R u113 Z2604 113),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R Z510 u78 78),(R (R Z5760 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1841,Z2978,Z4794⟩,⟨⟨Z926,(R (R (R (R Z7311 u16 16) u30 30) u80 80) u94 94),Z926,Z926⟩,Z2064,Z3436,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5267 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1286,(R u45 Z2336 45),Z3876⟩,⟨⟨Z333,Z5615,Z333,Z333⟩,Z1575,(R u113 Z2712 113),(R (R Z4550 u63 63) u127 127)⟩,⟨⟨(R u107 Z557 107),(R (R Z5827 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1883,(R u107 Z3045 107),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R u24 Z996 24),(R (R Z7381 u16 16) u80 80),(R u24 Z996 24),(R u24 Z996 24)⟩,(R u120 Z2091 120),Z3561,(R Z5078 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5351 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1342,(R (R (R Z2460 u16 16) u47 47) u64 64),Z4116⟩,⟨⟨(R u24 Z372 24),Z5655,(R u24 Z372 24),(R u24 Z372 24)⟩,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R u120 Z2774 120),Z4644⟩,⟨⟨(R u45 Z633 45),(R (R Z6797 u30 30) u94 94),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1943,(R u109 Z3151 109),Z4925⟩,⟨⟨(R Z1089 u87 87),Z7610,(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u43 Z2213 43),Z3633,(R Z5128 u78 78)⟩⟩,⟨⟨⟨Z173,(R (R Z5407 u63 63) u127 127),Z173,Z173⟩,(R u92 Z1393 92),(R u49 Z2523 49),(R (R (R Z4186 u63 63) u78 78) u127 127)⟩,⟨⟨Z474,Z5696,Z474,Z474⟩,Z1778,(R u49 Z2902 49),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z7060 u16 16) u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z2021 u47 47),Z3317,Z4993⟩,⟨(R (R Z1143 u88 88) u94 94),(R u60 (R u43 Z2248 43) 60),Z3733,(R (R (R Z5164 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5238,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u24 (R u23 Z1209 23) 24),(R u109 Z2317 109),Z3858⟩,⟨⟨(R u65 Z239 65),Z5591,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1477,(R u113 Z2616 113),Z4421⟩,⟨⟨(R u43 Z519 43),Z5772,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1853,Z2991,Z4833⟩,⟨⟨Z933,(R (R (R (R Z7323 u16 16) u30 30) u80 80) u94 94),Z933,Z933⟩,Z2079,Z3452,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5272,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1304,(R u109 Z2356 109),(R (R Z3970 u63 63) u127 127)⟩,⟨⟨(R Z347 u87 87),Z5630,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u23 Z1583 23),(R u113 Z2725 113),Z4560⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5852 u63 63) u127 127),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,Z1887,(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨(R u24 Z1008 24),Z7406,(R u24 Z1008 24),(R u24 Z1008 24)⟩,(R u120 Z2095 120),Z3575,(R Z5089 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5362 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1349 92),(R u113 Z2508 113),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z5663,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,(R u49 (R u1 Z1697 1) 49),Z2780,(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u109 Z660 109),(R (R Z6850 u30 30) u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1964,(R Z3179 u64 64),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R Z1094 u87 87),(R (R Z7771 u30 30) u94 94),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u43 Z2224 43),Z3656,(R (R (R Z5137 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z180,Z5431,Z180,Z180⟩,(R u92 Z1440 92),(R u49 Z2532 49),Z4216⟩,⟨⟨Z480,(R (R Z5707 u63 63) u127 127),Z480,Z480⟩,Z1782,(R u113 Z2937 113),Z4749⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7098 u30 30) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R Z2046 u111 111),Z3326,Z5002⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R u60 (R u43 Z2252 43) 60),Z3758,(R Z5181 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5248,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1255,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3862⟩,⟨⟨(R u6 Z267 6),(R (R Z5597 u63 63) u127 127),(R u6 Z267 6),(R u6 Z267 6)⟩,(R Z1514 u94 94),(R u60 Z2636 60),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u43 Z531 43),(R (R Z5778 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1861,(R Z2995 u124 124),Z4843⟩,⟨⟨Z971,(R (R (R (R Z7362 u16 16) u30 30) u80 80) u94 94),Z971,Z971⟩,(R u120 Z2083 120),Z3462,(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5291 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1315,(R u109 Z2361 109),Z4010⟩,⟨⟨(R Z351 u87 87),Z5638,(R Z351 u87 87),(R Z351 u87 87)⟩,Z1599,Z2742,Z4582⟩,⟨⟨(R u92 Z605 92),(R (R Z5868 u63 63) u127 127),(R u92 Z605 92),(R u92 Z605 92)⟩,(R u45 Z1892 45),Z3105,(R Z4909 u78 78)⟩,⟨⟨(R u92 Z1030 92),Z7468,(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R Z2177 u41 41),Z3593,(R Z5115 u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z5372 u63 63) u127 127),Z146,Z146⟩,(R Z1381 u28 28),(R u113 Z2512 113),(R Z4138 u78 78)⟩,⟨⟨(R u65 Z440 65),Z5670,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1731,(R (R Z2839 u87 87) u127 127),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6857,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R Z1991 u70 70),(R (R Z3184 u30 30) u64 64),Z4958⟩,⟨⟨(R u6 Z1101 6),(R (R Z7782 u30 30) u94 94),(R u6 Z1101 6),(R u6 Z1101 6)⟩,(R u107 Z2230 107),Z3682,(R Z5143 u78 78)⟩⟩,⟨⟨⟨Z186,(R (R Z5453 u63 63) u127 127),Z186,Z186⟩,(R u92 Z1445 92),(R u113 Z2554 113),Z4246⟩,⟨⟨Z489,(R (R Z5731 u63 63) u127 127),Z489,Z489⟩,(R u107 Z1815 107),(R u60 Z2949 60),(R Z4766 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7186 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2050,Z3352,(R (R Z5020 u63 63) u127 127)⟩,⟨(R u24 (R u23 Z1152 23) 24),(R u107 Z2273 107),Z3762,Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5253,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1278,(R u45 Z2332 45),Z3868⟩,⟨⟨(R u23 Z310 23),Z5609,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1518,(R u120 Z2673 120),Z4492⟩,⟨⟨(R u107 Z548 107),(R (R Z5806 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1876,(R u60 (R u43 Z3002 43) 60),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R Z988 u87 87),(R (R (R (R Z7366 u16 16) u30 30) u80 80) u94 94),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u120 Z2087 120),Z3467,(R (R (R Z5072 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5312 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1333 u28 28) u30 30),(R (R Z2456 u47 47) u64 64),Z4060⟩,⟨⟨(R u24 Z359 24),(R (R Z5646 u63 63) u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,(R (R Z1620 u87 87) u127 127),(R u120 Z2764 120),Z4592⟩,⟨⟨(R u45 Z622 45),(R (R Z6774 u16 16) u80 80),(R u45 Z622 45),(R u45 Z622 45)⟩,(R u109 Z1925 109),(R u109 Z3137 109),(R Z4916 u78 78)⟩,⟨⟨(R u23 Z1044 23),(R (R Z7534 u30 30) u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R Z2204 u105 105),Z3616,(R Z5122 u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5381 u63 63) u127 127),Z160,Z160⟩,(R Z1385 u28 28),(R u113 Z2516 113),(R Z4160 u78 78)⟩,⟨⟨Z466,Z5681,Z466,Z466⟩,Z1771,(R u128 (R u120 Z2877 120) 128),(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z6864,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R Z1995 u70 70),(R u128 (R u120 Z3304 120) 128),Z4986⟩,⟨⟨(R u24 (R u6 Z1111 6) 24),Z7798,(R u24 (R u6 Z1111 6) 24),(R u24 (R u6 Z1111 6) 24)⟩,(R u43 Z2244 43),Z3710,(R Z5152 u78 78)⟩⟩,⟨⟨⟨Z190,(R (R Z5487 u63 63) u127 127),Z190,Z190⟩,(R u92 Z1453 92),(R u113 Z2558 113),Z4284⟩,⟨⟨Z501,(R (R Z5752 u63 63) u127 127),Z501,Z501⟩,(R u107 Z1828 107),(R u60 Z2959 60),Z4773⟩,⟨⟨Z906,(R (R Z7263 u30 30) u94 94),Z906,Z906⟩,Z2056,Z3418,(R (R Z5035 u63 63) u127 127)⟩,⟨(R u24 (R u23 Z1157 23) 24),(R u45 Z2300 45),Z3773,Z5203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5214,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u24 (R u23 Z1204 23) 24),(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3817⟩,⟨⟨(R u65 Z232 65),Z5588,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R u92 Z1464 92) u124 124),(R u113 Z2605 113),Z4348⟩,⟨⟨(R Z511 u78 78),Z5762,(R Z511 u78 78),(R Z511 u78 78)⟩,Z1847,Z2979,(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z930,(R (R Z7312 u16 16) u80 80),Z930,Z930⟩,Z2067,Z3437,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z5269,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1290,(R u45 Z2337 45),Z3878⟩,⟨⟨Z335,(R (R Z5616 u63 63) u127 127),Z335,Z335⟩,(R u23 Z1577 23),(R u113 Z2713 113),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z565,(R (R Z5831 u63 63) u127 127),Z565,Z565⟩,Z1884,(R (R Z3047 u124 124) u127 127),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z999,(R (R Z7386 u16 16) u80 80),Z999,Z999⟩,(R u120 Z2092 120),Z3564,(R Z5083 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5353,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1343,(R (R Z2483 u80 80) u111 111),(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z5657,(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,(R u128 (R u92 Z1658 92) 128),(R u120 Z2775 120),(R (R Z4645 u63 63) u127 127)⟩,⟨⟨(R u45 Z634 45),Z6801,(R u45 Z634 45),(R u45 Z634 45)⟩,(R u6 Z1953 6),(R Z3153 u127 127),Z4927⟩,⟨⟨(R Z1090 u87 87),Z7630,(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u43 Z2214 43),Z3649,(R Z5132 u78 78)⟩⟩,⟨⟨⟨Z176,Z5410,Z176,Z176⟩,(R u92 Z1394 92),(R u49 Z2524 49),(R (R (R Z4188 u63 63) u78 78) u127 127)⟩,⟨⟨Z475,(R (R Z5697 u63 63) u127 127),Z475,Z475⟩,Z1779,(R u113 Z2921 113),Z4736⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7062 u16 16) u80 80),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R Z2022 u47 47),Z3319,Z4996⟩,⟨(R (R Z1144 u70 70) u88 88),(R u43 Z2249 43),Z3735,(R (R (R Z5171 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5241,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u24 Z1218 24),(R u109 Z2325 109),Z3859⟩,⟨⟨(R u6 Z256 6),Z5592,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1489 u30 30),(R u113 Z2617 113),Z4423⟩,⟨⟨(R u43 Z521 43),(R (R Z5773 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1856,Z2992,Z4836⟩,⟨⟨Z934,(R (R Z7328 u16 16) u80 80),Z934,Z934⟩,Z2080,Z3454,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5275,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1305,(R u109 Z2357 109),Z3976⟩,⟨⟨Z348,(R (R Z5631 u63 63) u127 127),Z348,Z348⟩,Z1584,(R u113 Z2726 113),Z4562⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5855,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,Z1888,(R u60 (R Z3076 u28 28) 60),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u92 Z1017 92),(R (R Z7414 u30 30) u94 94),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z2097,Z3578,(R Z5091 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5363,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1353,(R u113 Z2509 113),(R Z4124 u78 78)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5664,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,(R u113 (R u65 Z1714 65) 113),Z2785,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u109 Z663 109),(R (R Z6851 u30 30) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1975,(R (R Z3180 u30 30) u64 64),Z4947⟩,⟨⟨Z1095,(R (R Z7776 u30 30) u94 94),Z1095,Z1095⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3660,(R Z5138 u78 78)⟩⟩,⟨⟨⟨Z181,Z5435,Z181,Z181⟩,(R u92 Z1441 92),(R u113 Z2551 113),Z4221⟩,⟨⟨Z483,Z5712,Z483,Z483⟩,Z1784,(R Z2942 u105 105),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7139 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z2047 u111 111),Z3328,Z5003⟩,⟨(R u24 (R u23 Z1149 23) 24),(R u107 Z2269 107),Z3759,(R (R (R Z5182 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5249,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1266,Z2329,Z3863⟩,⟨⟨Z300,Z5600,Z300,Z300⟩,(R Z1515 u94 94),(R u60 Z2642 60),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u107 Z542 107),(R (R Z5782 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1862,(R Z2996 u124 124),Z4847⟩,⟨⟨(R Z983 u87 87),(R (R (R (R Z7363 u16 16) u30 30) u80 80) u94 94),(R Z983 u87 87),(R Z983 u87 87)⟩,Z2084,Z3463,(R Z5066 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5301,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1316,(R u109 Z2363 109),Z4012⟩,⟨⟨(R Z352 u87 87),Z5641,(R Z352 u87 87),(R Z352 u87 87)⟩,Z1601,(R Z2756 u56 56),Z4584⟩,⟨⟨(R u92 Z611 92),(R (R Z6732 u16 16) u80 80),(R u92 Z611 92),(R u92 Z611 92)⟩,(R u45 Z1898 45),(R u45 Z3113 45),(R Z4910 u78 78)⟩,⟨⟨Z1031,Z7474,Z1031,Z1031⟩,(R Z2178 u41 41),Z3596,(R Z5118 u78 78)⟩⟩,⟨⟨⟨Z152,Z5375,Z152,Z152⟩,(R Z1382 u28 28),(R u113 Z2513 113),(R Z4139 u78 78)⟩,⟨⟨(R Z455 u105 105),(R (R Z5671 u63 63) u127 127),(R Z455 u105 105),(R Z455 u105 105)⟩,Z1742,(R u128 (R u120 Z2868 120) 128),(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z724,Z6858,Z724,Z724⟩,(R Z1992 u70 70),(R u128 Z3195 128),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u6 Z1105 6),(R (R Z7785 u30 30) u94 94),(R u6 Z1105 6),(R u6 Z1105 6)⟩,(R u107 Z2239 107),Z3683,(R (R (R Z5147 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z187,(R (R Z5463 u63 63) u127 127),Z187,Z187⟩,(R u92 Z1447 92),(R u113 Z2555 113),Z4248⟩,⟨⟨Z495,(R (R Z5737 u63 63) u127 127),Z495,Z495⟩,(R u107 Z1818 107),(R u60 Z2950 60),(R (R (R Z4767 u63 63) u78 78) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7193 u30 30) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2051,Z3357,Z5023⟩,⟨(R u24 (R u23 Z1153 23) 24),(R u107 Z2275 107),Z3763,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5256,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1281,(R u45 Z2333 45),Z3873⟩,⟨⟨(R u23 Z320 23),Z5610,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1572,(R Z2678 u124 124),Z4508⟩,⟨⟨(R u107 Z551 107),(R (R Z5810 u63 63) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1879,(R u60 (R u43 Z3007 43) 60),Z4860⟩,⟨⟨Z989,(R (R (R (R Z7367 u16 16) u30 30) u80 80) u94 94),Z989,Z989⟩,Z2088,Z3489,(R Z5075 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5326 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1335 92),(R (R Z2457 u16 16) u47 47),Z4076⟩,⟨⟨(R u24 Z363 24),(R (R Z5652 u63 63) u127 127),(R u24 Z363 24),(R u24 Z363 24)⟩,(R (R Z1622 u87 87) u127 127),Z2769,(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u45 Z627 45),Z6779,(R u45 Z627 45),(R u45 Z627 45)⟩,(R u109 Z1930 109),(R u109 Z3139 109),(R Z4919 u78 78)⟩,⟨⟨(R u23 Z1056 23),Z7547,(R u23 Z1056 23),(R u23 Z1056 23)⟩,(R Z2205 u105 105),Z3618,(R Z5125 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5389 u63 63) u127 127),Z161,Z161⟩,(R u92 Z1387 92),(R u113 Z2517 113),(R Z4168 u78 78)⟩,⟨⟨Z470,Z5685,Z470,Z470⟩,Z1772,(R u128 (R u120 Z2880 120) 128),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z7054 u16 16) u80 80),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1996,(R u128 (R u120 Z3305 120) 128),Z4989⟩,⟨⟨(R u6 Z1114 6),Z7803,(R u6 Z1114 6),(R u6 Z1114 6)⟩,(R u60 (R u43 Z2245 43) 60),Z3713,(R (R (R Z5156 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z191,(R (R Z5498 u63 63) u127 127),Z191,Z191⟩,(R u92 Z1456 92),(R u49 Z2576 49),Z4292⟩,⟨⟨Z505,Z5754,Z505,Z505⟩,(R u107 Z1830 107),(R u60 Z2961 60),Z4774⟩,⟨⟨Z920,(R (R (R (R Z7298 u16 16) u30 30) u80 80) u94 94),Z920,Z920⟩,Z2058,Z3432,(R (R Z5041 u63 63) u127 127)⟩,⟨(R u24 (R u23 Z1158 23) 24),(R u45 Z2301 45),Z3793,Z5206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5221 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u24 (R u23 Z1206 23) 24),(R u109 Z2315 109),Z3823⟩,⟨⟨(R u65 Z233 65),Z5589,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R u92 Z1465 92) u124 124),(R u113 Z2613 113),(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z512,(R (R Z5767 u63 63) u127 127),Z512,Z512⟩,Z1849,Z2982,Z4800⟩,⟨⟨Z931,(R (R Z7315 u16 16) u80 80),Z931,Z931⟩,Z2077,Z3439,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z5270,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1292,(R u45 Z2338 45),Z3879⟩,⟨⟨Z341,Z5623,Z341,Z341⟩,Z1578,(R u113 Z2714 113),Z4554⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5837 u63 63) u127 127),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1885,(R (R u60 Z3073 60) u64 64),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u24 Z1001 24),(R (R Z7390 u16 16) u80 80),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2093,Z3572,(R Z5086 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5357,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1347 92),(R u49 Z2505 49),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z5661,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,Z1678,(R u120 Z2776 120),(R (R Z4646 u63 63) u127 127)⟩,⟨⟨(R u109 Z657 109),(R (R Z6848 u30 30) u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1955,Z3158,Z4929⟩,⟨⟨(R Z1091 u87 87),(R (R Z7697 u30 30) u94 94),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u43 Z2222 43),Z3652,(R Z5133 u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z5411 u63 63) u127 127),Z178,Z178⟩,(R u92 Z1395 92),(R u49 Z2525 49),Z4189⟩,⟨⟨Z477,Z5700,Z477,Z477⟩,Z1780,(R u113 Z2924 113),Z4739⟩,⟨⟨(R Z776 u111 111),(R (R Z7065 u16 16) u80 80),(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z2043 u111 111),Z3323,Z5000⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R u60 (R u43 Z2250 43) 60),Z3739,(R (R (R Z5177 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5245,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u24 Z1227 24) u56 56),(R u109 Z2326 109),Z3860⟩,⟨⟨(R u6 Z261 6),Z5593,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1490 u30 30),Z2626,Z4430⟩,⟨⟨(R u43 Z522 43),Z5774,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1858,(R Z2993 u124 124),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z936,(R (R Z7329 u16 16) u80 80),Z936,Z936⟩,(R u120 Z2081 120),Z3456,(R Z5063 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5276 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1306,(R u109 Z2358 109),(R Z3980 u78 78)⟩,⟨⟨(R Z349 u87 87),Z5636,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1586 23),Z2731,Z4568⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5856 u63 63) u127 127),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,Z1889,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z4905 u78 78)⟩,⟨⟨Z1018,(R (R Z7453 u30 30) u94 94),Z1018,Z1018⟩,Z2155,Z3589,(R Z5093 u78 78)⟩⟩,⟨⟨⟨Z139,Z5368,Z139,Z139⟩,(R Z1358 u94 94),(R u113 Z2510 113),(R Z4128 u78 78)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z5666,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,(R u113 (R u65 Z1720 65) 113),(R u120 Z2816 120),Z4688⟩,⟨⟨(R u109 Z664 109),(R (R Z6853 u30 30) u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1986,(R (R Z3181 u30 30) u64 64),Z4950⟩,⟨⟨(R u24 (R u6 Z1098 6) 24),(R (R Z7777 u30 30) u94 94),(R u24 (R u6 Z1098 6) 24),(R u24 (R u6 Z1098 6) 24)⟩,(R u107 Z2228 107),Z3672,(R Z5139 u78 78)⟩⟩,⟨⟨⟨Z184,(R (R Z5442 u63 63) u127 127),Z184,Z184⟩,(R u92 Z1442 92),(R u113 Z2552 113),Z4224⟩,⟨⟨Z484,(R (R Z5716 u63 63) u127 127),Z484,Z484⟩,(R u43 Z1789 43),Z2946,(R Z4755 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7142 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2048 u111 111),Z3339,(R (R Z5011 u63 63) u127 127)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R u107 Z2270 107),Z3760,(R (R (R Z5186 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5250,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1267,(R u45 Z2330 45),Z3864⟩,⟨⟨(R u23 Z308 23),(R (R Z5607 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,(R Z1516 u94 94),(R u60 Z2648 60),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R u107 Z545 107),(R (R Z5788 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1870,(R Z2998 u124 124),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R Z984 u87 87),(R (R (R (R Z7364 u16 16) u30 30) u80 80) u94 94),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u120 Z2085 120),Z3464,(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5302 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1317,(R Z2381 u78 78),Z4032⟩,⟨⟨Z353,(R (R Z5642 u63 63) u127 127),Z353,Z353⟩,Z1604,(R Z2757 u56 56),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨(R Z613 u80 80),(R (R Z6764 u16 16) u80 80),(R Z613 u80 80),(R Z613 u80 80)⟩,(R u109 Z1918 109),(R u45 Z3115 45),(R Z4913 u78 78)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7531 u30 30) u94 94),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z2202 u105 105),Z3614,(R Z5119 u78 78)⟩⟩,⟨⟨⟨Z158,Z5377,Z158,Z158⟩,(R Z1383 u28 28),(R u113 Z2514 113),(R Z4144 u78 78)⟩,⟨⟨Z459,Z5678,Z459,Z459⟩,Z1754,(R u128 (R u120 Z2871 120) 128),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z6861,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R Z1993 u70 70),(R u128 Z3198 128),Z4979⟩,⟨⟨(R u24 (R u6 Z1107 6) 24),(R (R Z7788 u30 30) u94 94),(R u24 (R u6 Z1107 6) 24),(R u24 (R u6 Z1107 6) 24)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3684,(R Z5149 u78 78)⟩⟩,⟨⟨⟨Z188,(R (R Z5472 u63 63) u127 127),Z188,Z188⟩,(R u92 Z1450 92),(R u113 Z2556 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨Z499,(R (R Z5742 u63 63) u127 127),Z499,Z499⟩,(R u107 Z1819 107),(R u60 Z2957 60),Z4771⟩,⟨⟨Z883,(R (R Z7257 u30 30) u94 94),Z883,Z883⟩,Z2053,Z3412,Z5024⟩,⟨(R u24 (R u23 Z1155 23) 24),(R u107 Z2277 107),Z3764,Z5197⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z5257 u63 63) u127 127),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1283,(R u45 Z2334 45),Z3874⟩,⟨⟨Z328,Z5611,Z328,Z328⟩,Z1573,(R u49 Z2682 49),(R (R Z4510 u63 63) u127 127)⟩,⟨⟨(R u107 Z554 107),(R (R Z5816 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1881,(R u60 (R u43 Z3009 43) 60),Z4861⟩,⟨⟨(R u24 Z990 24),(R (R (R (R Z7368 u16 16) u30 30) u80 80) u94 94),(R u24 Z990 24),(R u24 Z990 24)⟩,(R u120 Z2089 120),Z3546,(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5342,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u92 Z1336 92),(R (R (R Z2458 u16 16) u47 47) u64 64),Z4092⟩,⟨⟨(R u24 (R u6 Z365 6) 24),Z5653,(R u24 (R u6 Z365 6) 24),(R u24 (R u6 Z365 6) 24)⟩,(R (R Z1623 u87 87) u127 127),(R u120 Z2772 120),Z4628⟩,⟨⟨(R u45 Z628 45),Z6786,(R u45 Z628 45),(R u45 Z628 45)⟩,(R u109 Z1931 109),(R u109 Z3141 109),(R (R (R Z4920 u63 63) u78 78) u127 127)⟩,⟨⟨(R u23 Z1057 23),(R (R Z7601 u30 30) u94 94),(R u23 Z1057 23),(R u23 Z1057 23)⟩,(R Z2206 u105 105),Z3619,(R (R (R Z5126 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R Z5396 u63 63) u127 127),Z164,Z164⟩,(R u92 Z1388 92),(R u113 Z2518 113),(R Z4172 u78 78)⟩,⟨⟨Z471,(R (R Z5686 u63 63) u127 127),Z471,Z471⟩,Z1774,(R u128 (R u120 Z2883 120) 128),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z7055 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,(R Z2017 u47 47),(R u128 (R u120 Z3310 120) 128),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z1128,Z7815,Z1128,Z1128⟩,(R u43 Z2246 43),Z3716,(R Z5160 u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5502 u63 63) u127 127),Z194,Z194⟩,(R (R u92 Z1461 92) u124 124),(R u49 Z2579 49),Z4293⟩,⟨⟨(R Z506 u78 78),Z5756,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1833,(R u60 Z2962 60),Z4782⟩,⟨⟨Z921,(R (R Z7302 u16 16) u80 80),Z921,Z921⟩,Z2060,Z3433,Z5042⟩,⟨(R u23 Z1161 23),(R u45 Z2309 45),Z3794,(R (R Z5207 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18668 ok18668)
