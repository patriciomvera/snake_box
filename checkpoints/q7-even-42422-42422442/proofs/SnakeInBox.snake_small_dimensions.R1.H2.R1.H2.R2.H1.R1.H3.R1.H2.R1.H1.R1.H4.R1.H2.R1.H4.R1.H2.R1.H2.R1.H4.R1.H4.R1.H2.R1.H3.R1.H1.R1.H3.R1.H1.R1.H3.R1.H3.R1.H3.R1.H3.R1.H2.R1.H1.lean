import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s37420 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 1044936280029069354) (lf 57349)) (node (lf 1302559) (lf 756683905725431824) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 9371954901322555981888) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1062952875548573708) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3244397) (lf 103366442500146) (lf 79791760605869320014209030)) (node (lf 128105521160357) (lf 9371720692151699734552) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 1004393987374891044) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 1153018271562596372) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593089371192508422) (lf 94568939094044) (lf 1153049060707205182) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 918844280247222300) (lf 16040468623) (lf 16040468623)) (node (lf 53331750363153) (lf 8559919828922833928200) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852564565) (lf 129754184122416) (lf 7852564565) (lf 7852564565))) (node (node (lf 46731190509587) (lf 900825489529700416) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565532782744) (lf 1008898681950601256) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973385241) (lf 6493920523659648335884) (lf 5973385241) (lf 5973385241)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 8707800044979138199594) (lf 7158066364012550996100)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 9371900865823608832078) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 12349194254) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261243017) (lf 3449251) (lf 1153035865762168882) (lf 110512261243017)) (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 122608164405296) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 140750106034196) (lf 7315497005) (lf 7315497005))) (node (node (lf 13892706439) (lf 123151745048604) (lf 1153055660595642472) (lf 13892706439)) (node (lf 1071961176328683662) (lf 756691602306826270) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1008921229322158224) (lf 127552476479496) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 15570763880) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 954873085252239432) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1008900880973856812) (lf 532543) (lf 532543)) (node (lf 1007709) (lf 127552744914956) (lf 1007709) (lf 1007709)) (node (lf 3211535) (lf 1044938478649671716) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 1062950678941237296) (lf 10000375941)) (node (lf 1026913085091496068) (lf 9371900831738748370960) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485877828) (lf 116011094343692) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 882808890587643918) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624270987) (lf 89619861569552) (lf 1071971072872398928) (lf 13624270987)) (node (lf 130304007577771) (lf 1008893184392282140) (lf 130304007577771) (lf 130304007577771)) (node (lf 100948774286038799349235726) (lf 122609506648144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 114360215797796) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750796) (lf 954870333990141982) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879653521) (lf 918821190502875166) (lf 11879653521) (lf 11879653521)) (node (lf 119311307415701) (lf 846773496096096264) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985325) (lf 17181425726) (lf 17248985325) (lf 17248985325))) (node (node (lf 10330573011789929414664) (lf 1144030866671910996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 927847081589604404) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056347) (lf 828755799320117260) (lf 2056347) (lf 2056347)) (node (lf 3391773) (lf 846773498109362214) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208302727) (lf 3359067) (lf 9002866888664269963312) (lf 11208302727)) (node (lf 57727649128485) (lf 7379409281792660979736) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 14161362986) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 17181081620) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 864774695634100248) (lf 1062957276816310340) (lf 112709673787531)) (node (lf 130304812884109) (lf 954857684640038940) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 1098994320709419076) (lf 53331750412365) (lf 53331750412365)) (node (lf 1657385143260479568) (lf 96768432144426) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 936845489248256140) (lf 105557411659811) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 133052920774802) (lf 8265060166213724373022) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777863) (lf 8560172030501967134728) (lf 1777863) (lf 1777863)) (node (lf 141304358887615) (lf 17181868148) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 972878684850651272) (lf 864770297587531792) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1153027620231151792) (lf 1144030862041055284) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1843297) (lf 846774595876175884) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 1153049059096592422) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 882808892466692138) (lf 1204357)) (node (lf 10551960982613777367054) (lf 9371702673355143708688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 9371864833728054919240) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1153025967607234572) (lf 1892547) (lf 1892547))) (node (node (lf 110510650499207) (lf 3441009) (lf 1062950679075455026) (lf 110510650499207)) (node (lf 128104984289417) (lf 927825091356950552) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388872717) (lf 122607895871524) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 882806691967041556) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431691) (lf 105557411520540) (lf 8560226106682844512324) (lf 113809185431691)) (node (lf 12819193999) (lf 1144024264971190300) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573325) (lf 846754804398145544) (lf 123709085573325) (lf 123709085573325)) (node (lf 16443662549) (lf 12349489202) (lf 16443662549) (lf 16443662549))) (node (node (lf 46732801155093) (lf 918841539252813888) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565532782744) (lf 8265006128515753967656) (lf 105565532782744) (lf 105565532782744)) (node (lf 729161) (lf 9002677717688710758412) (lf 729161) (lf 729161)) (node (lf 3514795) (lf 1153018272636338212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 1153055656434892842) (lf 2483101701)) (node (lf 1466531) (lf 8265006115321614434320) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 14966390792) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 846766899428884494) (lf 7852564549) (lf 7852564549))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 104466222612542) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 7822347312344609701912) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1044957720908464176) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 8560226080294565445652) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 139646432731164) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 8264898036627138740254) (lf 35737416605713) (lf 35737416605713)) (node (lf 679955) (lf 6493992579054663139336) (lf 679955) (lf 679955)) (node (lf 1007723) (lf 2097336) (lf 1007723) (lf 1007723))) (node (node (lf 204823) (lf 954875284275494988) (lf 204823) (lf 204823)) (node (lf 8523358271) (lf 7600923344060025405484) (lf 8523358271) (lf 8523358271)) (node (lf 1007691) (lf 6272631652368769122316) (lf 1007691) (lf 1007691)) (node (lf 3440913) (lf 140750106165284) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 855787295105073200) (lf 13221666949)) (node (lf 11342766215) (lf 774702701744455704) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485861384) (lf 140751649472524) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 8560226076996030562318) (lf 7449927719) (lf 7449927719))) (node (node (lf 15944059559947) (lf 878307490117713936) (lf 1099005864776204392) (lf 15944059559947)) (node (lf 103915460059277) (lf 864783491727163420) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405666967751) (lf 129756533555308) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718415) (lf 134151425392676) (lf 17114718415) (lf 17114718415))) (node (node (lf 97316511015053) (lf 92369915904040) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751766673) (lf 1144001175226843166) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 1153018270757289992) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140754267570412) (lf 17181474884) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1261056275853246472) (lf 5829855753602429288464) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 21475369008) (lf 918844280247222324) (lf 21475369008) (lf 21475369008)) (node (lf 6510321693) (lf 9002776796880513089548) (lf 6510321693) (lf 6510321693)) (node (lf 3522845) (lf 103366442401830) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 8560226095687728234544) (lf 13355835527)) (node (lf 101716168335525) (lf 9371657641756916432920) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 14966718512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860201) (lf 1153011674492731412) (lf 860201) (lf 860201))) (node (node (lf 112711552868493) (lf 900827138058944536) (lf 1062963873886077008) (lf 112711552868493)) (node (lf 8707709976289488486540) (lf 109955995041820) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 140753059438696) (lf 5436465225) (lf 5436465225)) (node (lf 1990771) (lf 107763548586026) (lf 1990771) (lf 1990771))) (node (node (lf 3422724115) (lf 109964249595956) (lf 3422724115) (lf 3422724115)) (node (lf 64324987297813) (lf 9371873817837565493278) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 1153049057083326472) (lf 2023635) (lf 2023635)) (node (lf 9445881521099197104318) (lf 7674593222366639472676) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 237595) (lf 954842291477118992) (lf 237595) (lf 237595)) (node (lf 581699) (lf 7822320312737077985344) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 855785093665898508) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162411) (lf 7010555475006696325162) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 1071960076816597034) (lf 1204359)) (node (lf 999886538786652302) (lf 9371720687753653223440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 9003074034455920082956) (lf 1925283) (lf 1925283))) (node (node (lf 84122371432581) (lf 3359091) (lf 936852088532107314) (lf 84122371432581)) (node (lf 8560081976655523119240) (lf 7379562404179991855128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344237589254090412032012) (lf 1004417077119418404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943819) (lf 140749837598740) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671497359) (lf 109962102112284) (lf 8781695128555888640080) (lf 10671497359)) (node (lf 16040583335) (lf 1144026463994478620) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573265) (lf 90169080578056) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783975) (lf 127555295051826) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 954870336271843392) (lf 117108257235091) (lf 117108257235091)) (node (lf 1414164371210584090) (lf 7822338313941447966760) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 14564368585) (lf 93467883945996) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 103366442385444) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 8560090987698906873904) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 7822320286348798918672) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 116010825875464) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 846773496498749454) (lf 16443580645) (lf 16443580645))) (node (node (lf 2885787659) (lf 3383707) (lf 134153036562548) (lf 2885787659)) (node (lf 59926672416805) (lf 756691601501437980) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062962225558880396) (lf 101167015813170) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 91270471270436) (lf 15906480301) (lf 15906480301))) (node (node (lf 44531361898505) (lf 756694358199435294) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477609) (lf 7379472335485979164702) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 8781388844198808289288) (lf 1728659) (lf 1728659)) (node (lf 17114816755) (lf 15570796648) (lf 17114816755) (lf 17114816755))) (node (node (lf 10268893331) (lf 1144026463994478659) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 7822320301741961707564) (lf 8523341855) (lf 8523341855)) (node (lf 1827019) (lf 7231862344203410636812) (lf 1827019) (lf 1827019)) (node (lf 3293461) (lf 8560226089090658467876) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1062952877964492848) (lf 1006706695)) (node (lf 1384489) (lf 918817891967795224) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 116010825973780) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 93468420816916) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 1008913528579162128) (lf 140753327554668) (lf 42333143965709)) (node (lf 97318390243469) (lf 954855485616750620) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532684431) (lf 116012436914256) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449976881) (lf 97867675353126) (lf 7449976881) (lf 7449976881))) (node (node (lf 114910844559503) (lf 954855490918711336) (lf 114910844559503) (lf 114910844559503)) (node (lf 434227) (lf 7822284265248361283614) (lf 434227) (lf 434227)) (node (lf 778329) (lf 140749837500424) (lf 778329) (lf 778329)) (node (lf 140753864851644) (lf 17181573200) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 101715094446217) (lf 7526956208386795044880) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691389105) (lf 1144024264971190324) (lf 106115691389105) (lf 106115691389105)) (node (lf 794719) (lf 7010555458514021908492) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 936852087726800934) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3514795) (lf 8707908134668730171440) (lf 1122313)) (node (lf 128104984289447) (lf 7822176175558769311768) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443753096) (lf 14161576004) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 8707628896098669903892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046280383705464964) (lf 1008913529116033048) (lf 1071984267280367720) (lf 7527046280383705464964)) (node (lf 12819243179) (lf 123151745187868) (lf 12819243179) (lf 12819243179)) (node (lf 5436465169) (lf 5239505895649074839560) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 17181261866) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 116561319460916) (lf 12013707411) (lf 12013707411)) (node (lf 1387172460461588500) (lf 774711498374479912) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2023623) (lf 828740406157099020) (lf 2023623) (lf 2023623)) (node (lf 17249067201) (lf 828755800930730020) (lf 17249067201) (lf 17249067201))) (node (node (lf 10671579275) (lf 6346391609265000529936) (lf 10671579275) (lf 10671579275)) (node (lf 1613893) (lf 7822338327135587500096) (lf 1613893) (lf 1613893)) (node (lf 140752589668568) (lf 1062950676525318156) (lf 140752589668568) (lf 140752589668568)) (node (lf 3391789) (lf 9002803834970951778346) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3506497) (lf 1153025969620500522) (lf 1335435)) (node (lf 8191210140077751713934) (lf 927820693310439440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 6912860231) (lf 8265096220299510841420) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 90169483231246) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261111941) (lf 3252619) (lf 1098981675117740082) (lf 110512261111941)) (node (lf 10994736873683535806474) (lf 8265006119719660945432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724082885) (lf 950357389721616432) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1044938477575929876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 113810124955787) (lf 113260637044764) (lf 1153052360450097232) (lf 113810124955787)) (node (lf 1071961176731369638) (lf 1008922871206674460) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085524113) (lf 12349145096) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233883224) (lf 1540280) (lf 25233883224) (lf 25233883224))) (node (node (lf 116558434312338) (lf 1144019869408149568) (lf 116558434312338) (lf 116558434312338)) (node (lf 1414197356559417370) (lf 8265096200508301541416) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 14564270233) (lf 12617613324) (lf 14564270233) (lf 14564270233)) (node (lf 3244301) (lf 1098979475154960420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3391821) (lf 103366442483760) (lf 9463472261)) (node (lf 125905692598437) (lf 9371864802941729341456) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 14161117196) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 1153018271159943182) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3506559) (lf 140750240546878) (lf 11476770955)) (node (lf 11068532859376786243596) (lf 900806791724777500) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 61028331806735) (lf 950373882530496562) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960527) (lf 12349374500) (lf 7449960527) (lf 7449960527))) (node (node (lf 44533509398541) (lf 864777994370547742) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686313) (lf 8264916051025648255006) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249034429) (lf 2097340) (lf 17249034429) (lf 17249034429))) (node (node (lf 10671546503) (lf 1144027568137027662) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117023) (lf 8265096202707324796972) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056403) (lf 846767998806310924) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 1153051257985663012) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764852231) (lf 3424599) (lf 7674701315354766327856) (lf 4764852231)) (node (lf 26940786663433) (lf 1143997876691763224) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 14161313828) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 12617678868) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 107212584484888) (lf 1071961177536184382) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 864785690750451740) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125265038) (lf 134154580099188) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315726417) (lf 114360350015526) (lf 7315726417) (lf 7315726417))) (node (node (lf 114910844559497) (lf 864785690750451747) (lf 114910844559497) (lf 114910844559497)) (node (lf 12013813906) (lf 8265042151815214858270) (lf 12013813906) (lf 12013813906)) (node (lf 581655) (lf 1062952875280138248) (lf 581655) (lf 581655)) (node (lf 1720444884026638398) (lf 130857722298476) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 972861642219094152) (lf 711647907975233552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 141300197728441) (lf 954876376337989684) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843423) (lf 8707655913298387664908) (lf 1843423) (lf 1843423)) (node (lf 3195173) (lf 1153025969352065062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926016521) (lf 3228003) (lf 9003074054247129382960) (lf 40134926016521)) (node (lf 101716705222821) (lf 7527046284777389129752) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893214411) (lf 15839518828) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 846773496901402644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 86865915133980) (lf 140753327587436) (lf 1171471)) (node (lf 11879637135) (lf 927847081589604380) (lf 11879637135) (lf 11879637135)) (node (lf 6510223437) (lf 828739306377019400) (lf 6510223437) (lf 6510223437)) (node (lf 9224480056519836713138) (lf 104465416306736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 139648916504628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 170428463464470) (lf 9371720700947792756776) (lf 170428463464470) (lf 170428463464470)) (node (lf 1777753) (lf 1152999579327774732) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1153014974101405732) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873654468628) (lf 7526983229984559317008) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115941660810297348) (lf 8265069192104676802624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 855787292689154060) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391797) (lf 8707664936990316838954) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1062950678538584106) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 7379454313390888255504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 7600977402648716738632) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1071960074803331084) (lf 1876131) (lf 1876131))) (node (node (lf 79791760605869320014209028) (lf 3342701) (lf 855785096216035378) (lf 79791760605869320014209028)) (node (lf 128104447385737) (lf 864774695634239512) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634004080183119200394) (lf 950356289404665892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 828760197903564820) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067841052682) (lf 107213926793244) (lf 8781713133058793504830) (lf 9961593097067841052682)) (node (lf 12819194023) (lf 927851479636181020) (lf 12819194023) (lf 12819194023)) (node (lf 5436416017) (lf 1152998479547695112) (lf 5436416017) (lf 5436416017)) (node (lf 7852564533) (lf 130853695766576) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944596496389) (lf 900825483422752832) (lf 15944596496389) (lf 15944596496389)) (node (lf 12886417576) (lf 1144006672784982056) (lf 12886417576) (lf 12886417576)) (node (lf 6510288969) (lf 828743704692031500) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 8560081973902582349860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3227973) (lf 8707908131370195288106) (lf 1089541)) (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 9371954909019137376334) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 12617629710) (lf 7852630117) (lf 7852630117))) (node (node (lf 6198790635083801870468) (lf 3473785) (lf 1153049059901898802) (lf 6198790635083801870468)) (node (lf 26941055131685) (lf 9371846792941266337816) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 950367285326413872) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 8560145015501272629268) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13892837519) (lf 123156241842204) (lf 1153052362329145452) (lf 13892837519)) (node (lf 1450033) (lf 7084306415907579953182) (lf 1450033) (lf 1450033)) (node (lf 1008921229187940496) (lf 129751499767816) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523833459) (lf 15839199340) (lf 8523833459) (lf 8523833459))) (node (node (lf 1677910035) (lf 1008916280780783688) (lf 1677910035) (lf 1677910035)) (node (lf 4362592287) (lf 1144008871808237612) (lf 4362592287) (lf 4362592287)) (node (lf 761883) (lf 129751768203276) (lf 761883) (lf 761883)) (node (lf 3244303) (lf 1062952877159186468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 1071957878195994672) (lf 11074117765)) (node (lf 1026915284114751620) (lf 9371954874934276915216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135164195684672269221896) (lf 122608164110348) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 936852086116188174) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476885643) (lf 107212047613968) (lf 140751448506448) (lf 11476885643)) (node (lf 103915460059301) (lf 1144001175226662940) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 127555697705043) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773452495) (lf 127554355527716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10035389090457605750792) (lf 1008913529518686238) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953460881) (lf 927828389891833886) (lf 12953460881) (lf 12953460881)) (node (lf 134704738771093) (lf 7010555456314998652936) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248985277) (lf 114362363281476) (lf 17248985277) (lf 17248985277))) (node (node (lf 1261056275853262868) (lf 1144037461594194016) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 21475369022) (lf 954868679756480564) (lf 21475369022) (lf 21475369022)) (node (lf 1126021966727823514) (lf 846770197829599244) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3440925) (lf 8560081975002093977638) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355786375) (lf 3391835) (lf 1153025970023153712) (lf 13355786375)) (node (lf 57727112224777) (lf 7600770210677578252312) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 14966669354) (lf 119311039013001) (lf 119311039013001)) (node (lf 860263) (lf 6493992585651732906004) (lf 860263) (lf 860263))) (node (node (lf 112711552835723) (lf 864780748853870616) (lf 1071964476071067716) (lf 112711552835723)) (node (lf 6936768500368374268044) (lf 1008900880973791260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465229) (lf 1098994321514725456) (lf 5436465229) (lf 5436465229)) (node (lf 1657385143260282928) (lf 97867943788586) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 936845489248256136) (lf 105564055535668) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 29140480991253) (lf 9371864810638310735902) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023641) (lf 8560226073697495678984) (lf 2023641) (lf 2023641)) (node (lf 140204310388927) (lf 6494001601647080685604) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1269787) (lf 900799095143366672) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119024) (lf 1144037459110920244) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 12986944728738600517712) (lf 8707664920497642422284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211559) (lf 1153051258119880742) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 936852087995236394) (lf 1335429)) (node (lf 86441664369572064459407374) (lf 774698304234946576) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 7822347338732888768584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892515) (lf 1153029266142167052) (lf 1892515) (lf 1892515))) (node (node (lf 92919001325703) (lf 3457393) (lf 1098979476094484530) (lf 92919001325703)) (node (lf 128105521160329) (lf 954846689523826712) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 116011094540324) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 1044936278552674324) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365063) (lf 105564055535644) (lf 1153049061109858372) (lf 87420906365063)) (node (lf 16040583339) (lf 927853678659469340) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 7010402333927667777544) (lf 114912858316945) (lf 114912858316945)) (node (lf 16443547861) (lf 12617924658) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190509573) (lf 927847087293972544) (lf 46731190509573) (lf 46731190509573)) (node (lf 105565532782744) (lf 9371810772940340330536) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973286937) (lf 1153002877862707212) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 828760198977306660) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 828760199782613040) (lf 4630585349)) (node (lf 1351717) (lf 9371810759746200797200) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 1004392885984198664) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 846767998940528654) (lf 7852564517) (lf 7852564517))) (node (node (lf 7379454317793767399558) (lf 3219847) (lf 107764757495876) (lf 7379454317793767399558)) (node (lf 59926403964965) (lf 8265096191712208519192) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697860) (lf 1098994319367241776) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906676941) (lf 1153049057888632852) (lf 15906676941) (lf 15906676941))) (node (node (lf 26939175854093) (lf 139648916504604) (lf 26939175854093) (lf 26939175854093)) (node (lf 4362477613) (lf 9371702681051725103134) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 846766899026231304) (lf 1745107) (lf 1745107)) (node (lf 2089211) (lf 12752224318) (lf 2089211) (lf 2089211))) (node (node (lf 188435) (lf 1008918479804039244) (lf 188435) (lf 188435)) (node (lf 69823350956063) (lf 7822284272944942678060) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 6493992581253686394892) (lf 614427) (lf 614427)) (node (lf 3457297) (lf 8707718976887310499876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 882808892869345328) (lf 13221798021)) (node (lf 15503532199) (lf 83566373601304) (lf 15503532199) (lf 15503532199)) (node (lf 114912455614661) (lf 14161182740) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 1153051256509267982) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143932939) (lf 900827137522073616) (lf 140753059119208) (lf 42333143932939)) (node (lf 130304812884139) (lf 900812289282998300) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967695) (lf 134154580066420) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712696983758) (lf 17181212708) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059469) (lf 878307491728326696) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751733905) (lf 7379562407478526738462) (lf 106114751733905) (lf 106114751733905)) (node (lf 1098997070630109332) (lf 8707664918298619166728) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140754267570364) (lf 127557308317776) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 84122774184073) (lf 684626311687372816) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421881) (lf 927851479636181044) (lf 106115691421881) (lf 106115691421881)) (node (lf 6241820749) (lf 1153014972490792972) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 936849888703545382) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 8707800048277673082928) (lf 11208417415)) (node (lf 92919941079177) (lf 6346436649659320827928) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1728696) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 6494019607249497178132) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552835717) (lf 918841536568459288) (lf 1071971073140834384) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 112155286732828) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523123217) (lf 1099008065611399276) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 127554758180906) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 113260637044788) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1387137825643986964) (lf 8265096195010743402526) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1728663) (lf 1153051256106614792) (lf 1728663) (lf 1728663)) (node (lf 9445881518900173848766) (lf 8560036937906308562980) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 253979) (lf 1008885487810871312) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 8265042170506912530496) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 882806691430170636) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195179) (lf 7231916403891613597738) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 1098981674580869162) (lf 1335431)) (node (lf 999903581552459926) (lf 864770297587728400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670172895966150788) (lf 7822347340931912024140) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 1153051256375050252) (lf 1990851) (lf 1990851))) (node (node (lf 92918464454789) (lf 3178869) (lf 1044938479589195826) (lf 92918464454789)) (node (lf 8560118009301034123400) (lf 7527136356769936703512) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827885064449117683724) (lf 1004399485067329574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 855787293226024980) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124972175) (lf 109964249595932) (lf 1153049061915164752) (lf 113810124972175)) (node (lf 16040386703) (lf 954876376337989660) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556937) (lf 91268592222216) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654554599654) (lf 129754318340146) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 117108257235077) (lf 1008911880586788928) (lf 117108257235077) (lf 117108257235077)) (node (lf 1414197357364789290) (lf 8265060171711282511912) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 14564368537) (lf 96766418878476) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 855785095276511268) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8707664940288851722288) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 8265042144118633463824) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 116011094310920) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 7010555459613533536270) (lf 15638241477) (lf 15638241477))) (node (node (lf 2885804043) (lf 3408255) (lf 17181409464) (lf 2885804043)) (node (lf 59926672416781) (lf 774706000279355420) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062963875027648652) (lf 116010826219570) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1067481769849749676) (lf 93469494558756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398543) (lf 89620801290270) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288670225) (lf 7527046288075924013086) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 6494001586253917896712) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 15839232108) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671562903) (lf 1144026468625399884) (lf 10671562903) (lf 10671562903)) (node (lf 8523341855) (lf 8265042159511796252716) (lf 8523341855) (lf 8523341855)) (node (lf 2056415) (lf 8707601870102859120652) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 8707908128071660404772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 1071960077219250224) (lf 2617319431)) (node (lf 26940786663461) (lf 927825091356753944) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 116011094409236) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 96766955749396) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 1144003925214478352) (lf 140753864425588) (lf 42334217707533)) (node (lf 130304007577765) (lf 1008898681950502940) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 129754989428819) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449944145) (lf 12349390886) (lf 7449944145) (lf 7449944145))) (node (node (lf 97316510998665) (lf 954870334661230632) (lf 97316510998665) (lf 97316510998665)) (node (lf 7717953587) (lf 8265006123018195828766) (lf 7717953587) (lf 7717953587)) (node (lf 729159) (lf 882808890184990728) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 129757942218856) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007061) (lf 7822104113566684741648) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197744825) (lf 954875276826345524) (lf 141300197744825) (lf 141300197744825)) (node (lf 778319) (lf 7231916387398939181068) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 1044938478783889446) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40133852209157) (lf 3539297) (lf 8781695110963702595632) (lf 40133852209157)) (node (lf 101716168335497) (lf 774702702281457688) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 15570985064) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 1153014973027663892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401546) (lf 1144021517937393688) (lf 1099005865044639848) (lf 918828891648401546)) (node (lf 11879669903) (lf 139646432870428) (lf 11879669903) (lf 11879669903)) (node (lf 53331750395977) (lf 76974940848136) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662515) (lf 97868346441776) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403111059) (lf 123156241842228) (lf 10403111059) (lf 10403111059)) (node (lf 4228276263) (lf 7084324435803647606824) (lf 4228276263) (lf 4228276263)) (node (lf 1630359) (lf 846754804666581004) (lf 1630359) (lf 1630359)) (node (lf 141304358772929) (lf 846770199440212004) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 86871821664394) (lf 711647909451644944) (lf 86871821664394) (lf 86871821664394)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668560) (lf 1071957875780075532) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211569) (lf 1153018273038991402) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597579) (lf 3522881) (lf 8560172049193664806954) (lf 1597579)) (node (lf 303139) (lf 954842291477315600) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 9371900864724097204300) (lf 5302181895) (lf 5302181895)) (node (lf 1876069) (lf 91268994875406) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3375481) (lf 140750106279986) (lf 92919001391241)) (node (lf 11611234443) (lf 9371810764144247308312) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 116010826203184) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1062952876085444628) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 113262784528412) (lf 8781713156148537688168) (lf 13892706443)) (node (lf 1071953479747289230) (lf 1144030862041055260) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1008921229322191048) (lf 12617580552) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 206715971502168) (lf 12752191550) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 954846693886673028) (lf 1144019866924638272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953559213) (lf 9371900844932887904296) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 104463000387596) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 140749837729828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 855785096081817648) (lf 10000343173)) (node (lf 774711505958748292) (lf 8265069165716397735952) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 44535120437257) (lf 14966423564) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 936849887092932622) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3539327) (lf 1044942878038360132) (lf 13624254603)) (node (lf 97318390292645) (lf 918821190502694940) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028197556239) (lf 1062965522482430002) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449927759) (lf 12617809956) (lf 7449927759) (lf 7449927759))) (node (node (lf 44533509398537) (lf 878307491057238046) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953460909) (lf 9371720695450234617886) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 8781397851398063046664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332141) (lf 114361960628286) (lf 16846332141) (lf 16846332141))) (node (node (lf 1253401) (lf 1008922871206674467) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 9371954890327439704108) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 8560036924712169029644) (lf 1728667) (lf 1728667)) (node (lf 3490073) (lf 1153055656032239652) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 8560145030894435418160) (lf 4765048839)) (node (lf 57727649128487) (lf 6346391613663047041048) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906181) (lf 14966620196) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 114359142055956) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 878288798956634136) (lf 140750240579646) (lf 81000834017446539126980612)) (node (lf 103915460010125) (lf 900814488306286620) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092016033906830) (lf 17181597884) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315726385) (lf 129753513033766) (lf 7315726385) (lf 7315726385))) (node (node (lf 792713258540826760) (lf 864785690951942188) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16241811618) (lf 9371846796239801221150) (lf 16241811618) (lf 16241811618)) (node (lf 12617996333166321254422) (lf 1071960074534895624) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 14093884496544365527102) (lf 134156257230956) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 972878684850667668) (lf 756683904920027152) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197728433) (lf 1008919572671742004) (lf 141300197728433) (lf 141300197728433)) (node (lf 1827023) (lf 9002803818478277361676) (lf 1827023) (lf 1827023)) (node (lf 3227941) (lf 8560226090190170095654) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926082057) (lf 3309923) (lf 1153051258790969392) (lf 40134926082057)) (node (lf 97318121808009) (lf 7600833261072361553944) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 16376291444) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 8707655917696434176020) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 43431850270731) (lf 107212987154460) (lf 8707908142365311565886) (lf 43431850270731)) (node (lf 16040468647) (lf 954868679756480540) (lf 16040468647) (lf 16040468647)) (node (lf 53331750395921) (lf 846753704886501384) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 139646432993332) (lf 1220629) (lf 1220629)) (node (lf 170427658059798) (lf 864783491727261736) (lf 170427658059798) (lf 170427658059798)) (node (lf 6510288981) (lf 81373255860236) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 6567833613938326896676) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654468620) (lf 7822131135164449013776) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115943859833552900) (lf 9371873836529263165504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 882808890453426188) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 1153019372550635562) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1098979475557613610) (lf 1106053)) (node (lf 10551960982613777399830) (lf 7822176171160722800656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 7822338331533634011208) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 1098981672567603212) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 3375473) (lf 936849889508851762) (lf 84122371432583)) (node (lf 101716705222793) (lf 900803493190074392) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679437) (lf 1004399484933111844) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 846774596413046804) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 10939170844) (lf 1153051259730493502) (lf 87420906365067)) (node (lf 11476983951) (lf 954873077803057180) (lf 11476983951) (lf 11476983951)) (node (lf 6510223377) (lf 78074452492296) (lf 6510223377) (lf 6510223377)) (node (lf 7852433461) (lf 134152230699056) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004497941) (lf 900827140743299136) (lf 29139004497941) (lf 29139004497941)) (node (lf 12886417560) (lf 7379562412976084877352) (lf 12886417560) (lf 12886417560)) (node (lf 794713) (lf 846758103201513484) (lf 794713) (lf 794713)) (node (lf 3350935) (lf 8707655926492527198244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3293509) (lf 9003074050948594499626) (lf 872488965)) (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 9371954912317672259668) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 114358739402766) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 9003074055346641010738) (lf 7379382255801213173892)) (node (lf 26941055131661) (lf 7822338305145354944536) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 950373882396278832) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 1153025968144105492) (lf 15906726093) (lf 15906726093))) (node (node (lf 7600770206283894702214) (lf 123151745310748) (lf 1153055660864077932) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 7527028273677414498334) (lf 26941055115281) (lf 26941055115281)) (node (lf 696403) (lf 17180983304) (lf 696403) (lf 696403)) (node (lf 8523833451) (lf 15973417070) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080579607) (lf 1144024269602144328) (lf 2080579607) (lf 2080579607)) (node (lf 8523358271) (lf 7379562415175108132908) (lf 8523358271) (lf 8523358271)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 1071960076413943844) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 1098979475960266800) (lf 13221601413)) (node (lf 1368103) (lf 711652306021744664) (lf 1368103) (lf 1368103)) (node (lf 99135754491495030974873608) (lf 1071933684510777356) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047274567) (lf 1044938477173276686) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 89619861766160) (lf 1062977067757174888) (lf 13624500363)) (node (lf 95119232770189) (lf 774711497837576220) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 127557510299752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 129753378816036) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389090457605734408) (lf 1144021518340046878) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 106114751766697) (lf 954849988058710046) (lf 106114751766697) (lf 106114751766697)) (node (lf 134704470204565) (lf 8560081958509419560968) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248919741) (lf 127556503011396) (lf 17248919741) (lf 17248919741))) (node (node (lf 10330573011789929414664) (lf 1144037463741677664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028272) (lf 1008911876090232884) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321749) (lf 7231889365801174908940) (lf 6510321749) (lf 6510321749)) (node (lf 3473693) (lf 1153018272770555942) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 8707746005082144538672) (lf 10134610055)) (node (lf 57727649128457) (lf 7822131139562495524888) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 11811840048) (lf 128107132035209) (lf 128107132035209)) (node (lf 860261) (lf 828752501322055700) (lf 860261) (lf 860261))) (node (node (lf 95117487743109) (lf 864774695835664408) (lf 140750643232836) (lf 95117487743109)) (node (lf 8707709976289488486564) (lf 1144008871808172060) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523155985) (lf 1071984268823871592) (lf 44535523155985) (lf 44535523155985)) (node (lf 1657385142991847472) (lf 12349423658) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 936845489248239752) (lf 105557613084724) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 64324987412517) (lf 7822347315643144585246) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777815) (lf 8707908112678497615880) (lf 1777815) (lf 1777815)) (node (lf 9445881521099734106334) (lf 828753601907441700) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2080612379) (lf 918813493921284112) (lf 2080612379) (lf 2080612379)) (node (lf 1153027620096901296) (lf 7527172407557188288576) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 12986944728738600517712) (lf 1153019370537369612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227943) (lf 828759099868315690) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1044938479052324906) (lf 1597573)) (node (lf 87421577519247) (lf 7084324422609508073488) (lf 87421577519247) (lf 87421577519247)) (node (lf 7822338331541218279556) (lf 8265096218100487585864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 8560226075896518934540) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3482023) (lf 140749837844530) (lf 110511187370119)) (node (lf 6789194545579406164104) (lf 1008889885857579032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551661581) (lf 122608164306980) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 1062950677062189076) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 105557613084700) (lf 1153051260133146692) (lf 9731956871)) (node (lf 16040419471) (lf 954875276826345500) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 1152999579059339272) (lf 123709085573321) (lf 123709085573321)) (node (lf 134706416615636) (lf 104465550524466) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 46732801187861) (lf 927848738507571264) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228276267) (lf 7822320299542938452008) (lf 4228276267) (lf 4228276267)) (node (lf 729113) (lf 90169349013516) (lf 729113) (lf 729113)) (node (lf 3178761) (lf 846774597486788644) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3375433) (lf 846774598292095024) (lf 1409392645)) (node (lf 29140078370853) (lf 7527172381168909221904) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 1004393985495842824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 846770197963816974) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399556) (lf 3416479) (lf 127555966795880) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 9371900836136794882072) (lf 59926403964941) (lf 59926403964941)) (node (lf 936861435992506508) (lf 140751649767472) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676909) (lf 1153051256911921172) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898509) (lf 139646432993308) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288702993) (lf 774706000816341022) (lf 3288702993) (lf 3288702993)) (node (lf 1728707) (lf 7231862342004387381256) (lf 1728707) (lf 1728707)) (node (lf 2056435) (lf 13154877508) (lf 2056435) (lf 2056435))) (node (node (lf 253975) (lf 1144026463994478627) (lf 253975) (lf 253975)) (node (lf 516127) (lf 8265006130714777223212) (lf 516127) (lf 516127)) (node (lf 1007643) (lf 828752500785184780) (lf 1007643) (lf 1007643)) (node (lf 3522833) (lf 1153025969217847332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 936852088397889584) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 864774695634042904) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147973) (lf 14966489108) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 90169885884436) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 918841536031588368) (lf 1071986466035187820) (lf 15944059559941)) (node (lf 130303739125901) (lf 918826688060915740) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 134155385372788) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449976937) (lf 93469628776486) (lf 7449976937) (lf 7449976937))) (node (node (lf 97316511015049) (lf 918826693899681832) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 7527136360068471586846) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9002984002601856041108) (lf 9002812823478508863496) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140754267504828) (lf 129756331606096) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 101715094462613) (lf 7084234350616960499728) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421873) (lf 954873077803057204) (lf 106115691421873) (lf 106115691421873)) (node (lf 6241820701) (lf 828759097855049740) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 1044936279760633894) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8781587024572645507120) (lf 13356032135)) (node (lf 128104447402149) (lf 756688303771942936) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 1728700) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047028777) (lf 828755799856988180) (lf 7047028777) (lf 7047028777))) (node (node (lf 774698310208405636) (lf 927848735823216664) (lf 140751448539216) (lf 774698310208405636)) (node (lf 8707709976289488437388) (lf 113254932578332) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510223439) (lf 140753461166163) (lf 6510223439) (lf 6510223439)) (node (lf 13651140117478999998514) (lf 129753781469226) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 10134659219) (lf 113262784528436) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 9371900839435329765406) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827015) (lf 78074720927756) (lf 1827015) (lf 1827015)) (node (lf 9408965512754617893054) (lf 8781397866791225835556) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 221203) (lf 1143993478645252112) (lf 221203) (lf 221203)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 1153045214564909264) (lf 936849886958714892) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244331) (lf 8560081977201117233194) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 140750106214442) (lf 1597575)) (node (lf 999903581552459918) (lf 900799095143563280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 8265069198701746569292) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 1153055654421626892) (lf 1990819) (lf 1990819))) (node (node (lf 92919001325701) (lf 3195253) (lf 1062952878098710578) (lf 92919001325701)) (node (lf 8560118009301034107016) (lf 7600923333064909127704) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 100344827939109294114947084) (lf 116011094556710) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 882808890990297108) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892722831) (lf 112161125400604) (lf 8781713142954398154832) (lf 13892722831)) (node (lf 16040583311) (lf 1008919572671741980) (lf 16040583311) (lf 16040583311)) (node (lf 114912724066449) (lf 93467615510536) (lf 114912724066449) (lf 114912724066449)) (node (lf 206715971502168) (lf 134152364916786) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 83572884127876) (lf 1008913531800387648) (lf 83572884127876) (lf 83572884127876)) (node (lf 1414197357364789274) (lf 9371864816135868874792) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 15101272265) (lf 97865930522636) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 1044936279626416164) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3539273) (lf 9002812845468741419056) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 7600977371862391160848) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 1062972116733624328) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7674638246268285353998) (lf 15638241445) (lf 15638241445))) (node (node (lf 9597722763) (lf 3441023) (lf 1062953978012991550) (lf 9597722763)) (node (lf 59926403915789) (lf 86864908501020) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 122607895986226) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 96768029491236) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 864777994168983582) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362477585) (lf 7600833264370896437278) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 828753600028393480) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249034485) (lf 15973449838) (lf 17249034485) (lf 17249034485))) (node (node (lf 10268893319) (lf 954876383787122766) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 9371846803936382615596) (lf 12953575583) (lf 12953575583)) (node (lf 1826971) (lf 1153011673955860492) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 8781695104366632828964) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 1098981674983522352) (lf 4764803079)) (node (lf 22542605918217) (lf 954846689523630104) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013061) (lf 950367283447365652) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 97866467393556) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 1144021517400522768) (lf 936853188714823742) (lf 42333143932933)) (node (lf 103915728511117) (lf 1144006672784883740) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191291231262545068174) (lf 129756533588076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449944113) (lf 12617826342) (lf 7449944113) (lf 7449944113))) (node (node (lf 114908697043081) (lf 1008898686447255592) (lf 114908697043081) (lf 114908697043081)) (node (lf 417811) (lf 9371810767442782191646) (lf 417811) (lf 417811)) (node (lf 729111) (lf 936852085713534984) (lf 729111) (lf 729111)) (node (lf 1720444884832075870) (lf 130857453863016) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 119309428007049) (lf 8264825971336519286800) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197744817) (lf 1008918473160097844) (lf 141300197744817) (lf 141300197744817)) (node (lf 1040479) (lf 7674638245168773726220) (lf 1040479) (lf 1040479)) (node (lf 3522847) (lf 1062952877293404198) (lf 3522847) (lf 3522847)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 1153049059767681072) (lf 22541666230281)) (node (lf 128105521160359) (lf 7084324427007554584600) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181295691) (lf 15571083368) (lf 7181295691) (lf 7181295691)) (node (lf 128108541542568) (lf 6567833605142233874452) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 918828891447050372) (lf 86863767650332) (lf 140753059151976) (lf 918828891447050372)) (node (lf 16040468651) (lf 900825483422728220) (lf 16040468651) (lf 16040468651)) (node (lf 5436448841) (lf 6124949611188743929864) (lf 5436448841) (lf 5436448841)) (node (lf 16577880243) (lf 12349472816) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 123158389325876) (lf 12013723795) (lf 12013723795)) (node (lf 4228276247) (lf 7822194198753371848744) (lf 4228276247) (lf 4228276247)) (node (lf 2023575) (lf 7010402336126691033100) (lf 2023575) (lf 2023575)) (node (lf 17248821441) (lf 7010528450110397169700) (lf 17248821441) (lf 17248821441))) (node (node (lf 1279038238836817932) (lf 7084261372214724771856) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 55530505183301) (lf 9371864829330008408128) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564909264) (lf 1098979473544347660) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244337) (lf 828760199379959850) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335443) (lf 3547567) (lf 8707746001783609655338) (lf 1335443)) (node (lf 319523) (lf 1008885487811067920) (lf 319523) (lf 319523)) (node (lf 6912794631) (lf 9371954907919625748556) (lf 6912794631) (lf 6912794631)) (node (lf 7852597349) (lf 96766553096206) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187435657) (lf 3408249) (lf 8560145031993947045938) (lf 110511187435657)) (node (lf 15772000427) (lf 7527172385566955733016) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871749) (lf 122607895969840) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742797) (lf 1071960075340202004) (lf 7315742797) (lf 7315742797))) (node (node (lf 10671480967) (lf 116559171977244) (lf 1153051262549065832) (lf 10671480967)) (node (lf 1071961176731369614) (lf 1144037459110920220) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 941365585509941392) (lf 104462731952136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25233784920) (lf 13154844740) (lf 25233784920) (lf 25233784920))) (node (node (lf 116558232961156) (lf 1144021520621748288) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886450348) (lf 9371954888128416448552) (lf 12886450348) (lf 12886450348)) (node (lf 761939) (lf 107761535320076) (lf 761939) (lf 761939)) (node (lf 3326221) (lf 882808892064038948) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 936849889374634032) (lf 11074084997)) (node (lf 1026915284316102818) (lf 9371873810140984098832) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 57729259970569) (lf 950357387305697292) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1044936278150021134) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403045515) (lf 734170311808974864) (lf 1044949475108126800) (lf 10403045515)) (node (lf 103915728511147) (lf 927828389891653660) (lf 103915728511147) (lf 103915728511147)) (node (lf 61028197523471) (lf 14161510584) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 104464611000356) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389073414974177288) (lf 900827138461597726) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879686289) (lf 864777994169122846) (lf 11879686289) (lf 11879686289)) (node (lf 102762974708232082422267924) (lf 846770197561163784) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846332093) (lf 129755123646526) (lf 16846332093) (lf 16846332093))) (node (node (lf 13745439023113) (lf 1008922871206674499) (lf 13745439023113) (lf 13745439023113)) (node (lf 139650863194270) (lf 900825483422728244) (lf 139650863194270) (lf 139650863194270)) (node (lf 2056395) (lf 1153012773467504652) (lf 2056395) (lf 2056395)) (node (lf 3522841) (lf 846770199574429734) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 8707718983484380266544) (lf 9597689991)) (node (lf 57727112241161) (lf 711652307498156056) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 14161330214) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 129752305074196) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136196747268) (lf 89620398637080) (lf 936856487249707076) (lf 81000834017453136196747268)) (node (lf 130304812884133) (lf 918828887084204060) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1044951124778221630) (lf 1712209) (lf 1712209)) (node (lf 7315529777) (lf 130853024677926) (lf 7315529777) (lf 7315529777))) (node (node (lf 936828446616682632) (lf 1008913530458210348) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 133052920774802) (lf 7600977379558972555294) (lf 133052920774802) (lf 133052920774802)) (node (lf 1777875) (lf 140750105935880) (lf 1777875) (lf 1777875)) (node (lf 141304358953199) (lf 17181802604) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7969822186296669536392) (lf 774698303697944592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197695665) (lf 1144027563506122804) (lf 141300197695665) (lf 141300197695665)) (node (lf 2089183) (lf 1153018271025725452) (lf 2089183) (lf 2089183)) (node (lf 3309861) (lf 8707908129171172032550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3342691) (lf 1153052358302613552) (lf 79790579942186610048679940)) (node (lf 128104984289445) (lf 7822194189957278826520) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 2097235) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 8781442893991406600212) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 43432789811215) (lf 92369915805724) (lf 8781695118660283990078) (lf 43432789811215)) (node (lf 12819243151) (lf 1008911876090232860) (lf 12819243151) (lf 12819243151)) (node (lf 5436448785) (lf 7010393326728413020168) (lf 5436448785) (lf 5436448785)) (node (lf 7852679253) (lf 114361021104176) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496403) (lf 139651063988276) (lf 15944596496403) (lf 15944596496403)) (node (lf 170428463366166) (lf 918826688061014056) (lf 170428463366166) (lf 170428463366166)) (node (lf 5973385289) (lf 6051198665889813790732) (lf 5973385289) (lf 5973385289)) (node (lf 3252619) (lf 828759099465662500) (lf 3252619) (lf 3252619))) (node (node (lf 10478164980977407000588) (lf 8264852992934283558928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 936852085981970444) (lf 1925349) (lf 1925349)) (node (lf 3522869) (lf 103366442434602) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 1138821) (lf 3522871) (lf 140749837778986) (lf 1138821)) (node (lf 10551960982613777399822) (lf 8264898028930557345808) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 8265060189303468556360) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 140750105968652) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454791) (lf 3408241) (lf 1044936280565940274) (lf 92918464454791)) (node (lf 128105521225897) (lf 918817891967991832) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162629) (lf 116010826104868) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 103366442254356) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 13086654492) (lf 1153055657777070142) (lf 9731956875)) (node (lf 16040419495) (lf 1008916274136809500) (lf 16040419495) (lf 16040419495)) (node (lf 114912858317001) (lf 6493893499862860808200) (lf 114912858317001) (lf 114912858317001)) (node (lf 13724904574675183108148) (lf 17181311024) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190542357) (lf 918839888039215168) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416516248) (lf 7822284270745919422504) (lf 12416516248) (lf 12416516248)) (node (lf 6510288921) (lf 8707529812508821061644) (lf 6510288921) (lf 6510288921)) (node (lf 3482023) (lf 9002803831672416895012) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1153051258388316202) (lf 1409359877)) (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 14161084424) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 17181032462) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454313395251101828) (lf 3539321) (lf 1153051258925187122) (lf 7379454313395251101828)) (node (lf 59926672416811) (lf 9371864807339775852568) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323533) (lf 1044951123838697520) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726061) (lf 7674728321559367811092) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187857) (lf 123158389325852) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 7822176178857304195102) (lf 3288703017) (lf 3288703017)) (node (lf 942163) (lf 6125057697579801018376) (lf 942163) (lf 942163)) (node (lf 1040507) (lf 16376070260) (lf 1040507) (lf 1040507))) (node (node (lf 1677910023) (lf 954875282128011340) (lf 1677910023) (lf 1677910023)) (node (lf 4362592287) (lf 7527136367765052981292) (lf 4362592287) (lf 4362592287)) (node (lf 1007699) (lf 17181016076) (lf 1007699) (lf 1007699)) (node (lf 3375377) (lf 1098981674178215972) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 140749837828144) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 756688302966538264) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 1098994316951322636) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274535) (lf 1062952875682791438) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 864780748316999696) (lf 1071984267011932264) (lf 1155085)) (node (lf 130303739125925) (lf 92362466721820) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 127558315606120) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 130852890460196) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 774711505823563816) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318390276241) (lf 1008893184392462366) (lf 97318390276241) (lf 97318390276241)) (node (lf 1098997070630109380) (lf 8781442887394336833544) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443613373) (lf 129755526299716) (lf 16443613373) (lf 16443613373))) (node (node (lf 1261056275853262856) (lf 684626310076760080) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028272) (lf 1144019866924613684) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321741) (lf 8707628891700623392780) (lf 6510321741) (lf 6510321741)) (node (lf 3490077) (lf 9002812839971183280166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 1153029268558086192) (lf 11208351879)) (node (lf 97318121824421) (lf 8264852997332330070040) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 14161412144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 860233) (lf 846766899831537684) (lf 860233) (lf 860233))) (node (node (lf 112709673787525) (lf 878307490654584856) (lf 1044949475376562256) (lf 112709673787525)) (node (lf 8707655931444491223180) (lf 105557411659804) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 140753058463827) (lf 53331750412361) (lf 53331750412361)) (node (lf 1657384043480219696) (lf 12617859114) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1204243) (lf 107215269134388) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 8265069173412979130398) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728711) (lf 8781695088973470040072) (lf 1728711) (lf 1728711)) (node (lf 9445881521099733975230) (lf 846768000416923684) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1946378251) (lf 927820693310242832) (lf 1946378251) (lf 1946378251)) (node (lf 565315) (lf 7600959383852160712768) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 103366442188812) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326247) (lf 846773498377797674) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 1062952877561839658) (lf 1138823)) (node (lf 105014032031887) (lf 7379472327789397770256) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 9371900862525073948744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 1153049057351761932) (lf 1925315) (lf 1925315))) (node (node (lf 110512261111943) (lf 3506545) (lf 855787295239290930) (lf 110512261111943)) (node (lf 8560118009301034123428) (lf 1143997876691959832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947140) (lf 950373881590972452) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846282987) (lf 1098979474081218580) (lf 16846282987) (lf 16846282987))) (node (node (lf 113809185431687) (lf 107215269134364) (lf 8707908152260916215888) (lf 113809185431687)) (node (lf 12819161231) (lf 1008918473160097820) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 846758102933078024) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783987) (lf 114361155321906) (lf 17114783987) (lf 17114783987))) (node (node (lf 83418980840616371454885892) (lf 954868685058244672) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8254808107) (lf 8265042157312772997160) (lf 8254808107) (lf 8254808107)) (node (lf 15101272277) (lf 91268860657676) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1153019372147982372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3408201) (lf 7010564485504485965872) (lf 2483134469)) (node (lf 55528357437477) (lf 7600959357463881646096) (lf 55528357437477) (lf 55528357437477)) (node (lf 1646665) (lf 1004399483054063624) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 828759097989267470) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 3359103) (lf 129754990051436) (lf 1006739467)) (node (lf 26941055082509) (lf 9371954879332323426328) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062963875027697804) (lf 140752455073840) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307497500845) (lf 1153052356423565332) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854089) (lf 139651063988252) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416572945) (lf 7084324430306089467934) (lf 35737416572945) (lf 35737416572945)) (node (lf 1990867) (lf 8560027915313891016712) (lf 1990867) (lf 1990867)) (node (lf 2056427) (lf 13960183888) (lf 2056427) (lf 2056427))) (node (node (lf 188423) (lf 1144026466477916236) (lf 188423) (lf 188423)) (node (lf 1040447) (lf 9371810775139363586092) (lf 1040447) (lf 1040447)) (node (lf 104576584825608356753915930) (lf 846766899294666764) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3358995) (lf 1153029267752779812) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1105927) (lf 3424597) (lf 1044938479454978096) (lf 1105927)) (node (lf 1035920284480454790) (lf 900803493189877784) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 950356288330924052) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 91269397528596) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 927848735286345744) (lf 1099008063799459948) (lf 24740957921293)) (node (lf 103915728511141) (lf 927833887449874460) (lf 103915728511141) (lf 103915728511141)) (node (lf 131405532717199) (lf 116011631607876) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976913) (lf 96768163708966) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059465) (lf 927833893154439208) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 7600923336363444011038) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 1044936277747367944) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 137455329968316) (lf 130855843250256) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 101715094462601) (lf 7379382255796850196496) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197744829) (lf 1008916274136809524) (lf 141300197744829) (lf 141300197744829)) (node (lf 6241755165) (lf 846773496364531724) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 882808892198256678) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 1153035865627951152) (lf 7305658333200028598407)) (node (lf 101716705222823) (lf 7084306412609045069848) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769480) (lf 1827004) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 846770198366470164) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918813498284261508) (lf 954870333587488792) (lf 1062977068025610344) (lf 918813498284261508)) (node (lf 11879669927) (lf 116553870114844) (lf 11879669927) (lf 11879669927)) (node (lf 53331750412305) (lf 140753462091886) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 134151828045866) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 116559171977268) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 9371954882630858309662) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826967) (lf 6493893502061884063756) (lf 1826967) (lf 1826967)) (node (lf 17249067233) (lf 6494019616045590200356) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671579283) (lf 6198817656675055681552) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 7600977398250670227520) (lf 1663171) (lf 1663171)) (node (lf 123709958062288) (lf 1044936278015803404) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309867) (lf 8707655929791062081578) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 8707718980185845383210) (lf 1204363)) (node (lf 999903581552427150) (lf 918813493921480720) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5302198343) (lf 9371873843126332932172) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 81373390077966) (lf 1597603) (lf 1597603))) (node (node (lf 110511187370117) (lf 3309941) (lf 1071960077353467954) (lf 110511187370117)) (node (lf 1400875) (lf 7822284261949826400280) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 1062972119015325738) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 936852086518841364) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480971) (lf 112163272884252) (lf 1153051260938453072) (lf 10671480971)) (node (lf 855780697633505422) (lf 1144027563506122780) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085556881) (lf 96766150443016) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233883240) (lf 17181327410) (lf 25233883240) (lf 25233883240))) (node (node (lf 954846693886673028) (lf 1144019866924613667) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414197357364723738) (lf 7822347321140702724136) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 15101272217) (lf 12349177868) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 1062950678135930916) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3375437) (lf 1153019372953288752) (lf 4630814725)) (node (lf 95119098552453) (lf 8265060158517142978576) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 950340894631034892) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8560081961807954444302) (lf 16443613413) (lf 16443613413))) (node (node (lf 10403029131) (lf 3473791) (lf 1098982775032021054) (lf 10403029131)) (node (lf 11068532859376786292772) (lf 864777994168942620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 950367285460631602) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735147) (lf 97867541135396) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361882121) (lf 864780749256523806) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 7822194193255813709854) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726248130400632900) (lf 846767998537875464) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249034477) (lf 16376103028) (lf 17249034477) (lf 17249034477))) (node (node (lf 10671546515) (lf 1008919579315667022) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 9371864818334892130348) (lf 17114341567) (lf 17114341567)) (node (lf 1728715) (lf 6494001588452941152268) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 1153049058962374692) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3408215) (lf 140750106263600) (lf 2617368583)) (node (lf 57727112241189) (lf 1008889885857382424) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 1062965520469164052) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 12349243412) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 89620398440472) (lf 1062953978281427006) (lf 42334217805837)) (node (lf 130304812916909) (lf 94561490010140) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125297806) (lf 129757338894444) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449747505) (lf 107763280150566) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559501) (lf 107213926858796) (lf 114910844559501) (lf 114910844559501)) (node (lf 942131) (lf 7822320294045380313118) (lf 942131) (lf 942131)) (node (lf 680007) (lf 1044938476770623496) (lf 680007) (lf 680007)) (node (lf 1720444884831944766) (lf 17181769832) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 828746454143238280) (lf 9371630615761105649680) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557171377) (lf 1144026463994478644) (lf 106115557171377) (lf 106115557171377)) (node (lf 778271) (lf 8560081960708442816524) (lf 778271) (lf 778271)) (node (lf 3178789) (lf 1071960076548161574) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852274697) (lf 3195235) (lf 8781713125362212110384) (lf 40133852274697)) (node (lf 128104447402121) (lf 7379472332187444281368) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302214667) (lf 15839420524) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 828759098391920660) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 918828891648401540) (lf 89620801110044) (lf 1071986466303623276) (lf 918828891648401540)) (node (lf 12819243175) (lf 918839882200645660) (lf 12819243175) (lf 12819243175)) (node (lf 44535388905489) (lf 6493884492663606050824) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 12617908272) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 139646432870435) (lf 12013756563) (lf 12013756563)) (node (lf 170428463464486) (lf 8264916056523206393896) (lf 170428463464486) (lf 170428463464486)) (node (lf 9076798002143725928598) (lf 7674485122781442850828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304291655872) (lf 8707628904894762926116) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10478164980977407000588) (lf 7379409277394614468624) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681079912863791333380) (lf 7822347334334842257472) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 140749837533196) (lf 876647) (lf 876647)) (node (lf 3375413) (lf 846774597889441834) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597587) (lf 3178821) (lf 1153029268155433002) (lf 1597587)) (node (lf 352291) (lf 1143993478645448720) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 8265096221399022469198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 97866064740366) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261177481) (lf 3424633) (lf 1153025970157371442) (lf 110512261177481)) (node (lf 1053936882281627786) (lf 7600959361861928157208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 112713566560397) (lf 116011094638640) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 1098981673104474132) (lf 7315693645) (lf 7315693645))) (node (node (lf 113810124955783) (lf 116561319460892) (lf 1153052362060709992) (lf 113810124955783)) (node (lf 1071961176731336846) (lf 6346436652957855711262) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1008921229322190992) (lf 114358336749576) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 206715971502168) (lf 13960151120) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 116558434312324) (lf 918844288233209928) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 864785690750517292) (lf 1564735) (lf 1564735)) (node (lf 761931) (lf 114358605185036) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 936852087592583204) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 1044936280431722544) (lf 13221568645)) (node (lf 8412490009117514285188) (lf 8265096187314162008080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 116010825908236) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 140749837549582) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476787339) (lf 878285499884830736) (lf 1062963873617641552) (lf 11476787339)) (node (lf 97318390292621) (lf 954849988058529820) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 116011631575108) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773485263) (lf 107763145932836) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82209907429028706310520840) (lf 927848736225869854) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 12953460905) (lf 900806791724957726) (lf 12953460905) (lf 12953460905)) (node (lf 134704738771141) (lf 828759097586614280) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846266557) (lf 134153170223166) (lf 16846266557) (lf 16846266557))) (node (node (lf 1261021641035644936) (lf 1008922877850550356) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581121) (lf 918839882200645684) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 6494019602851450667020) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 828759099599880230) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 8781505959779352690736) (lf 10134560903)) (node (lf 26940786647049) (lf 7084261376612771282968) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 14966636582) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 134150351650836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 107212584681496) (lf 1044942878306795588) (lf 95117487743115)) (node (lf 130303739076749) (lf 927836086473162780) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 1062965523690389572) (lf 44535523156041) (lf 44535523156041)) (node (lf 7047094321) (lf 17181229094) (lf 7047094321) (lf 7047094321))) (node (node (lf 7674638247921714299016) (lf 1144021519279570988) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133052920774802) (lf 7822338308443889827870) (lf 133052920774802) (lf 133052920774802)) (node (lf 1827033) (lf 1153025967338799112) (lf 1827033) (lf 1827033)) (node (lf 141304358953151) (lf 17181818990) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 972878684850667656) (lf 79168327090192) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 869299194305118384) (lf 1008922871206674484) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1826975) (lf 828760197366693900) (lf 1826975) (lf 1826975)) (node (lf 3326245) (lf 8781695105466144456742) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605864921497911300) (lf 3178861) (lf 1153055656837546032) (lf 79791760605864921497911300)) (node (lf 101716168319113) (lf 8264916047727113371672) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772278987) (lf 2097375) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 9002803822876323872788) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 107213658325020) (lf 9003056047545201262654) (lf 9961376916589078724614)) (node (lf 16040583345) (lf 1144019866924613660) (lf 16040583345) (lf 16040583345)) (node (lf 6510223433) (lf 7231754255613330292744) (lf 6510223433) (lf 6510223433)) (node (lf 7852679221) (lf 127555160834096) (lf 7852679221) (lf 7852679221))) (node (node (lf 46730922074131) (lf 900825483422728227) (lf 46730922074131) (lf 46730922074131)) (node (lf 106115288604825) (lf 954855485616848936) (lf 106115288604825) (lf 106115288604825)) (node (lf 729173) (lf 6272559594774731063308) (lf 729173) (lf 729173)) (node (lf 3293443) (lf 846773497975144484) (lf 3293443) (lf 3293443))) (node (node (lf 1279072873654419468) (lf 6346436645261274316816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907840344261) (lf 9371900858127027437632) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 1044938477039058956) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 936849888971980842) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p37420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbc2f852af8b124ab6333871c8bc7160c27f85e2a557044c8ae52a98ca619da953d12b00414a960c281f8a5470ebc3ab524d8c6a08f2906c1f9241a4932950c8b1115e48fa91dc5c924754a7e91d81a510e608143eac81d0fa94a7628b85ee90072284401529b8b92161c91d81c3253321ac94bc8a10f6d4a56458924ca51f1c9c94752939022206445888710f9621bc10285a30bcd4a4690b8204a2bf105c239915ea51f0ea491cd239247d484e90988aea51b17741dc82130b821d9a945c1a9075a4a2a929d2530f954a2e2c385d103d602b410252898e661cc430c52878082065400b80f4a50b14bc39886f8a50722c43e59136a503044c26a527f8a56152a93ec3fd0a8d49ee2858479095949e60d69232a4ef031c0fd5275818e056a939c52b0a8d49c6438886ea4df1a1c8fb526d82e20d62935c1a9038549a60f481f8a4cf07e4932d21f0f6948460f281a524220812056d153038502ae05580050159498e2ee926187761d9a92fc7cb1162497640883c4a4b7193492cc62f0ced495e1a8909a8d8b1b043628618a44f1494913508f86a2423a92ac5d12266219c45887cb226149462ea9250a4a722c4433524d8baa4932928c5e7249f219c458924d915e1d5a925c1f1020a08420f0c35103c148ae2c085252455201e40e8806a49344cc923c3c3248b21bc4388818a487219c920c8b1115d48fe2ea83a90ead48f62ea83b30ead48ee2c385e6a47322bc458923790220f0a91ac42108dd48ce2eb83a303d60812918c86922652136426882f915a20ba427c8a1109d48be292857b0a7645d4899522d915a22ca915c53b038648a642688ad0f69489e29d884f11421f0c0fc52258c9a1d923e9c8710fa5488e1a88f08a44345a40fc521f915a1f0290ec719243721bc43888a4a4330e9c89b9217878648563e5921391622042908c1f9241f1f2c906c8b10f7d469e2ec91a6a41707c41094231806e08c2904c3fd0a91481e2c681c68fc301fc3f088a90f19481632e865b0aed480e8f386f3003e1862036c2250cba01b21afc60d0c2205dc1af5201808203d28ffc29d0c3147f645291fb90e21eea8fcc653239d47de31786b2a3eb089c05c82c9053d05260a480eca3771a3405c82cd053d03de8dd87d881e703cc00380f6a3e718bc32982710ce947c63af8712a35708a48d551ef80ca15da8d5c171235547b60598298a3d7194423451e98fd21f5a8f3c229235520964328824a3cb46e43eb51e38bfe183435951e18942170a8efc42308dd47760b891db808206528ecc6830d45475e15f829ea3ab109401051d387ce14d41fc4db1845236c206cc0af025603628e8c5910aed473e3178674a39b01242a2819ca39718c433a406d80da093a8bec04922f91e5e4558796a39322c444d477d8fda1df48d247798ef2000a8e3c12b066d471644c8880a2531cfc895441387d612a4209489787ce18a429a83fa8f17088c894449d893a170a3c0c78b0f79063e383818f0f02225a8e1c0690aed47061f58412a37f01b42bb51bd8446010c16d823aa37722ac3f951a98bf21f8c45588769107088c8d447858f0a220a8dcc8a90fc146de111804b0c8209023f2c64d0ce91df63be87e490fb17e43c2887c89a30fb403484d10cae10b2344c6890d16170a3f5c7e311561faa3cac7e90f2946d61f5804b0c82103a8d9c7610eed1ec61f5804b0c8210423c0c7810f611fa645487e8a3631a34359479b90ca1e6a8d7c799235b226441151ab8de60d7a3edc2230096190411f469791321f6a11ac627006608d2062c697018a0a7a43cc77d10f217e28d4c35906b600242ff8242a34f163c2f751a5843e015c12351a391621f2a8d0c64d0ce5467e3198672980718e43a44a2f945e140c27a919e945f300c8cf84e3145d300e27e84f11805467e51a84e9145946767d083691d31466e0298647048d466606285c2a32f1c74419c3c70f13227c45088148f0f228c45287870f1220cc3dd84470ab207128cac8a32327223441951918bb2165428c85eea31f199c530467d8cce2cfa33dc67d0bf619ea8c6c5d90a56163c2bb4d2f84b6094c697518b8bb2142423c84d4a313176c8ac518781720afc076518588b611342bb5183a3061b7c36e90c4a30740fc36c9040a30345e4365517fa2960864238c1f1004111ae238856108d545f61f585450c7a104a8bdc75f0eed45e6348868f0b8545de2cc81dea2eb21a48b9c8ad109945c62e6853922df07dc8b6c84f11421f0a8b5c5c903ee17948b4c7c1115a21a28b3c4730921459624084daa2c73afc13c8efaa2c3363413c8d92a2bf1af445c84bf108f1e24423515d8bb6108423c850709a9456e2ec850d22b3108426c51578842176428684d4a2ab176428985eca2a71f2c45887b2a2a31d5c8a7c7d310e222e20f0c1e90729075e0f0856503ad4536061829ea29706dc0f78218a29318c433951478d4a1aac30c5145866a13f40688140a26f175c0f29136a2871a9c3568618a2830e8489fc35106f144f60c481c4a2770d441b751398b1a1c6289bc3a7226144d636986cf21dd166e0ec81db01360e0a2a8c5250aa2166c29d51338ba215ec2e285e6a26306b4102512f8b8e13ec248512d8ba214142c385eaa25702dc05d85c2a253011c1214db182e20d72696c21b046133fe696802f005233fa696cdb1004a34b2893c04101dd) (ReplayFast.packedGroup 6 0xd341c1839d207148ce9bd9232976706cc5d9809d070645da5d9c3610cd22ecc9bcc5890e394d164168361268a4a3c99b8a80a6cf05ec93f53378662163499b92fca68b20b41b09311268a165c2cc9366a68b20b4988836126f24a3c5dd833123220d349a2537d87464a449bdc555232d4d162ec93450bdd4de61b0928f176a0cc4334858926714dde397872d0c314dd628584aaa6e717043a74831914220c2993d327038d1f2640e87c8a6e317340c381bf24ca49a29b3d36717654dbe0d9809d03b14db60f29130a6d704440b15367977619b42c48727074a4d0638e9295113517c62ec85f0a543174439385e72542219a984d2bd0f6548b62e892bf2475202e916880aa4a3172439381e907624944983c55522a1493e2ea924f0bc54a8e39383af03c149860688d9e905b0d844168a750b1a4c1c5d68669115e2ebc395876f26822cbc2ec85f10ac64982457c5d50e4e1c7444d88b1115e4a8a983ca7525ff17442c6866910de48ea416c1e906c220b459785d725fe4c1c5d686690ede2ebc39383b10eae22bc458889b22a2155438e5307905a2cbc2eb9306a5ff20b41b092ff266a2eb297fd2ff165d4bee2c292818e4e0ec4928482d905a2ebc9888bad0ede34ea8afc5df0842143c940486fa61221ba416c1b30bbe0d849b586690b2e17bc26e915f141a0ccc97d88af1162221437286bd175214345d2858900f220b297dc7270baa177c3ab8755073e1af497d8216a2bf177c2cb85ef09ba1c9c2ea919126ce144428b8ba50eae2ea48af8ba6a6d74b0c5d651598bbe45629b4c0e70041456609191588a73149429c4d3b8bbe34ea9b3c1b326cb177c1cf8111042d4ca699483c8a6c706142e693618e0a48aa9afc18724554a0e1d3928324b94b862eb92e0a68b144c07993451b254d761d39196a6b7228444f871ca6b3487c409533186624cc29abc83111421ea29aac3f322154d0653a86690b1a4d043ddd3090f754d4e2e692f8a6a3105c223482d905a1e9c2238143028a105420b80f901a22ea48c58ba6a5df173c977534f913e2284444534d831a07e29a5c4f909fe13b45d38ba522ba2ea22a5c52b0a954d2637d912e8eff000c432877ea53f17240f285d7253d4d1e0d281c2a25f14ac8975345942203445db52ff8b9216142eb92fea263175c1d991308a9707e40bd854a8f8321a445687c103f54d0e336871ca6830694986533f8706075a99ec599013a05940b180b501ea01140208469267715cc0ec53398e3a4cde44f88a126254c6638e86bd2632228a99ac5d91a77165c2f847ad903a1eb2698cd671a62095c69d483f916220fa999c64d0d954cc63349196a65f00e407641c9a65e1b920dfc1c90aaa06fa3dec7bd0ba6130c40e8848a65f4904442532d8b5a16840fc532b86ce07e2994c1c3264f4a5c40a532589de17242e8847326421e9c3d588b1111a20fc43684c10aa61792991c5250afe063438285cd0a7549f6295927ca64303442728140a41314ac904531f8cda162403c841709d6111a98ec04501d94c6e1d483c2a6331b9498bc88d11154c565d3930181a207fa2a3c5d12601100e2018546a62720541e453118ba24c1e9838360a61f1744983530d83864c2e0c28b9ea61321c4452871ca56b160495a53078b0a1edc982c86f10e2229497e530390de21c440c83c8a6034b043db52ff8bce21bc43888a50b0a4bf6334871ca5f7048c5d452f9830e07e2948c5d7252148561d181a50786485491952f7a4ca070a97ac3b122a317548a852e78b1a4b9a979d2db0e314bc63338446a54b07a495252ef81a207da976c55903854bae23c85c2a5d31614899870524394b9e0e191fd0e314b963df81faa44f06342e68705244d45468a8820496e317743b88b70a5c7199c37252e1a4be0812909d21307894b7e2e892210f6d4b7604e9176a5b745cc44e52d98122021401052d78e0a1c6296ac379072a4b4e40092d1915a202a3ffc8b10ffd4b3e1a89082a59b1b0493c51c9a3921ffa964d2411135215645888550ab549e638787110c31485e1d3921724f14b0692283c6a56f16b491e512f8b26152a67cc6fb0e312dde3338f209037207440d4b75916e2116446884496e744bc2d581fa96e31cac3b34b1f80ee071a562c81513fd29ae068807719f127fe19a83c886c32b141b08b1f0bae07940d68b730af22dc45bb85970b1e29ac5ba8187038627fc3d94b718af207942eb8b70a56b061c0e14b73958a48645b992b516ee4ace2ec92b2a56b2b145bcc1e50bae16145b8c5c90bce219c4ffc8b10f960eb489847b78b0a17242f34361958a0d843db8b770b2e163c5358b75035217340c3922b0e0a2dc23dbc5790aca158c2e487b7128e2de43b8928c928f174496047b78b9217449648b7286c3177c56292b716f24b3495a92b716f20ee42ef89470ba216142e481e90bce21a443588ad11421f043db877106c217041098215034215d40d981110ed629ac4ff81fb0602071c09a8f0686c33d042ef87670ed215d438786c10426482c14f81ef1de20d841c68f16a59b2b1495b8b790bbe4b349588b76a59b2dcc965c5d10b0a1724964c5e7258f21bc4388819258b0e841e152b78bbe4adc96192b316ed4b0e2ea85850b924b062f392bf90ce4af645888af25770ebc95cc5d50e4e1d5a95bd28f16e54ad65bb87730be14ace3ba85f0a563)) (q (ReplayFast.packedGroup 6 0x4efa426c5cb10991ade4ac86b70a2e2e9c28c8ba50a222ea453a858b0cce4f549e8926a909b0fcc4268538a7ab105c23987b30f7220fc8c984bf08821af41f98baf17564f4e2c792b0908f12fc3708847111d4f469858ad8905f1104417848ea79f105c978495994ea06a453a8ad912b22eb29e6c1b700414f2e2df84daa79303e41a0815aa76b20ac21a8538915b18f420748ab81f2057235bc8ab0d6e22b29b5c47909a51ade03888ab276a3c7c56c86b7165e46445d286671e960a1c9b553c7a5e614ea9dad3b5115622b678f8d1f0516027c4568f4aa78716ac26053b594ea4f0c5d58071175a4ed456c53c58682058a9e1cbad14ea2b640c385c514ea161c2f2886b27834a5c93553bf8bca45d429d4179836e05e2986c3511e1d45ae395876892b7173c0c392b507e645aa4acd19b10d64a5c2c6930c915b199c5d2477f8efe21723c1c11509b11ade9df8bab0b1e17d43b78baf14ea06940f285d700e21634455895b12b22e7c0c281c325ce1ecc8fd88ad0e061bfc8d19241114a16842ce82030e3a1d5442a80510cc6199c35e86b70f0621729dfca75034a01c445585cd030e4ad4456c1e511594ef6319840ea76b466c435929710b221a44138867107e17242c6930b0386156438c871d0df6198433393b5174a0fc42c8927d273e2e9c5d48473091e4eee36684bea773164493f53b790b2222a9dac6610cce11ac5d253b3817203d2456c7b30f6a468c90f88aca7631bec89c53af8df6153a9d6c693053d4eae025938d8c82090a94dc72b0ecd4a4e90d85eaa45f199c38f522990ce17aa908c8592559480e2c685eaa3db1cac3b251d788e612fa8cdc5c9275545fe024840ea2e311e426a516ba45214e2456c20303ee03e406388ac9a5f1af425f48b18c66102a456c34102bd22ae2f68ad8915300ec01f854880c7018c2bb48a18b264e3244fc5d1253522662e89292912b175c90847878b161e1a448c5df22fd2236292917090f717448b548778b8a48ba43ac585128d21c61149202846318b411847b78ba21eda432c22723ad218e10e91ec90c30964697481d84ba466a11ac21b0469081e2eb82068bd717442f54247843a091a14cc21f05310fde1f383f687f30f9c1fc43fb87ce0fea29ec5250a7913062e984c08a77149429d45378a4a14da2f4c5d10bd11d5e2ea87568417175c10542038bae080a104c5d704111d562ea87548eb717543ad44c78ba6131a262c5d3098912fe2e984be8987174c2614233843608ca3fec81d0ff920a643888288f8f21c43e3477b91321dea3c8c8990f21216e455885a90bf22ac44a4821915620823ecc8ab0fb120ee446883a8f5722343d5482b914220aa42cc8a1113d20e64568858904f22b441c47f9915a1fe23f8c8ad0fe11bb645886ec8b5f22c42d7416b916205aa404c8b11011203e40788268f0721943c147a590ca1e923c9c8650f2517e645485f8883f22a420f477991521de23cfc8a90f3d1bb644886ec8bf321d42fc485d90f617e242dc8770bf116be43085ae90b3218c2d7455b90b6156a42bc85f0ab520ae42c855a905321742ad47af90ae156a20fc829083d1e0e415841e82d71ebc0b540038f06000a3bdc77b00054bd639381eb25e9178e2e885e2840b06b42eb8204a757161c2f2c5d10bc94ea600b835ca4fb164493e53a78366084a3acc5d50eb148962ee9224a53b176494e536f8b324dba905c5df241549b6114926ca56317749584897806a225a8b2c5db22c9090e11182428483088c120440b87d6102a208c3eb08211be629786f8a29b089c8a641798a6205e211ec223047908fe111823e8477088c11d424f844a093a2f9c5d90be517be2ec85ee8a9f14ac2a745498a5615222a6c52b0a99120e1f78482881b0fac2065127816e449a207c3eb081d13562ed84d48beb17642fa442d87da10b214fc227053d135e2ed84d689a7176c26944d98bb6136226dc5db09b51db62ee876c8ecb17743b247698bba1da21aec22906b90d66114835886b708a41ad42178bbe085a108c5df0421084e2ef8212842b177c10a47678bba1d9a3b5c5dd0ed54e162ca9384a50b1c3c94251bb844e46ea062c227018945562ca9154a297177c8a553a5836207629d1c11523154e8601f80a28433177c10c539f8842143c237534b89da4d2c08a8ba8a73b11cc247539b88f212ba9ccd2c90e314e5e3a084b2a72b181c33a539383520df2201c52b0e16100a912c71124494d860c49360a7230da47c8538fa5a21f329c6c1db03be064496c524b8bbe492a972c53519551f2e3e588b125c94e162ec9384a717176435e8ba90a1a17ba8e2c3330dc9208e8e28822907b21c441e482f905e20e29c4c1e503f121364268440a477174491d5387820a042c01053858a2617ba9c1c46b08d218c43288674a68b1614334886f0bcf17442f35311a4ce06fa926c58d00f619b43dd81c697671424255482d913a1c522f6c82d06c24934416836117664d149888331079217b440a88a1113e0d8453fc6691117163438e45ed902e223444588151142227c39585dd14fe19a43b785ed09ba1b9c34d87490df61c5a9c0c5d7034a08129bfc5cd030e49a299cc4e726a12ece4168361176649362bc866906624ce2919c22324992ece4169345262217749588361066219a41d083c9102a228444f881111621f2c9198b391766) (q (ReplayFast.packedGroup 6 0x45d4991419fa43e48c20ccc19f0012066243dc4fb01a221eaa6ac187113d534e091915ca9a306a444f54cf8b9a52d489954cd8afa4efaa65c705278d53260f281870b9a499ca1954c7a866454c9b654c5830a227a001c0d101920fdc4078002a987010c07654c1a5762a02a5fc0bf004152f60478020a97718bc3a854b9a43e17340c39388a96f061c2e694b2a96b21a490f9388a967488491d542d8df650b2a58d2b710cd52be3ff87b2a95b0fbc2e1443388661c6aa55d49d0bcd050e03c8142a95317142f254a7a29e1d62a52c4790961528e8d1930aa94315d410c549fa26652761d681eb040b219c8d18204a9370edc5b8549983d60eb49c05497900a200c3e99495916a44c2a48c63b28f7010c12146718cde19c430c542d90b244e29fbc3b70ecd217642e882507ed210607e884109854f4607e813ca71703f41014bafa35a0fda5d6c1eb28592eae0d493f69753203c3ef4ba7a0ce14d474046bf8d861afc30c4ba58c72103a5cfc7650ece1ad41cf947b09892b660f8811904212836333858908e6105c35e9493097d1ade5d686b70b2e28345d286670b124ac45d78ad9173e1c7444d88092545283635b8bad0b2e2eac9588baf29222e9c8d384dd0a1a4e2c5d48473141a154c9e892ba941b52445d386b717562b645d69191141a03448d3850d1752165c9588baf0b9e137495d88b3116a209c42c916714ea1c62a49d35b108552465d686b70b2e4ac45d79385174a523e3338589115d523695e889aa91710b42bb5403831a3a825d5cbab15b215fca015489835a4bd2a43c53710a2125aa42c82d0a6d520e06883f31b39520633386bd26b6210c45a93fea8ff07c408b8210a8fb14ec416d173105951ee42487d5040d20a641488a4a8f31efc8d1883f286f50dc101522f8b1248ba990d3210da21252a01d403173d51de31e840aa8eb06b4101547388fa12c2a35c6fb28d5519e2e4858528cd51c63ea88a6a8df4e24a36d1690bcd51ae38c9467914a49c42f35465816a03b298ac57108dd2eb65d68ad90b9216142f3886b10b233e456c8bad0b9216142f3886b28ca1adc98a8ad90bda02845d685c90b0a179c434859324e6519c5d384f907e221ac42c882710ce490438e866128d61a6c366946d175e1ddc3aa87210e9151b6395839d0e9d51ae24b848f01a211cc506939f175151a621084d2a8cf4c5456c8bad0b9216142f3886b24fa51969088ba4a8c7022c0da81d8a43b48742f2546190b21c62a2fc6690e3d517693885e8a8b711cc2d754598ac615d40ec54578c7a1042a2ac41723ad514e2088639095d514608b811d0041513ea11874ea89b21aca25c8590e295126124806ea88f494c2f254458136075aa21c4c5025e1b92a20c47909b550fe32091c0a87b3d2c76c82571d8150ee422886ca87306cc0ef54378ab213029f7c4e123ad4c565d68bab0b8a15ec56c85e710d245cc9918b9ea6170eb40f58204965f1af426284c30ab221062d582028f7b1a1c35946b7a62a1adc50687bd0a0613f45d29385174d1ef63de884127dd29d61f886fb24e5210698a858f25622ebc2f88a7515b24c2c8d38b2f0d6e28349c2850d27162e9c0798ba901a22104976c7431b31210606892731b4a0fc4420940b0f69210623986fb24e60fc4a05884125da12fa3dec7bd27df2e9453a86b7141a01dc59793ee8f7b2eac98a8b2f0b2a4ac42f78baf0d6e283456c9315270a2e9c06885950b9a29d40c394330f7a1ed40f1921f03ed50d694c919aa7cf01dc9ef5315a86a2eac53a8bad0b0e1adc5068ad90a0a466c435885910624a5c9f38bad14ea2b6435b8a0d0a0a466c434921f0b924c2c98a8bad14ea2b6435b8a0d0a0a466c4358859286a2eac2c3942ea8170344a05543594ea2b6435b8a0d175a14148cd886b252e50ce0d492b4a85316f43a74b2f8b1a29d23dec6b7141a29d4286938b175211cc3de8b2f2866070c3d9883f2482130ca148758a86706842ac8213097e0e7ca18c845116e1d623dec1a501fa1ef40e153e7974a01dc9f3542f99f249f2a16c3b1270150ae022840ea85303e41cf8214a84f12fc5ba8754a84b0fc49f4c17b0a91110e2c586fb0a9e0fc49f48442a84716f42585421818e12c2a0fccf924fd498e3959262a83b01dc2c584170cce111ca0dc8350f024f7aa0cc0a5282f00440ca5415908a1f42a09d3770b8550462c3818912b1503e35e8754a81b1984236531d895602d498e540b8b9e487c41381f7281316ac2485407808203b2a02c47b0c31500e991870525e550068a3847b09554ffe25f93fd8b521d529fdd12b01e14ade8d1924122634adc89853f98ab6464c22353f78e0a062497353f58b1e17d29f9c6fb24fd1ebe292846f08d610541f887af22e614da9f8c0770b164fbe33387bb27bd4fb600b8194a7d74f7c8fe9138a7d315640e353e78cce4ebe224844707e215640e0871502f64eba9f2c69b0dc54d9e37d9366899f45e42678482a7c7108426a53e188fa12b29efc1a9038d4e8e20b84c0a69700fc20646b78d6e4d2c9d18ba7232213d45d253a3a6961adc94e8561270a2e9427493a317514f7608a84d6a72f49f41fe9396a7b706940f28202a7b31cfc2e153d78b92179c0f288672346080a9a5cbad26961ada907d20f04054f569208754a7a32dd425f53bf87e614e42478851907621424acc5c50e0a) (ReplayFast.packedGroup 6 0x2f54a19895b0f6a2f3c90f94b9168e54e49808a1caa730d2c04f83b52ac204442ba922b02c62dc413a866f0a1e0c7c18b86930d9548ae2b2857308d93a4e4b7855b17562f7c0c385cd035254e49158e92a9c714542354e93830e538c1e983d90ee22f8c1d78e92a9c756543a8874929c61cac1d78be2ab2b25d44b986a50d563a84a71873f075a0ebc5a38be324f2555a4b7c96f0df62eacaca8aef12e344e490d923a92df56745d595950352161cacf8aef0b9248ec4358859252e071c038896f10ea2f824b7c71d0cc225bc4b8872b0772555c25b87690ac615c43439279255a18e42368bccab3f2eacaca8b452b2a2eac577929f875a4a7aaced59517561dc45f092c315dd12de39587710e9110c60d294d480b306a42e285250b0e17440c3943303ca1ecc3da92972346215490f917310d6080c0fb8539295212dc02c80af006204b421884890202565e1fb88210f4156560d48bab29aa5654acb559b8852043c26a5597ab2e56662e28874ab2f06a4a6a8af2ab2b564c1dc949f1569564e395877116e21da4387835b1e823c5c1b9838d1dbe0c1c7784f7585623dd2a82d58506b12eae5d592e92a0954d6306870caa0b54d41e59504ab233c2c72c83631d7556360d6958eaa6b0dfca9a8a550352563458d958fa57653cca76558d96e21c3c3b8835b2b170d4478b55898ee23ce2ac3d2bb16d956160f781b7042505e60f78178ab070eb40d6954103d620143e9820a975754d42ad837f14ae54d42ad8bab1631201e99188072a8154d6a9e9534ab030694a62556f8d621d32aa8c6b10961000e0668002aa6b54e4a9a83d92ae21dc41bf956eaa6b0dfca9a95512b0255beab5956eab030ee4ab58a64aa6b3ce41bf953907ae55aca9a95452add55fe0d494c4aa6b2dc41cd85752a8a299453e95612a6a274a97bd2f7254955f6265851eaaf700e4077557988e6130aabbc7051d3d55d62bf9226aa7b5504a9e930aaae71af43ac5571830a39629e6c1871cb14efe0dc93cc9a5f13d423984171a5d4eee27a847327764efaaaec1110429526e0c385810e370794056455b8e36156c1bf955d2ad6526c37d87752566158caa5956f955a55b695192d111664aeaa4dd2b30ac615e49cc949b155955ae0c695698b9a532e2bf94caaacf15fc9e355658a2217caab1c57f0b122a8238dc55b2aba0dfc52a87050afe1c6c0d68a4527322964946c77325191c6e1bf955d0ab62954382857f0e36296438c889b0ffe53b238dca550e0a15fc38d8667149e54de2ca92b28e371dcc9468a450e36226c3ff9536aabb156c2c6955d0eea558c0d495650df64acca758563160a199cab38b1b2a971cacaa55567a9da472438e5565aaba558c0d4855b0eea16342f894eb0ac62c14333871b11361ffcab294ed163555965b8839f227d558ea9c855b0eea0624730555d8ab655741ec81852a723962ab0c3b52abf044410b528d8be2158c2b2928c905320a438e555daaa2156aaadc3b916e155662ca851908dd555e1dc8766aaa354e4aa2c1851cc1536e2c694daa8370ed410b53f98b2a14642fa455baa8a15fc292877506fe17cca7584dd2aa2292c57481a90cce156c4ef807727f22bb42848aeb07e6506c22453f98ba6105c9fc455b89ba149428b851115d62bb41f985d3082e11048c9855aaaa31dd4959856329d655142bf953906fe55445428667293655564578a8eaaa7199c5e8522b8df648aaaa8c1871cc1553e3338f56a6bf17340d4935eaa9b03e406387cb0405551e0f29380aa8b0dfc5459545276e551aaa5c74b07962dc2aa3d54506fe2a2c3ba858d0e3a22948fd94eb2a8e2f345e993e71436552628b85f2aa8f53ac5e684f5116a210c2c692bb0e3a2f8445291fb27ce286c959872b0be6158c288876517b21ad4a2a55458eea199ca758bccaa8703442e781faa7cf16349f352f38b1a01c49ef4537a5e614daaa0c1ad2a6d54fe24185c2aa7b1f4c40254878b960fcca43553b8312397aa9cc37f033154de1d6913eaa6b0cb478355318aca17c2a95d52b2a6a54c47f3553585460abc6e155338e5a1c32a98c2a91b9d54ae7bf952b1ee554be15182b1201d54b61559050aa570a946d755298c0e1c32a93c0472a3f18fc12144338b0a547a0e2c5250866212c429917310aa1e0444e81c5086e1c6a056c1a5015a4e02a92c04923811546964871c886714942a8853d2a4a07143d9878110aa229c2195525886a10f442a889b0e35548e45a92baaa4316842f3551f8afe1634555453b8b9614eaa8ec46108a215da328c6510c9e15daa8dc4d5062a134aa8cc72d2a2f18fc38655158b96544e96d853a90a3172c24a88510a7552ee31894baaa2353ec79b550fa4621792a86c63b2a19201e4038852aa1b0b7c121550b8b8a4f1aa84c1a9227d541e795950587a63ce2a81c57f2a03172ca6554ff87e614e2a7ed21b0bc953ee78583651d7553e62d185a122a153de1a282eca9eb0f642f854f3900e22eaa78c1a925cd53be3fe88a6a9db0ebc89f54eb8b2a17c2a46d48d227153a62bf94e78e0a4e62969c1a906a20ebc95192d306f14e669cc92baa9cb4c24a1954e387b20f2c75254e19ada341409a8e1ca9bf14142f454dd8b9251b62c2946ca71317249c44899874e06b444c83c2a96b1724a5a87b6a9b74a5c9ef54d9830a070aa6bd267038148c694a8866a2eb)))) (q (q (ReplayFast.packedGroup 6 0x57b600d800d01e957ae33389a2abd3129c28f40138026005493c55e78c7608faaf2d5e309fe13e44cf55e3934613a44db55e1871a4052aefc7ad10e557760688144abb714242fa55d98c7e08f23fec7050ff9575e15a8f72abab010c11d55d3896e0e1aae8c38d1bf1573e0be8386ab9b1a4c8fa5447a88e080a6f4d0b5260237a2ae5d12b280d300e3858c0324e55726815903b071a3f92ae3c7b5243e07d23fed323031a0dc642987fd06e157167c48db505663ee2adfc38d1de156b606286932ab745342e151059ef20d9415890290e8e409a80cd01920c60a8c15382a51f5a44149808e08a9fb53f438e5555812a022c0104f6384ba3d8aa91c27b047516760f59541075a1672a7cc017033952e602381d8a76344aca9c80eca117422c74183691f154c26ab081f2a423007400f9278a26318ec11e4b7180820672360c00b001a49e22cec80125a20e422a5c5cf01ae07f20ffc58f0be107d60fa85a303fd107e327871283cf16142f3417dab5e1b041bf817d0b0a44c452e84b7083e0ee4547955527324afc33386fb03ce2a142e3927d150d107e1bf817d2b5e1b0425b85852262297420f8a8f16e2158c52581e90b92079c434886b243e216467c854a883f161495f81e70b92292a0f3c55b0bc905f62ce95af0d8212dc0be89df086e06a420f8ae903ce21aa632c5c70bc92dce39a85c2913f171c27c85e48b3b56bc360923b10d605f42ce8587096e227c2c892111429227ead786c1035248ec4359367096d217e08f811900411676ad786c10b0e48ec43592970352071c03b9131096e217c4b88587247621ac94b81a9038e01dc44f817b10d2209c90f8b3f0b2248242ce8b4092f7011443ac0b501dd217e0d4923b10d617249b385630b2221d4aad8bd08c8b02e4077459d81a2172437d854d07e22dca21bc5870a0201dc2f5929927bd107e2c3923b0bce17ac4ef85c70a022bac9048ae887d30894111829082fb06a40be4221808e153a0bed5af0d82161c89884b702fa2ad491d886b10b21c740f3867c82fb05f41dc95610aea2dc20c1c047009615220bec34b2b5e1b042c384b704a2060c110817d26124f7a110c1a9261256ea0bec1270b0e548c42c871d0a6605f42c382210b3a179c433924112f508860d485870ba220ac21b8ae903cf16449b3417d804e06a42c385d10b9225c491d817d10ce21a443587ff24822164110871d0c3a25ec41583e90c8a015421b807f0f1a1e3c20f877910be079c23b88390e461c1a4bdc5a70eaa1b546324183835256bc36085872262174425b8251169225f44bc8af30b9225c444f923b02fa1bec0bd818310d221ac4138859252e1c740e3897b105631f41e994b892f701c4330897712f6049c20a8055086e2f4403f859124124e7c3c6854d08de2f5c5ee877907e213740659166a26356bc3608585096e4ec4a7c942f2b5a219c43591a310b244c4aa9871cab5b53e4ad786c1285e48ec579542f835a1614a1754f9835a56bc360858506fe2a3ca17c3b3257e53e42f353b1a76256bc36085c70b0a52aa9d8c4b72b5e1b041bf93b1150e161498592930f9e2a1442c942ea76356fc25b83ad261656b43e7856310b24ec4aa555bf87ba0f64ad786c12b7e3bdaae1c163094a056a898c1ad0b0a16449049367116a21ac89885e70b8e2f5a9b3c859252e4d9a949c58509fe4a4c95652098b2249f490486fb02f653c2110c21d04420deaae0d3170dc556fe98585850f9e468c42c88670e3a1b7c2f555bd8b4a12faaddc58d038556e61d695aca6cf16349b39138ab67216495755af896e56a62c792b2a6cf4d9c0e155a78b1e528e93995af24fd1b0625b837f067e569ca5195b307362e843608b47075a0cb477c46c187362e8457880cf07b225d44b995852b521b040ca8041065a364aad4c3d92b5156de091953eab6b0ebc86d55b3ab4e3cac19f8ef7075a2d1cac283591e160dcc1c68ed51dce09d41838f310daa3cd2ad8d27f24e605c4ad7c049032956b62c6930b03d61f3c0568859283f05eca0f54a3a946569c25b897312ea2874a5c8b4707b256b43b88be2ab5b0ecc79554a3896e25cc4ba95a7143a52e45a395ad29461ecaad6c37f151a06a42c681c302f6569c4ba8973096e1b04ad4d5a917c51b065b8872b0ac61da493f86c10e1649e2a53c3b3294e4db2ad5c71925921d52a5cd4b9270d56a61d78f40ab4f0ed41db8b4729122f8aad2c5212b3e147aad1c481004156862df8218ab3f1644904559d8d16120aaccc59108dd56563028672a9730d2c1da956129721594a9cc041008a15229c3d585270e5436ac28217042a06e423854b9ab0a558408881b9042a056c0f880930041527e93c876aa86b041c0868020a603010ca8652cda86a4ad2749d28917571d9c966876891bf161c2f347818bfe0d6a2adc5e309f214142768a85150e3a4c4e544b79756156c1bf8781151a2a2c25b949f14b912de1bf8bab0f02156c5468a8b086612dc3b89599151d12de1bf88df11ba5664547872b0772555c3b485750e221c3c35a956113961414899886b10da216498b87190df612dc34d91430dc60cb45394e93a5562a224b7c7272a1d1e065d5855b12de1e04578495b8b7a12aa3c0c55b175625bc5ef81870b9a06a41bf843312b60fc429c88530f024ad24adc96f0ab62eac5ef81870b9a06a41bf84331d26) (q (ReplayFast.packedGroup 6 0xa4ab68c5c711bd5b3e45481d8ad9b069497a4a038cce19a450156cb8b2a143491a537b87564dec94a537d83d64df291bd4150981216e1d592372346490442d56c987564a442d69238ad8f07ac1d192e0a6c3172c9b0529587560f1c97088110b5a4a52a5ec5950a1a1084233846f007e52f242dc3ab0d3f1d5c2d693808d3b1a7c34e885aad8b0e94b61d213247d5b061d181a52ca6454c90356bf89fa034c35084970dce223e41e888ea5371dbc94d56bda1ae403c1c69094ad770a7c2fe8242ad730fb42968576ad6f1a8437156b58b8e178ab59c5dd0a561cac89553a581be039401050ff8b2606449d2509d8afe521280ed1cf0c5e592a751d09d1d460d9c87f453b8502115c026437186e214ea6edcddb0a6a36027f5cfeb05660a9480e4feba0ca0ab47f556b1836a01bab57c10d28931094a2456ada26208f431f87489afb361c6be82b11b015aae82590550a6a39e299dc56126755aa6212806eace30274b3b9670ad4f11bc234863323815a962cc81d903b602841c152d78afe4b5a51dc4fd09f2138c51d56a3a47e1c9c1a896a191664b441ca4d298a4a172c41c491d923a247c01040838cce34a2040c0810002020ab4fc6bd0eb22dd4abc569d82364592b4dc1b5011a076229bc5890b960fcc3828536ad3317c42b19262aa6354c410b53e38a1e4f8ab4bc7272d2b1af4a1347678e561d9c5d5856318055a4e19583c0ad23165428685eead1f16340c49500ad1b045436484d8ad1746a412356898baa490442a85a70ead5a1e28885ef0ac2159426a85bf042153fe2e594feac13182c11282270c221b2c18c52818b924a028c1d1832c1116761a8859caa971dc4aa554d9835253629f5c58d27d559ae2c192ac92b316144ac484d8afa2132b33c68d2cd5591e1bf9666ac4f0894b23552d854a589a0dbc1b704214f7e151952c8a5316349ef416b8a5205aa376c5270dd90e4e31e8392ac0319348e7556381725802a91c03d2a4508c62c695628437086c11856858b1e1522b41c5972565100e2c88402a47f1c9c91f54cf831a533a92fd25f040d568e26c84d70852568ab40c5e309fe21b498b86e6a3a314ac8e8567f89ce105c25f567d8b86133e06084ceacf706cc0ef924b25b159e61db95929a8b0fac1f686090c0216446a256778c12180433a4bb387d60fbc5d956758b1e49cab39c3ef07da144408a84d4abdf0fac1f7851709553db61f583ed0c1218042ca85191a8b119c234809f0ce934c66a28d3104ba098c7b64f838a2a3e0a888c0a12ce1443e88790690da244427efc27b047d3ed62e0874c9ed7199c4744d459ace3f7c12a8fb49a73171caf74b7387d60fbc2968b7324e521866938d4510c23dac12f8d38ace30fac1f6859908d957ceaf9900aacdf3f0c80182b11fc93f0e15182ab20813e0e1f583ed013a16642344dc19b9a37c41538dc09a8b349c6a28f8304aa3f0ab36c27d2cad466e8cd9169254959ae16086b29cab39541b28e4c90cb26241f98990890302e443241098212120426a53bb882e173c2c583f3030e14e4426884b107e4eea1c9c54508210e461c985ad07211a3e326868f0c3159a62cb92b0accf15bc2af809f03bd59962178520acc752c42f448af8b1a22ba209c0450c72104ab30c99d132a50bc49d565f97fe2ff4a178b50abd3176c2ec95e8903b1af45a7421d843a2072b2ec0610145596e8e7874eacb305540764ca1844e0a7c3078020991b335c65082b11919579e02195e698c7316c63482a318c5595e31a8043047d595662d8c79056231a2621cc43191a0abc650565383d64e02b27c6352c9d59463cb80daac9f0a0c62fc03d047d09de13b8c5e80fb1f743c9807cac9b01fc3c987dcac9718143595649875e2c6ab23c609049a0082b22c653049d471e329867499271ddc3a54c81875e0eb45aa4c5f8ca630be030824e985b20c49a84c2998be316c12a8c28985730ac6498c2f04aa3212615cc2d04a609646154c2d985a097c640514fa29e1d6a07bc0f7238d590e217851aac8317742ef83bcac7f014cb19563d81660a62b1dc5dd0bb21ddab1cc685053158de09380eeac6b015cb19c649048d1aa63548618ac6307942e481f6a95315eca545231a46217a2b17c7c10bd147a68f48298993b331c64e8261191158b60148d2cac5700bc696562988b246d2b13c0b1053155761da955cac4b165c94e562389da130a4d3c9a9134e0082b10c34307bd21d601c814710e9587e7cb83632111587622f8633007e10429e8c4e527a1521e2be9486ac3705bc05e8020ac33160c2f55617952249f454956158eaa22dc45c884524e212fc2a985e4ac271af4a188d2eac23164c048819303b1583e2e492470bcd58366e78f7f056a4142b05c03f0c66117c2075609a17e40f436d90bcac0f1a3431d82c70d652e3e3348667171d58167ac96039e061b6c7aa5601858a010c07a55ff8cce244aafecf951a9e09547e655c18b0a17acae0886cabf710bc33955f981a237927b1c00b003203b2699c6390c7a1d42694c6691595349e694826104b609946934d299a52098c12b8d329a533d8c69455f79f4237fc157904e9e233adc76882571e2157d6387835a9fef0d0c0794de19f1a3fdc1548de0abe73e7c1548dfcabaf57ccaeb8dc3055636baaebc2ad2bad57ce7008fa30552403aaf8c2ad21d157be2c284f92439) (ReplayFast.packedGroup 6 0x2bdc5268afd293a5b42bf9c4792b355fae20d877ea8bf0a1cbf953d389fe13e45f2513d8c724702361d217071629345738ac92fd606942c686c315fe1c7444d88a5107e49c48fd93d315ee60448c8851715ea469c03d913d15f54f4e2c6921728be5b4457d8afd234e46442888af51a5e2be2361d2172fd62b24573838b27a62bdcc0d8afd1e4219ec28a8f1f09da2be4210936b08f21b0cb0084ab07fe19d29e9ca4d0b1a517c57d93d315fa171c9a2571b864e5c6ac16c0090bfe0d72c15c2ab1dcd601ec0383c2b053011c0ce582787e626aa3c1c5110f0560968dc8246b0474894c10d74f22921d22c0fd3a502b50e4e0248392af075e0c957581d856a3c02c0dc76f2a91229e1d388a7255d5e5ebcb930ab03313fc2f551fda3fa4abac0bc56109a960562a488ad24fd604e023823ab0231ddc794580f9a4a3b2c12a8ede820f027487f980d020e0082b57c09d2d5d54862c29520820f5acc083580d8b32064cbda55219022206492092712a41602e2e29344ad5f06d4b575809878648e4c03c813243e4cb2c02d2470bd54a460f29290b0074ac42b1929ab0030cc4bffc66910655ff61c28f18aff71ddc79c57f9868e058a9e2c09f27895fde33483310dc95a36210968cafeb2bcc0c48b1aaf5f1454bd741c7834a071abf9c0f902c55fc622097efa32a4ababf6c869243e4e2284ed33b213a11a2bf5c66915915fa607c9474afcf019c12757e5a1fe0082bf1c4f915924c1698285e4afc318e431b9272afbf05ec9c4518b81f2462a9dad3b503815f7619e86b6909321243ea8202afb701c49a857d9867a056abebd265268d5f562c68828a2e3142c8b8539d89f24e72be9c4ff09da302abe8c68d22995f3ea1a815aaf9b1a6c6e082ad05663f92049c09302b547be03491eea71f4e3c1cb57cb80ba00829a1c58926855f263338a4e878b0f149ac81faaf8f03446cb5521aa421d5a083c10702b5514ea2984aca5c30e9c0d692e0af8b145c8d357c38bf2224abe0c5cf01ae07eabdfc085274a0582b79c6010041071e10181c701f25bca203c4070a9d5ef619a83c4a13b0fc484e57bb819e07eabdcd12b09055edea9c80eeaf6b1014454953903060132a2ac4df28a95ece3368716a9c70ff404e94e2af63162433384170a4a20a2419c8330e2d5ebe0748164a4bf0cd407e925eaf5b14242f757ab8a32469abd4c5970bdd5e9e13f91bcaf4b161490e57a38e0a1c5abd0c2870cf55c0628b9700af3f155438c579dab662b12bcdd5b310295e667838d2504be3b2aa3cc0fd08e651e40fd5137a26e5e5ead987ceaf2b173c06883352f2707ec9ac83c8aea30e9c0d69750af230e8c1e1578f865e0f1abc6c58511315e2e5068bf6a6bb1624333935caf1319a43338b848f5b1eb4429578587565e12a42c5cb07e6199ca42576788e65d9a453c8a710360f0ab86c1b52e195e1ebc385552d8d5e1e1d1976c9c7337746a481291c715e1694a85552ed94fee15093faaf072164a4a578186624df6334937caeff18e420554858b125212bbed1d50aed5a9e210850f2d4d5dee1de909f1d4a0d8c7d6577983d60e8cbbbd7770aaa4a42bbbc3a307865186a308814aeeb5da454b57738b2a14342fa5771835a5b22bb7c6690e2d5db64198718aed713948b3576987e622c2bb3c4e509815d96333888aaec7163c93f57618b2a10842868468a3ab0fb48ea575f82f65a12baec58f2a725c42ba1d3772e8529d63338bbc8e3f2164418871f14ea11027a1c4fd01a61a8424a48b19e8622c47a5575b8aae20e2bacc8390f995d5e28891a6aeab0a8c7d45753a5ea2f1aba8c33525c15d3e31786728fc3087402987e0ae9b5d1c1e1574b8e1649faba4c70b0d5a1d3aba3c58d102220543ff8859252e0de489c836703855d162879188ae871d343a5870922854d3e38b934f0dc15d0633384170d42211ab9fc0432dd15cf6902824ead73182430987132d715cee30086090ce55ce63288672ae6f180c3058674ae6b17eca925733858a549ab98c6030c1608941118673051d5cbe1cf92b894e329c403c89d2868b12dc1a283e4ad7f0cb4b5f572d8cd23d5aa1fc04b287d5cae3349514ae53199c9aa572787e63d12b92c4731a5222cab91c66d2a295c86699840aaa2b1c9c1d89340a8bf1c140c4951528bd5c7e2fe86050ce95c760238240ae371a843735497a92e0ecc1bc469fa346490434f5719808e5bc22a8c5510ead5c5e30186110d655c5632891ce8aa319a42a85713824201bab88c58f24fe22b4b42570f88b222a4207570d884a4742b85c0c50b855c26346829e892f088c11382e28927124c2cf8496a8e344e4a38930aae0f1dc4b7253bd852a0a343299148a5934b2495750cd88ae4ef285fd041219a1b5c85f57058c760902b81c425011e11b2b80c51109055bfe07e84c0a18b410486286d521995bf602291c0a71706949c5561fac3e3a32b7dcf5f1e0e1b547ab56f98abe170ab7bc5dd018a02e42e18733053d5bd631b86390a9d30362bf858918195bce0388162ade318ec12156ef821e058ab76c11523115bae08a8160add318fc12054958f9e5252b73c42909b55b96395874cadc7048401056e18c8251eab6fc2a31d955b761d892b8adb70e7cac94b9f81fa2e7ab6cc6392a4904262108108adaf135c26d84210a455b5627d8c64aa6b17f4a9a56d382fa))) (q (ReplayFast.packedGroup 6 0x262c485858509da172490e4431838e164c0839625242e2fac2c281ad15ea07942e4918b0bce026c433886b23462164101871901f21bec1a095c324e5041e0e39217170a041c2c4843117e6165cb3485ef17ea13742888bef082e5202218c1070aae071c90b84310b2e59a42f784dd0a22283429b978b17fd28360e384310b2e041cb3485ef09ba144490b8a0d178d10c65c28557242e2f142188afc820f155c0e392170bae041c2cb9669232217bc5f68be517d214445f38af50d7a11cc0f283b30eb222cc3938d288e4b15ac0da92a68aaf2e142ab8589242e071c91e86670e3a1c8e8fe889a8aaf485c0e38b85247a175c08396692322469c5f68be512fe260c26e851107662bd40d68be7105a07942e786bd08e6154c2ab841908361d6445988b51072216440187250e461c6497e837d0e065a2a93ac54b0d6d48f65e28bbf2cd246448d38bc7177a13742888a0d941a2f028d4c4f30b8e29ba8bad17522652e162f09293020d29be2f2864990d62164b354107a42e19240838c012b1a2f12416c6bd2862475a361c6510ce9192608392170b0a29bc36186490b0a485c2e38b853066179c4358859250220b25c2c5c70c92485c2c284f90bca21ac42c946a905b4b5c5ff46498b0a485c3619217038e16642c285c7170a094432485e710d221ac90f885919f220b2324c5c70b0a13e42f2886710d61ffc920885915fe2b9c4868909035a0ecc91e87192d120df43ac87250e461c0c02d96330c9246a25c2c77707063ca2537c585242e2fb49408af4905b5f7c93f4107a42e20b45f98beb178a2bf4083843197fa15fc0c69500820f485c0e3809d178a264c4ca90ff301a041cb5780212d664f24ac14107838e603404e90ff242e2fcc2cc8993132a2e241c1866903be06d401096b3020e5dbc37d9273178a0d641a89583210e03e422b815c820f264c4ca88a3262e10c4083971b2fb920b60e3921714de026c04e8be50b8e2e144164a6f838e485c5378be5177e49d49e292e917e14f164c389892d5e0d040835275a42e071c2c2933f02f649d29ddc5850b8a1c14a89976ea4eb2bdc5c3c5c928dd29be2c292170b8e29bc5c393bb298e07942f3886710d2468c90f927502f64f1293ac5c70b0a179c435885910d2209c43391a3038e166490b96a50342080c07c871d0cc248ac9cf83f109f256e496b927517ed56e65e09275868249d48b354c78b0a171c27c85e510d6216490b946b95ce4b5c57d53bb977a2fa43828d38970f485c53785c70b0a2e1c0bd93bb03ca179c43388692346487c9e2d631018e035c35b83472fd2056a9ddc5c70b0a485c57384f90bca4d8e43391fd8ffe55025c3c1c70b26171c2c2946b24fd2e162c985c70b0a4f4c69c85e50df621a493f921f2fbe2bd2537c1c70706075c0bd85c70b0a485ca3785c70b0a5f8a416c585177a2e145f493d30e0a179490d976e8d872fd49408af688631374271968d17f1082e35e8af8838f485c10586c3038e2a0c21891912f8a2a441188a970cce4c8c382882c8863071c90b8a830d86082c54c85850b92179c434886b22e621649918a97255a238c47384851522585ca0086fb2ede29ba0e3c1c70d86145c8d395490ede464410592172da210c45ff8667277522c606381f48f7706949b14431a3fa50ca0e3d7970d86082c90b88b1298e145421881a503ca071ca1987b323464f120e3c58d03ca485c5fe923b10ce21ac8d192970682071a218d217041622c40d28b8708621eec5c44b8797fa4c3c5c354c783ca2faca5b8be89163082c361921711621454acf927d1a8a5254a00929d07161d0c78c5495801600740ca48b1a53e2faa361d2170d8646444588a93152213d43339495153652ac54a8511234e5dd2a55c4f5141952568c88a910cce13d4395876f256207fc2f98563152e14443b29485152a1ad437d8473082e1d2434d884691631b0c1059217295656e44588bf5298e2fc2458d21704161b0c8c894ab2b725b4433388b127774edca4a48b189ea2ffc1f993bb116214445fd56d197da531c5f447bb8b1a19a43dd92b4ab731b0c2c795b8a95716340d2919103ca485c2eb872b0ede4ac4c0181ff0be631f42b1839f0a221d949c086b50f9a1f3c3e887d522e64a5c42294ab17ca2fbc20b8856a9571634b68945517ee061ca7f46c38d86485c1058a990b0a2a4c2e794aab06b56c49425833a5022f1ac18d12b01e9606e42c9764aed356cc43546c38d86082ab68d43317d11b0e90b86c3253e2f1294ec38b1e51462e9a28b848d8716340d28185298a4d1c5f987b50b9e487c952420ba42e2934b6886c32322552428b929d15ea1dbc8d385610cce2bfc57d85250b1a06942eb83b311165f549a0889b082e16b48d1820b23162be2361d21715fa5b4452686c32ed22bec899886710d62164bb291a315ea1454c0d582f813e0d1cbd7581b834a07ac9e2c20301f24f12bb4d2170b1a243c485940115ea199cc0c93b710d5500628a809f24fa0ff4384846b0cde500433856d1a42e29342c681a50bae2bdcb688aff3036464457a866709ea34bc57c8511234e5da457d4d2f89ea34bc35e8473082e210ca1385a71055606ea178afcb02349fc2a7859123695b4690b8af7149a163439596d123221dbc57a81ff0be6199c27a8afb0a22172c1f9948515f21bec23984170e921a6c41756d1a42e) (q (ReplayFast.packedGroup 6 0x58c24a7c39b0ee21d424a6c5b307361d3a2b6c09d0b3207641f283492f5e5494120856d084611b423486610ca613744a68651185658c42e285c717212536298819c92931724b18456d873602742cc81d907ca06740b78531002e09041a497af2a4a5a9cb38860b129a0b949bb91430cea11b42b68948929b02741a497af0b3207641f2819d002e14c40b796a7013a0d24bd7859903b20f94a9296710c1619d4236856d26ee47fc4a4c60d2a7d182e1f2809d06925ebc2cc86030c16002c00e8949238224c40ce81d89263027447ec67524550f9604e834907ca2524bd588fd12612526111822506fe0a32498c223044a182c30189550cea218247ed84507ca088c112860b0c0608a404e83492f5e166447e837f0cea4e7c430894f1292253427185c72f4a1bec1cd951091fb088c112860b0c0616648bb81d7051a15cc0bd867508de218426e893117ca23f21f2c09d21fe0d242cc95df2ce2591c1bf97dd00360e6c1f281f316e5577e04e90ff06925ebcb4f80e501be4e948ea969b036a4b741bf84032bbe45f41cd809d06924e94b7781b525ba039406f91d5286a5ac4b1393770e9e1d2c35382cd0ee20f4c365831cb0c71984b18c58529f9483e0d681e5241e58c2b77c50f2ddd618642c92fca88f07942c285c9288d2f962c28be4b0bf16149eb569f813a0d240ad90ff301a50d2940c585035a4a049eb8ad4a50316141d99281159e5a7c566571598565c5443055df813a1664234846d029619d432996b08283577c0a057e9afd23ae2c2ed70505d208eac2dcfd907ae436ac2cc57f0b0a2f7ac2bcb8317024b0c56343b98772564aa26c5850cce51342f157eb88325faab79c1df03b6017401d961aa203088cb7982409fb3418c7ec825b04b2094c8808d5f1f5a615601e98538c6a0902c28cef906e63bcac27d44501361e2c146584d8a6214ac0ce584bb09641d4369906eb0971b5c36a9112a83706cca0d56cf8b26064cb675849a4fe611e379835ab08b06ccab058438366492c108816303de4b62a3ac1eb28e961060288025025201fa30fc61f043a0fdc41087e2b07f60fc18482e2b07f011cb82983d86120ba2c1dc1351a355836991818d10a61f240fa5253ac1a494aa50d67d294160e62aa8559088d5ed62c897b48d2b1a5414f58378b0a17aac19c83f2482131abf6cf7d1f2a096c7b24e659cca0d9c7cc560dafda58341578e00afdb0ad41588dcea4a73e8c929960cafd33bd41308f20a9174814a4557e38e561dbc3a54895830a2252beec1b322ed42768ae80f9066a4272be7c5c709f617a2a2dc5d30b8e516abcbc72b0e915a1e0b78194ab9f0284b6553fd877e041a990d5cf0709131e9fe84c28413044cb4342078412081c2ac85ab0b5a131c5ba875a909311cc27280fd0b9e03440f2820310921f343e888270f564c82bc5c1b3042d5dd6004800506ba181c127574d8012001c161829f0c1a0d72b8dc2c72de15bfe03280690aee074c1c256c19e523bd41ed8f18ad33049ca2f850317d558ce0c68d84aba707bcb3d538183525d32914c3a303d61614b609381298e468c09d9228a78717242f35307824258ca420c1eb0e4e4c1c2f5476b81fa468c41f93c3073e1dac35a8840a82b13bc9e1886728295126ae98384811f023ca2454ff8ede5a62267c5bf099d30362c28c0c8afb15f4a7f569b8b325a6a0dbc1ef036d07162c581c4a88713c4a2153b18a564ec2b71c47b0d3142760a080c7213945460d69150a82b03f427796e30bd6168c2cf8553040e5054b7f484981fa212426156198a025862b71c4ef0bd24f0c43356d18d8e136ab4ec4272d39494e1598dae971b494c2f44a05940a01dc5c656c78c6a1e2ab5bc24b05255abea9397190e9d101ea8f8407048538d61f783eb096135de6bb81351c695a36298852f06b9237e3d99297234621ac46f568ba2ba0c047d8563388f25b9a5c2c4ff1709570e93887d311bf237c2d19380a8bb517445c53c3907e468c07e8209040e15649e155b98a1e5a32a89c6550e2504262878108aa030e9c1e354ad8a5a52b2a63c1a52d8d520628285eaa8d710ac2bb545f89fe141451054418cce1b82a1bc4b1096611e429054319ef23ee41568db4a8531804309870ca7cb14bc38653c9822a142c9e3c47909ad4f16358874ea5d7566c01052db896612bc2a29428a54f0924b58523d8b22119a90ec5db25d510262048548a4371ad420a9440965f03f4597411b82365b8a8c5c32d2d6d427623c85071f6212bc35a93e4908321042ac84c49fb701e42234fb188f2141ca344d6388e603f4a1b44318e0a4c8c96d8716838f08b47db41078862071c0839625242e358c5e28723255d358e949843097cb1724bf685e4941b1c14a54921b2f651ebe6b18fb104aa3f6a2abc3412f9d10c60e381072c4a485c2188557013a14545068bc517fa1c142bf8719113a45cc99187ae941b041c2ab8515038e02742189625242e16143d78a0d03ca17242f3886710d2468c90f97df0b320274b52944526760684237945f0405155e21881c7020e589490b8beb0aae2fa25c2c4ed17cd28362cc809d07064cfc96e8573036211a4200819c8f5f16642eb8ae715f62bf438281ad0afe17149e387af02f6198484e4557977a45d457a4431838e041cb1292170b2610c404e8f830a2a49f41fe93830df611a4a0084211326) (ReplayFast.packedGroup 6 0x1f2e9b680cf0f955a9e0f88210a7234e44743569f9f220d948405391a72242c2a59c27d24654d362e6934c948309d4b224a27859e548a50dc627056a58aa4fdc58d268127a60c294b293a7286cb4f89fb13d207a44e98a2707722904b50c727075e47fab4fd53d143547fe1a896a1257528fe8ff83d9079e0f6c81d49d393a628fcb4f8585258e179ab4fc9d3147e17244f449d393a627ec90c89e893a727a4b4f92c5102a4a5c3b78d3b13a61634a6c8a1aad3f4a3c52056478b2e591cbc5567b87526022b23d6f3042558f6c198866a54316149504841a9622102b13c58730094bde0c292f6ac4322a4c0a560191525c42a2dc0e301d60082538c4e118ca516c433485d87ce21723bec77d10c528c6b7a854f24fe12a42c8942a940b29c4502807b00ea28c2538ca711541577e341963cab7f0a84359554baa3a19eaa92c565288d3b261b183671d91540e795838d1dcd52e631996fca8fb5dd4120546f8c6a471aa23c06d049e01ac2bb53bb87b23c1a9d2c0ed016e084284cc00f000e029a74fcebb1dee094c76a4e859d0a399c7d383671f193a1684c8e8506ca3a7a84cc36906c64262940c12d1b2548ae7838e270256369a315c00f000e028a019c62b06d200cc119520f9e7247fe7a083cd1e0d47662e08218963f162c58f50d98b324754010808d08d1435e0d981df2cf6053e0a781ef04213f6672b926d1e11358e41f91a303ca358a6aec1b502160842693c09d0b320ff4acf8515301a11a40c891d501c24f82615c1d72e1e469a5f2cf412b7e3c5a5c9c3cb07092e4615591d896533a441b1908c929f39841b18f16929b357421e90e49263108c236460b8d420fda2b6c47f09b50f9636a86db224501364a6837f2ce2114430583e5013a0d24bd78599009a031c0728931165205ec0e6819d002214c45c8856d129e4fe45ea8bdf0b962f945a39387073e2e4a5f2c94d0ada11441a4809d2f5e0f94305804d01ca031c498837f2ce22ca40bd894f27f22f545ef85cb0b3206740088b910a6207341d68b93aace3f6437d83cb0ea24c04b8a494f86fe59c41e993872d062d1cc2c87712e562f8a416c4e3105915b6305894d06fe59c40268b2902f60d2404e97af07ca1144072894f07a615b49c39683161e2d844038c18929f02742cc8b5d129d2ca604e85992d3607640d893a4929f0e6c92b456d86fe59c41e993872d06564c2b695032b1a3092498c37f2d062e645c98ad31702172c0c6932303d245ba026c94d06fe11441a4809d02b6059407c8519308a2ca404e83492f5e0f94228894d02b603e40b285190a1e0dfc1cd984517ca16644a7804d07c21d0417696e92a2e46dc31f80470c0e24c40ec404d813a0d244a6837f02b65ebc1f2845101f2059428c850f073661145f2983f009a60f25f2cb4717b62f545ef85d728ea11cc29285cb03d61f3441c87272cf22f8a5aec35924da05d40ec494f929a611404e834902ca14640ad80f908a20f94bd7894f009a05ecac1856d96c2540c5b5404d87360d2404e815b129a0dfc2cc969b009a15b418291b705c5013604e859903b206c40d0933b2d360d244a6837f02b62d743059671073661140b284512f5e2f9422b8c2b05c60134a5f4c2b82ca14640ad80f92c0e0c641db95832b1e2dba5f2c46d236e21825aec5992c020c4c43091b72e0a48aca5c494f8736253c3a882e907a60c345f28b6f075e2d725f2c3ad16bb435c82486d121b12ca65ae8b289723093cb9a856c96e705bc0f94b5dab062e024a6c60b013a0d248bb81d7036206d44a69671274a056c5ae839b307d2d761cd9620959f15fca3e494d87ca253404e81d707ca45dc0d88b5c88a30f9404e8451096e45dc0eb81b1159e2d76072819c959f11441f2894d869202740ad84b722ee06c40eb839b07be12dc1a4830f051a08dc0ce44518b0a02741a497af07ca182cb388451036a06c49d284bd02ca13740ad80f9036606842f2886710d221ac8d1917310b22534567944726464bf45904acf8b0a2b3c97e8ab0959f03e4a3a494d8b0a2534c2f92fd15a1253697e8b26897b17142e385c91619114604e83490b32076422880e5008e12f41cd82ec897b166404e92dd08a200140ec80490ada0d24072816509ba011c0bd83e52f5e12f42e49863073602742cc81d908a2012423684230ae2011c1a480e502b60024b38860b22861cb41a482e306120d641f087410df115b6036824f0ca611b225ec4bd10c25c54693862f0ad214bc2dc85bb0e1a0e6caa5874b07a64e9c61544bd958e2b44a818acc88a32d74228856d0bf602741a497af0b320f94b5381d902f606740089561049e0d24bd78b73159e12f455f8abb0b962532567c4f9172112f625e8b0d12b22baa25ec3b3035a16143a985c718ca58c4433866924825a245679281097a1d625b9d67917c92d76ab0856d0bf602742cc81d907ca0674008824f0b9211441a497af02f61614a37894d929a21848db846b09ba19a4b18494d964e2c94a818b2088a34b7404e859903b215b42ff83492f5e0f94b53817b0cc218bc318819d129a2dcc228816302ca03e4063839b0ea2253c1e9958516ba2524615cc2b157e2ad49dd8ab098572f942c2951497cb2b5458d93bb15e52d765ae920f28ea1f5445d92bb09da2c5a5aec4ed09f22d725c8c4ed16152dce2cc85310aee253c20f49558b8e))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c3580351ca2344201ac0350c8e61ac5be82ad1b1a051c33086250d060a840a980391d723b3470c80f301da1214315805703a2393202bc057016609141f3821f10ba0fdc374881f23721de48d2816702d20d747884035b0d62df41568d8d028e0a84011802b006a3444726815301da18ac0e8986c828f2df4c358147005605243058d11050a61b2305c14904f209ec68c4149854e3ad468b827f1de9051e5be82a730d6051c3238ee9028e191c305986b028e191c3218ee0828f2df4153986b0292051c7748149028e182cc358149028e386417c8eb0829309440a48b7d054e61ac8d286cd1dc63ba675a8ecf04d23bd2771c60b1dc33ac417d8ec68c1709e41338ed28293189430587e2828f39445be82ad054e61ac1508149028e09ec6c68e191d9b00e40a99464828f0a8475a8d931c3a00f40a341498542344468b8cf31a0a010c0a44d9196fa0a9cc358ebb1dee364413d827d04ce346c7988ed51ca310f401586a10c3d364634d986b1d7649ac68ac04316ff0a8411d4b7d9dce3b94c3c8ee9278261ac759869b05424d945be827930f63b825beceef047646f411e80050012011c01e8d910bf617fc31a8e511a2a123477585351dc62df412e824f1d992df65be927d16fd474e01a91d2b0f361ac759938d80960a849c653c1b0d63accc3f93c130fe61ac75982a130f252cc7755879b0d63acc150981330f23454c358eb305421f6c774843d1ca208ec00495d9047a3bbc2ff853531023b8e1b3835d1dc562061108bccb0ff61ac759869b05422ea45ca8043047661ac7598ee130f63b92c3ec63528f561ee14086db1dd561e6c358eb330ee09fc7724147828e5192c3bc2a130eb00f411d587382a64aa684c80ec84e309c49545871843a3b32c35c2ab05623b8434d982b054261acc37c3d70739052605a8148b0db3ae4c35c2ab1dc94d9615095d90c7e51ecc358ba904f24d92c35cb95104309e46cb460b9042182a935d26b1b313d2629a8f48b05760ac7995867850a07441c54c17b0ca619c1548c169fbf00f47ef5867b0ca3acc1569866b0d300fc5d258679d8a1d147654c17856a305c77658659dce0aa475d586384f244c2c1fd1b9043927464e880d301ae271a4e8c9d1019e2942ba3c7411e7158be7a9843d1e8d4f0613c8ee4a6cb3c8c1568ee4a4d73ccc1568ee69abb35746c882a31b19357615782a51d6534b66cc82a51dcd305e3a28ef098130a8407946eb885e02920c7c1690dd60d9c0c74ba997520acc1568ee097533bb41528f00972b364c6d182a71b212d8e588835386a62d8a4d9d29713631634935435387420d4c5538b110b1a2ea41e189afa78220524d6c0770a06199c1e3881510624a5cc1c8b1e8d0306a4ba3435396221a0451c8353183a1edc43fc873101b206c4ff46eda8a22242340c353183a1edc439881b03664d922fcd6cf270d0d4e2cb880d14720cd458885ef09ba0efc4d689b117ae27fc4088813102a205c90f87f922e6216498b9323183656cc604850d182e21fc33486630cca2e54050883f17ae06cc4d689b12d4a05ec0fa932d019a033c5db83530d0217e43eb8d2d06a20daa340c6b90d021b8a1a9c6ff06a61bb2340c0c70d021a0c261812920be346c15e8d1490ff1c5c37286e70df61bfc38186bb0d725d8c2fc817b10fe07d406786a2901b2c442cb85ef036626cc4d791912496053c60481d90cce05ec5eb843118365b3cad990ff270e008440a880d0f860e7c6ae810b0782078c191815b018e07f42d081e0a6cb4d941e14b63a4322d8a5d4c18517ad22c60d493668fab17240f480cf2c5d131e3ea88bb0fa2211407e86bd098d086e5d4821a909705ec458457d909615f2110c04b044160f677c83db1e5560ce1a5809b02b5131620b84eb098958f6b1e94a8b00b16142d4859f2a1d339636886db19c914e60c38538a7a31724934484b909620fca2a48a982224e1ca9c88a902b52146bcf95ba8b5716ac4284d6381a2358c3d393d0afbb00e4052800f01dd5ee62e6818703ed5ebe3ba85f28887110c0bd81beaeeb07a4aa1573582f64bba0a7c1b32496053c96c4141828217a2a3cc1e501a21394a3c572b9ac61efa94ac1a525291a463488482ae2b3ec418a915cae1f16fc28a840101ce12b2a27c6b1289d591e252897a9ed306ccb2346c38c6a1b0a431c63f2e39114e2bb845303bd17de8dc87e9234a17dc43147afae1e3da412e87aeae1f08ac13187ae99ff00ac67f570587fa12aaa6ac3bb02461db42de85c109b615cc10c53b5814245da59cd4510612561259bc5d51566296cb82858d166e14942e681870352535459c877529d62cc495d88b3116a45cc94b93b4ae0b296c55995a92e0a2ce2aadc0c50d1a556a8e2c66923895c16abf8b2ca6334a5ca6c515b8a3e49f4290514589e24c622a3c3a9078e204492092830eb2205c3d5881510b2151c59c86b5255e1af45988b3522b63ec407c8115166645144f856fd816e03ba8f4c683143602c48f456f58c8e1a0c3be56ef8d0602c406e8795053146568ca931eaa5f06cc108505f9b2604a468b505ba0b6417c366905ca35f46bc06e53dfaf72170a89ad1351d693dbe1568f6ea26b3b841548d928e4b06c439248578a4a4dfc3e488569f473e8c89a90e70d9a43a27d1d0eb21e21b6487b4f739ee654bc9ef8fe69ee73dfc7d182a71ee5) (q (ReplayFast.packedGroup 6 0x2682476c4731a522682467c91b127e233c476896d131a26d44d7c58d135e4b124dbc1e524ce4d1a49fc9b9136d233e48d9419127e25b44c6810725060cd44675419937226dc2ec859703665ae44dc9669136d26e64b6898d2596246a4b6c9b912d94b7e0f485c925bd26e6a9e893f077250644dc4f99a1163a3c1b18f9885070a0cc2a5443b0563aeaa0cd56d123526d61f5817b030e5a144da53ff8b7216cc2bb53398b064ce28cdc5c923354f06beb81f48f370b3caec40018f361e9406d800101fd4eb604f97f8a6cf0b0cb5d536584fe5ba29aec6832a594a6628287d4a4bb510c9a8524f825633ca446c1e90b160fcc06881871119079e0d495bb2532079a921c7270eae490c0f3524d8d7a3d7a909c57b12dd1e063c08240a3ff34ac12c8f66a2bf0ed489bc5df02225574ab08343226e16ec0f885650aea511c3028659053e0c7289bc1112aba0d0c18b831f03e24eb278ec6691e393da61a18227044a04441da83169e3b13b4b184e19a4da3862697cae514f3131c53c86b715c60ebc480890302220ed4aae95610686506ca8685652576292439388a91172161c5709271113e171456e924f1a5d29e61d48f1d149229e456b4f1d8366044410881e315ae1c9c8ff4f1189da1af4b1e4d2fae1e2b6a59ac3af14f33da495d47838b8e4aec45c927109c217a22a3c2110b7e457a263c547098e2cd494687752d064acc0ff857914f206a43c14a7995020ebc53c4b378cce4d0259ac4c70d6e2ccebcd92c4958b163c0d49367158929ee1d4858914f3199c393934094b7484c38e49f1866a1ece1d487598bda49722a3c4c7085e151c4f88f110b1229e45998a7b16762cd43ba86b70eb24abc52d87b311352cd62ea84c7266a17cc52d8511035234bc59a4a7b8ede4b247ab4a79898e5524b1287750ede296c35b8759167527c62eb84c70b12041c3ba96832aca07fcaa481ad0f0629ec53c86671a5e3d5c78e8a808f07493479484b706c11d660d492af1136490441f858907521d6495496890d6a2cd420a87828f67490441f84c72cd2165c59d85ef2552144459a45478f6659a4263854713e25e0c5084547ad061adcb348b371566151c59d4b37ad061adc263833526b91ece3d984c72cf24ffca448b368f67131c35b936527824ffca0c87b3226e2922a0cd13713b91ece0d292b70f654ffe50893f115014f0659d8ab30a8e27c29b2c4c70ede3c74aa752c98e56608a954c41709d21af49ff52a3830a55a2932c185301148962f68810a4271e244ff51bf8cce3d523adc7270eb51d6696487589ed353cca844eefaf861c1a6b1ceef2f9d2ede3828876963f0cd494147b38f662c7a5d8c4f11ed117b69209572898f17b4b4184c6905b13946b144c7898e2edc5d8938515ba1d4c4164bb1a3222ec435b8335237d47961d496a2a37f5b1435b4547866a151a5dbc4c7232217b426393850b2e03cc9588ae5176e2844068839d1b313da61d58206976b1af453b8754905b1adcb488ae515be48fc1d2882d116a156440194ed15ad2ec635b923f11664b449518a0a966306cc088821094ef5a5cbad88b2898f29dc5da84c7251e1ada53bd6690bd9283e1cf8f68898f5a0c2f642078d7a131c07e82068bdb17b453b91bf16622ec435b91e5141e0cd4a6351e58bda2ec40838b31237f17b45d886b729fe4a3c5da475ba4261d6a2f6d3850b2a2ec48c892b101e61adc2f6928f176d17b635b85ed13ba2b948b0c3352d8917b635b85ed22c24a3c50851618d6e034419a8d931b2e458414391bf0c4236828dfc2511b264584143826f050a36846c78cf3043a4794b164bb1aa6e29dc56d92b30eea163c5d88187033239828d2d2b30aca55828b1c1a51091423e0f2972b25dd42160c1951e9e3b1cac91294eb30413c463338b309df746fca4547ad8f5a5772777d1692a8536969b68da50f993ba693281c09dc71fe43da4ee180765062766d08124da3a1a763c1a926fe499495a4ebf9f9a09847df4e1986a242126d2d21f2a8502b60f580ac9b3b01242064d9183a607342bb4b7d842e08542ba85c12aad21762c985df0366506cb6796b928a1207e00d801f03e652b23bcc5cf28f11ba61d0908e8c8706240c28ae08c1707fc25b4057894a433201ac03500ae61b210fc633285500d602b80351e3a015c5be82a71dea0a84156821f1e3e051c6cb421f85421f6c13e86d91e41051e0ab821e80af00d45be82ad054e61ac15080571d763cb477b82790fb5015e02b81471b3a45843ed4147a8f646f4320916280af015c75a8d8d1d7e051c36c8ec1043f1294079416983aa5cf20a3c1570db23b0202bc14702d23becb708d92806b2df415682a730d60a846c8803500ae051c0b48d9330fa3bfa0b4c279296646f46d04147b0de3ad202bd86d006a3c845be82ad054e365c150965704fa3bd201acd9116fa0ab4153986b054200d4217843d0872051c02b8169237a08ec01e8cf282d309e413f8d1680af3ad46c68d1100ae0a1401c92a88293164c9394147b0da00d421e842f16fa0ab415382a11a323bd46cb827b007a61ca02bc15302ae347a01acd9116fa0ab4153986b028e00d475a91bd1b2500d60a38d91006a46f45be8d91028e00d431282ad0d360a849b2823b144e08f46d28005008e33cc2fd8d7b23a6207c8dc821d049e363a01ad86b006a3ac417d86cd1d8d) (ReplayFast.packedGroup 6 0x17340f483eb07de19e419a83a1078a031c06880cf135655444ae467991d21734475833509e219e42ca83352d8a1764420923d1ace26d2475d37f26b227fa420c1e9108223aa474c927118613c419a8679122e23a446c968f120d23a62788335247a24bc1d285ed0d7a22148e286e511fe198488848cb91361c623d9d46107910d4e25d80a9119e0d4c48f892711860cd4476923d0f6624ba1a9c4bb071e02a446781e906a6274c4df833509e219e44d485cf10830344bc946798b2a0fac00683ef07da006c28984ad08ce11a425580ed2cee0a24170904c86a70e3c05484bb119e00342c883eb0a92007c93981950df605ec00d928f0cf227144da88d506a64a0c69d80d101de4bb233cc6790ff2204c9624679a47a44ec4ba4353938a4a0c1a944bb871e02a425d92cb0b0a247c4618591290221ac42c858507d633e493944bb8152233c2e292cb118613b419a93030bd10e3e1c783eb0976164c2a4927302f61bec33c85850e32227445287f924e21edc89d89068cf30e3c1f584bb0b2649cc37d854902f6232caf589750e2e146e44e87f9227512ee465838f2e760fac28d95eb11e2330c2ee872b124e207c33c85490a9e158c93184bb0e863a6233cc00d003e065228dc8cf0b0a13b42f58869243e146c0bd929327a2244a28dc86b07d6153c37d851b2b6621ac94b885910a212ec489451bab6623a225dc18511dd0e3e465838f2bca146c0548c0d2e7612ec4d183a12c1e244a25dc3eb0cce442425d91a9001a007c00d8015134e1924a5444e7913e50eca2a44bbb04e26fa1c7c8cb2e76233c3078609071e268433384bb0d961ddc4b489c0897702a4465838f137e5f4c25d85df1342199c1f5800d07de007c00d80150ea61cac89094ad123a078c3db85c910d221b490f931703f619e4a1044bb937e25041d18841138217744a4438f8152232c467838f134613b496394a8871f149446580a9181a5cec467893d1f32171427385e510ce21b498b910b2242177c920923f119e139c2e983eb07de183c309801f0036199c33c84b1095603a40ab814b125e240c14f872b065652b46228fed1c6e0d740f184bb20620e3c2d746798c1e006c34d86b12d021b8414f832306561ad433c895ea2430fac00683ef0036148492e510b8152232c4678f9909ce30342f2887310365e4447d4f999196249a49ec0a9119624f2673c3bb2abd330e3078609119e2714365877712d31af488f493da5963034af195eb0b9a233c20b92c51026205490f8859106249a422085350e3123be4ba929312d1232e46788cb247a5cec2e9800d003e1dbc476819711de244caff88d9082e339c48dc1a92fa923be3b7942911de246c3339449219523be1f58f6b11de44847558535221523b61f5800d003e0654b4248cb8c1e1824365973b0152233c47689b50d7a232c08391bf127926d64da89450746497c08388d491db02a430786090d961764b9d88cf07de14b466185c303c63e64393923f0d7a232c45991bf1e6a3d7c2e983eb0e8a1d0caf7967511da267a7ccc5d907de14b4467973b0c1e18243658cc30b86078c4d286671f323d5a6b4c0a500ee35a27ccc9a50cce1624497973b07d63cc43a196751382489c4be4d6783665ae2661ccc3134a199c6b387391e61359e49783eb001a007c69d90f511e61cf4b3a89c1032e061c7554cc3874a48fc35e88bb1036330c7af87390e6e43dc6b0c6db078d330e88f873921e1232e91f88b52b660e9446583352d85311627492e292973ee470982a9204d2526395881e8cf30eec088831c8387164c2a440a9815223244a4894b119e070c4ca858509de3e6498241c38cf259a433c80a90386232233cc0a9188a2322054c949198626546b3876f12960fac00686090c02005499a93f92a9207fc47389850cf202a4432866d00f635826b3ccc3132a4b342ec8d6727cf06cc2cb96b89acf233c6618995133a25244a5800d0c1e1824300801511ce3db433a86cb0cd21af44c280a900f6359a966c1071275330e4a4894b261e243a4a4c8cf1292232466188e7259a265427693e728314b362ec8597020e24ec0d9923d2d71330e0d492cd0b1a06ec4a488c9119e174ca2e973b130a105c4148385198551764678f6d132a13b4a0ccf992c614faeb4295272ce94b364a488c9119e0fac1f686610cce26147b6809f132a11b42768591132206a4966890e929331144a4923d03871dbc47393eb0b1a0fac48781a9111622948fd943303865d7c4c853eb91ce049c1f5800d07da006c3308667130a1654236915500e2262448780ef01a25064b3a86fb27d5506648788e7001a007c4c88197030e362a91ec5dd0e561dbc69d881e9293233c2788995121e48f4473894927cf19843339111130948f648789950b0a233c27885c90bca21ac94b8859024e0fac1f6897127ce50cc44586fb130a2644330915b2479311646784f1133a1c9c35e8755117249c4622983713293116467899d0d7a1c9c3aa88b5106222dc422931721162614459860f0c121b2c09385d3001a006c48781e925062624077847301a2173c6228838a5070fac00683ef0036144c92ec4ad09561ac4076508b89e21624333841724b93e662e4890e9ccb3e6484583651cc942c698588fa9a535a7c85849b9a8ba4aea4dac1eb03d223ea4c6c5c10e9125b61da93a6927f0e94ab9491b9d8e))) (q (ReplayFast.packedGroup 6 0x2a21f3c5890e3d000e1f38002965f13c4597453b851614ea622c4fd231530360d69496976b172ca664b758b0660621fdc047032900de01b83fa898b1d545ba84c4974f0cd497083c70b46206493894de8bf306cc2fc420595e60e7c1e78ba7040a2f8a5d3d68303fe2a3ca4d8be0840b0e7c0f485850b9208142f34ba5807251925bec03901725962539c2812dd128be0228413095256645d249c182ee479a4dfcf5f1eba1b347ab49b585620acc6c649af974e41fa4d4cf97056636b24d1c9a31a6a3efc1328fcc9347268c12c825b1a9d268e69f825d207d1e7e4d1879f2fd9268e75f8f648f3f094c12b903e8c87089cac2820d1942005408e950c8c17177c2e1856b042508361138007003602fca8641b9847a08ec2fe8007053d000600080c5076a56140dc830d017e048c08e811105e61a5414f8ca10bfa1814306868d0f3e182c07c95852b260d7410683d90e86190c4d4947b007a03dc4d181d714e6272c5258a89150e2a341969324934751ec07b8f2313462b5c3508aea93530a3414780990ce5268ea3d822101ee3c8c28f8f1f147626a40c38bd28c873994a3d804b007a088407b81d70526147c791864312be268c0c28e5b13531b743678e7c93472c2c5868b0f13ca13c4a0846438a3e268c4d486a10c8526a66c1848b091a3a9a4d1c6610a3e268c4d480d11476367a4d4ca57097a13ecb18495f94a255b4553420dab26177c1f184b70e2614ac2e187492f6a083421685770a7e257a4d3c6272c59268e4e389a1aada275a4afd7b5229256942558a2f30964462305c7750c160f8a3cfc0010f3e06e247ec4ef0fa91e7e05f829f0d1a18142fe82f3061a19d425ad60505970b2c36886d51ea50b2e78086cd1dfd08d62cc809703b106e61da9585000203142ef8215042e16ec2e081f12fa245342b981b92b5a17f430284db19420c7c1a183db067e54c411a80f3008a00e425588fd0a4108d61ed80c50ae6136c07b851f12bd03de2578521080212c2000c00101ee0b0c1da9585134d03de00089af13420c3415e82cb05860b2415083b5283656141ac80f71b2a0dcc6cd40f7ab0a0d641df823513520d8c1298f1301ee387a11ac2170aca56141ac83bf046a0f64a7a817d16fa12d41299850896b2e045638a6d245a2e0a11acef51e46268c71040f781ee286a081c3631e1100064d789a1057a0b2c16182c905423b3c758830d044e363c76d8001079e3b7a000ce1b025602bc100958506b23b441b182350fae1f743cf8001020603fc24684b500a23b5c0548d13007e54324d7c9a1057a0b2c16182c90542393c1868e53077e35ec72e8e4d1c2e268e313825301ee58aa4d0c2bd059626841da9585134526a67298eb506c60da477991e71e09268e4d193bb1de9268e4d18f5f07b23c924d3cebd06e60d6475b49a38da20d6479e83731e25268676e8ecf0da23b6a4b4c42f0859257e7af8f510d9e3d724aec5ff2729252636494d492831b240d983bb0246535410c8571279522560ce8021036a22820fbc351075a07ac0d688950317168496a40cd8b9a03340c581f6927b512c47f491f8ac647b2483d42f125d23fe42188b5255123c60c3950a91df06ccaaf48eb8366164cb5c48e98b8a1c14bd2420789e2081a46ac3b3229e4db2467d36d0f9a487c9a644e78b06139a33cc5c708e65852228c66b26a102a605488cf0cf2114427688d510ce60da46ad1a32482210449783b92161114646780a90cf216142e484ed0bca219c4349241243e210422888d5254a12ec4be48d5acf223ca45fc5c925f11146054967908a2233c05486790b92161427685e510ce490442085e111aa1f544af839b117e5cec29089a50cce439a45fc8cf0cf217242c284ed0bca219c920884108a223543ea895f10d2487c0f485e1103e147c35892771c69207e2cc83eb07da119c23480a12ced114646780a90cf217242c284ed0bca219c9208841103e16647c1809d08a259c4af6837f276a60cca1c81a101f2617cb3c8944903f233c05486790b92161427685e510ce490442084bb103e269225dc5dd0975207e33c88cf0b9202a42c284ed0bca21ac418866726725cec1f5860f0c121b2c1a198451eae3d5463a8eff103e1b4439b962e90831c9ca0746798cf2233c05488410c1e182445f86cb11d227043ba924c91d302a4b4188ec917f23a40544841908202a446788bf001a14cc00f8841032e02a4467860f0c121dd447486cb2a6e5cec475818711e63dac4b448eb9d563abc33386bd134923a62ec928d129122fe3ba88bf122e54dc1f5973b122657fc9aa48bf91b2003400a91552e76244caff84e92226145c6b488c290835a0c0544679924e02a4b3c89c52ada25d22a6c5d30e4e2ed225dc3b912910e3e2c8835387d6003400f81950a9102a61c780a9119e0d4c25d92cb09da0e842a6962711b115361f583ed0b3202747c1846d122e19844aa44bb81520e3c1a98f6d119e0fac49381e9097626fc2c88d450a2a26ac23985cf0cf2210447889af258a05ec40a942d0a99210690c8943107306cc67346798152233c2e9860f0c121b2c4e287770e4e48fc35e88b319da20e225dc9272ad625d21e2c1b325b90d4e1c780a9119e0fac1f684bb06a623a40f483c511a2165433c923d117e4dfc9b887c3276e01c4a0646798ba623549418727247e5c9446643c591d2) (q (ReplayFast.packedGroup 6 0xf8c1d788af0e8a40ec36d90b4917f1f541dc88bf17c64c841d78f1a917f07a45f283b90736172491d8869243e22fc0fc81fb02f636a4000896b060a1d0c10b856524fe48b45f04da98736031c5d48d8f0e8a44c40be83e297cb0f6cac283591b5254c41798be49b530f5c6d4833f07720e6cc2b8f6f041a06e414f971f1e413dbeac2835907b62f926d4c3db2b0a0bbc9924ba585de00024b5c3050bbe0f8c1068215042e05f414f85bb0c0a363247ec039174a4e9241ecda910791f561da81b32d06085c7b787d5120a25ccab08123118a23f44b54f6f824602a23eac1b30426078c10b920b2b0a5a0c1dc87d515e22f8cab0945110ba4aec50e8bdf116622d406785cd243e21640fe817b1f0a08d4c2b9343179d1f560d9821707723dbc95d88b924e21f54ab081232586277c2778aec8fab52a40d995852ac221744e987d515dd3dbe57995610246287c47e8bdc9cdb1dd4aa44e6ba7563dba6f4c18d030a2ab26e4ce6d200a0d9c7fa4d7f9cd60acc6bf4d879fe2372415990249b03360415282ad1cf536066c082a71b0d371e81d82a7054a37a26e0cdc11b8d3dbe84292729b7f0a8c1578dca9b5750247c4483d907a36ac15a8f6e9b5736ac1558dbe9f033fa47c04f97acde3dc67b882a71f2d5066158961e96532ca47cd5417856237c29d4c72d27521a5280bc3b1202d50467be8e7706c640aaa06c017001203b2a04cff305523772a01d07b056a37729ffd2b70f7d4176a3681fa9fd341741558fe8a7db001ca7c5201817248026dacdb51f120a947bc4c9b8566326a4e0d68d13814f464d48f7ca7830acc7cb538fa1a63a441b48f9aa02f07ac9c7930a9f57522455a4f759eea3eac15190169eeb0a9c7ba53bd8c7e51ea9d7d03b216a0ac47c95371a08e401c15182a7054a3e6c86893011bed4c2613692329fcb0d6c1ac860d002e0a7a7e1cfc31fc927064e085c2a25306142c693c09abb1dd4a7592b32d06357419689cb142a199cb3c88af143d35762ae93bd0eea1764894937105421cfcaad8d5c905f11cc20b86672612172c4175309ad2e2f825dac473176944a63ba85f32a9215942ae93bd0bb20a840aa93710e7e48f4894974f01ea4ebc00493090d114dc63a4872f26e14ef63ba85d905421cf43a393bd256615742c79535229a36a4895803901da552407a53cb83fe1c329dec7470e7a1dd42ec82a1064656a4a9a92b329d617cc2ae8565229a36a49d7867b02fa4ef29d7c5d922560a8419193cb275e145cb8080f50b86002498453cb82fa0a529d7c32d064e28029cfc323027604bc6bb53958646571415882af1c254dd67a98f4708723d329b8d3711d8a0a8c1578eed23ea368a9b8c03523ea26d29b6c6cb09694d9e88896872a7d4d962fe947a9e433b4c79082571d71247e48f85f0a6bb14242f9535983fe06729aac5c12add4ce62c28718a64b0d645f2531987420784982cf7707854c0e2cc939ea5f3026c1a5984f051a18d414952ed8b7e039c2858113095a00fc0ae525f869619ea908c47926e93fbe2d095aa9f0b0dfcaaa81d69bb321644189297275d20f66d48f851fde0aa46ec482381a21f1c41e94092a851a8e33385030dc91896312925f10461a8a360c6c124220672971c6cf0dae3c0296ecfd91d720d9479352cda7fa2daa954c3cd2b2545368a6970a972b2ea45ca52a78ad25282941d67d043149de35584b0a4c741147be8365205545feb3a917f2ec5497e312803107ed341692f81330276341292fcd170262387292ecefd1a3e493609a8d9e9c3f00fc70f523d8bf6592a3f0c25d0fc1489e058825505521a123f0c0250fc1474e01a8da31dda0aa47624e938c6a09f433a473381523a4c36547318e621ccc362949ea37f0e3480351a9a72236c46944f0baa063c2a84dd0db2bc2426a8c5c225044e0c624d9c9b30f85453e0029416a277026c2ab513586b6426a0c7c18f1a6d44860c68185152d444600393eca217062457d4e8f83121c1474750b1916221aa828c6330c6249ca818c67b2159400e0b693fe9fdb4c643e14fbf8b0e0e84b074f9987423caa0c7c18f1fa5132696c81d8885b13242164f8387223dde4048810831f098c7b34027804e063a417c3f3105d3db60cc94029ed70eec3bb4f65891a333a7aac4592695337e62b8ceb0a6a337a79ecae507662aca792c5b70a5650fc3d88457095d1e569ae879501b519de21786769dbb14bc29595169daf0a04c294ed18a5614c4c144ebf807e44f2412c7dd104a225a758c15902aa0b9a30fc43d0c3d39f6297852b1bb5393e028812f00fd38de020984c9c3f16dc2959453081914b601c852d0a6202d4be54e1b8aba5be270bd0511b9e0ab47f34dc1af9a370415290029b8f5f348204da99b520abc15982a51eed36a66d48db30546371a6d4c2a7056236a26f5cb6317e9301e60384fd09f228ca603ca2d0a0a301a266c5db0ace13342e144879bda37c42438dea9bb718c438647eba86e148a342c6850fd5374e34280b10fd758fc3f582989b2b376c6e94d8f9aba44d26c6c5752a49187e015861e9ad30b0c0dc48f18af623c26b3c08b254d14e62c085389723163cb00462d8c4e2e4201bc62d006d34fe15395de9a6b5d349b34cff80e233fa689c14b2c8d33b631491d299cf59cc05444cf8b6e133a661c03d26c931d6168966c97670b7caf3471f9766) (ReplayFast.packedGroup 6 0x2d7e9558b12961b1af4b114aa5ab425b5a2d2caa51836169460c92c316192a965528b5f1fea59e45f84bd3a9024914bde4aa5961a0ee42d28c1925962fc24f8c667115d169681a8b5f1fea2fc43ba89f1154a06945e98c1b0baa403c4e9956527f2304c2f88c050d7a13a420b857911fe20ac2d385a4a06b2f4c60d900f206a274a807cbd3183627c455293f1180a1654959916117e127c65e98c1b2d062fc41d4900f13a60cd44f89691180a1624333919693e3274c4f88c12a01f2f4c60d9683201e2fc281ac2092322304c6029025ab6623fa5e9d025251a2d7ca9e8bd2a04b1dbc5f88b0d17a63fd45af8d3b154a405e0c281a9074244fca5795baa01f0ea47fa8b5f0412304c912931aa00b02749814ff5a4322c327f8c3bf2452041c4e9407b89d25fbc03d4fe9a1de3e8415a8dfe8b4b1694a134451876a4e1a03dc58b00f611427e1c193112929de2ea87270b9e21042398a768437165c0d981d8806f086c01b4fabad0a12949fa4f9b8452088c7424f97a242442c5264f8b82c600e40b04e4dab3611e47264f819cee41141b3902a9efb164c0e896209eeb14aca9c98309ee31bbc3894e5d9cba42327b7c36920693bb61bf94449d8b3b2c78b984724da3a3e7b083691cc139767cd836521a5394e70883671bc53936002800f01e9385e2b085630cbd375e21e87e09473415c51c90149b773aec77382a31ded36de80a975520ad134e1f683ef09a602a26d4c2812cad364e0558ba09abb0c340ad46438c862b5a680d1c92a1133d67c88ffd054640e263cc72d0e121d2a626d28714612f9682a8e05054a404a5d4cba904b609646804ba999ea09946dd4b8399ee36dc12e8dd694730a94703496b9c2e25ac51c82a51c0128e6807896b85660a9c6e148d5802e002407a48838a56170a417c00b003a0672243c18d264645b42a542059f2e121a055c64312d6081405580f7105e2354b418a5d1106272a46ac0ab0c8620bc1028be50156081407b8b47143a220e1d8832d241d20be32181e912d6081439380ab01ee20bcb41888306861f3490f8a39168e5f045ea88d50d6a1af49e48bda91070d0c07b80ab040a190c4b5882f14725a0c05588829473190c0f482050e4e02ac07b85c924a23c1c1938b2102fa51141f1817b073e4832441d30b168d20be52e9251151a39b4ab2882e8c8708140558faa840b59e4102435f802200140ce4205815603dc5a4820515e625ac547968317c617241af817d268a2e0a1afd68307c62f8c2e48b4903d61edc434921f068607ec0678a1e81ef0e6c3ba87710e8a0f641ed888301ee0d7c5798be312d6190c54749b58faa02e41924643a9ba17240f2938903f65f040bd80c7019e2ea419280c5275606e425894451471182e05c8ca086bf54f407bc88307b60f6439c87450ee20f3c3ba8743073626d46d4835f163a182c07b8a588c1724bc495958503664e9c477920b042e27b4b7985050b26166458d8b0912b228340bd8f8515a90d7e6c98e4d155e31340628643041a0a7c305835f18f2357452180cf1b2d39360f489c5138606cc9d388ef042e290cb7980cf0b2630940c685cd22de4c8a6d4cb6f158636a453483512ad62db42c98e6b24fe49b46e3d02b1f160ac48444da9a3363bd436e8f22936b220c3b880ab1691220e1ed8883015626d40f581e91569364e2e496c11e461b6c36e96309af700d4791478ba8a254322b6c705159d121e7e18f7c81ef31340628643041a0a7c305835f18f23574106829f0d2617f432180c501ee0c14000817b0f164b7207bcc792b0a06ec10b85650ae6528c2b6819901ee39947478b0d0a3e4eac4e980d3090d357689b80938222024a63cc04100863992626d585037659bc6e08c4d065a3dc411193ab07f6010ca3d854f1d1e18049c389d2989b57247be835d0bfe51ea441c3db07b21d141e7839b11052d162c98e6a91070ebc9678883275d26d61ec8745079e02ac3938b45156a5b741d889b4968b02ac1e78b450eea2f9450e8b47065a0ec4c1e4be5a4a24a644f94b458e4e02ac5a292510f6e219c4349241243e503c3aa97c116861ad49e48b40968b1dd40558b4707621c9c1e7874507b24ae44dac8b325a20e5c14b8dc71eea3e02417d5a92d064acca7585f3150e2a242bc8a8509ba1a84b3c882e92d70e6c4b587710e8a1ce41ed89b5006a2e543ea8c7918ee44aca61804328f64eac07a85fb0bfa18d4908936c936b02ac4b583cf0ee20f6c1cd87450e722d143ba8297136a14ac5f295ad0abe39acb2a4be583d212d433088af16922f8c0d2985f0b1a17249e180f910d20c7c90f930903f6031c1924b45837614cc0c381991896394c6268e5d006a0acc158914d1af64d947264a6dacaa170a4dacb452cf2156c5f047d5806a22fc3ea8f0092d706ec9908f28917f00d477647d585463b122adc727202d0c9619289b51d8a0abc6d143259d6a60746c940ab876a1f545f2855b0eea53aca9883e3022205f405588bf14962ba44ef8ac700f60c9468b48bf8ab60e6c5f2877507c605f4959856504261704b5685f309ba54c4091811101f253ac3ea88bf02fa163c0cc877529d635740558e531a2e061c50248bf950a272c5448a6d019e0c9403c931f26ae04fa2adc7d5077222fc5258a8f151a1c9c2e48585075e4aeca8788b924e2156a45fcbe50faa0ee445f8af32642)))) (q (q (ReplayFast.packedGroup 6 0xe849628811102a205c3ff8859262e07845cc866925fa5dbcbfb86e70aaa1aec35c8623227e0de41ab8eee83c34b14409921f102220fc40487ff074213c419a8251154a2f7c98c914103c216a42ac86bb097d2a960f490350b422f4c5ef47738ee629969478c248ee720e43b94707868a1c1c8b7475597fa1e9c3838bff0b0a227c4339241086629940d98aab17fa161444f88672482121427c85c903d24ae42a68727073e2fdc3aa81230d6a2a92555d72f11dd29961a2965e8e0f10ccb34834517fa1e9c2c2889f10d2487c219870710725dd44e94707868a44dc5fe443388661c1c1a28aab14c92ab6aa185a494cb48645328b1f251e2ab25b2c5a12f752c7e1dd876f07420e1485c4aab971a1c1a219c34508663fd45554893963e274a219c707112610cc7df81a90b9e4bdc5ef4b1f83d25e523b9c77316d622be58f89d291271c1c3d38aab086606a45b247078e0e2f32447cc45111e3d0a383c345152e07a438385cf1126274c9f884fd17d22ee45ff92bb115e153445a866117ee4a5c97996ca9773165495848938e0e2f645a8919104122ee45f48bf717fe29f43b786b5123d1c1e0d485a517c2274c9f88be922aa1dbc5ff90d3166a4aeca4688af116a199494b88030a520de41be83570e0e60fc4494be18b4a2f645a8919104122fa4aa48bf70ede40945ff4bd9ad9a4c2c5ff87cf0ede21649fc976517d12f361a28a9703522ff4a628bc2977308248c88bf729562fa25d6c4e32af12e360d4858d16cb0e849628681161b204440a87ff10b24a5c1be837925fa1c64445852900a60d5c33186650e0e60944494a8b80e2481a53ec5d30cce13a495784171136246c41f95bc8f83163403b93ce8ee70d149668bfc868b1f041a28a7d157e1dcc2d2968307722c6458d85c70b0a13e439396492a1d11fe23f869894fb1f041a2968316321dcc2d285c725f64532322c64505c926e60da81de8f830d144dc87730b4a29f44e987c12d064b0c8cb47c187725a0c06881e90b9e30943e0916c94fb26e4c22834493730d14b418a7d0ee616942e78a8b16d613e4b4189b916d52a2ea448a7d868a1dccb419679184a169427c85cf171a2ee21a2c3451619281677e8f4d0db63d2a09ec7d10f5604f21a2ca7d15161dd4a7587730b4a46944e980d11b4e03ccbee839b1a4a0d145024a7d83d229f4b3c8ff1155929f654587730b4a2eb45ec8a8b0eea1dcc53e8b652ee62f34b668b5694fb59e44e98a8b0eea3084bb98a7c97b31dcc2d28bad13a6173c5f0967917b12f86272854d88e615325ecd16316d92eb63ba93f92aca2f645d68b65ad9a2d925d6c7270baa173c2398be1175a31f4bac4be1a9562d5a5ecc7752aca4fe45ec8c2118164b24aa74bd98eea4fe4b3c85d3181e199c20b8c7d12352f362d289d301a201dc6d397dd1a492ee69858b6c95435b5c28f4a8b95422a2c586caef161a3ddc58d4b0d877254f455f4aa196322aac0cc8bdf030a2c343b895931d420f2c7484a7da7e2303a4f8c6d3209d1dce5dc96830ee62ee49c28a7d14aa27c458d4a7d97721dd45dc8f2b15421dcc9c285f10be655242bc84dd0a12274c5e6839b14f92f360cc954517c22f345ec866700ee30b447f477397721dcc2f885630e564fda550cbb92d062a82554c3af1df12a865dc96791542295458d938513e12a86b3c8bb91e564e1405587751cda5ebc0cc89d309ba14241968d932a8a2a8455481c98cce1af40e488409b2737a47304bb99e5612143d38d9307362ee26c9c4850f4e2c647958d932cf230926c9c2a12ada364a795cf2b0eea3ce2262c6bd09893cae24287a71632465c61283b916d60eb41db8f2aa32f55b45ef49f193e22c127f8d48914c93dde59a8a54961b2aac59a8c2495a316145af47a78b4a21543d38ad1161a2bec1d08b7513a65e3441c8abe97a70e841a88f7707812dd62c28bd296bf5274a404ad194aa2b4455f8b0d1fe22bea586d6790f4d2b465868afb0742491c2c3912d16ea17ac56889d2961b0ee43d34ad189da2d7c58247a796361c9cb2492bb116a22e445d924110b249c440d8b0d15f61e9c4e9858525fa4abcb498ad1160a60bc57047a78a0a1e9ca6f94811626167c2a99694961b465c8e48a55308a2c6c95d88b7108a59248e48a55232e274c282941b01f2048c5899805161947262c38b1b2c924aec94788b915f649c489689d3257622d44018859035222bcbb292fd06fa19845828ad1048a027c25b834b0525466e95b88672902155497a5197957e522458d514dacf22c6a7bbcf77072942d6ac29451042d4116393923090ab42d48a690452596465c4e9916d10d62164434921f0b9207a40fc817b03664abcb528be88b4f169c394877f035e106c42a41e186a2078489f839106ee16a439485590efa13028cbc83922df2ffcab68bc2a2db1724a6f514da16a4b2c89bcb7916a14486186815ea21749445ff50d3875e0e845ff50b5acf2411485a81b325861edc43588590b0a17249a28b9b096e4ed49568c0ea16b4b0c5bc8b6ca0ab14144dc504595164114abf8fbf178541165458ff4a07704d477a4a8bacf22a2a81ac1e92f75403e1cd86b12e0d3fd69658a9695172a2c5f0957f15592a2e916956d1515306ebc68abe8f4f14143d38867110a586484e8b0498330cd496094de9827136c0544c0581c24da25f8c4a505d9) (q (ReplayFast.packedGroup 6 0x25f491f88b510b2208c5ad8209255e28525adc6af12fa21e459f91a709ba2d0c91f88b510b207a45ad85cf0a9a4abc5e54b5ba55e2f225a1d625247e22d49c295b3142925f68b08879a4321abc59f8879232207a499a876f270a287cbca8bd690f31abc59f88792cd22d2243cc1e9167e1abc2c783bf266a06cc3b796cf234e25e44be8bd12f3a287cb128b63029e435cb8885cf21fe05ecad987c303fa21e41c14b3f8b1e28f69628811102a1ffc42c8a3c953f09248f44a3d874233b489f817b27e65e7a4f9c76f0be5208e4f98b3f2c4a5d5c4118b40936f163c1f580a90e3e49cc3a095da917b487cb9a9710904752ac5a146af9f7e1aba3b3d6b32f6d1abe41186af0ece46444e58ff1150d208e3b386af104653ac3b78a9f117a26dc1d09264936f06142c68b630b9e26dc2e78519266e06142c6858f165649a497b809f0f7e1f0c90f8559107e4edc4098661079248d436f86d523ae2da245eca9f0ece53ac3b786af251e28f45b14823953e0614b3d8a9f0ece4644476858f16b6208c51e876f117a2eaa51ec58f1046173c0c2858d03d249a497b93110f7e1f0c90f855900e220fc9db88130cc20f24b6586df0daa475c51e4b5b953e061435788ed077e2d8c3b7838523d92a7e3b391910d5e163c54f91c91046469254fc58f0ede0efc1c28ced06a205ecc24908c914f3fb40fa47679f7e229c35787670412469c26e8b5b14f62a7454f85cf03d215325adc58f25622cce5998aa28ecf163c95886af2392163cbce882315391abe476858f0a56176435791550a26100cacf927d07fa4e5c888914f292a1c243a084ab2a72008423d816d0ecd1abe947858f1fea1abc9589085242a2d6a842c667276e481a7fac6af114f163c95888a715463fd453048a7a51e163c95888a714d11abebe286af077e423c3b792c9070a421450a8667219542161df908f070a1dbc35797c5210a23b40c291ed9d2252545d5508f8d5e5f148475085877e273c3338a7b13ae1dbc964838521951abe9c286ae8ecf1864211865108cd1abe3578ac524324212357cac5077e0e1490088ed23da1cac3579847211a0eec3b390b9237f089c8df5207902a4b12900c76f1f7e47b64ff8811102a490442c92af25762a8a8f4c58f24e645fc8da86330521472694789d6a34b4a3c5b1478987861e2489c508fa51e275c80b8a1e97233b845c8467989c219e2272c4e5211d465e26995a2a2e317eca94516f87ae4eea8b1c2ab23d145360a8957c9b1b15ac6c6514185924802321c39b0c85247e3b7891ea26f0b4cc3145398b9a14e257dc34515f510262c9840880af011402b44cf8b62133a872c25130b5114e2cc84528e4b15bc39249ad866a26b259cc227167143660c494ca9df717649c297ad1df5434ea70905f025e493a85bc58f05da0b9405c97b6a10b5e745305083a3aa11ba81ad12b2f6d34360958d0c917b3efc45e4ff5875660241e1929102f620542aa976310b233e27dfc58f1f7e4b127f8c58f10453efe45888149f574eac9f54f9387761cc2454c11117ee22a27bbd0510ce5212e8aa851310953d0ea9c8fab281a06523d7c7af1a3d3cfe29585d922aa0ff4c068513272e44ac86c484bab3e212c9cb482381a213f42e789ff1026206490f8823284a07d20bcc17909913b3e2398ece899306cc92584c89e574a243b64f1187da0fbc6094bab87761d9a2cdc1b30b351cc63988baa9e1b0d1cc0f4f058df60dba779d0b71f260d948414ebd9e7e3af41b28f0c9ddf3bcc78283651d692e9e1d38ba69d9f137c9d14409832610226f4d6e30d5242126c9c4fd281533b61d09807263131f6aa18c1c988b4a143624c2da48e5f3a610c1910326514260fd56d1519303e025846a981713540544bf7844a089c18b4be98aca08425f0cce717b306cc2cb8bd9105e166a5c6d72117192f662cb81b3102e04441c195d304212f4e2e08c92979b5ae40104879818e155a20ec2b51b3106be3bd8879035e10744154b9baada28725ccc1e926992e5ea4489f2971b0fcc8724b6d943e3c4450c4b5783c60842593c1c1026e5ee21ffc4b3095e0ffca024b1f8a124daa556c123278d1e963d280fe84e318bc1384aab8366492c10881ef0e961d2496c82d702b51abe3d3839d0e951aa635786a8909b105c26f884c954b14249cd4a6587762524ac280a90f1525261dd8949024615d410b49bd9cb23cb429a8f3693773cb472c8ced1e6d254e395876c92a347b4353927891df3b3c77f825d1a2d22be24d85c28d8b1b2405486c49127056425947a78d621d223b9c11322e11c1e56c811f004110ce27886bd2fed07860f0870708661e9c4e98335068a1dcc2cb81e9112653fc96283a112a2204c9c2921f1559224e19a96c503d22db49628813102a487c42c876f2a864abc2fa85a50a262d5a3d3c3450ee6224cb1285a50b9e07a445787a7107223bc1cf919112a30f0440888152482216491f92af181d22beb1285a506460cc4593895312a220e4104811130862e6c5cb84dd0a99224e1a28773102e1e9eb3487a6902f026c1a081b30222086c108815b03de2dc23d3d587116a2164957919116ad1dce08388ae8c47042c03741e18e0e10cc0f0862311264b2c5b5883914c9188e90c870683c31c1c21987a70ee6274c19a81e12d8a30920f0c77313a648645b58941183e13c419a89bd1376) (ReplayFast.packedGroup 6 0x7dead4808f80062a6c0018b55011e2daa01dc03b040e07dc2d488cb098e2e822d4c4c7177507de01d94890b52081c0fb8fed17c507de01d81f7040d16a601d82070b52069400197531197061446545a9840e00ec00181f7178d081e1038bc90b5200ec75083ad0736541a766cb9b14853a861cd8f18981b030444148cb83ca369495b87bf265916a61038003178a00ec0f28f1b0076081c0018c0115322f142c9800303ca369495b94a7181a16842d4889b0f7e20dc996932b02f6232c38b85490b121b341f88beb2b3e2fcc369848e97ff0d9c1bc42078076131c103968317fe52245474bff87362ffa6d2c3b322a12ffe3ba968317fd081e10384c698fb041c5094bad8a5640d2103c8cf03ca000c5d683b3020e284c6d292b722a22efc3df85a10d6207ec10380c7154a2f025d6d56d119d131626281e091974adc46548cf800654f45e348bd9e7e0644acf44c583ca233a049c6bd175900ee26288bd1da600ec5a38be301262e8253bc17d1702085c334871d11364904091884117b5024e1cd81bb26420ebc1da90a88077131445e8ed31d8e131445e8ed317920e6c0c281bb00760664a248e8680770e6c79c8093073606140dd8f1907a60f74ac2803b173655842b28353115100ee0dd8e591dee0654020803b30763662049c39b030a024c7508c791b62495a049c9c513860e6c0c281bb03d20d4453b8a4306923b341c383d3270e03940494a77936229dc3da9209243e31f2769c4c71da63fb61cd877503764c848594ed3898e1dd40dd839b17ff56a45e548bd898a000c5ff8bc500062f1c45e94e5178522f62c788bc97ff13145ff80031da51536271854c9f8759d4bb1917f009217f49b34ee1944240945124bff97fe06ec1c28f19166a06140dd83511dc21d143a18b6b0b1e569cad890892b0a16341a881e9035206141cf950925aa20043ff85a1243e1fe4968889b03fa0dac1c892fd22c53c161ee8f389dc33a44936908c94ef049c0dd8c1100ee29da676c16d294529de68d8ee11cb122f695d88b11169131626288bd1e0a29dc5b7956d168d29de6768345179236742bf839b06760ed4c22941b02460f7c5cd837f2ad62e0453b8bda99db06ccb6785930bbe33b4b5c8fbf876a42d25e4cbc917753e6663c91349e0b13147824f1baaea2ff2782c003178a3b4eab68c0097db4654bd948bd983e13162638ed32d0622f45ff44478cce162428184c511fe105c0e48831025e111a45ec44103c25a0c45e8b6a94ef19a41999144917b17342cb85ef09ba5a0c001956b03d24aec45a95b3177a5a449c28bc10a9a2efa220d6830006023c22088bd2ada2f04b488bbc917b165c2f784dd000655b45de81e9270a29dc5df444183665b3c2cb8003204a11041048f1a8883000c217956d1782284c95d81e92f5a22cc45e8bbe811f06ccb6785970bde13740018bc71332267485a839f06a211045f69191270a5a945158deb24da064461080d1042207c4b7e80211bbe023c1c1444186a2162433392af1136227445187ff0ff2464c89f85593072110403883f1043659d40bd8f049edb1c143338ace9e3755b45e04ed397ba1dd41cd833b14ba0ed41f04bc983d22f22763d56d16dd3676ab58be299db270cab6897297ff000c5ff4c25aad60d1260fcc1f155d04fe07c813e94bb29a4ab68a5c97ff2d54ab68b3c97bb000c541956d15352f661e98bd787aa40e25e5cf6d06892dae0018bc72ad62ffa586c5df2505000e001858d202e06a476392c507422c32001d2cb00052d6e3a18741212e1b4484a4a67813643fc7e19444947b40dc1b18f88800748640018a3d14ce2d1cab58b5b16d528f69478a3c97935a845d04a3da5962f245338839000628f450e956b16b6274a51ec3bb077e28f41ce8f98947b27fc1dd89411026205490f8859106228f419c83a1066a3be251ec00303d2550c51e81e10afe55d497e8b80947b0efc1c1859300060e8451e90b921522f6c5c08bd50e864c7c93e8bce9793000c5338be303d2000caba8b5b18492e5eb0897e496d30a8415182a51d7652446cc41a3800e068a5adc5931479299e9478a66966754743394a67a5962ccc00183bf0742486453383bb070a3c6a5a1cd191da6095475c4b3380064b2c5574a158b9a173c2d24003a4324a3c001487989d20722357c85911fd19f6a3b8a14800721e4001867d2cd22d243578ce716652cfe9a58d9d04352cce1df8bd8942b5dfc3a4467d80062cfc3b793f916661abc0f08879142a4dfc3e1867d276d285659f80030ede4fe49648b3314292cfe59986af03c23b1c5344b33800653fc8c886af03c23b1c5994a198ba6105c48d4003800659a435781e11d8e28643b794eb2592285250cc76f10f20eec9908a17874242e250ad18f1ead000e43c8a1f000607a435781e10b9a15fc2cb8879169227fc40988150bde487c41884dd2a8649a45eb817b0a265eb410d955317a25f6c5ee4977873e5e2a001c6af03c2000c76389d680071abc0f08879066a2a3c4bb8003143d25f6bdf8162834f449c10841a388fa514a001c1870b9a15fc99483c90346069c40988152ace487c8b99297276e1c040fa8539037e10f400148798d5e208eab581e08d5f0efc59f887912fa1abc1008107172d1abe4be8879167e1abc5a181e91046464450b85cf234e5a4426e854d1431208e43c86af167e))) (q (ReplayFast.packedGroup 6 0x1284b438e1b24e527061d9803b0542071c047821310a6233c38d971903764444b84952a8e37023c0dd81992222084c01d82a107f60104b43871b2d76217601a8f328e370a846468f73018a1a5444143b38076023c10981c710a606141d989c11cf206140f0871b10b9270601d808f0426071c42988ce87670a844678e7907660a8415882b31cce36149d593bd0a9d233e1a1877690a706ec15087752ae20664888822d10a60fec459d7c5250d214e0dd819910a6055c8d34853916606ec4298de6916706ec0cc82a11f5622cc15a88531f2122ce42990ae90bb0a8474d82b105660a9c73396331cde010c05c96ba90a70d041c541c78076023c0dd8213054255c48889407038e0fecb8c884b9dee36641578eba87f70a844b592530d2a5aba0e3c03b011e084c0e381bb030a0fec40ec32307ba5b023e9cde71f220aa47fe43b39d361d042a78a31275636141578e66838f0ecc0e3471b8e8255da1d9c18503760a847d581f7076608b438d441d9e66107475d422d8b1e14ac2ec87370e825f84b3a95a702de1274116471b8eea0a840dd8fab03ee0e146f385ab9f220ad485743b3aec61d041d943fb8542000c51480cf1cb211046cc43b39cce3a6c15a8d84842700ec10980ab0b51084e01d808f04260ecc0c281bb0b1a16ac5c983fb1d8e0eb438d43fb81ee06ecac283fa8b5703dc794454b8566365a1fdce6122de0fec0ca8ecb00820abc6d34441a222501a1d9c185037656a40cc80f71cc1084e2d4803a840f0abc9e041c7a5460782047c03b042616ac05581c703d21104546897312ea023c95d88b31172487c3e99845168e51d407c83b317020dfc776983302f6031c2a581fd17aa1734103834487670ecc193881d068641241e99056903b42cc5eb90a88f970a84429454d81563662220c54d038e023c01d84411d9915360e3808f1736153410981c7011e00ec15080cf0b562d1c055897303660ebc1da95851bf2217447e8b7130b229dc0eb45abaada023a2b6cde701ee37da2a6c1c7183d131637d848782f644ba109c1c7011e000cab68bc4838f023c01d82a1038e084cb418775098a02ac24395a9150e0d1406b8e0701e64fe45c68a84890f131405587752d0607941508e6d22aa272c54280cf1c0e121c1a285cd03f6140c3df90ed234620fc2848b2f151113163ba96832b520d140cc818d1cc1121e2c78f4284271dd410980ab1e71084e3ba9683042656a41a28199142a063426292b329d61594ab0918f0ad9084e3ba96830bb20a8473691552b520d140cc8bcb0b9a063495997af0aca1374284854d019e0cb46c58e81094e126c1eb83cd090e084c90585c129861d244e08b288a9b3db44e744c5854227440798d8a890f29840e48a62838f023c01d81c7090e041c39182a101e616a46cc4487890e07940f085cd000613143e58c7c890f121cb128003256e226c3df92af10962a42243c58f000611049c297ad1dc111060f292b71b4a1efc5b241c7811e00ec00181c70b2e11042f781e109ba20742a68b3d169a06342bf870501ae121c35085aa8a9b00ec04781c7103a11045f081e10b9a000c46796912ad62efc5e081e90a99233e15080f30e4616a40018b3f1bf655ac465cbbf07e62ef2391c0030e45207622081e10b2e5eb400193852ad62f048128bbc8e47033c06b8a228883000c22097572f561c8a3e4cfa51c060aa480844418b2e0a847d591a703fe000c3e480f308822cf44fa8b4d019e173c35088cb1c021d04bf087bd22fe380cb48881c91971a844fa85d90e861d14bb196751c2236cc1f883652d7e378c6f88667039a36c45a586f508964742429d2532a565f848d847c98b2e000c9c297ad0e4711045a790251695071e0018a5f1506071cab58a96838f000c8d384dd038e0824be29191152a2a4c54886bd08e65d020e3c0030b1e17c41508e6b150627340fb80cf065a16a46d78dcf038e2a4c3508e010e825f84b3395b11c0a0d946f041c7a70a5eb40e38a908b530a841ce422d8d121aca0fbc58f0bb250349d887352b4d071e43c8a94811f00ec04781f7038e2aba103c0e1114206c40da8c04838f2f8c0018c01184a00ec5f182071486000c60082a10b2639ac2d48c1d0b9e035c11680f7038e02741d68b5d0b3a0d4451f82a31f1d071e2c982a1038e0dfc04d834b052a1f2497c422d983a1a845f182a10e46603411680f50212308c2718473092a47f441b422d9b5e379c116837f17391c8e2c9872306fe026c1a58295051a1f261258f768b530a842c98e6b138a270c5f18d270b5203843e4872301ee071a3e4c37f14cd16a620489c31a4e164c4e285a90df649cc89781910f9203dc89d81c79822199c5ce867b038d1f2660886670926128c391809b06960592391cc110cce2e7433d822d1f4116a64e18d2718221c8c9174493a4a6497c7f44207800630040f28127019e55d41a28593040e1bec939912f07e205ec0fa87c5107616a4608927d183a13f435084928b5307d4ad987c2840f0a841038c7f1e72369c7b0873d2761081e15080f71b323cdc6378735276107de4679683151e233cad485a90689023e0478be3151e000cb418bc6811f023c0018c0103ee36741a241f7811e2abc0018c0116de06cc4e289c3040d023e04781f7184916a60c685cd264607a442984870f922a9c0fe8e6d019e275a103d6cf1f7d) (q (ReplayFast.packedGroup 6 0x1dbc60e83b29433199c2928a18983b000c1df93852f8a041c0cc86af18fa145c1df8c1d01d20e7263fc3bf020e1abc0cc8003251e2bcc58d97f50e0a397a63ecab5157e1c14a9d46af800629645258a45149e295410492d70d5e294a637c003251e48545614c4d80062964bb88a44983f0cacb6243b38ede0ecc60f8743189a000c61293f1251e2c22629cc2518570cd46154c4d989a0cd46124c4da4fa30ae1e488152d8a30aa621c9df25ae274a615d29710b2000c5798851163530960018c23a51e27b260fc76f000629644e38335270a293c43c8a530a1211e409198172f590ece9c28c1f000648541d94c1f8006296452289c72f920cd49bd4c1d82220572428c70503122142609c133027233c2608c1371add302e0f08afa97b713e451142d9894e0b6221fc43f17b52f5671682a91c512f265ea8cfa92472f244914c078cae11ba4e1c6c90152089c4e14be1a81a07ca5efc17506b12f6e8738d55087a43725ebd3770df2450a5eacd3d055234aa5e7d00d05523e825e5c03d04812f26001899297770fb41f78c0a974300241ac4b9d9916327c1578c40973736146fd85351c092e362b581dc9703346c76a8f2d0c3e3cc24e0cfa11bfe0aa48064951b0ca3662129c9c104a63f020e7c6ad12a105a603081cf02d1018e0318d1a96d727940018a2283875ba4025886303852d96002800f01d92d761fe919e968f02e416294c2905320a477b4b3fa01657c46fe4b2f8e5655ba03ec42f0a4500a6014807d134d018e6cc81291c45017e02f8062965300f4b744acf854203b24e0c25313823dfa557d6510f1d26f64de8344954f508c3a64aa59a36366409b8f2e951b3e5c54147cb8c260fbc36287ca95133ff485782ab1f212a1e2818c06887f2a1c86f843f1aa52a1e21c843b1aad29de53b90ee94c734ac6ac82ab1a7928b651690e8831f298c0c749fb93f63f5253bcfa105564032531ca6304ae09746954a679c520aac7164a639f42355c12a8fd294c33e741559008945b402c1558f9e93f73d9c1558fbc93a3003467380ee93870c2c39843f7815e0fda4e0c2551a8125d68488f9f06c63a5a414c8291c45259e01e965c929b010c02584b09197049446591c2927b009403f41c3aa2e070c1c548cf8272347a465c065024922ce09d8f2e90a73364667853518a520a60978d1a84a747fc12f82531a6d1f2e1f68c128ed710bc207410180a204c408042d982ae0b64079471b8a0a2792325c457236915b6282856c8b5718ec1698fde87ef00c48d783f68adb13e427f8a2c8a9b18e4a15424786622b3202dc64b00b6091a249c9ed251e2782105c20b15fd11461d08450869b0a841a64451875e2bfa21ac94d21e9101e52b8b3515e10fee27a8a368767291456183a3074a1c9c4fd43a38cce2ae2193c3a307622bfa116c9ed01a62c4210fc9e101fa2be2106d489163907de0f59750838f1dac40841bd841a5c220a2d6850b1e30aa047c3431b6d00ee01d82131e7100ee109808f037600ec00181c7028a07dc5f18bc5037a087c5ef8199030e08b473c8327170205f4743422d87ba3a1a10fc7410e6e000c5e282a1045a270c1508003178a08b4b8c821f17aa48f406b83b30f9616445e7974f0cce57da1d9c3dd0ad9087e150822d2e3214ac3a0873724fa2f3c333821f2a56310caad422d8e821cdc1508a310a9e49fc9d5855f0b222f3c333821f2a5614acaad421f87ba0d2c81841bd80062f144b98975037606f45ef8199030e3a6c3508bd5043e039cb668451168d087e74d8d8505660d0c73c41bd80062f144b9897503760a840de9111229e087c9438c0502da5b34ab08b46843f0a841fd83dd0696604c2d5856c837b16342ea82a1045a0ecc5ea86a11d3606f42a7927f0b222f3c10f866721dd06f666b8cd30a56163439a8f753062164429f8039179e43846ac8667086a06f441443b380062f142c6822d0542567c07380e1179e101c24983430765124e333852b0b1a25cc4ba86fb0e6a1c5442c88ff17b6142c726921d180a07bcb668b46845b000c5e2822d0a9a2f52116c2a12b3e2f3c33384932756153c90886fb127a2f6a0fbc1bb0542000c3ba8bc70e36066411688b303ed1c6e00187750bb20a8438d87370e825d8c5e185cd030e314c42984131d2a233c5df9831119600e428c97611d2e138c5e048cf818e314c2ec80030a2e478474b81e303fa1f0c42c88cf1cf21b7c44548cf82a64644687843b1779214e0c380031b0a035c5df85171d2e214c73c86df055e0a9436b8e991cce39bc74e82832241214e0c38c530542214c73782a91cce44c413c8e8690a71764aad471b80061dd44b189670bb21c6c5e185cd030e314c74d86a1177e145c74b86d90d9e2b3c74c8e9d0df619349b9874f26ee460431992108e37000c3ba8bc70bb20a842c797630e6a07dcbe28f7483ef0a847d587750006494c19181f7177e153606b84418d4238020fbc7750a2e2a949cb8bc110f22ef20a2c1c70426023c0dd803b0542000c0fb8bc5143a033c2a680f308820cb42c680cf00062f1472c8187068a567c5e780770cce140c0a28dd90f5107de0dd871b03ee066238dc0030eea06ec0fb93cd178507de00187751426033c15081f71b310ece150874f0d2a3dca0e3c03b011e084c0e388530766233c0dd819905421c6c39b87411382270e62680410952) (ReplayFast.packedGroup 6 0x1e1c0e48a4c8f0f1d6c2f0821311791d6e6378ac518551c1e29585d92b4e5d8c3a480090d4e4d9a342d53d13bd071e07d9335038d16064038a82838f03ecaa481c687cf0e84640436f874a1d6a118cee306dd071e0e380fb26b9071e11881c72cf20f9a193c1e5034a0c9a1f3c5e1042508c60e38231138e294c1f38a59251a291407e95830c850f9e07d91551a32293a118c1c701f6455432185f303fe13741a28199046206241f3878713cd0f9e2e981890e0a07160d481c48463190c07d81ff068a06242f885630736131c4f18b03065a053c584929b25520f2c73b414f8d7a053a0e3c0fb26ba03ec8aa85e1038e000c11885f309ba17c42b183e7139a2a4454a8a5f0076105c0f2872b173d0f9e0e3800301f608c40ff8c0b22aa07249649803073e526caa78b4a8463071c00180fb22aa17841188a910cce00ec39592c915060e141ce83510f4e611c8434231838e000c05480fb22aa08c44638d4b144a0f9c2c080030352289420b85d30b16215a1f3c6670b16000c515935b11fd08c60e38003015203ec118872b0e0e0f9c605868513162eaa383c2310e56071c00180a901f645544c083e70b032eac60543e78352000c9af88bb0df6033c3d386b68463071c0e4c5e10075071e07d9155038e2be457a8a4d0d0a27820e3c0fb22aa08c40e389c714a62914be48bb10e0e3d5a0e3c0fb046207fc8aa81c71aa6352c4f389d3034a2fda0e3c0fb0be6137407d85f10ac60724c01839f135a2ae458181c713fd072619a8581252a0722118c0a901f6455411883e711ae271c5278a53066a21e45d58a5887cf03ec11893f509ba163c05491550f8223046a589e70cce105c1f388ff175627b23e0cac5046303ec8aa87c1138e5f241188a5a8f8303ec8aa87c11a96279c50c89d28f834fc407d9155160a27fc40a8859252e21445744707a5922962342c503283916060018b0914b227b458b87c1101a20d20a7c58d21b21c147f740fb8ede1dd42c0800308a203ec8c8814f18fe2c245798d01255d03ee2c0877501f601c40a7858d0d0a30920a7c581029e31f2342c00308a25ef40d493268b031dd4646876f029e293407d807115fe4aeca6d88b4864f16049a981871dd1053e38380fb0eea1d0c3b78977064e000c2cb85ef0d0a2bcc497892b1586053c4f68a0f0142025c22c8ad524e62c6c3829801073e1e2a507c335000624ac5b1892f161214dcad98b1b102a3df450783c08d0b000c6298685013602740418727074a5b149a083310b122b2a342d23f2d8a22d4342885901424abc6a54c5380060cd422896c2864f1dd4083876f0e0e000c07d83271846000c19a83c1102a5dc4ad997811612028456a49778e0e1dbc3ba96250006165cbd6938512ee352c4f6902513cd25de19a8003270a5b1458495b326251c1e3ba85e10e0e1dbc109897715fd1c1e3ba80fb0bc21d0c3b7821318a61dbc57f872715ee2b9c2cb85ef1ab25a4457a85890cce14dca8a8afb156e5d8c0c887069ab3278457b84fd15fe082c28e93d5014222148e28ac898a71dbc3ba85e104262bfc2cb97ad270a314a0e4cac3157a072455c497d867a50d44be4915930e000c48a4d5596a2000c55f4d5393ea000c4ec4d4f9696000c55c4d4b9442000c4f14d3d8b124bc269bc10714bd34ae6a790c71bde40047ca92271f9934767648f1506d23ada68cc727088d33c62fe959499b3345c77f82631d69335e77c8d9b026a3472669c1291c41087e68c903b1b2d03ee3b78c8d01f61dd410f8ccf949a22f657f8b3515cd087e07d8775191a1d0c39c876f15fe333c57d976321fe22f457f89770b2e17bc383821f156d333e57f859715ce1c9c66749778b2e17bc8c8851118a51c1e57b8ae70b2e2bfc3938ccf15f6064c26e87072d222be4105884108e622d4a1388030ab253b2383c1b31216243c57a851d0b121c1c4bb8b36917b165c485890f117a5eb4629421f820e5b7445a88b72b66211457a93852d222bdc57c821f0125333e57f857f0e0a56ac10596912f5a2bd429b8af6991b17843b7821298a72be48128af4989b041c55b47878cce01dc3c392ae8aa31c9c1d785509887162459b4bf78ba65ec254fc0791a411e2eac2878a9177061cae392b487670eec08883b317ee0394a86481780060cac19a89dc8d0b000c198833513b50ece08897d881f70ecc3a187450ede22ec40b800315e624bc4958597287206cc1df839d05420e8407d89ed2c4a46449258b11161214dc58d833d172e2a7c1c140fb80060cd42cb85ef09ba50e410d83c1102220543ff8809107e2164ad98b092d224e1458b8b1100062bcc1df926d07060d4489f825106ee0e442aa85590e3a5d9c8eb86cd01f61a146a54817876622ec3a1821b1886339c1df839d2322589400183a12d8648fc1918331116a2164957891115962cc4088881723d207bc1248f0c988706cc00183a12d860cd44ef88c3118248fc45a91e510b2078c6218c21042122ee3b78003189a2b0c91f83a5116a22ec42c881b255e0f0455c833523222762626c3bf020e000cbb881f713d90ece1d98c4d18fa1d0c39c876f18a531fe2c68003074a48fc39388b5166e200ca848ae898a7314c8c882090bb231fc2958fc298a7309419a83c9102a314c2c788b098fb1dbc637c003251e2962626c76f18de1dbc6264c1d8cce0d4484343b38e86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x172406581670b0e0d4c35f923b10d64a5c21b943306ea2f4235fc5c90e0e059a1bac7c106890d4e4a38a1e82cf0ee41a98167019617240f489a11ac6257c2c287b710d221ac90f885924d21c740bd959f0cce28521a9c16722ea0d120b3c3b90196272c54780d58b924152065ca192afe215c0018a192ad62a5c2c288e711c60d4c2e480cb02260dd450b886b152221642c884032e8a1c6435f86fb3069032e42b8003152a215c0018a192ad62a5c1a881e90b0a239447083850b920dd450b84ed10ce21a454896312f4a209c2c8861d0cc61bec37f92732b62528cb0b83f11962059c2398a710922032c06a85a69433215c2f8c003150648ec435929710b217c44b8888b286605ec37d8bc300064ee453a485787720d4e42b858706a648ec4359297245a000ca6c8bc690af2f741a9c353076a5584aae83432b0a15940d081e310ae5314990485787c60f7c3a194b729460d121a9c3b502223da4ab0834310ae159426e8a1906a60e5a50cc345289252a41f183df10ce0e6c07b92412981285e27f86672c612856542956d1545283e28297a486eb178c1ba4397876a0e5cab049e384960c1c79549d19e0a3bda0b4c37f02d126ce05b8be0932b006c4e8497781f63c624b3c127150d0f3e1e78bd891fb0d146aa426b84d6259a460c56f1b191536254854c917b03ecbf145a78ba6169a45dc6051bd1225644a819487ff38d41ff48a981f63bda446cba917051896246862490b7048c054945090af2eec7c5938690a3141c9cd41f188f2142cacd921d03e207bc9768020909f11e4283915d263a4e6a415c4f9306d20369498af48f83164445847bb8b06251a383c587128d0dd644f8374804f56ec2949133004d1a86493800313291a46561800316a919f61508d8f2e120c922d7d395280657122c0cdab1b7e36d229bc1b311fa501c0eb44759b960ad47bc444396a6000c560437595260dd454843999cf6419429a9078872f15944544375a2da17944e684ed25562a5214cd267136106be40485af08ea06bc3f6829907320e5c1ba97eb10550f26125829087475e34558423182261dcc2b98216838f07941d69254838b00d47ae414f8a0601dc42c8831252e110c91740fb81f659e40a740fb8f820e8c0a781c701f608c40ff81c4873b54f452f41c5a7f21cac00181e10332124c1ce81c507920fcc1c2867d1d110f26001853716990e769fc92c90bb20824958891f070a15742b28e8b24961a442e181ef06b23a0c1a88a7484630e8c001814f038e03ec11881ff300607841cf83c929361602118c3a3073a053c3958003038e03ec2ec83850d42163c6018bad0e0e4b245c8917f0df6611c3dd82311bee034460e8a208f77000c5df8a13150629ac5de47078b1e17643958bad06a6300c1c297730e0e1becc2387bb0462173c001880d109e03444e689b32549213e1a88dde901b000c0c289cd06a257e2118c003152616340c294d906a208c23ddc00312c63e4a350c3a303c2071c50a80fb029e0eec249872b0006176494d916b254e078c0fc87c3252e213c99185f193622a0a29bc00329922a4a1e4cd5300062d3452f888d1772353a1d1c14f2cf203ec1e493f9266a053c39581c725920e741d18af715ce2bd427a8667070a42f41a88511210e49b4c238e8b0e0e3e5a1d1c0fb029e0f249fc92c9266a1cac0e383850be21eec1d185370d4117c69fc9335070a1cac2ec82090be2247c2ae85650d6a492c34885c303de0d644068351211920365258ae914fa2bb229bd3f9266a14dc2c78c0322fe1becbbc4537a42a293c29b8a548f772ad490a8a4a87470e8c86543c98f760f241cd84c687930f244ef880d079203ec0e389e513be34ec1c289c706a25a3c84689d324da611cbb1480daa7a27621e4c14f038e03ec1e48af715ce203441ad53d156d20365738d3b149a06a4485890f26c22eac57d43c981f6071c3dd880d10a217cc26e8857066a0f2440888152346216442d88352ee64abc9858ab890b70cd41e4881510b2204441f88090ffe11cc1d08351227e0ddc1c885550ab21c7499884c123ae198c35c877c90af07dc55a485181f634ec0a783850776285a406caeb101a34ec52889ff07421a0241acabd2a7a2bb2406d53d15751eee0a796790b511d6e1bf89c68d5f1c1457d46438e8e41ea2eac3bb0d9245aa2d6cd0d1a05124e2998003030e2a320e2c0031522353c3dd8bbc829f072424981c5038e03ec32181ff068a1c14a7596830b5a55940a78b11290a2c220a7c705029e5a3ca428a4e829f29440a78b0a8b5b2794b4789c6892707140e380fb0baa124c99a93f903fe16b46f58af316365a3c52c45ad8b5a2bdc5738afb2d1e29322d6c6af0eb60eac91c96c90b5a0694bbb8a4b0e0a29523adcab5157214dc55f46af9576216c52845d5838a071c07d849303fe4fe469d85d51bd62bcc58d85371611175610486af0baa2bda357c20118fe1aba350d2171575175657a94ab15f1071607d81ff03890dc67308f491ec107163ad96830eb6049c0e380fb038a0e6c95997af033203cc263834529d615e426e80ab01a61c141b8960d0d42293a1b8c0ab0e0a06246c183711b120f5c11587471af907162f08213038e16943ad80fb0c8653ac3828a5116222c040c485d503891d6e3ad87c18b2e03ec2f846a18d42521a3c3c00315762ec4585475b8eb6) (ReplayFast.packedGroup 6 0x54f457844539586114c554448795a21a12106c34530160834560445386662762216c33313bd0f3e59a89c6878b25746ed41af99b206bc68882651d850dde9a3915327b508d68318d5f026a3822118c4a317e107f637a8db0838f00441ae41af99b2098412f8d20833f13b428289e6830302a408a8118829f053c435415d82ba0d142bd85c90bce21a48b99323005e59e44a38b4882870ccc0a1415d838e0d1208fc1870f9a1f3c90f9297164d046630087ca8193048406440cd879e42ca065c5150cf503262148d66812f10a42bb876309b5013e9a48718805f025c0f4802f023e03242e485850006032c08c85e510d2487c4358859009e1c62064c11f0b0a07a404b80cb0b92000c0f0815d22da45d411a886910d6209c42c80c9177e034443d8719128214d4bb58bc0819300bc0f08097023e0574001917525321adc35881e922da21a490f80cd10d621644b0896510ce141429285850b92174438c96310dfa1c04331819f03f6060406380c9035e21445e041af8b4e06ba0aec0032ad6284a08cc50506e6567c20481910231047e017858503d2025c06581b30b92000c9b783c5013a059c0bd8383023e07840ae85e510d221ac90f88592f4a1c7437d866124fa07f406381ab07d2261c1a3927483574dbc0c881b32c22059c054809d078a492c5cb8169021609bc0ad415d89f213b44c58d2717dd047e01780cb26de05ec0d981670b0a025c2e48003023e13b42f2895910ce4904118411f800655ac5e0402f805e047c2e485850006025ca2f8a6e823f17242c28003012e517c2f2886b10b221a48b9921f01962ef4991871903c21bec2439268809f13140fc402f8b0a07a404b80cb03661724001924b023e026c0ae81e10b26584487f859b02f610b42f2886710d221ac3ff8809243e1fe442c95b312fe260c4c28981177a00842fc87190dfe1c0c1a8804f073e07f41b58379072a0ddc1c8871d005e06ac394864701621dfa216c4dd170a4f4c27f8479130a2604975415d8196025c2c285c9000614cc0ae85e510ce21a49209173264608c695d8839178d057604b80cb000613745c293d309fe044c23c84d70ee626144c0856102b9047e2c280970b92000c1c1867b2f1253f411890ca8233231c27683730232289408f915c87bf21ac42c85850e39046626e850509da0dcc40f8a25004204648ae43738a0a2f6a118c5e109ba2e149e9811308f2135c8d98230846b251c5e341dbaada28aa0eac64505d9067e2e481f9033e21520b4c02123aa188a0aec1b32496195c268821103de4b642648b7106be10b40ae41678226151a0a0d16f13a1025e1dc8096814f0ed43c54097876a025c19f80cb0366482cac2809706fe4ed405383e307be05040bd81db0b265cc41a28f85073603dc0c689568283032c9d381e302cd025e1da81d5012e0c8c1eb89d0812f032c0ea81412b0a06cc10b85df274e16ec0b48359014e049c2f081232c12141442d80970a423c3c76c83731e7505061da80cb03aa06cc2ef93a7042e16ec11a83dd05f2050476f980f1a4a097429b8f56846b032c0ea958506b24e9c2e085bf0b7606cc9058217014e049c2ef85e102460474054960900425b3c1a284530a0a17c433e8043008e497411a85208cfb141405481270bc21afc290851f0b3208d4200846d126205ec020857110ee19f425886fb06c21be435446bf9ea23bf468f83d9116517c633d895d083e547411a804124b9114e06581b3274e085c091960901525614905811d0042029c0ea84530b76177c2f085f1024e14dc021804711de223411a81350272148468f45f18b8216ecbcc886107b219ec4ae841f230a1664a8e86512706596a29bc67b0b321b0a229c0cb274e16ec0d98217024e177c2f0831300ce048c520973d0b32141429083539e963d3c36a8efc83ab0ed406581b30bbe4e9cac28217241616ec0ea805d06a6114c17c81411e4200f48804141864603e405385c90281114e1f183df01ee0e6c1b098752fd10d4e229867a83ab032c0d9821701f2482cac280a70b92077c0eb91770b2619ec0ce8b71008e075419182f91e42050619d8361019e14140a041d587be19f4bf4839b06c1059e2e4922122d9029e1da80cb014e0dfc06a833f0d7d029e06580d502ce06cc2ef85f10a6e029c0ea96b9076a06cc2ef93a72b0a085c90585bb06b201740108169012e19ec5018f3107b243947f083732145029e1da8537019603540b381b30bbe561410b920b00ba029c04b85991799029e29b80cb0366085c1a980d50be20be402e867b014e00f4790445392ba107c22946bfa74e0f8c1ef81e301ee0e6c50596a1142114de06580d50be206cc35f853707ae0f741e893a7042e3ed489b82f9301d14de35f80cb01aa06cc0ef917703ae164c33d93ed1406506c19d830105f20bcc29b98131a551afe1da80cb01aa06ccac2821701f2048c08e80a92c121bb4b6783452ad62db22f8ca012ada28221a9c0d5076a0f8c1ef839b01ee0d4c505437583660dd2238c6cd20d90dd610896b108e1059e0b388c486a755b45084167aada234a06ad84501970d4cabf8167070a035439583530196177c00189cd0b921edcab5886b152e216428292af2f4a2a4437d85912c2e49f41ba40d586a655fc065800302ce273406a8a9a86eb2eb4be343538be2059e1dc81670b0e48ec435929729b2)) (q (ReplayFast.packedGroup 6 0x230c00188c88b4301341b0800d0c02090c41e455186c20bac2a8925285d325ac17483608b073dec7c383671cc515ee196832b119114a64878335118513be16693b2898f00d47998ee716d23bda175c2eb2bae0d82204c585072b0e849628351102220644049271072a179a1dcc94f1d95053e0a7961886f71b1c58f43778db6432a1b0c37700061adcb3c837700760ddc0178361165a0ee4ab68b3a86c30ddc2c293c310d62164434921f10ce1ffc0f285c900061adc0ae81ad285e59e45d1958126722a0438e932b168a19841bd8245268a0d8419f837f051d0ee600196790d6d0dde1bb86b707420ee21bbc4c715ca0ddc2048a791565131eb6d83b888130ee41cf82012b263cf21dcc4c707722acc2048ae5035a563c56b440988120edcac9840887730ee45248409308a0dda1dcc40906ee13bc55983b91a5e0dda277c5870352570c46f88a5100a26c429492fd111644e49c9807106c219845ff824506965b4a204c409098f131c571440988121adcbc68ab306ee13b427c84ff15be2b749558ada881310242c385eb10e6206c1e186b6872b168c2d0839488131adc2048ae5149213bcbc68ab289df20e41bb44098d6e0ddc4809627149210242bd85830e0e2b6c6938add0b8e1d4c1bb96631a5e2aca204c75306ee34bc2f594b115650dde1bb84ef15ca10242f685d5156517b64ee84c715a22b8a277c377098e2b8c2c2840913ba4aec1d788b924e25b547a0961915ba5c5456d4377898e2b8c2c289dd06ee2b7427d8c6510ce490427792bb15c913be27787710d6d13be263837715ba10241df877709de252455944ef902e131c57189dd09f616146328873103654021bbc37713ba131c57184ef15b61924b0c44ef898e2b8c20489dd1f621ad4427869b0a0a205cae0437786ee2b6c2638ae30d6e10243b88ae5285e534c5594377898e2b8c35b89dd0a021dc45728667075e0dda204c4c715be277457187290d6e102455994152cf23cf2204c7290d6e1024b3c8ae48813277456f8ae30e521adc4818901014e1af42778727075e19e42f68add10ce44b4a548a4908121c1a394cae307422dd44ee4707868a1adc0018ae08c470c8c31186448e07113c22e85768dfb2fcc0018b0e8df3000c58546f5805e242a376c96300062412361cbbd178e40945e046858eee464434246bfaf021a42354c6d30d9e3ecc7ee82551ac91a163a086b1081e052223ec0e108fa12ba33ecb2300062ac232bd84b20fa447c36f911888e311c483490710d9e41ca238c4710db21b4c83b447188e241aa322d10f0dae1b7488d46238daa1b7c88a45f18be204ac0998dec8be338ec09c8d708ba316143d945ad86ca3ae22d3cecb241e0a8c778459b806a4dd22b6c2ad1fe5155631a91a08aa30bd41798f108a8f3b2c7ae82b51b4d14dea268bd08a671724ac0944d154514862878d4489a3185c0c043fb92ce15b41fd8a32899324bc0ae89c4886f16e42d9865126ed101e00c800b01de125a1cdc593236e060cb748148870f060ca9c82ec86ef1614b1885a1268101360268ea0869338e42d6812f026a35e219dc1850b1a0dda165c6d9209d0836694926d272105f604589b88287101c58e411d8a06050a06ac5610ae6077a026c04d096e0dfc0be839b01aa047401783b900750476264957f06a23e643b8953d14b9035608e804d096e0dfc0be834901aa0ee421b88d9072d035602684b72b5205f4229804d01aa0dfc0be82cb2cf20832165ca51148a16149b1889e81ab013408e834901d20e6c35894f70502035425a420daa7a2cd456140d5809a04741a494f705d209fc6ae40838d360b2a026c20d010659e401d804c81070474b3c804d01aa020c3db88672346490498592bb1655020e987804dacf2020c58e83af070e59e458e8727023a01345838b8f0b124d02041d679023a0cec56a8ac70e4e0ebc1a88757166a22d45238803009a0de42aa808326810cee08e833b308a0e1a19dc387023a59e4026858525fa0cec44d87ff2482550495d8ac2890f2e843c04437966a24bc1cb433b95e62ad4b918ae8823b0474ad7820d023b0cec0be811d073610dcabf84c8886f0cec0be811d086e114c1dc8b351639114ea9e8ac0886f047419d84b702fa114ca9e8b35086e13441dc84871611134621b8ab9090f44b42c890b088a706ec1e7953d13da0ee44ec433b823a06ec1c3411d823a0cec1cd845302fa0dfc24384c9ab1200ea243c02f258654f479c877114d1114e08e833b023a114c24384c5acf200ea243c02f0b0a121c5af8b20890f4b0c0f4953d1ac62c948078b2a88a7281c500802f2a7a27ba19dc33b08a612dc0be837f14ae16142828b5f148a0ee452c83af27321c9ca878b370df6171c527927d12bd114e5638ad30a0a16145af8ab107722b541d793990e4e543c59b86fb0e0a171c565834524fa2b3219dc75b13b5047619d811c841b5a0c1c3411d84a20e1cb3c811d2d060832216d4670e31083610683e1805e00ea106c20d258600ea106c3e1085a08345b7442daa7a08345f143e1a61e290a08ec251023a0e1a106c5850cd221bca40411dad0659e41cd811d07c20ed41068c791e0e0d6cac5842c823b5a0c1e9845303665614a0d811d024602a4b0486ed2d9e0d142438af129d22c72243c57b090e15442e28af30e0a283a243c9df29ce27b2229c453090e) (q (ReplayFast.packedGroup 6 0x89c11182290dda248c07d811f03023a143a0813c830303ec0a78223044e047c0478611003a002c3019359105e52548d384a70d661a14203415d811e248a0a7c2270446125ca958360823f0b947b98360819b1854301870c811f023c06680cf809a03dc1b040cd811e03341e583d7009a0d84055822704464064067811f1f123fcc1b282ab0c8641fa08fc22704460e3488240cf844e088c1148f8f1ff60a8c81b40cd811e01341b080ab044e088c1148e5d0e8e03341918a3f237e3e3c7fd82ab214d03360268361044e4dc2047c0cf011e047c1ea80cc827b185430193ca823f01341b0822704463dcc6db822304520f4c0a740cd809a0d8411382231f5240546db82a307a20332067c08f009a0d8411382230452033c08f813d1f1a0aacb5e909b07ba053e3a08d28827b047c1c690a907ba436a08fc22704523ff41ee909a819f01341b0822704463dccb8b8227009a0d84111952b1ee612a4047822921361d047cd9495029220ba047c227044a033c04795930686582408a8316811f01341b082270446023c1ea83d319e9023e067804d06c2089c111808e819f231408f8933019e0edc4bc919b12e65a0cb6688dc819f23140268361044e088c11480ce823f23140268361044e088c11483b5019f24147b1811f019e57446f0411f918a01341b08227120a3d8c0678dc2823303f409e938a81e3003411394be81db2f140018af0815302a457880a9000613145e240a9ad06165cb3496250bde464428886c300062bcc5748aed29562baa013c1a9004d0296b5081e312d9006e3dd8ae8801b02a42ed800d003606b425d80a5124e24bc07688fb0aa2230c95d88b924e244b447588d881db029400d81ad124e12ec48340a5801a0fac052858501da052437d842c81db0294017800d07d603c40bd854f0df603b44b888da81db03b400683eb01e205ec2a786fb071e02942e4802f003612ec4a285330a6d03c6006838f003602942c284bb01e24f0c076886b134a606c47940f1814a00bca6888da81db4944052c01b097600ea00dc00d014a006c001893b005e1a84476966907c1006e05280a907da243c47d80ed0ee6082400d89170d42244cb5a8867248248fc0c0892e81db03b408c800c81db14a4006890f07d6052437d928f125e1744b3486a0814b02940768107000600341f585d501e2052437d96690d42172450740f1801a0e3c47685ed130a053c35040ed814a243c076852901e104661c788ed12264a4c35040f187de003405485db0e56220c0f192e081db1344052c0a501da04642948ce701e10466076890f014a00341f592950bda052437d978481db029408385d501da03c6a1786a081db000c00680a90c1218044db89952d222624339898501a2199c6d040a5933a000c497401f894e254200dc00d0a4202a200ac04d06c219241ed8546801b0054001800d014a0464b308015001a029408c84c902ba52244a14015801a029408c892f11f650bc493400d81520fac006801f00361824300801501da1424286867301e2247448b89132bfe5c9a078c11f015203b42848ce70baa03c4466411f800602a4076850d0a12047c4c2899f01e31dd4078411f8006180430480a901da14343398509132a0fac3338f4510ca01341b08775019e383a076cce7014a2eec269830d060203b408f893b000623ea08fc11919ce2eec269830101520fbc1f6951b023e000c1d2892e823f339c2698bbb061a0c04076800d003e2644220857f032e047a076c0fb001a006c02683610eea03b451c411f977603e448785d50bda4f6c0f28187034a047c72d444199ce2eec269830107d618243009683103e175433989850cce140c83491090af621941b086b10e3d0e961df800307561754294929520b22364281881f1225029608c80a907d600341f7801b0c121804052804d06c20d141d284c90aa203b42d0802f042623440678441095a141caf586731bfd11060268361019e00bc307860113561acc22045a1809a003400d80ed124e230c2d092bf295116861f583ef09ba13ec25689168aa30134054800d0c1e007c1f6801b0c0200543b995ed0d660d0c65085a0874b02940d6c04d06c202a4006860f003e006c30080150eea17cc65085090d660712052c1190152176c0d686a1041217542e280a5125e243c48983a5135a4f9c46c40a5835a1a842e280a904121754006801f000626442a88197014a17b22e2c0a9001a0fbc00f861710b6455a052c187000603ec0068015130a029403b8d0e8aa3000c05482090baa0fac006801b0b2e5eb4b4880ef1312520c4c241ad8232003400f801b002a00bc497891d0b8a00bc950890e823304640c0c6130c2e1804362800d003e185c42d8f10823306b408c8927003e0054006801b123a59e4487861711f644cc439881b030214a4a8041ad8c0202a43b79773117a1bec08c800d0c26007c30b83ed0036005448e8913290a245c3628b1e823359e400180a9132206b44c481190a1227ca08cc0030afe185c08c41ad800626442bf86170aa21dbc08cc6a1005e24ec0d693d701f204622a8c003132217342bf80a90aa25dcc35084f9005e1794a4e893a8aa30fac30486010ce65ca44c240f1815203ec242800d0c1e006c300804d2aca1acc078874d0aa21a5411f833f0b410cf619e83608c93013419283608bdb239c00188d88bab) (ReplayFast.packedGroup 6 0xa6e14d836081c7038c1b0423f854208fa07ac2a101e90a7e150829e85db0bb41b042e785ce0d821cbc6ad06c108e611c836085c70b8c1b04347868e0d8206fc0df06c103960728360871b4f141b043718d620d821a1c6b306c103a6074836085cb170c3448482847b5a9c010423b83c2199c582420598c2327c1518c8a8373054c99740f7809a604c3ed95d90a9e00544de40cd97ca5aac5cd82a51cde14d4804401580020054026836101ee029e055808f86a23b1200ac04d06c244c4aea81b917290006053808f00020f5c026836101ee02ac00a8e5c814f023c1eb804d06c202ac1ad86f324da10b2047c001009a08f411d982d019900061a1804d2baa0f5c1b080ab281a0004020842d23ce040a000c04d000226cc5b2940d01e657541eb801d06c203dc055860b004202ec1ac80a7009a023a053c73f0e8e12a470d8e6524e62dc2000c2e5003a029c02083b5009a57541b080ab00020f5ca828102800308141728001009a00740538041008a57541b080f70e8e28c41f58344840b0b94000804d2baa0812000c01d009a47d405c80a722be1814a038005049e0002172c2e506e20bcc38f8ba486e30b941eb83cd2a0a01341b080f7019a02ac1b887471cb90dc617283cd2a0a01341b091d3019b0f5c026836101ee02ac3cd838d2262604c6e480cd076d0b96026836101560dc43ed9131047a08ecc0995d90372153c2ff8009068a0d74172839907520e5c7298367054a361a1b8c371009a0d84192804d076a06f238fc01d079a561410a85c5042e16fc0248565036612ec3a384b101e510deb26823285633ccc75d82b11ded003600684368e0f0034ba1411b801a046a0bcc00d02f11bd6006945a8ddb003442f40a7801a029a1bac00d06e905a6006816883e300340f846c3801a278a1d9c00d07651ade006878a8d6700344be46a1801a2f5a347c00d1f251a1600688ba8ce300347864649801a2eaa321c00d184118660068aaa839f00340e74617801a301230ac00d0e6117e600685f88c27003444a460f801a4efa304c00d1671180e00687248c030034a004557801a155a2f9c00d297917b6006868e8bab0034a0945d1801a586a2e6c00d270d1716006950c8b4f003433845a1801a22822bdc00d26ed15ae00692d88aa3003493c454b801a4a2229bc00d112114ce00691468a5300348a14521801a1862010c00d004111d64a59431055611d2269caeb005e2d0200ac747002913461cf85a683bf15742b581de899312c40ab84aa898b054c44943eb87d60f2a1b8c04d06e112ee0ca8199009249ca24bcb4d00062aea220cb8517d613a45fc442d9cae3c9c1b48eb88207395c0818eb8880f517cb4c8a2887df321c665836519650fb665192e5189d0fae0268361052e16045188345135e0a8c7dd8faf0a6a39a21e5d0291ce614d480f438f98c232b41528c4886e3363c1b040f3871e01341b080f306e20f2c02396bb00690f562a58ef486e30134079836127560f541f5837106890fae1ea804d01e64eac2a742e587d6361c17285351afd0fae15382ad1b290f6e1eb83db1e510e36026838c87ab03cc1c7804d277a033c02683611e520f5c78382b31b4d0f4e68182b31a910f2e9f68b4522210ede746908906ce433a1d4d0331bc60a947fc438f871e033c7ae43a5860a056a1cbcd811ce103ce07982b5809a02ac1b042058faa0d82079c20501e60e3c026836111aa03dc1ae91e70dee1d22102c38f002903ce1c7804d06c203cc8e9838f01e6013415a8ff7009a08141b042b5809a0d841eb87d481e70e9415a83a9076e01341eb838f06c2595400680b923ea01341eb80c501e623541e581f322be0e5c25b43cb910654d21dbc2b507ae0f4a1d4c2b507ae0e3c02683a906c10ad60268361071e0f2c15a82f505e6031407d83b687a3323c64885c2879701341e582f505e603141a183d087970f2c026836101ee0f8a1e5c3a5009a03141c7836107960f3439e82b507aa0fac46a80b9076a07cc62c8a6c87d701344d4836087ab01340628c83190a50442e180c3076a2dca15ac3d522820f7482082b51b990f76157941687ab5064a0843d3871e19221e8c0fb2dae2a8419c8ec0874b0134062838f01f60d8407b87490d2a02fc1d283d705ea0eda103d2631b8e081c6fa83651b590ede1a196d715420ce478f43a9936a1a521d2c04d136a0d821b8c0f706e10e3e02691e306b601341b080ab06a201341b080f71e2d0e3619f81b8867328ec19c84ed09e228da19cca3b146a141460a430181f61d2a172cfeb1b8903361568df6811f07141b0401d811e033400e896305ca238c485802f2b0224da172c08f019a007437a80cd011e24dc00e858512c6242c8ba87b7131e21a4435921f10b233e4bef912e84533bc476582a91b4d061e7658f1706ca3d820c0c87f2901033600e808f08121bb200ec15d019a1dbc047801d0dd904f69aa8360803b07fc00e40cd811e06040cb818702ba04f4066800311ee023c376832301f6088c11494fb2f0906b619c8360819b023c3768003019a03ec19182270446002c00c8603003a163c8d381ff0eb2246428697ad01de45fc3a082ea819b023c1048919003a5eacbe289112c26245200ec0fb044600740058229033a03347424197811e065a0c3c08f030e065e4cc80031255061e04783a9030300ec485413d811e)))) (q (q (ReplayFast.packedGroup 6 0x40fc36690428c47431436886db218d18660e681d32409152e2a5876c8b5b0e0c1c281d10521160e3eb962a89f704cc0968cf689ef04c446844f39aee04ec60844e18b06138473a83651cfd13861b18f6e88c73e24740836920fd048e09180aa880f347472a8e5e87df234c55843d1ad1a0fba1e7cf270b5a3c2206ec031009a225c29a880f0f3a0374001875486e733bc36a8ce885cb01341c142e1809a0e1208bc371022d05de0bb835885bb28f474042d787ce5dea123c3b90155061e2af856f03b1050e0c380aa822f050c08b82dd003a02ac02687470e8a091c1f383bd220e3eb41b2909e848f0e5c62281ce8287045c16e801d01560134b46984706b249b41ad801702ee1bdc3a2824707ce0ef40a142478bba073c36482e48287441c7d683691d49048e7478eca822f0e5c00e87450d1e0e6439f8747022e00bc12382e105ae0134228812302221864667962714a229642c285c712dd048e0a1802f015603ec1e8812306e6148c20389ed079e5a840d98b56880f00bc22880fb21a611642319273097a306457f92130c450dce1b980aa87a3050c05580fb0a3e0dce1a890a0862b3bf46cf812b1c49050e2ef968d06b2005c0f795b7036d045e2ef824705ba03ec1cc81430222048c08b851f09060c540f780ab06b24c320a1c397003a1d1434780fb009a02ac0a181b30422078c1098afd23ca2c720a1c0fb0156050c0018a9925a630020a1c0fb02850c5639f874701564f64b4685c307a232e41b28ce2848f03ec026840709c21bf427984e106e6234c18a824709ba03ec28184f109ee231c7d88b5889ef000c07d8aad162913ce270837300060c5446c44e189c20dcc0018315033d138618a824709ba03ec270915902464f1c1fd44e1880e234c18a8247120a3ec428289f8880f234c18a824709ba013420384f309f613848ac8d5289c313cc27084fb06e6000c18a89e689e70dcc001831509fa2362203c37300060c5407d840709e613dc58344f3862a0dcc07d8407000627aa203c04d09f613cc6a54373809a03ec123831511d60dcc20348eb89f213f4514437391d623b47d8837291d72fcc7d888ec862b0c544808315048e03ec24288ef0006234c27184f511d6044458a9745160d23ae26e80fb11d65bb45ac48ef862a03ec02688ef09ea2faa477c315048e137407d804d09c65bb45fc436f91a62af218ac24709ba007402683710e8a073c27c84ff11e60dbc08a91891601091e26e82e105ae013435a831511de23ec48183710a0a0dbc4f28115048e057a1b7c003005e2fd49288496848f13fc5808af716220dbc04f8246920b141427f89f6920723ec480c0fb009a0dc437e48fb91de0c5426e84f909fa0b8416b82132dd62362477c31506e2013447788f389f213b437c88f291df03ec37e821309c62c5218ac745062923b64768bf909e228a2476c50509da2892463c8ef09e223b2220c4410006231a475c8eb09c623ba479c4f909da2fba18ac3970d92007430a831511e523de5a984ed169d23ce26e82e105ae03ec1b88161067123be07d88d316cd23ae07d88d316c10cfe19f88ea91db03ec46989fc91d716a416a48e7aad62ada472c341070523862c2818091bf05ec96e48dd881202aa157cc5b18d20abc61d48db8006271a46cc0fb13d523560c8802091a754f405544d38006296215ac09b0aad03b633586e6815702ac07d82b501d902ae15a80ab09a62de457340ab89a602ac0178ae6913324fc35e88b7108a59fa269c8990402161400183a1258a492440a881915de216493887190bce1bec2e384d324fa59ac57448998b0a2264055c8d301560134469cb3d00062ad2468d39f1aee04a46ea48cd8d260a7a2b5c1b70ad5232693d8bb32421231e4638b1509d22c1a463c4ff09da2c0a462c63b047d191630782108c472bec0178bfc88e311c431186db0c89230e302847b0ba922ee9c684aa858337946c583671c290a8618f83210fb60b020dcc2a103710d86ba48360870f0e1c1b047078e0e0d8237ac6f506c107560ea8360846308c41b0404d809a0d82450c2a1265d0ece1d983608d431a841b0489585423d8a449c2a118bd22465978360911b0a84937487f8542501a0dec2a1037921ee1508f7490df42dc1b046718ce20d8230cc61906c1073e0e783608f4f1e9c1b04865aade0d8242fc2a11b51215e150923c90ab0a849d448518542572a427c2a12d8d20be15093bc903f0a84735481785425032404c2a11fc91f6e150955a8fab3ac41b047cb85425c223e0c2a116f91ef615098128f770a8491947b3a75a0d823c5c2a12bb11e0615091f68eff0a843de41478542051a3b1d44f06c11d6e15094b28eb30a84a3d469585421a523abc2a12a3d1cf615096f08e630a84b8c472985425c5a392c2a12ded1c7e15096ba8de70a8480e46b38542593a358c2a12cad1ab615094648d4f0a84a914689854244c2305c2a12a4d153e150933c8a530a8494343eb85421f6a062c2a101890ea6294836087331a9c1b042dd85ba0d8216fc2df06c10b4e1698360846f08dc1b042438542090a16bc2d706c10b3e167836085c30b841b042db85b60d82162c2c506c10b26164836085a30b441b042d585aa0d82166c2cd06c103ae0758360858f0b1c1b042c385860d8215dc2bb06c10b061608360857f0afc1b0429d853a0d8215ec2bd06c1) (q (ReplayFast.packedGroup 6 0x27244e38003139a0ec43ba942f13a90ec64e3823b13921c9c92883b113aa53ac62189ce8477029411d89d511b627343ba83b52b6908ee01789c683b7236c4e640a5847602ac3a985b7091a00bc59a89c7014a4a3c0ed45b7ab1a02aa246d56d13b108ee07d8753042627aa0c4c18901ba1234295823b18e5123606e848c831306242d586890c760b4c4a78242891b09f433d419b905e0b420c4c19b199214ac298982903110cfe0d688628313066c0c48a271979062619f85b70a5603743d884b103120b3c35241898336234429580dd0f6232f4055875b197e30fc6188c51198a123421e818915390cfe352833f23791a9665e819b83360b4413c8d14833709e4344819b059e1e6c3de80ab0a5e14c41ae8d690d4e25141568c60833714ac2988edd305209e40cd86898d120b4a0cdc52b01ba1ec42db84b10335037635285310a5631b406e804b271a0674297835d287e0b6c08b8f25009a02ac07d8641044616e438687a70d4e1ddc3628ce48d4b14c42958c6d01ba012c9c6819d0a5e0d7416780ab189e32641b38cab0e8632b21f6c1ad236d0a9e69f812f00a21e943f7419b99aa14ac0cd88530b49066e7b28c4081bb0a9c1f6819b007a037439e889711dd03761538c6d0586318408b8edd01f63b4406e453b80420a6c174419b833614ec02686a48a7715742b3846d0c6a11a476882a704861eec29d8cbc8d4b1a940cd8cbc8d4b15742b3846d071f0a041c1419b8aba159c23684691da20fb4153819b085e0e3c1618c611cfa045c055852f0a620d7435286a7128a1a0c312438f8c6a090c3dd853b11de581c3a2838e928b30dc623836718791a9e62b8ceb06ce32ea352cce118aa0d9c65b43ed8a5614c4c1485670aba0fb4236875b04fa013416786a507062342352c04d070232f21f6ca2718d9037661c8c7718e2123406e42a7a602159c2ae83ed08da18d43ac82db0a5614bc15343eda602066c297852b0ace1574141846702aa302416d83ed04720a9e38682a687db159c2ae828308ce05540cd8c0926020b6cb9f82a78b721d3a0cdc2230a5614c42b3855d12be1a940219301105e34543ac863508da5c0c35380a10042066c05c8c61054e0d144a242a799be0a9c1f646a592be088c2db852f0ace1574258873d0d1200f423686a50b4d03762958c3918e231ec62580b101b9257e2db895f06e212c24b0cafd066a27aa4afc2db18d9255e29593e4929f012c0218c39184e31c4635827904d20a046338c5d18e6252e09a8dd6928f006c54149458b5231b24a1ce6f0552399a38dc4f90e350336171804d0442012c02380cd068922ee39e88ba898f207406784c7009924fe234828908cd1716ac286ed0b8924de36c86d321ed067e49b819f09e22c5249dcdef0d9a37ca090c4290242135249bc19f13d524ce5338e4692632f546b948b9959e1cdc89548998c6e1dfa43cc01b15cd19e61a28bc28c3b1a3448e45eb894e30222cfc0072e350efe05c88a0834f006c049c03b15cd009e0d48003078e5db4408881510321ffc42c929724e20de438e861d004d006e001801b156a024c0fb89de8127000c00d93fd1569006e001801b1496069c578858701264b1c2f5409389f2141427f84ed15d6024c4ef41a780364c844bb41678c6e1a3a049cae925562bb200dc003074224cc5798727257622dc45c87ab262e49c400d8aed0126277c0b38af10b2e17bc2868c4315d1059e00185052f9e5864575909d15d1024e0d980030412059c578893115d1006e001893315e6024c4ef80a90d7a000c95d88b924e21c9c00e84ed0cf252a45758aef1a4e006c574859f1131024e001893315e64aec45c927109e2024cc1b8af081270cd409383bf000624cc57992bb116e4c5c42281b310f210cc60f8ae9158e4e14b5280a1035a2bac04980f9034e417a499c0031072277c47094ff15e124c656c801d00065864b5a89df15d6044c2858479042206dcacd92ed0041230e58393b916310ece2fe88c283870cf41d940f781ee070a497d85d05c505060a096c089bf137c5da492b809a5902493c01d0af5248e07d874e907b20f4173491d853e0132171d52b05c51a1630886849233000c60d486f81f621ba309c01d0c251a861cb86a0922f01345e942eda4a60bb2489c65123bd0866185821889ef03ac27b490f81f64e44694819902e2569a2f8c52128d60082155cc6119aa0aac645412d8be23734717812d20790c5618a890f1ada04e470e490f82664a02463cd051dfa38940978d1e89f72adc47e8431167913de11b82ec83b7076c4f044f389e6347c27d88c71a0d13ce27b84f292071f2c163478b86e212ca1eac02f15910f4e3a18747105e1d5c01e878b07aa09a414083d320f6243c4178757007a1e2c3a383d504d20a043a183d3271a41d44819066921f20bc3ab803d0f161d1c1ea826905021d0c6a483d3921e0f4c6b5490fa71a243c70981351fc644746eb910c921f0acc7078e0b0566241e7288dbc920b329c65485c2920739447e249019b960a9c70948fb87aa20bc1ec87471b4e3d741598f0687ab20bc3a383d51e4523be61f8c9b199123462ae8b8c918f4e7c609489784fe61da1d1c00307462b4a407ca29005e27821a5c34b00290d96666836519111e760f285c913d202aa014c05300511bde37b86d70dba448a37bd1170da24462311c6232082) (ReplayFast.packedGroup 6 0xf5a0b4d24b2d9e06440b443d781f60f5c221927d076e255455d4029819e1eec1c180cf01f61d0c89787770e8a21243dd838f0cc209441438275051600a407d81e11632209457d46c1815603ec3608afa89f7041c27d48498e86033c07d92850eed1eee3a187bb071e49b4246435fa2560d7c173483782de2dc23ddc743071e1eea403c29d0aa10f461e880aa8c1706cc1de43b7888613e424b438f876e0e3cc29800912ba0d721dbc60b106e1d843ae872b0bba0edc140838f059e0b6c08b8283019e155406e884917be46140bb84b3161a201a424c3d9106e19341c785dd0aaa03743ae8bdf166520de39585dd071e033c1ec80fb2d1a20bc8bd883717be2ccc303835b071d2106221924911f920de06783b7071e0a0416782db05061cac41783bb100d20beafa876c900f059410f875991a6354a2b4c0ab01f62bf42c283510e3a53bc1b5438f819e0e3c2b446c1a5d22bf2305c0cf01f61dda300c26d28dd17c605581e90be22d448999169269917c605594cf221515a691180aa8a3754f422143b787b202ac305875b109e090c3ac83d30e8a001c6e08d35076e146c1598f8087bb0f74a08451b8d82360a270c6010be1123621680aa87b3201c31986310c5e18d42ff80fb0cc212341ec8383070a094413a828b0eee052428d8569005302ac014913310d62164bd1402981f606ec055852915fa1c1496b889d0ff216a41ad835109c23f1c6a6836d214a0cd4014451b870a02ac0bd882f0e0a146a417c0fb0ad3078458c8afb0ad2209641c8918886310c4055436586ca32d240fc3e107aa203e9478ad4900f1ecc246c6310c6a17fc055848d01560d6c73247bd81f63daa3ddc3cf01551ece40e8287070512366d883ce85830c8c9ca848d1202384c70383d3271a1ecc1608e0b048618d47078df7112e09a44838d02891b0c8c15982a521f2409c05583d3224a1eec023974d09191eee159938d221a090c5bf8635223a434444b82691ad6252c7f142c18156011c16047b381562dfc3de82c1ae9a0b020cfc19f000623b21eec3dd27a11c96055870506891b066fa83671bbd182e14087ba8c0302ac40381e08be302ac07d8b53156e45d447e456981f62c6457d88e113a513361e9882f05d10cfe17582e90c160cfa241c9c30ec90e1e010835f81864662155c5dd06fe1cac1af8383035a09e41a0838705560bc417a876d0ad2214420e438786fe5d1a155c2eb055621421afc3830c021dbc3a0801d06fe1c941c3819903a207340e9835f023e0bb4020984d14ca120c2668291060e3cd479886d51ded1336a9a85dd0df605ec31886512e721b0459987b3118e354c4e988772a7a2872241d535060a10ac2d686310d810d7e3008725070e06648d581d3039a074400e953506be4fb43b787410e5617741bf86fb02f618fc76e828104d2011c360819d14ca15dc0b785c30be25ccc40784cd024a03a4241480f863646cc18b45f185d210ac0ad90d313a621dc25a8a1d14520c2c374442b86120c344a943878c021d0400e85dd06fe14ac38585430e120e1c1c281d1039a06442158269101e0ba414e829b0aa217c2407c01d070a064438587090d8a14ac3b785dd2e665acc18c831b004245ecb7f442b8bba007408f82ed01720a7401085510a42092421596ff00dd1c963a0837f0c16047c17680b9008221fcc26838510722dcc392460186fe3ce228dc0ab0a364b5a2d7c0ab01f62bf45db8afa8a53208c055437fa3561d0c1bf43d7815603ec2218bb711f90dfeac580aa86e71d0c3a3801d009a0f5c47d80150b5e12dc1bf8e37008214a48ed91112d0e205c30081c5053e23341d98cf106e632ba37bc6f720f641f4367906e8e032e240018ad28ddb2dc40a491da8c8721941b894228b8b404c1548e048a7706b41c1451d8446089c08f44e58c321a2210dc4f115790686278850317cd032602c953d13e901664f08059019228aa02cc1a1101e27843b78d3b00b10686407858f03424ac451541a18ea60f844f0405983b6274c0d08a29101e23c44fa870100b106860ed88bd0df64d7a0a2c9e11452076c407929f13e903263a983e081530a7c19e40978e820bb2049c093012e4e140d08bbe812f4cd40498bc1177a1784054876f142634645e34093aeae284c43c858f2f5a2efc068969103fe024c59e81e501561dbc0648bc714ea4ffc977817b2e9644bc0a2975d2c421d0420e8da1267e0a1c4374093803a163c29585d90bc206ccb4897ad2d9e2b64c0a85c503221bb4010952f0b7e025c04941a190f217840548a1301a2173c06481ff0ede2f1c24291a709ba2f0423986bd111e068441b8885092a471434d8b7b035a21ba0d0d241108103262f080a9142621e424291a70b1e207c1cd818301922f0428e80a1035a139410d96a5167a068442444e5942621e4242801d02f6139459e86432a5e5bf486940c98b1e207c1cd82390306178400e80a903fe17640559691302a45fc0c887410e6a2eb406481ad0a751fbe00e8a648f4f1dbcb7247a5807a303a3bac7230ee91e6e08d91968eeb27840698af68d4f06cc10882fd274d1a962a887648d1310acb5843d587aa2e2207ec0fd17f116de5c5855b1645123685383671d5902960528a2b000627b21dacfa121be43cc74c882500650ec60ab8c088477412c6a0904f0c3e3f020edc1db047659e44eb423b8476))) (q (ReplayFast.packedGroup 6 0xa5c27080030e8a1d0c01480ab02d2051493f85790b2203f452f8185097d03f607d8003015603f42e4879d0bce5da45484145805a1d1406780fb052e13840018029015605ec25f80fd0f3a0db207ec00315320cec08384b5028a1b2407e44e1819e1d0c0558169225e05ec2ce84bf800603ec96f8b5282d3000c27040ff87c214a43a1801d225e064c532402d805a03fc27684bf018e05a406780ab01f65834261817b03ea1efc90f87ff10d21edcaa0844282d3031c0678743003a02ac07d85df07c200bcb068bfd225e164c0c996b302f6156c0fa87c310b24abc5f5970d02d21d7c2e644bf89da03fc01680cf0e8603ec57e84bf0ad21b04949859302d22bd22b4c0cf01f62bf40558aff08a25a842d19242897f12fc06780ff106a02aa25fc34309da00b400e80e5097e1732276c0ff005a031c067839d09da00bc2e481eb20b913b606380ab01f62a642c68185114d12669288a5e891b55fc05543c1953655fc57f40ff805a03fc1e043c391a6000c9478ac287830d0c16d80cf0e860dae055838511be123207fc02d0686033c00e808106d612fc07f80e50b990dae00180ab06d6102446c436b866a02ac001874301f610241d083c1102a216496b92af16322c1c2c9816881af0dac3a180d7249212621b5c00301f64a3c58e4213814a06ae0d98111249615ac0ad40d7800630b41e188192a4249c4588961924fa2c22016c1ab005a1d141a182e711ba234c001822b019e007405580fb15820d441b583a10fee1fe43ff8813113a54241e092d714ae258458c80d70bf106ae016874506860b9c11580cf0e86084c276856903d208ac00e80ab01f655ac1a88bfd06d605241cd87f70ff61fe43ff87c7113a55049578b5317d606ac1fe80c925de1bf22b4c0ab005e17242c28b8711ce23f41a88149142e0dac6a787fb07fa49c444f8b4c89db08ac06780fb15fa1d0c05585850b5e05242b483510cce0dac57a87fb07fa49c444f8af68427084c1cec0cf149a03ec57e8743015609ae3dd92e91815084e016874506860b9c11580cf015603ec1b6957f04261ff45fe839d04d5062e05581e9073e0a641a881a903150e763a182210fdd09ae016836d01f6033c055957f04261d141a182e70052110c08384b522520cec514876101f204ac82f826b062d0db606780fb0ece297ca5a8a98805b033c05580fb005a0d9c7cb836d030a1d9c1ce436d8e86033c3dd8a4c86cf000c3d980cf101506362c383948103000c05580fb251e102458e402d805a1d141a1808105cd05de07d8afb17fa0f842f840818e8605ec897822b0156130c0c6817701024b5c1a8889d0ff20db20bbc8d3019e03ec3bb83a102ee03fc2218b751aa505de0d980cf02f603ec3a1912f0e8a00a4b5287b102ee46cc25f87eb08e105de05593a702ee0d9a261c743225e078424c8afa86cf05ec75186db20c20d9c81740818d5e02aa016c74302f6130c897874506860b9c0678739005202ac07d8da31eb63c0401683671e263c8c0408f470a6a12643aa8afa89871d1406783851e4512fe06780d68933000c05580fb08122c62040d1b704fe0944b4681bb225e1ec4a1f8177085e020464b90230b86126436f9020810312140588081186a170c24c8d1f0dbe3592040c135155e020207fc0ff015512464698d4e874b0bbc1d24453850a0d321ebc6d5220503fe3b783d72f1a03fc9498d4e81ff000c3b783d72f1a23e447a95b9157a13b407f88e911f903fe27685990b0a049c00e8d27092e171c44f8d3908e658c443388690df61bfc331883f104e49cc1f8939d09221b3434e84bf09861e8420d80af01fd0f5e001845286df199c2c497f081af03ec3bb83bb01f61d0c3de814907e2049c8d9839f037600a4055836f189a041c2218939126a17242c28a171a9e4014a71809d11ee2d3c24b96312f4a179478e86630dfe21a433e882722ce4e7406b86cd0db61a741a38d470f1e02021b7c0fb0e8605241f8912f02f600a400188d3088616149498d4f200a538c1eb836f092e171c44f886910e6209c40d8d6127391ef61cf80fb0f7a20944698840904b1ef427086c0901b4ba457d480b949a03ec46e8a568f7703ec57e87bb24fe164440647bb82f603ec57e87450b5200a4055835125160e149368ab72112421c36d8669205606b41ea47b381560e849c04767949a00bc54c467380523ca20f5c1e903d62ada2adc19311a9153e143834c89f7010c31a82428863202c1c843d995fe156c55b438f83fa5162014c0290f76033c1ec80fb0eee1cac1c7882f06b62e4c5ef926d0c0e5a94339438f819e1eec1ec80290c9a19cc1c2926d17be5a921a1c0cf0b5100a606785a907b2033c3dd80fb0eee1ecc014838304ea0e3c1dd8342871f0f6407d80cf0eee1d0c00e8c4482d349f43b340298f7605a4067802901f602ac1c78743080e07340e987770e5658ec3a283d9003a19847778c45070609d41a1917b0eb20cd441a843103c214acb67819106be5df4b9c4343803a254c403831882d31eec06783848053033c3dd8385019e03ecb1d87770e8a1eec1c783d9005207440e981cd07060a1c0b486732e72193c71b883d0856056a0b4c7bb019e00a41c18275050e07340e88743003a1984412816909f65b3c0c8814924fa115c2a7834282d305ec00e81690a5216ba412c17b01f61ddc00188d31072) (q (ReplayFast.packedGroup 6 0x45c01481771eb905360fc8143018e005400e80290b0211d40a682890c5e0f3413b83210d0e2234326925b2d161cca0fcc1f9028600a410982a91d95084e0fc81770286031c00a8029022e0b9c3ea8fb9223a053488b86211c961b4c89182fb1fc6095c2fb8582840f045c17341f982ee050c06380150052409c114811682ef050c00a80c70d3620f401484750679050e01e80c7144e020408b82830052101c7ae40818e7a020204ac27f1795020600a8029058241ec2b68ddc802b020400a804d0706020410c801505860af4339879f060e081a040c0810286005416482bd009a007401480fb02ee0e7404a86730516084c8698309046902560a18177036602541034177848e0a34040803b0b92005402681eb02860b0c01480ab2aea1edc0bb8869243e07e40bd912f308e0b5a146c081002a013414b83d8848f02041e14219810200540268297043216dc00183ee8433005402680fb103e02060a1828d010206cc04ac30d0616085a040c3490102005416182bd009a025410c83830f3d02561a482470bf60c942ff8081002a0a3418681430586045c16482bd009a03ec148828f06b602540e8809b01420f043ac94570fd60c521a4c3070519091e14680291385086600a804d11a619f2040c081002a0b94339408184320054339828d061a0b2415e804d0516020210cc029002a091c08b898d02860a3418681b30431091e14686930e5600740148631048d0c961468693002a045c00e802906be5e5a146c0290e5600543b482c9057a01341468383064a0a2c1dd83090692056c3ac432580521cac00a804d051a1d94387835b0ed20b0c15e80ab060616b41dc428d8052005408b82bd0ce603ca103c015022e0af401480f28287005416181170052081c1bf87490e5a36c40a142478aa2120a103c207002a0b0c026984706d5081e00a82c3048d03ce1f2911f223a1b4483a40158b520f6c2d480f3237603cc39f8015040e167c481420781e602ac3a383d10fb620241b24015840e12dc00a420781e6081c39882af01e614ac39f87da840f005425b820701e60f4c110971a840f202412340f381e6005410384b7101200a4270828d017247d4ae686950c0a1d241b9959f22921262146c4e10649081e00a802907c603cc270828d09da005c10391e710aa1d22103c0ab040e0f5c1ee44ed81e6031400a802907c60a3425884e101561a5414f8749101217f4306870d0a8a0f72146c4e1018a00a405c91f50d2a17f4302860d06061d24147828d0e1a1f04b82914889c303149c6894d096202e438f44c78052369a261ce5d24da4e3a24cc029015612641f290a306c63eda1f2c3e520f61b3436d907c8977011c76b44999d5a3abc3668eaa8923181c2ff857b0719123682689f120a510c62b193148127006c04943cd879a16a419e44079eae1b6c78342478052091a0bcc01d077a0dfc0bc440380523ca21ebc017239a51ca1e0c4070155050e0148142824700a409143af87ce0e762288003005e0ebc600439183a2335a1b6c6310bd90d9e13f889286bf1c24385852085970d7c36e82ca86bf439c36d904c8687010c45c40cd819a131c8dd8029009a033426380b9103a0ac4021891d0bfa090a19dcf531e8e348c30f8eda819b013440e802904d6033442542b39a5a3bda135cf331dee0acc6cc418ba87e4e143d840cd805220743a0873d000e187406641698b8216d42dd87da828b02e49f040ff8ab6164c0be40d7a0b6035c36d86d121f9035e1eb90fa819f00f439e408182b6434c3ac402d808e20f2014c0fb0102033c06b80290ece1d0c055802d04d62bf2016c029019e0e1407d80d701021d9c055818506a23f62014c08101ae03ec0678029015600b4ab584c306a249b407f83d5070619a4843402d868600b40d680cf01020d0c0558351005a0b3c3a1802915920e0c3348f952192421c1b4926d1d1503fe1a181ad005902061b3800301ae00b41a180cf0e8602ac07d80ff010206b44a0819f11ba051458c84c322b60e0c70c4145819e0d0c01681ad01f6237438086690e8600a405587050706432207fc343067a00b206bc0d700060d0c46980fb158200b4067858503020cf46a940d781ae0e7406780ab01fa55fc06780d701fa05a40f587431a6e076c3db8d6310d656ccb0b40fd81f6146c05540d7819e02ac07d851b019e035c3a18169225e05eca5a84be81af02ac0678834805b033c05580fd01ae20d406b80fd068600b416480cf0e8a1d0c01480fb11a62b042c281811aa603ec56080ab096a4ba418688fd02b6058494984910b22116493940d7868603fc0a280cf005a0a5c07e818b08a20b2400e80d70425062e22880ab15fe0d4421892ba828b03f406780ff08a200b414b8ccf028a4c141c8414586a202aa07fc343005a0b0c06787390e8603fc1c2814501560eecac2882f12a639942b184ba828b0d0c01682c30e8603fc067838501fa0e74055830d0ec2452c1ac83a11de503fe0168297015603fc1a892c507423e0a07fc0fd019e02ac07d8afd101a0d0c07d80cf01fa2bf42ef802d05861d1439c8743003a14ac897835f0ab64a4c57a8403100e5c3207ec02d019e1d143a1802901fa03fc07d8003005e02ac0f4957517fa1d9c0c2818b096a561418694a30aca085a07ec003005a0a5c06780ab09c203f401d848d09320f0207ec0cf005a) (ReplayFast.packedGroup 6 0x2e72338c0011549198e000882880c70004031464980022242316c0011165187600093728c27000448b4607800226ea2fcc0011fd117de0008c788be3000449745ed80021ba2174c00105d1179e0008f0a8bcb00047d142ed80020bb22e6c00125b516de00089328b5f000469945ad800257da2d4c0012be5168e00095908b3f0004a5d42e380020b8a2cec0012a21161e000919c8b0700046dc458180023d9a2bcc001192915b60008dfe8ad700047e9456980023e822a7c0010e9514ee0008dfa8a530004720451b800242aa27dc001201113b60008f2c89c3000486f44d180023f3a264c0010e9d131e0008750898700043a644bf8002390a25cc00121c512de00090ea89330004829448b8002356a241c00121e111d60008e0288c7000479a445380023f5a21fc001191510760008fa4881300047ce42eb80020baa203c0011d75047e000811e880700046c243ef800239621f2c00121250f8e00090d487bb000484043db800230ca1ecc00120590f5e0008d5687a7000482743d1800243ca1e6c00121590f2e0008fa68787000479b43c180023f021cec00120990e4e0008fd0870b00046fe437f800233ea1b9c0011b310dae0008f9e86cb000474c434b800238aa1a4c0011da90d160008fc8864b000477b43218002346a189c0011b9d0c2e0008d408603000472242e7800238a2172c0011ae50b860008e2c85bb00047de42db8002404a16bc0011ff90b560008fe6859f000468442c98002388a161c00120710b0600090a8857b000471842b1800243d2153c00121650a960009056854700042bd85330e990a3e00090e684af2fac0178af4848f000449842218d8a08d20c7c001031d007e000802d003e095c11082472c4a0a3c5448741121d0a3e00f9625051303341c24247851200b200fc01f0059077e0008f2e803f033412381df003e1ddcbd48384851b5a2c2ca8c070d95091e00082470e82095c9c88d2902e20a3425486ec851b00043e98220848f0004110811f019a091c53b854f1511091e0008221003e091c516401f8002088400f944283f300040bb81f90c3e298200fc001003e0882144c0cd0511095e0668257005a0a260ef877684af03340ef85e1034d0336066802c83bf077cac982210ee213420efc1df011e08820efc28911ca08842ee872b04ae0a2400087d31512054c07380e103ae077c309816f23c10a260008221090a0d3410c8453050e09bca21895109522e0212bc0012ff90536395814c84a700044a8414d8ede053448f42478db205da11ac55112a508860008371023e000478c804d809a14ea10cc0011e31084e43c801b005e2f12107c0012ff5081e000825283f300044fd41ef80021e9a080c4b90201074e2178392838b1ac416241ab80062c020bcc00102aa58a4176417780023cca0a6c0012a920c0444c87a68287000421f41418002212a08bc00119b503f6000897481f7000466840b1800243b2055c0011e61029e00084fb1e610296000885c811f00046dd408180021072027c001056100b60008f388053000493540258b2654e4301401588f61322000c081005a00940278001003a0b3c16d81aa8003020401682cf009e080408b80250002005401480a5208e43446a8808f200d029604082e0805b02940408025067a00b40bd802901560b74c238462814b013c01280810646050c00e80e5005a05ec0268001014e0e141c1933b014a1732053c04f004a00a41008015200e020408b90d100023544047c0b1022238fa016c08f014e013c1008081022e00940008015005200b48688d51200e0cf408890471c7e02c605982a6805b49b408b804d003a00a41c2838303a62cc41a3898d02de05e42fc802c814f00a473040a5966207bc1078d670ce1023e040804d009e009404780a4805b00545b8802d03390296027802500523a4400e80290c9220e40cc408f90720e12027c04f11a6020402680ab156e102407e404f8102013407d80250006013c0838b52809f16140018081009a02ac3db886910d645cc42c932311a62d4425f957f02f6013c52f40818b52029c00a8029038a009400a80290696160404083d3271a1cc41108345135e0f2c15287251c29009600a80291de205346d38025009a0a940a04025829a00a46d380151de202c40008d25015616a408b8f5d004a389c09480a51e0e0b3c04740a5854e08043ac4025800200a4692814d1b4e05dc1678f07026a029439580250ed20eec3ac4025800200a469282cf1e0e04d408b8f5d004a005477880fb040e121424581f8840f02c43ca41778052045c7ae80011a4a0054778814d1b4e050c76581771ebe081c242862d11021a5c50d8313301d081e00080291a4a05346d380fb229a3d4409b848b16d505de91382f91dbd05360008015005203ec0a681770b520b5408b8ef11a4a3b2c78397991eba269c3eb87df0fd21e1469f862d1c4e1b4436e84851ebe07e6abe8f5082ef16a416d414d809a029e00a8029038a4c0405340018002100a091cef11d960a8c78340018002048cbd3814d005202acc2383b882470004bd3814d0245000600084c6828700540148142829b07441c280150052013444b8ef12dbe05020a1c581040d000600a80c70002045c0a182e708060a1417240018052031c0a180150b02053423a8001050a02ac3a384c2800300041a6414d829a))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc1ce83d307820b5432386830efa0af405a8d13047603ba1cec0a70f121d7c16f839d02ed1e2602c832d0f1108ee242823a8f13302424284a50475029e0ab814b0af20a443c480a70f411fde3b8832b8e561322053c0430e7a0cac05347a182ae0c923c4c2c505be05dc1ce83d307820b54b7a82bc873b1b6c05540838106580a1bfc321015610f427642af855e170a185c30b06fe0e74189c13706250dfe09d924c86170c2c68f813906fd1dde6a18dd1025238ca367c161062a01620adc15b0d9d0e961d283050d9f434c02c44918922023a24cc4b70dba126225bc39d0da212da24cc6cf093115e60c0843f064a15e45d9826123f21a5a2bcc43f064a05dc2bc832102aa1b740ef4601820e125a2bcc43f064a060412f826504b2101c0558601069110fe0a98321030210fc0bb815703be1b3c23182f5014a0cf221fcbb3080e098c12a80ab23f20d221edc43f07b609542bc42cf859e0d2c12a82e684c3101c13080aa847b06dc11e418ba34e062a2d6c5ad069a0fac2b6815702a611ac01387770f1210ec7a247898b5a0d342b681571e951dde2d6834d0ada054c69045ad85a215b20edd385004e199c05541a38e6e46440ed801f0a2e068c3e541dba322009c33385d910ae5d3c38f85ad0fb60bc40de83e719b90326210802680b30164064877680b3000c61180590f1259a40ed478980b20e8445e86fb0f11070e38a869b0385016642987f70f4201643db886723464c2c41e4853800627ac02c978d1079016602c800313d601642c28395003506360c6801a90a316540134849917a1becbb647ef90921fe428287ee8f931f240018abc8f83294400187c08fab2c5c00187d488cf165423343af823e054c17540cd819a0eba109c0cd04250ede06683b6834f03340d34835819a20d2049c0cd012507ae06681ea8c1703343054767819a1d9a155c0cd0555068606681a0909f03344a34731819a1cc23bac0cd0ee9032606680c880b3033402c419f819a067a426c0cd10f1212e0668cce892f033424b4443819a110a424c0cd11d5210606688f28dfb033437e46bf819a1afa348c0cd0d21082e066820a8927033424943e7819a0f9a41ec0cd1aa520e6066891488a303342284723819a1c8a417c0cd1f2d20a606691b2904b03346f5481f819a619a40ec0cd267d206e06696a490330334b1d4813819a45ea1c1c0cd0705203e066899a901b03344cb480b819a242a404c0cd13250d36066834c900f033447147fd819a2fba3fdc0cd177d1fe60668bf28fef033451447ef819a288a3f4c0cd15f11f7e0668bc08fab03345fd47d3819a2a523e4c0cd169d1f1e0668bf88f8703345fe47c1819a2a4a3dec0cd15311eee0668a9a8f67033457e47a7819a2bda3d0c0cd13c11e760668a4c8f2b033457f478f819a24323c2c0cd12111dde0668a128ee703345e24771819a1dda3b4c0cd16791d960668a5e871303341c443bd819a0ef23b1c0cd178d1d7e430829103011d5628e84a9029d151e70b91de822f151c08b849c8ea314ac06e87b087870f0c203836907dd0e060668381043115f604e802689bf137c2be86cd1099050e0a1870188d6009a347c5bd09851856050802688834e1401343d5917a07bc3b786370c290e2e23c9469004d041e066810686571b6c0bb42578cce009a0f8c1ad0301070e37d8922804f095c1d080cd04ae009c6a581c316ea0e2a0e1c0cd04ae009c6a5833503860f5412b8003161222f437d9786838703343478d4e82cf22f43b7816703dd009e0668027020e353a013c0cd0d1e0e2c1ea825700062c243958911004e11040d587730ace07c2013c68f0716095c00181c3149e0e8401341c387aa095c00188391611009e12b858507aa000c58492030352009c435832b252e2a2c0e1468f84ae0f5400194ff16110f56947825687471dbc3244257819a0e8c12b85e100762bd21d1c2570ede033412b8981117a1c9431b868f1a9e54f45de4257819a0e2c57a825716f2353a1c5c0cd17d6000c58341c98cd6140c7ed41818716000c40783a3019a0eec0c0838b07120e841604181819a07241c580030e0216141d188390302276a1d1c38b03920e8a1c5c0cd159207241ea87010f6e219c8d1930b164507263a8838b0ea607221c5c0cd0eaa1d440018b8b2f1219ec3b7933507160f323acc76f0be91d560668751000616549588b8a8ea303343a88ad50ede59a494e4751819a4a3c5644257819a095a3a7c0cd09e22be20e3c1c7049d0dee213837a89ff033457b802f0df906ae06693d309f213fc0d5474d819a11023a5c0cd10f20d642f6420f819a083a3a4c223044e007a344d1710d12156a3a3ce1f093912465d980a4862f092c18b400180021242246c00109191d160008aa68597000416542b380020aca135c00104d50cfe000833e8e8700043e4451d8002147239fc00112851ce600087d28e67000459f423b800208ea1dac00107691cc60008c92812f000404b45c580021712321c0010c851c9600096e48e3f00044e044f7800213da383c00114c51bfe00089368ddb00045e446e9800229da36cc001145904f6000813c840b00041024435800210d2360c0010ec50e36000838c829f00040a7436180020d82358c00123511abe0008706841b0004106469780023a7a0eac00103a908c600082308cfb00045e746738002) (q (ReplayFast.packedGroup 6 0x13543bf888d0d9216f431c863708ce1cc2167c2f305ea462215bc2b705730a5c26e85950bdd03b627884fd01da000c3fe42b7a3220e7426e82b727c646242df82ff042a018a15bc11507390aa61a6827b04fa11aa14bc0590fde13f4001871b0df906ae01381ab09ea1bf2138c00502b209ec1a6426f85ea17920aac155000909760a9800484ab0d34127c27b0009090e35b81b328fe008442d808d2d520bdc0ad422f8a1a009a047c29d011d08ae9c285d90b1e4144b9c42218aa21c0a0d3c9530ee2195a0a8c4252d620a220a1c599004d04de2149712820f09fc5d9410186360c6408883bc811f18343088605023e023c1d440ed89fa13c458540cb80062912041c4b71e99018e08383b680a316142bf8b1880830c0c361403385120a4a002c06300a2020c0208005006631d40a18157069a099c12880ef137d018e00280830066010463a814302ae17aa028c033010600140208c750286014431d84a70efd014604182f501490106020808305de018a020c00500660144020814280a3020c028807f869a0a1c10c4063800a014400f8c0880a300141218082800b0014129837306420144002806305ce04a402c808300fe032c34d8323052e0adc3f888870d1a0d041778181031e03b43c040cb80fe0dcc1908051000a018c17380af0066102467f808306d610ec24482f5005a10743a0810107961e8c3148bae80c7018c0c083e5019601441b9832119a60162065c0cb00a20dcc1908033010604dc02c834d04e204a4069828704de0d2c30f8300826f069c031c07f01961a340288373064200cc0028cff0106094412a822f069a0bbc17a8b43031e0b3c26884530f0202bc242813700c60e4a09bc5152f41032e1b98005182d01461b983210066001404182f305f2032c0a88059069a034c11082a900a204dc27d422181a610242c081378c3e19f414387388197001403f808305e60dcc1908033028616a409b80590682007c379407f800a0202029c3410cf50016019808300a600143ad814280a7020c12788210699001626e8083064608ac110869b049e0ae43f88887064200142c18053006614ec015812702a20b94065856d087a097403f878d237258d4371424f81060c84002824f0eb600cc041814305ae0d3413c8345079a0164069861f0a350b5e09381510a520c046eb834a849f0c84002824f05ae0d2409487e101550b5e019837e849f0c8409480590442093c065c08304fa032c379424f864204a4455805881db137428a80ed004d08861908005006608840418177014a0dfc127853b09a2138413881270fc1093e127812705ae02ac6eb834885af15b47288582849f0bd412784750d9a15b2127c2f300b2093c0948e51069509c602c812905e614a20d3c1a70105093e02c812905e60c02110c08304fa0d340198221048f09f433d8e930a3216548f54221814a020c13e82f10c6a088c016813192ba1dc4b8f8220800b020c17780050149018e21d95970201001604182670c7608fc002803300c6020c133863b047e0014123834d030214540988026848f215c12741318cd609c40554063ac8a050a019c13106e600cc0988083048e01641798062806700cc0bb82ad117d04c69c68083048e0b5c25280450066461c02c87070db204c435685b685af3024123c0830486020c10e80330101090e1a0843e8453199c38f421d86820faa019c033076a4e34129403380660ed431c808305e6599c25183fd004e08a410e8058845300cc31c80832cce0ff404182ef06820fac1144033876a18e40418033004e1ec420584a3003e0bcc177821d00b20d04114c1810cf6063a10ec5031a3e0e1428184be834f0d040c0405185ba0aa42c14033876a18e40d384a308ae44f4b6c943f0046101c04196670dda1c7c217862104c6090c2018033024e054401682470e8201442e28369086d00ce04196670e3e1bb413183c105f2160c10e87e304521f643a080330b89090e38f86ed085e020c39f82a904860b6c3a0822884870aa413180330fae1f748dc879330820b840a882d7069a09bcc3841a78106069c016873704864e34236818109160bbc61483db0939122e9c6801e88db0f941da867100b1090e12185b50b76069c01687370fb6007a121c639034e10041214385826204a41c243e58682020a1e0c06300b1069e1da863901061dfc42b95bf2cce5b64a1f868b0e8616a4a34802d0e821b4c38f845b073a17843ac91cf050e10b40d343b58c7212a42a684130b22215c394857b005a206443d423b88da009a041c08304764c04041823b2376023a1cec8410dfa138c1b2c7c700062c52041c3650476013c02180830d590d9604183638cc6016216ac5b111750af63b38764814f15ec264408382ee020c1658499014e0c340b140a786c608ea041c2bd02ee020c11d857904a2029c18380a4857b08ec16a83650a2a0af4027436581ea02e41b1c11f10be35ea16ac23b0086013a15ec32502ee1b442aa8462847709ac159815b017e1f2a119c695099107e609a837280831d7c0ab88170762121416c8177028e07e417a91870046010411d818f07ae15ac241856906ca0ed4b1f86270fc61f64119836323ce0f920fcc6e903f21c1a077c0ef014e06241688043057a2d1c05242bd894e57a439b93fa84771b3424584531ca212e2077c0a70f121d7c02182c505be) (ReplayFast.packedGroup 6 0x18f422e81990102025402c81d50c560c8c021842d109a213c00d86790ff614e427e87ac812b0a6c1d740818102027c0c080a5002a0cf2040c0592af617bc1e1884d00360a5c04a4053807a00a4b05801500a602041d78099057e0604052c3892fd10266014803d0102005419e82ec8103014c0c080292c164e8403083891e41014e01e8029007e00540408052812b49843fd4081807a582c00a809f068e05e48d381ab1409014e0d681d48087027c14281d4807b61a42278ebf0052582c1f8803d0e820a24153403d85121644038803d00b249fc0bd95b1079e2134427801b037e1fec6c987b4807b00541cb859107320074295809f00860604ad883cf0cd22134427801b198e4bfc2bb87730aa200f49fc404399da49fa014d60b007e19043a8943f236a58a40148043012a014c2ec85db0672330203fcced3021014e02c801505a60b7c09682b9217a430c81e87370e821b54c0890c12d0e59f2021c01500520b1c16f82d3236a00fc04f85f0805300a401f864104f6090201ed1910ee100a632096292c1602548c14015802a00f413580430172001401488a08087029401ec02900b20054021803d0d1a0a7c05f922b007a1a3414f80c3018a005402180050e6e033c33982ae8087001401483bf000a00e40148059002a010c3a4801f094e12a4250810705aa014c1a1832d208d014e359856701ba14b426a802700a60ca40d080fa80a716ec2dc8ca3194a10e4482404f9a2e0c4c92e40438052302201ac3050ebd00a601a80a5006a00a402180152ac6013a021c029002a039c01a80e100a6010c1194053805200d400a811f099a4e34264815512b5010e3ab804e806b00a401a80e10f9600f601a80292602007a01ac029000a00e407a84ef26020054631820522561cdc0914029802a09ac01480cf000900a60a08015802a00f402180350052007c1d886d88053005403f8271051e00a412b4035808600f40a64029808600f4029834d005209f400f8c0905d500a601e804300520204029834d008600f41d88147090a007c13d8267006a0cea040c053069a010c01e80150e661b6415487a5112a3024567818904f6099c32082d5093e44ac05b85d50e5e1cac2a3828d0ee202c2021c0430b560012021c01500860b640ef404384a600f6029834d007a3ca41428004807b020404c8053007a02a402182d9044e0bc41ea85d900b20bcc17782f50e6e06f408487230eea034c3c3822c821330e415040a9810201fc0ed4099810201fc021809903b6599a04cc2f10102176403f8053069a010c17982ef05ea005431c828f0cce009c2ca82dd0bea1cdc1504081802a077c02982f100861a3417a8227007a147c3558235041d01fe03f8053802a077c0ac80048087010c12a804305e20bd41a0818107d6014c04085e5044e18d411f80070d2a04c42614081802a19a414786b3048d014e1388043810202e40dc8004807b00f404c83410302042400a815302ae010c05482ef059e014c3d740a98212010c04c81570682060405480150db2215c0a29259004e19ac0cf403d81320d040548117029a215c0a2925901320d040c08117029a02a40a280270cd6042401e871e828b045428782d6807b00f4002409982120d3400a80a9028a05a404c800482d3148c0ef4145869a0424004800b000e051403f80aa828b19842f98256821302a400a8117021205a460481450152045c08481691812009c42b81a32e9e08a20d1c1090152045c12a8169804e00541a081810cd605a442b9259033e231438f419f85b20a3a0b4c015029a031c0ab86d90cf616b20a6c015028b1ccc13882ea8213045c0548015028a0454287810905ae03d43994145822e02a460482530e7a02a4604834d022e093c1754117818a0bcc17882ef05ea02a42ed84db0ace108401381172cce18bc15087372a9d045e05481170762020413881168153176c23c968b01521424285814505ea0bbc17882f309b615c42b38427029a461c0b4819f271a1faa0cfc7490d5615ec15041698e92020435581690ba9053628480070d2a48743b681690ee2130a0a2c0a904e2007a054c479022e007c054834107d62322054c479022e095400f40158152009c00a850300b1045e17a82f309ad005600a80a9004e13d427481ab022e082430041178df21ff200ac117028a053417a801504ba1bfc2fc401589ba045c0a6938d09660054240414d828a137408b80a9004e007c9c6859a828b02a402941178152014c08b87370059045e0a28741022e16fcaa4825d01521374256938d0e9a007c17a93dc822f05143a484dd029a176c90e97f308f214c40c48617022e12b20a6c0a9028a1d04aa4874c828b153c0a28005015213740a985ab033e1d340a697c50345067e2ed874724f5051635580a909ba16fc0a281530b5612b400f803f05ea10449ee91a70e9905162df80a9004e13740a2801f05ea0d049ee82ef03021d3433595fd2c4a0e220a2d3010b7e137410e84ac81530adc0cf8341030219a40a280a912ba02aa0a2c34107d600142d584c48153067c1a08181056e1d2426e801f05ea0bbc054853308fa0ffc119815323961aa469840a9856e007c0cf84dd0c0a0b840a280a885c3067c15b8341030219a405583fd2c3a00120cfc2b72d164e140cf42dd8aba159c49f41178e761d0408b42db92a61dc216bc4212312))) (q (ReplayFast.packedGroup 6 0x2260448058845315f402c40e981d20162111c33d00b1088628b8058843f142c02c421d8a2201620a5c14b00b1045608a80588223044402c4213868e0162043c08700b1042e0858058821b043402c410f821e0162089c11300b10416082805881bf037c02c40e581ca0162042c08500b10246048805880c7018c14b420983a21392102c275070507ce15696ee83b7005435041d789220aca053c169014d07563a482a2839f171c9ce41cd8c220eca0e5c0150d5d070e00a8612837f00540e741bd82d21732000c015000106e6378836c8357005432141a3802a1e2a0d0c0150d81067e0b484ae831700541d4413d802a04f20c4c1690985061e00a838c82fb00541b04179802a19220b9c015073105a600a837082bf00541cb4159885e102a0abc42f08210556217840c82a710bc33d402788de009a0a8c469004d05362028026828f141c013414588ae009a0a0c459004d04de1fe802682631004013412d8a2a009a091c50f004d045e22d80268213113401341078896009a04fc09f004d0406337802681fb118401340fb88be009a07ac465004d039e22a80268113022401340e18b22009a06ec425004d035621180268197032c3b240d38fa6000c52940cf89a61eea062c80d000624a2061c8070006235a060c80f000624b205fc6bf0f2902f63068684817706dc1ba4041844a0102054c4272da1029600a81cf0e490286013919100b10276013851900b1026e20b86670b1223fca13884710b21c840e14099802a0e8a04ac09b00b1024e37d88bc810300541b8832a80ff144c013406b8eee01ac09781351ae901ae67e812b1a1500f600a857b00d5004e01e8013051101ae1d484c880a70b2c0bb403da87e46d42c886410ea2088c00a8053007a192c226806b236e1c24337826d0752148449386af103201fc16280810aee024c2df86990eba107a049c223236a00f403591b704da19bc00a943f0e120ea432085210d5e01fc16280530c9602043a8881922f20c64a1f91b50b2211343a8881923e215da040c641124e0b1411185210ea22064895804b0446183c2ba943f236a1644040917908fe0c6c465818b00c63c7a040c04b0446183c0b981f280ff50fc03591b5007a46dc3208223002a19bc38485210752014c14e82e880d700f432580530026012c32091b5287e088c00b8015302246dc128866f04da1abc2bd881909920e6416f82c7011a01ac2a8807f2d0e220a03fc015099e01fc68f8fcb1ffe43046e98dec80ff133c08082b880d746dc8da8641287e088c00a866f0d5e206400985910ea201fc8c2403d8c8250fc1118015007a1abc02980172d6e46da01ec053007a1d048c1801700a600f48db8293287e088c02591b50ea2112c04080930e8219641af88190d2645e48e882e9016e05cc035802081271d0431140818e8202043ae862281030a4c32d8f70807b088c32091b500a6005c01e8431010213242bd865b0526268c0c04081844600541cc82df0aa21dc428c821f00b100f600b943f236a190400980810e6e206401e80150b22088c8ef95b10d410236279815f00b100f6a1f804b3022088c8da844b23a205b40468065007a0082046c01505be014c00b815a8103088c26485b30af6108c8e8859100fd014e0258641048200a600a81ac8027005c0258751287e46d4320801300a616441cd8223002a5a6c87f81d903ae008413c802905d203c40ad4053b0221c241cd8223002a0e6416982df0e760ea42d38423030e5a6c87f945903ae056c0108269017a59f432f40438bba1c442bb403d8ba203040214013a87e06448be804b0c820e6c8da85910446005c00a803d001e05f425d826904f205448418d1300a613242a7839910325c3400987712b9e5674441824303e5014e0c88591001e420c0be81b502a21cac02982e90e6e07fc15a81370a3d014e30483090aae0f9c1c88058807b50fc0258641073646d48be87510446005c00a855b007a09e402980df12f60d8a029c1cd032216440ad80bf017a030417480430b661cac396857b0e6e244c21181ff1b22544c15a969d0a3d010e2a78819110500f6111943f0ab645f41cd91b50b22005c00a91770ade00f402184c905a6056c05e8c0c808745dca1c80d504460054397872b0e5a169c30583e7008655643b88f28808701640d68cd6807b50fc8da801722ee088c2ad8641073600541688029858a037c4bd80252d6615ec3058316802f00a400b943f236a02841cd40178052582c01f801722fa18f445691c1013a028422c8043007a1d041c193f5052e430a021c1810e6a4fd414b8669222500f600e808d1036006e295856f004a06c41c382ea802f00a400a801d002e0e641cb8ebf30d214ac897809d08b207440e591a7052e430c40c82210ee1005e014960b007e005400d8017007a02740ea957b04de0baa01ec01b002e0074014960b26963df489785930bde072c2ad80ff0b4201840c083fb2879006e014803f002a11647aa840f1efa17fc1b086b10e56213400d809304261dcc3b192510ed1005e00a8095007e00540ea8017035a426200bc03f002e131c01e819d234e1fda01ec44f002a00fc0ea8029225e47042ff8059002e1874038801505360bac43a80bb09aa03b401e835d01f900f6426801b0ff61f7c41686a70ed100a6b05803f00e20fc400a8029007a014c8e0840d1eaa) (q (ReplayFast.packedGroup 6 0x22bc19f4119803e01fc077863f2a661dc40c440ef82d200ee0408771098d008e03f8119004602043b8403782d2007c4a680150482614c8db85fb24ee1b2c01d4023800604b400f84dd02d2005424286fb006e008c075804b046e0ba40c083c506465dbc33488a30b5a4c5c8e286e70cfe07cc312901a806f007c08c8735002a5ba40d6800304a201fc0968119003e13740b4801d05d2213401b82691dae09fc077403780060b0c19a87b315f625644178603006d046600f81690312546426340db831216cc0bc81690d1e04f400a870d22e218c42d792772302034615f80f2814b132c1164001803a611c000835a80770b4425a400587da0ba2001c0050bc2000c04c803a8007000c00285e1014a1c24385803b003a00143b781ef0d8a06fa052c0050bc222f401d409b830654e417540039046001400e85e100760f5400187fb013602941dd87df0ef21da2052c01d04a6001204dc003000a026c2cb92b10bde02843b1821d204a1f7a04dc0030cf21fec00281990926026c050866709ea0fcc7548ea70c66056204dc0050006027410e84df0fbd021e33a802680ef0afc168801e80e706043368153015501c611182ec80bb1af404d40558446044428e81b702c600840428089010e054c1c4918280330a6cb1b400b8032002cb1b814e805f17bc0ef850310a10016001802f0ee655ac002402f800a44cc434921f1732219c8d1802f0006015202cc29d0d3101362de84c8806f18540ee4005806e000c00287bd16f20af201bc003006e20243e1820f0ee61cac0be80590e121b14052801506b60d445ad83dd009a0f6202cc17d0bba164c295912f0102132493981930ed605cc009855124da08340ed80d51b2100e60da81c2806f00dc2c981e0806f07843db886b10b221a490f85850b92507c9344005800a00dc01c4055a6161da201cc005005e48ec434921f000607ac9a981e0806f48ec435929301c222c2002c003000a110c01c81e9035200dc97386fb010213fc2e78298807300141f0844280570e740ef4005802a00140d681bb07010016001800500e20c9c3e181a503ca015c19281810056027c2c5803707de0704a6b87b90b9e464c3fc80e9037a087c0b484dd0f8e05dc36d9350806f000c0c28772805706ec1928003000a01c419387c3034a079401581df024204cc09c805d04060dcc3e6803910ea487c09381f501c204dc9f4402b8376080402b8181064a000c0028071064e1f0c015837301a204ac3fc82c900ba00dc11b8127028203840a385492222049201bc057080e08c401b84ec805713740dd8003000a01c401681e5018e04643e380db0072000c2e787f9028e049c3b886c9260d00160d281e50006001419081f9030206b4192802b027601dc09786630c5a04d41018d130f9a487cbdc81f50f8605ec070854880570014001832103f206040d681a50056016412c80e90b9e1fe2015c321034a000c00281f9005601cc0c081ad064a0cdc3f9879703ca137402a80c701d21fe42e780db83f61efc8d183ad2a8d0156002837302b603e408a82030f8e1f4420b88451d9e130423b80da805700140018181035a0c9419b87f50f220c840f282110ff2173c12c84dd02461f1c239802b06e6610449e820300aa48da015c4dd0b9e031c0a581fb05921f14727883b0056459a12cc1e500b255340b14211825a08420fcc05700ea088a090c003024213f43fc41218376341426e83150072000c09084f10f8d048613684790242049a0ebc50106c9071606a802682770c940fc8320809f077c0e2804f027601620e3c11f09520b8a059c0570301020e04192e31e061b747ac40578166015c19041c599e6345c467805880af015c1a482590649013e0278058816702cc02b8696817302e4b1b40b38506075a02bc1d704ee03d41288057060a071c059405781ea075c128815b038a071c02b40f5864a075c07a811f04a247e207ac1d70ca60944182825f02b61b3c13880f484bf0ccc0eb801504be18c41668251060a194c617825b02a602743fb979884bf09448e381d684b7231c0b141d7864a098410c825104be096c1328bb30c7609ec0eb830506ce056a13dc251058e015a132c25b04be12d418883070bcd096e12d8324838f071ca3e425f84a2121a0e3c5ff0bf6071a12dc34904b602aa059c30f0bcd015e2f3830f0592179c18881d7064a0a14190815b025e099412f80e502c6015c7758eb304f63b9202bc0b3043202ac23184072c72194c02b86352e3a29cc3f68677235a181a142c27701560c4436a846284f7194c31a971d11820e2433b814884e30bb4317867683930ccc33581c9045a486c372426d88f208ca135c8510bdd099e00a80e903450976895963680831544020425781aa15da12ac85914fd094e3b786c9014908f611090cc842303a402c4091802a03a40cf4085810a02440d9811104790416082823c838703742bb4149828608a40ec404383665b3c2c9852b225e052493681c30e560204942817d0ed6010c01e41c383860842127c1b3049d08460d981110421093e1dd8111042d091e00a82228487032426c423f81c204dc2a4404381aa010a119c0c909a9049e09386ea80fb049c03e422d824e5992051c12701450596093851e824b049c092405982ca01620b0c16100b1058e0b18058825b04b402c41238246016204fc09f00b1) (ReplayFast.packedGroup 6 0x19e0018b1a80a7000c3d3404d80061e72025c0030f29011e0018b1c8077000c492403980061e3a012c0030f09008e0018920801b21442c78156800b077c27581d6800300040b48015000a06b401181a3033e01340068169000200140118015035a068c8db826f003d008e00a8076800b00040b4801d000a02040c384c712b61dc4011837b014e18cc0294023800205a40c380810e5e014c9998082800b00040b4800500a618c43f283830045001600181690df600144268001003a00944ad84ab08f211ec01c86610e2e229493880830c620624326933306be21c404c87610bda000c3a78afb29521eca01cc16900a5009601281690002014a012c169002a13dc0028001004a0a04145801f01060c3446340258006198431e895707e21bec002884d000205a400e8023037219340c495fb16ba206408b80fb02121c3438b86ef113a15dc8b982c3066a2bec2bf853d105e180c1854005800205a400a80e90122099c026822305d20bb4002804b011a0c342388a730047126485f400d878a054c09b400585da330c141918280030014011800d00022ca4431806700fd00160068005002a008c00082c5236e06ac594863f0576007403487708003000c000800d0302008c37d800509ba05a400a801d090a0094199866900721cd4bb788a323261eac98b91c50dce1ad401d804705da0bc4179829d00e208b43b883830eda1c442a891cb0c3618f449d8e3d07ee42ea038c00309ba5dbc4519317238a0ccc04c807f04162fb4b6287d4808f00340028015057e02ca01dc33309ba14240a3807900761624063813f039100e600681810666008c37d800509ba05a400a976f11464c5c8e286b5007214240a3803b02a6034201cc1890e5a16e4011800502d2005406d854528460afc152402582d200540748070800300340008003109a0e0c081400d800600e44268023000a00040b48015003a00940c4872d0772011c0e98667284603a407582bf0116026c2a1800c81371c3431882b0801b1a3c38581cb01521b1c08d80f302da0032045c1890e5a16e40118005045a07fc06d4047800600940008039109a0ee40c4872d0b72008c0028169002a00740a380db026e1c2c2a181cb2846040406a804701d60afc0798615032a19548014025802a06b401280030072213400085a2804b0004011803902d20bb400a84f701c6126c04588190e6a0074c2685c3106e5a1c2a1802503a20aac3b8822b052218647b88efa8117000c40c8735109a0074081984d0b8620dc07f9686807705a411681d3294900e6016800500760054162802304421dc415d80390c7e0074034c15b053a154421540398072008a01dc0050046005416282bb027600e66618218806f25a42bb402381de000c0118005002a088403f8153109a0604333807906660f5c1e983cd07a20aec40f85868047000c0c387210102000400a80ef044201fc284884d00d20cd40d6808b1ddd00160b48015003e008c00280390102131c026894d006e08e401d815703420b443b8808b830e1c8404085090cce01a419a83d305023bd2034c0030f2a111c3f44037800605a400f8039009a25340c3872f0102001401184dd002a0904c2991b724ee03a4168884d030201a4284803680d3000c33683d3065e1ecc5068afa8073008c00f803910c62ca4033c1810cd620740a98389079900e600f863f000a008c0b4953522e200e404c85092bf61b2c07e819b096900e600f80230c7e001400a823702ae00e40cd801d22e215ec0c4800102d2179c10c8ed700cd00e601d8169096211e41164005803e14ac002855f0ac6159401c954b0502086201cc00500721c24011801f000201a407b81810cda0f32034c01f043209fc13c858f0a7e05a42f3843500cf20a425a4039800a163c0774005803e05a400a803924e61294002403982d2026c2958023003e005400e863f0e125ba401c80fd01c612940cd85490ab6022c0da811900d2019cafd88190ca101a600e855b02d2026c00f82492dd1019e00180670a56007c31f87090072005400e802302d2026cb7480fd01c6066c25285490ab6022c08c8735036a00ec37d806f0d1210a41af80bd0d6a199cad987171086222445186a323260cd484587e880cf14ac00f8039002a0074011816901365ba407e80e3033612942a4855b036a00ec0348067024246348f780a512560c62090c01f007200740b4809b2dd203f40cd801501c612942a4855b011614ac31f870902321cd4090835f0e261d7405e412182d2195425a4119836a05a400e818903aa16cc00692050d1203cc32a91ee81fb05a400a81ad05d100e600f816901365ba401d80230072152425282e904f209f45bb403b82d20054074821305d100e60b4833f0046007c0cd8003064a4fc419a879c8047007c000816900fe008c0708137047e49cc431863f0e1200e40ea87450202011c0cd827f02ee0ddc152403981c204dc9398709003e18fc11f8169013614ac3b888190076038409b92730e6a007c11f88630a5605a400a801d0c2a0644023835f017a11ec3ae84b100721bd2023c0d5020208ea01dc819003a0654b4385e702da073440982570a41008e03f81690076008c07e814300fe00041c0801d003e18fc8b8857b031205a42f38829096a09e410c402380fe007c0b48023008e03bc31f9533023217744ab819d02de)))) (q (q (ReplayFast.packedGroup 6 0x11c40028013002200ac32e8019145e03da00cc00b00120062015c00b0026218400cc47102d2005a008c009000a0944009801107061e7a008c00b001211c40028251002215c4bf38c2f145e0232008c0130016001400480110082023c11285210a5e094400c800d288d00662978471034e0c0c07a82e30e1228c42a09446802309441c18c9c80130014128800b0082054c8e38005002603ec103400580160104009808f0032462c11a80570302004c00580190632017c01b80050056002c166804e800b002c02080192316060402f8013000a0024008804505da0dc40ac801b822e17ba008d1c102ae04040534009841e002400091c08013002c009804505da05a40ac81170e8217d2002c1810026023c00580410032462c02f800500220024024876b0035012607f8136803704041af401180be015c0c08013011e002c02080190632462c18f8037000a14fc14d80110bb24fd400d8021008a025a008c31f23160c6403980f10f360154032810c800b015c0c080130016006418c918b063e017c01b829b00220124bb1927f022e0014039c045009d0016078879b000a0432024c04901e21e6c08691a700aa0196002813680ab03c4086963702750046009800b0082015c00c8319063e060402f80370536002402a80110ed6045c93f4011802249fc2b0958526d6013c09280e880ab05c405480991d7900de01f80fb051603fc10680a880571dc437b401b8a5601948f786510aa23dc200cc01900ae002c0098181006e00ac00d81c701d20c24463401b806e00ac022800b00360c6c08880b52c6d006e14d801b2c6e015201bc037002e14ac01f85df0016010400981c70eaa04dc14d860f00be0a2c03980d880bf002c0714037807e002c020961d238205a4238401980ae002c0208013003203d41848037007e58748e0847109521b3a01bc01301ea0c24005875f0056036ca5c402b8016004c176801b05c5006602b800b0026060400c802b038e0c2406d808c8057004c00c800b0056006c041402b85c60c6c022802a80370b34184808c8033005c009801905c60a6c0a782ed0016010404780e300362dcc1de852b0bba1cac24e401b851601cc01f852b24fe0ef42ee855100be008400d81750ca221c200cc00b0082004c0478019038e12a424f830908e2135c145803700e714fc2a0807c806f04dc3aa803f0a560ef407485dd0aa2017c37a81270362194401b4019807e002c020876b10ea027c00c831a80af002c009806b00ae0c0c0e380170026002c035807300ad01d632981c480e70c3c005825a80d7011401f82e3060a023202bc0570016004c0c0806b00e60b342388275058101ce07a81c7063a00ae05a9637022a469c015406b8026002c1718305011a09cc1604057844a002c0208013011e0e7c0c0824b013215442a540418c7218cc238400b801600d61c182188037040c054400b803601cc04e822f00fe17640a28141002606b41e4808f0ebe002c05c86390a4215ec29780f7008a58dc05b93de803701cc0a28141002601d40778035002603bc03a829d003601cc0a2814100ae0a4403580410c7202e2020c227008101ae03a80730282051400980ef00ae0a44181801b01720334166806a80eb006c03981450282004c03a80e702ca176c3638057035a0fa408f82e301ea18e4022852b01e5015e02b818081eb047c20982e281cf03bc0098075003601cc08382e3008a039cb1b916502c9039e00980e681e715ec12e40ef80ae07c2073cd1305c5015e03981450282004c02b818e80eb128c25282ea80af006c039822501de0be417d82f700ae041c10a86b70b7e04c426d816480af03bc00980730282051400d82f705f6015c07380f501e601d469040f59a2201d603a80cb00e22e9c02640f384c60c82073d45901cd03be0098073028205140d7405780e6004c02b8141028a01240c782fb05de0bdc2f38171032a0e3c073c2db2e59006e073807302820514009801b031e0602073c2230036060400980f4803701cc09681450282039c009821307d20a4414a80ef0c7a45f407e91c1020a047c18380f30e6a0a240a4946300350416077863d00e604b400981410426051414880fd23820fa408286870cb20d7a082c21300e6051407787412df503f602280f681df01cc0a08013028a084c14a8291020e02a407b83c301fa03bc08f40fd815216742098045309a47746d881fd1b2220642fb40f7874a0b8a03ec42d015101ce333807d00e64334055407d807e01f407e822280fb00fc02280f7002608c40ad807d022a590a05cc013046202e207bc013020a08c400b810901720bb408f80e5047a03da084c013020a08c431c876b02b2002402280492ec6025c05491e70771041626e83f1044606b40c0866b00f2028c8c988a326f103fe31e80010ed503f633381ad0302054c54f40b985da047c02280b881ef1d7c077c307096901ce0398013035a08c2075c1010389038e1a9848d0dbe1b5c24140db918e03a206cc6512bf5004e0008012801f003c08240a3888a154c22440918a0a13c41b2406180620242028c0610145000e001805081ab000c3a540d180061d3a063c003106902fe001821a817b000c46140a980062132052c0031095026e00180be8133000c228409180060362045c0031015020600187e880ef000c58940718006295a034c0030f65) (q (ReplayFast.packedGroup 6 0x5ea410e80a10d2240943e44007805e00340139293000e0d94812824f008d001e00a802f2526057400381b3022654bc0db82170b7e088c00a80010016057401780b3012a056c0728021085200c403788290cb210d42cf95fa804f00349498442801b00bc1148143003a02a401c806b000e06cc013804302925b3c01b855b01ba042c0068205017501ae05484430b0a01aa03bc123000100e6016877100ee00e402885e910d6216403c92d711f901e6017824e80ef00bc127844280d31624a49806880bb034c02f805c80eb00bc03a8851013a1d6203ac76f266a030c0f781730e56057c35286b50d3600fca2095b3111101ce10e8000802f063400b406d81aa005a008c4df002101ae1ca801680d351540084065a3ae0042031c69d002101861fa801080bf11cc00840538b960042028c5c70021013e1988016809b0e8400b404b891e004201fc4f5002100e627c801080370eac00b4005878e005a000c0170002004401f8115048e02840b0801b0072110c00a80e501be00640db815d004200143224045805e091a01cc011007e00e2020c017074e4abc44d91a32ca500e613581df0402013a018c10f2dcd00be0008016804f08a4a1c40259056004200dc01109f2077a00bc017005e006c025808b02cd005e008804100d213e42e380150b0a17a4435885925fa060401280170df61c54a268661004d005e00b801b0656012a012c01100d2005c27c85c70bd221ac42c801b00961cac02691390df6132200bc02f0036012c1dd801100d2161427c85c70bd221ac42c92fd03021a6c00b808108e621a44138495039e00c4436931710ce20fc045801b009605cc0af85510e5600540208039004a1db435a91d72af2139c37086e30ab2106c03080af0cc219943cc8027235a1dec02683f902fe07b41aa816a8083004420a85710ae601a427c802f0036012c4158867107e005c040847309824fbc07c86b5077647643b64017805e006c00b403f89ea077a017c0c70151009e0a18615003d006e008801b00d213e42e38753019a411200dc011004e13f400d808108e65a5c2ac958f0151006e95e889b003601342cb85ef255e08ba015c7830021009e00d804d0b2e02842f79025043a020200fc027001608ea00cc113003216fc10e98170bdd006e3a981bb0149006610e811317d217ba008c01f00a60064088801900be00ac028952f0b7e006c017801110d6216496b80a88037006402f802b03660e84a9781e3036e085c0288045007e02a41ac83512d4200b4021801b0ec2161437d8b5b2ed90046022802f008252a42f184dd0021017e028818d0089014602880a10cce00a453d801a8033003c00c402983de22f44f9891f0d361bec26e86b5269d003ea9e80a8800f001c0d9800e802f2524025400d81120032008c2330091000600b818100be00a400083352f1e205442c976f0df622f40084029800200a43348597002a0cd4a7f97a900c6002c03280672ffe1c140544029866a0004454806b0cd200a40c0406b866a00040358181115225dc14380aa80d70cd4b62825100be0004bc7881510b20954bb78093019d0196b3a86fb1065018e3348001002a48fc39385ef116a22dc62193410016216498b822f0afe5dbc21986fb2cea01da02fc05f030219a4055405f80025cdc1cf83d50131015e1ef983680032384000405581c20d7c9394017802a06b419a832480030cd400b83a113fe5b14408804723464c2c2218949077600041f1405391c20114028c33503ee014401f801907aa1dbc69d839f005616344244051866a5b1400d400180020592027c00100c50126000839c808b000437e4041800212f201fc001107100de000917c805f00042d2402b80021f0200fc00100a5006e00088248033000424b4017800213f426e8505005e1bf2002c5bf0009003606e823a801321440a840058852043c26a4003801a000c0028223035a002422080f907e20604281811d0f5201e433588310145000e00680030016005c8d38154802f0034428800b0bdd003600282230016003428184fd09e2141437e838b06c90036005800500120bcc17e801b003200340d68013002e060200cc00b0c72006200bc9530e22007c33a80170f5d006e3b8800b0161002600581df00120014111800b0a0613c4282824306c9002600480050446140c00582430055003600281ad0446002c17c82f70012140c121800d2f1606040689781017d003600d800505f2002c11180090a06090c00181ad001900ae281844101d900360288503001601b4048800d10a218cc013400d80160244281800d010d006e00282f90016088c004850304860bdc1128003035a0c8c126865b0036014403a88510055006e00d81b30a6d006e0c080d126fa02fa00cc6330bc9002600581de800700140d682230016004c022803f00060be417782eb0032347c00481808033140c098824301d900268f986691c9204a47064003807e011400281ad04460c8c00580130012198400c81810036347c03c814d000600dc175869b0dce61844444037801200140d68633003219d432782f100570b6c016401b8a0613f428281310df900660058009000a06b40a9801a80235b1404d4009800a06b4111800b0026060401f87af0a0613f4282813101da032401388510df900160058013000a0024008803f00d62182008c00b0012) (ReplayFast.packedGroup 4 0x1c62000c005009e0604000802d00160b6c00880512c624a4c330809f001d0046003802d00160b6c3878711048e05740c581a9009a035c330888b1136468c3ff837d048a0c7ca4c81110885002e00086b50016199c00b86c90021005e333805680171ad400080770016015c008c007000a013c000858d004600ec1b281a9009a1c7444d88a30ffe20fc98b837906fa0194370841900b61f8c1ab80628017001c0058005009e060404f82470cc206a402680112272226c3ff837d048a00ca008c007002a0044026807706ca017c0d48005009e0604123809f0cc20fa436d86fb002e007c402837906fa0d3c1228c4504721d7a00fc00723f626c200bc6fb009a00040bd800d017a20040298535104e012a008c017000d003e00a85630ae2007a002c04d0009003600381a917fe02a2002c007000a1a04054400189ba0004024400b8376001e003802f001a01dc069800b00e2003c06581110056033c1dd914b00d90036003800b252601c2005c007001e032c01780750142033c00c803f00b9001e007802f000e01d405097a9043a0034005948f0fa9002e00a81b3005e5ea400593350142199c2cb85d900d2409435a819704460444a3f80852a5e06dc0ad943903b216ec2df85c101ca05ec01080110412019cb3a835f0e820162006c02f000e))) (q (ReplayFast.packedGroup 3 0x3c3654005800a00640334011806a005c00d800d002203aa00dc035001a00bc04f400b8bae001400c800b0d21006600b89f30001005e0068001005e0272008c00d10a20002006c00f0016001c00686671116226c42c88ff0f92006c34f400f805e01cc000400d80160004003866700520104348400b800200bc00380a1007e00643338029000a030406287d50ba6105c04c888b00f60dbc48d8a7d1136228c03085270d761ae43ff919310fa4e4c69e87e72c7d00160178001291e0282000c20f005e001c2c68001073e00141dd844328e2526405687cf10060032002c007073e0144012886710d61ffc42c81e7001a) (q (ReplayFast.packedGroup 2 0x2003c0050006008a000c00b000100163068000800717f4000c00f0006008400080090cc210540028525000d0026008800d003a0152000c0170036003400480008007005400140238022007401e4021801a006c00b870080170054022808e800f002c48d8006803f53c40034019ad0a0002007c0110032) (ReplayFast.packedGroup 0 0x40bd8009003d00060008019000e000c002870c80131bec00340018026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37420 : (runProg 6 (evenMask 217) (s37420,get4 s37420 0) p37420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 27] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h29 h30 h56 h60 h64 h78 h80 h87 h90 h91 h93 h110 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s37420 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R Z7592 u28 28),(R u1 Z3 1)⟩,⟨Z724,(R Z4786 u90 90),Z724,Z724⟩,⟨Z1770,Z5782,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7005 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z166,Z3813,(R (R Z7688 u28 28) u30 30),Z166⟩,⟨Z1030,Z4965,Z1030,Z1030⟩,⟨(R u109 Z1931 109),Z6296,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),(R Z7237 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4130 u78 78),(R Z7811 u64 64),(R Z323 u23 23)⟩,⟨(R u87 Z1184 87),(R Z5157 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2067,Z6726,Z2067,Z2067⟩,⟨(R u60 Z2960 60),(R (R Z7339 u16 16) u80 80),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z466,Z4554,Z466,Z466⟩,⟨(R (R Z1460 u90 90) u91 91),(R Z5347 u90 90),(R (R Z1460 u90 90) u91 91),(R (R Z1460 u90 90) u91 91)⟩,⟨(R u43 Z2246 43),Z6905,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3326,Z7426,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7619,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4859,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z5842,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z187,Z3861,(R Z7722 u64 64),Z187⟩,⟨Z1095,Z5023,Z1095,Z1095⟩,⟨Z1979,(R Z6460 u30 30),Z1979,Z1979⟩,⟨(R u56 Z2750 56),(R (R Z7264 u30 30) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4169 u78 78),(R Z7848 u64 64),(R u87 Z345 87)⟩,⟨(R u87 Z1200 87),(R Z5195 u90 90),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2100 u120 120),(R (R Z6774 u16 16) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,(R (R (R Z7357 u16 16) u28 28) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨(R u29 (R u27 Z1573 27) 29),(R Z5438 u90 90),(R u29 (R u27 Z1573 27) 29),(R u29 (R u27 Z1573 27) 29)⟩,⟨(R u45 Z2300 45),(R (R Z6927 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3384,(R Z7456 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R Z7648 u28 28),(R u65 Z66 65)⟩,⟨(R Z933 u90 90),Z4893,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1858,(R Z6066 u30 30),Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7138 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3978 u78 78),(R Z7756 u28 28),(R u65 Z233 65)⟩,⟨Z1125,(R Z5068 u78 78),Z1125,Z1125⟩,⟨Z2018,(R Z6548 u28 28),Z2018,Z2018⟩,⟨(R u87 Z2828 87),(R (R Z7301 u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4232,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1233 87),(R Z5239 u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2196,(R Z6820 u30 30),Z2196,Z2196⟩,⟨(R u126 Z3195 126),(R (R (R Z7376 u16 16) u64 64) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z587 u16 16),Z4692,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R Z5610 u90 90),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),(R Z6961 u28 28),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3452,(R Z7503 u30 30),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3733,Z7665,(R u65 Z117 65)⟩,⟨Z1002,Z4928,Z1002,Z1002⟩,⟨Z1880,(R (R Z6242 u16 16) u80 80),Z1880,Z1880⟩,⟨Z2628,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z277,Z4081,(R Z7778 u30 30),Z277⟩,⟨Z1141,(R Z5096 u78 78),Z1141,Z1141⟩,⟨Z2051,Z6646,Z2051,Z2051⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7320 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R Z403 u80 80),(R Z4429 u90 90),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1306 u91 91) u93 93),Z5287,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2228 107),Z6864,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3246,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z617 u80 80),(R Z4758 u78 78),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1675 u80 80),(R Z5642 u90 90),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2435,(R Z6983 u30 30),Z2435,Z2435⟩,⟨Z3498,(R Z7560 u64 64),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R Z7598 u30 30),(R u65 Z21 65)⟩,⟨(R Z749 u16 16),Z4798,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z5795,Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R Z7015 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z174,Z3828,(R Z7693 u28 28),Z174⟩,⟨Z1034,(R Z4984 u90 90),Z1034,Z1034⟩,⟨Z1956,(R Z6312 u28 28),Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z7250 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z330,(R Z4149 u78 78),Z7818,Z330⟩,⟨(R u87 Z1188 87),(R Z5164 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2077,(R Z6739 u30 30),Z2077,Z2077⟩,⟨(R u126 Z2978 126),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z475,Z4560,Z475,Z475⟩,⟨(R (R Z1464 u91 91) u124 124),Z5377,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6915,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3337,(R Z7433 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7632 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4863,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),(R (R Z5968 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z7073 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z191,Z3866,(R (R Z7733 u28 28) u30 30),Z191⟩,⟨Z1101,Z5036,Z1101,Z1101⟩,⟨Z1988,Z6476,Z1988,Z1988⟩,⟨Z2770,Z7278,Z2770,Z2770⟩⟩,⟨⟨Z354,(R Z4185 u78 78),Z354,Z354⟩,⟨Z1215,Z5203,Z1215,Z1215⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6781,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4628,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1579 27),Z5466,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2309 45),Z6933,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3394,(R (R Z7460 u30 30) u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,(R Z7652 u30 30),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),(R Z4906 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1863,(R Z6098 u64 64),Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7158,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z249,Z4012,(R Z7761 u28 28),Z249⟩,⟨Z1129,(R Z5078 u78 78),Z1129,Z1129⟩,⟨Z2028,(R Z6554 u28 28),Z2028,Z2028⟩,⟨(R u87 Z2833 87),(R (R Z7305 u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z382,(R Z4262 u90 90),Z382,Z382⟩,⟨Z1241,(R Z5246 u90 90),Z1241,Z1241⟩,⟨(R Z2203 u110 110),(R Z6828 u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R (R Z7382 u16 16) u64 64) u80 80),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4734,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5617 u90 90),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2333 45),Z6969,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3458,(R (R Z7522 u28 28) u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,Z7673,(R u65 Z127 65)⟩,⟨Z1017,Z4936,Z1017,Z1017⟩,⟨Z1885,(R (R Z6248 u16 16) u80 80),Z1885,Z1885⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z7201 u64 64),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z289,Z4088,(R Z7783 u30 30),Z289⟩,⟨Z1145,(R (R Z5118 u78 78) u90 90),Z1145,Z1145⟩,⟨(R u56 Z2055 56),(R Z6688 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2893,(R (R Z7325 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z414 1),(R Z4436 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1327,Z5297,Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R Z6877 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3261,Z7405,Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4762 u78 78),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5755,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6993 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3517,Z7570,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,(R Z7602 u30 30),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z4812,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1781,Z5810,Z1781,Z1781⟩,⟨(R u113 Z2517 113),Z7032,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z178,Z3833,(R Z7699 u30 30),Z178⟩,⟨Z1038,Z5012,Z1038,Z1038⟩,⟨Z1965,Z6328,Z1965,Z1965⟩,⟨(R u113 Z2719 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4154 u78 78),Z7834,(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),(R Z5171 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2084,(R (R Z6764 u16 16) u80 80),Z2084,Z2084⟩,⟨(R u107 Z3042 107),(R (R Z7348 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z489,Z4568,Z489,Z489⟩,⟨(R (R u29 Z1487 29) u30 30),Z5391,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u107 Z2270 107),(R (R Z6919 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3353,(R (R Z7444 u28 28) u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,Z7638,(R u1 Z42 1)⟩,⟨Z906,Z4870,Z906,Z906⟩,⟨Z1838,(R Z5990 u28 28),Z1838,Z1838⟩,⟨(R u113 Z2550 113),(R Z7109 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3881,(R (R Z7739 u28 28) u30 30),(R u1 Z200 1)⟩,⟨Z1108,(R Z5057 u78 78),Z1108,Z1108⟩,⟨(R Z1994 u110 110),(R Z6493 u28 28),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u126 Z2780 126),(R (R Z7293 u16 16) u80 80),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z360,Z4190,Z360,Z360⟩,⟨(R u56 Z1219 56),Z5213,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6790,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3143 109),(R (R (R Z7365 u16 16) u30 30) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u107 Z542 107),Z4647,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u29 Z1588 29),Z5475,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2319 109),Z6939,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3418,Z7474,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7656 u30 30),(R u1 Z89 1)⟩,⟨Z989,(R Z4913 u78 78),Z989,Z989⟩,⟨Z1869,(R Z6194 u28 28),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R (R Z7175 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,Z4032,(R (R Z7765 u28 28) u64 64),Z262⟩,⟨Z1133,(R Z5082 u78 78),Z1133,Z1133⟩,⟨Z2041,(R Z6578 u30 30),Z2041,Z2041⟩,⟨(R u56 Z2844 56),(R (R Z7309 u16 16) u80 80),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z389,Z4290,Z389,Z389⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5271,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u43 Z2211 43),(R (R Z6847 u28 28) u64 64),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z7387 u16 16) u64 64) u80 80),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z605,Z4743,Z605,Z605⟩,⟨Z1656,(R Z5624 u90 90),Z1656,Z1656⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6974,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3464,(R Z7533 u30 30),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z7678,Z141⟩,⟨Z1022,Z4946,Z1022,Z1022⟩,⟨Z1889,(R (R Z6266 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2670,Z7223,Z2670,Z2670⟩⟩,⟨⟨Z296,Z4104,(R Z7788 u30 30),Z296⟩,⟨(R u87 Z1176 87),(R (R Z5122 u78 78) u90 90),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u56 Z2059 56),Z6713,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u113 Z2924 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4448 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5314 u90 90),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2238 107),(R Z6891 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3294 126),(R Z7413 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4769,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1731,Z5762,Z1731,Z1731⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6997 u28 28),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3528,Z7576,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3618,(R Z7611 u64 64),(R u65 Z29 65)⟩,⟨Z776,(R Z4831 u90 90),Z776,Z776⟩,⟨(R u43 Z1801 43),Z5823,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z183,Z3854,(R Z7703 u30 30),Z183⟩,⟨(R Z1065 u23 23),Z5016,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1970,Z6450,Z1970,Z1970⟩,⟨Z2731,(R Z7260 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z341,(R Z4162 u78 78),(R Z7841 u64 64),Z341⟩,⟨(R u87 Z1196 87),(R Z5178 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2093,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2093,Z2093⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R (R (R Z7353 u16 16) u28 28) u30 30) u80 80),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4586,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5403,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u107 Z2277 107),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3375,(R Z7451 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3672,(R (R Z7643 u28 28) u30 30),(R u65 Z62 65)⟩,⟨Z922,Z4882,Z922,Z922⟩,⟨Z1849,(R (R Z6038 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7117 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,(R (R Z7747 u28 28) u64 64),(R u65 Z226 65)⟩,⟨(R Z1121 u30 30),(R Z5064 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2006,Z6510,Z2006,Z2006⟩,⟨(R u56 Z2790 56),(R (R (R Z7297 u16 16) u28 28) u80 80),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z369,Z4215,Z369,Z369⟩,⟨(R u87 Z1228 87),Z5217,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,⟨(R u126 Z3188 126),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4672,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1608,Z5494,Z1608,Z1608⟩,⟨(R u109 Z2323 109),(R Z6950 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,(R Z7485 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3719,Z7661,(R u1 Z101 1)⟩,⟨Z995,(R Z4920 u78 78),Z995,Z995⟩,⟨Z1876,(R (R Z6234 u16 16) u80 80),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,(R Z4052 u78 78),(R Z7773 u30 30),Z268⟩,⟨Z1137,(R Z5092 u78 78),Z1137,Z1137⟩,⟨Z2047,(R Z6594 u30 30),Z2047,Z2047⟩,⟨(R u56 Z2852 56),(R (R Z7314 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z398,Z4329,Z398,Z398⟩,⟨(R (R (R Z1301 u90 90) u91 91) u93 93),Z5280,(R (R (R Z1301 u90 90) u91 91) u93 93),(R (R (R Z1301 u90 90) u91 91) u93 93)⟩,⟨(R u43 Z2223 43),(R Z6852 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3236 u59 59) u64 64),(R (R Z7392 u16 16) u80 80),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4751 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1664,(R Z5632 u90 90),Z1664,Z1664⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6978,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3489,(R Z7545 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,Z3769,Z7683,Z160⟩,⟨Z1026,Z4958,Z1026,Z1026⟩,⟨(R u109 Z1918 109),(R (R Z6280 u16 16) u80 80),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u124 124),(R Z7229 u30 30),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z300,(R Z4123 u78 78),(R (R Z7793 u30 30) u64 64),Z300⟩,⟨(R u87 Z1180 87),(R Z5150 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u56 Z2063 56),(R Z6721 u28 28),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2942,(R (R Z7335 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z455,(R Z4466 u90 90),Z455,Z455⟩,⟨(R (R (R u27 Z1383 27) u28 28) u59 59),Z5326,(R (R (R u27 Z1383 27) u28 28) u59 59),(R (R (R u27 Z1383 27) u28 28) u59 59)⟩,⟨Z2242,(R Z6900 u64 64),Z2242,Z2242⟩,⟨Z3317,(R Z7422 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4776,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1755,Z5769,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z7001 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3564,Z7584,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7593 u28 28),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z4790,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1771,Z5789,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z7006 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z167,Z3817,(R Z7689 u28 28),Z167⟩,⟨Z1031,(R Z4981 u90 90),Z1031,Z1031⟩,⟨Z1939,Z6302,Z1939,Z1939⟩,⟨(R u49 Z2688 49),(R Z7238 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4132 u78 78),Z7812,(R Z324 u23 23)⟩,⟨(R u87 Z1185 87),(R Z5158 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u56 Z2068 56),(R Z6730 u64 64),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z2961 60),(R (R Z7340 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z470,Z4555,Z470,Z470⟩,⟨(R (R (R Z1461 u90 90) u91 91) u124 124),(R Z5351 u90 90),(R (R (R Z1461 u90 90) u91 91) u124 124),(R (R (R Z1461 u90 90) u91 91) u124 124)⟩,⟨(R u43 Z2247 43),(R Z6907 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3327,Z7429,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7623,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4860,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5846,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z188,Z3862,(R Z7726 u64 64),Z188⟩,⟨Z1096,Z5028,Z1096,Z1096⟩,⟨Z1981,Z6466,Z1981,Z1981⟩,⟨(R Z2759 u62 62),Z7267,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4170 u78 78),(R Z7850 u64 64),(R u87 Z346 87)⟩,⟨Z1201,Z5198,Z1201,Z1201⟩,⟨(R Z2101 u120 120),(R (R Z6775 u16 16) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3117 45),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u43 Z516 43),Z4604,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u29 Z1575 29),(R Z5442 u90 90),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2301 45),(R (R Z6928 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3385,(R Z7457 u30 30),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,(R Z7649 u28 28),(R u65 Z67 65)⟩,⟨(R Z934 u90 90),Z4897,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1859,(R Z6068 u30 30),Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z7139 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3980 u78 78),(R (R Z7758 u28 28) u64 64),(R u65 Z237 65)⟩,⟨Z1126,(R Z5072 u78 78),Z1126,Z1126⟩,⟨Z2020,(R Z6549 u28 28),Z2020,Z2020⟩,⟨Z2830,(R (R Z7302 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨(R Z378 u16 16),Z4236,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u87 Z1235 87),(R Z5240 u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2197,Z6821,Z2197,Z2197⟩,⟨(R u126 Z3197 126),(R (R Z7377 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4706,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R Z5611 u90 90),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6962 u30 30),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3454,Z7507,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3735,(R Z7666 u64 64),(R u65 Z118 65)⟩,⟨Z1005,Z4930,Z1005,Z1005⟩,⟨Z1881,(R (R Z6244 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7190,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z283,Z4082,(R Z7779 u30 30),Z283⟩,⟨Z1142,(R Z5097 u78 78),Z1142,Z1142⟩,⟨(R u56 Z2052 56),Z6666,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7321 u16 16) u80 80),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4430 u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1315,Z5291,Z1315,Z1315⟩,⟨(R u107 Z2229 107),Z6869,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3255,Z7399,Z3255,Z3255⟩⟩,⟨⟨Z618,(R Z4759 u78 78),Z618,Z618⟩,⟨(R Z1676 u80 80),(R Z5646 u90 90),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R Z2456 u64 64),Z6988,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3500,(R Z7563 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R Z7599 u30 30),(R u65 Z22 65)⟩,⟨Z750,(R Z4800 u90 90),Z750,Z750⟩,⟨Z1778,Z5796,Z1778,Z1778⟩,⟨(R u113 Z2514 113),(R Z7021 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z175,Z3829,(R Z7695 u28 28),Z175⟩,⟨Z1035,(R Z4985 u90 90),Z1035,Z1035⟩,⟨Z1959,(R Z6314 u30 30),Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z7252 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z331,(R Z4150 u78 78),(R Z7826 u64 64),Z331⟩,⟨(R u87 Z1189 87),(R Z5165 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,Z6740,Z2079,Z2079⟩,⟨(R u126 Z2989 126),(R (R (R Z7344 u16 16) u30 30) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z477,Z4562,Z477,Z477⟩,⟨(R (R Z1465 u90 90) u124 124),Z5381,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u43 Z2251 43),(R Z6916 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3339,(R Z7434 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7633 u28 28),(R u1 Z39 1)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨(R u107 Z1830 107),Z5972,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z7086 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z192,Z3868,(R (R Z7734 u28 28) u30 30),Z192⟩,⟨Z1102,Z5042,Z1102,Z1102⟩,⟨(R Z1990 u110 110),Z6486,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2777 126),(R Z7286 u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z356,(R Z4186 u78 78),Z356,Z356⟩,⟨(R u56 Z1216 56),Z5207,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6784 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R (R Z7362 u16 16) u30 30) u80 80),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4632,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1582,Z5467,Z1582,Z1582⟩,⟨(R u45 Z2310 45),Z6934,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3395,Z7464,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R Z7653 u30 30),(R u65 Z71 65)⟩,⟨(R u87 Z969 87),(R (R Z4908 u78 78) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1864,(R (R Z6170 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u49 Z2591 49),(R Z7169 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z256,Z4016,(R (R Z7762 u28 28) u64 64),Z256⟩,⟨Z1130,(R Z5079 u78 78),Z1130,Z1130⟩,⟨Z2032,(R Z6562 u28 28),Z2032,Z2032⟩,⟨(R Z2834 u120 120),(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z383,Z4276,Z383,Z383⟩,⟨Z1244,Z5268,Z1244,Z1244⟩,⟨(R Z2204 u110 110),Z6835,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 (R Z3207 u110 110) 126),(R (R Z7383 u16 16) u80 80),(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩,⟨⟨Z593,(R Z4738 u90 90),Z593,Z593⟩,⟨Z1652,(R Z5618 u90 90),Z1652,Z1652⟩,⟨(R u45 Z2334 45),(R Z6970 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,(R Z7525 u28 28),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,Z7674,(R u65 Z128 65)⟩,⟨Z1018,Z4937,Z1018,Z1018⟩,⟨Z1886,(R (R (R Z6254 u16 16) u28 28) u80 80),Z1886,Z1886⟩,⟨(R u56 Z2647 56),Z7215,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z292,Z4092,(R Z7784 u30 30),Z292⟩,⟨Z1146,(R (R Z5119 u78 78) u90 90),Z1146,Z1146⟩,⟨Z2056,Z6694,Z2056,Z2056⟩,⟨(R u49 Z2902 49),(R (R Z7327 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z429,(R Z4442 u90 90),Z429,Z429⟩,⟨(R (R Z1328 u28 28) u30 30),Z5298,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨(R u107 Z2234 107),(R Z6880 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3262,Z7406,Z3262,Z3262⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4763 u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5756,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6994 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3519,Z7571,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,(R Z7603 u30 30),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),(R Z4828 u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1782,Z5817,Z1782,Z1782⟩,⟨(R u113 Z2518 113),(R Z7033 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z179,Z3842,(R Z7700 u30 30),Z179⟩,⟨Z1040,Z5013,Z1040,Z1040⟩,⟨Z1966,Z6356,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7257 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z335,(R Z4156 u78 78),(R Z7836 u64 64),Z335⟩,⟨(R u87 Z1193 87),(R Z5172 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2086,(R (R Z6765 u16 16) u80 80),Z2086,Z2086⟩,⟨(R (R Z3047 u91 91) u124 124),(R (R Z7349 u16 16) u80 80),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z500,Z4570,Z500,Z500⟩,⟨(R (R u29 Z1488 29) u30 30),Z5392,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u107 Z2272 107),(R (R Z6920 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3357,(R Z7445 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7639,(R u1 Z43 1)⟩,⟨Z907,Z4871,Z907,Z907⟩,⟨Z1840,(R Z5994 u30 30),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z7110,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R (R (R Z7740 u28 28) u30 30) u64 64),(R u1 Z206 1)⟩,⟨Z1111,(R Z5058 u78 78),Z1111,Z1111⟩,⟨(R Z1995 u110 110),(R Z6494 u28 28),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R Z2783 u120 120),(R (R Z7294 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z363,(R Z4202 u90 90),Z363,Z363⟩,⟨(R u56 Z1220 56),Z5214,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2155,Z6794,Z2155,Z2155⟩,⟨(R u109 Z3145 109),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u107 Z545 107),Z4648,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1591 27),Z5476,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2320 109),Z6942,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,Z7479,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7657 u30 30),(R u1 Z91 1)⟩,⟨Z990,(R Z4914 u78 78),Z990,Z990⟩,⟨Z1873,(R Z6198 u30 30),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R (R Z7176 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,Z4046,(R (R Z7768 u28 28) u64 64),Z263⟩,⟨Z1134,(R Z5083 u78 78),Z1134,Z1134⟩,⟨Z2043,(R Z6585 u30 30),Z2043,Z2043⟩,⟨(R u56 Z2846 56),(R (R (R Z7310 u16 16) u28 28) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z391,Z4292,Z391,Z391⟩,⟨(R u27 Z1258 27),Z5272,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u43 Z2212 43),(R Z6849 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,(R (R Z7388 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z607,Z4745,Z607,Z607⟩,⟨Z1658,(R Z5626 u90 90),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6975,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3465,(R Z7534 u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z156,Z3764,Z7679,Z156⟩,⟨Z1023,(R Z4953 u90 90),Z1023,Z1023⟩,⟨(R u45 Z1892 45),(R (R Z6274 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7226 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z297 u78 78),Z4120,(R Z7789 u30 30),(R Z297 u78 78)⟩,⟨(R u87 Z1177 87),(R (R Z5126 u78 78) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2060,(R (R Z6715 u16 16) u80 80),Z2060,Z2060⟩,⟨(R u113 Z2928 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4450 u90 90),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1371 27),Z5317,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2239 107),(R Z6892 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3300,(R Z7414 u30 30),Z3300,Z3300⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4771 u90 90),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1742,Z5763,Z1742,Z1742⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6998 u28 28),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3546,(R Z7577 u64 64),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3619,Z7613,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4832 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1802 43),Z5827,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2522,(R (R Z7054 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z184,Z3858,(R (R Z7704 u30 30) u64 64),Z184⟩,⟨(R u87 Z1071 87),Z5020,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1973,(R Z6454 u28 28),Z1973,Z1973⟩,⟨Z2734,(R Z7261 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z342 87),(R Z4164 u78 78),Z7843,(R u87 Z342 87)⟩,⟨(R u87 Z1197 87),(R Z5182 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2096 u120 120),(R (R (R Z6770 u16 16) u30 30) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R Z509 u90 90),Z4587,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u126 Z1560 126),Z5407,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨(R u45 Z2297 45),(R (R Z6924 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3378,(R (R Z7452 u28 28) u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7644 u28 28),(R u65 Z63 65)⟩,⟨(R Z930 u90 90),Z4884,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1850,(R (R Z6040 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7131 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z7749 u28 28),(R u65 Z227 65)⟩,⟨Z1122,(R Z5065 u78 78),Z1122,Z1122⟩,⟨Z2012,Z6518,Z2012,Z2012⟩,⟨(R u56 Z2793 56),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z372,Z4216,Z372,Z372⟩,⟨(R u87 Z1229 87),Z5221,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2178,Z6803,Z2178,Z2178⟩,⟨(R u126 Z3189 126),(R (R Z7371 u16 16) u80 80),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z565,Z4673,Z565,Z565⟩,⟨(R u87 Z1618 87),Z5502,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2324 109),Z6954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3437,(R Z7488 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z7662,(R u1 Z104 1)⟩,⟨Z996,Z4922,Z996,Z996⟩,⟨Z1877,(R (R Z6236 u16 16) u80 80),Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R (R Z7182 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z4056,(R (R Z7775 u30 30) u64 64),Z270⟩,⟨Z1138,(R Z5093 u78 78),Z1138,Z1138⟩,⟨Z2048,(R (R Z6598 u30 30) u64 64),Z2048,Z2048⟩,⟨(R u56 Z2853 56),(R (R Z7316 u16 16) u80 80),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4331,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R (R Z1302 u90 90) u91 91) u93 93),Z5284,(R (R (R Z1302 u90 90) u91 91) u93 93),(R (R (R Z1302 u90 90) u91 91) u93 93)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6853 u30 30),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R Z3237 u59 59),(R (R Z7393 u16 16) u80 80),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4752 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1666,(R Z5633 u90 90),Z1666,Z1666⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6980,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3491,Z7552,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,Z3773,(R Z7684 u64 64),Z161⟩,⟨Z1027,Z4959,Z1027,Z1027⟩,⟨(R u109 Z1924 109),(R (R Z6286 u16 16) u80 80),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2679 u120 120) u124 124),Z7234,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z304,(R Z4124 u78 78),Z7808,Z304⟩,⟨(R u87 Z1181 87),(R Z5151 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2064,(R Z6722 u30 30),Z2064,Z2064⟩,⟨Z2946,(R (R Z7336 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4467 u90 90),Z459,Z459⟩,⟨(R (R (R u27 Z1384 27) u28 28) u59 59),(R Z5342 u90 90),(R (R (R u27 Z1384 27) u28 28) u59 59),(R (R (R u27 Z1384 27) u28 28) u59 59)⟩,⟨(R u43 Z2243 43),(R (R Z6901 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3321,Z7423,Z3321,Z3321⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4778,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7002 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,(R Z7587 u64 64),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7595 u28 28),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z4793,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1772,Z5790,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R Z7007 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z3826,(R Z7691 u28 28),Z172⟩,⟨Z1032,(R Z4982 u90 90),Z1032,Z1032⟩,⟨Z1943,Z6304,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z7239 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,(R (R Z4138 u78 78) u90 90),(R Z7814 u64 64),Z328⟩,⟨(R u87 Z1186 87),(R Z5159 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u56 Z2069 56),(R (R Z6732 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 Z2962 60),(R (R Z7341 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z471,Z4556,Z471,Z471⟩,⟨(R (R (R Z1462 u90 90) u91 91) u124 124),Z5373,(R (R (R Z1462 u90 90) u91 91) u124 124),(R (R (R Z1462 u90 90) u91 91) u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6908 u30 30),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3328,Z7430,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,Z7628,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4861,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z5856,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R (R Z7062 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z189,Z3863,Z7728,Z189⟩,⟨Z1098,Z5030,Z1098,Z1098⟩,⟨Z1982,Z6470,Z1982,Z1982⟩,⟨(R u126 Z2768 126),(R Z7271 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z348,(R Z4171 u78 78),(R Z7851 u64 64),Z348⟩,⟨Z1213,Z5200,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3119 45),(R (R (R Z7359 u16 16) u28 28) u80 80),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u43 Z519 43),Z4620,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1576 29),Z5464,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2306 45),(R (R Z6930 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,(R Z7458 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R Z7650 u28 28),(R u65 Z68 65)⟩,⟨Z936,(R Z4904 u78 78),Z936,Z936⟩,⟨Z1860,Z6089,Z1860,Z1860⟩,⟨(R u49 Z2578 49),(R Z7140 u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3998 u90 90),(R Z7759 u28 28),(R u65 Z239 65)⟩,⟨Z1127,(R Z5073 u78 78),Z1127,Z1127⟩,⟨Z2021,(R Z6550 u28 28),Z2021,Z2021⟩,⟨(R u87 Z2831 87),(R (R Z7303 u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4252,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1238,(R Z5241 u90 90),Z1238,Z1238⟩,⟨Z2201,Z6824,Z2201,Z2201⟩,⟨(R u126 Z3199 126),(R (R Z7378 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z589 u28 28),Z4708,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5612 u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2330 45),Z6964,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3455,(R Z7511 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,Z7669,(R u65 Z125 65)⟩,⟨Z1008,Z4931,Z1008,Z1008⟩,⟨Z1882,(R (R Z6245 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7192 u28 28),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z285,Z4083,(R (R Z7781 u30 30) u64 64),Z285⟩,⟨Z1143,(R Z5101 u78 78),Z1143,Z1143⟩,⟨Z2053,Z6678,Z2053,Z2053⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R (R Z7322 u16 16) u28 28) u80 80),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4431 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1316,Z5292,Z1316,Z1316⟩,⟨(R u107 Z2230 107),Z6874,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3258,(R Z7401 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u45 Z622 45),(R Z4760 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1677 u80 80),Z5753,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R Z2457 u16 16),(R Z6991 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3501,(R Z7568 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R Z7600 u30 30),(R u65 Z23 65)⟩,⟨Z761,Z4803,Z761,Z761⟩,⟨Z1779,Z5802,Z1779,Z1779⟩,⟨(R u113 Z2515 113),Z7022,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z176,Z3830,(R (R Z7696 u28 28) u64 64),Z176⟩,⟨Z1036,(R Z4986 u90 90),Z1036,Z1036⟩,⟨Z1962,(R Z6316 u30 30),Z1962,Z1962⟩,⟨(R u113 Z2714 113),(R Z7253 u28 28),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4151 u78 78),(R Z7829 u64 64),(R u87 Z332 87)⟩,⟨(R u87 Z1190 87),(R Z5166 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(R Z6747 u64 64),Z2080,Z2080⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7345 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z478,Z4564,Z478,Z478⟩,⟨(R u29 Z1477 29),Z5384,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R Z6917 u16 16) u80 80),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3351,(R Z7435 u30 30),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R Z7634 u30 30),(R u1 Z40 1)⟩,⟨Z894,Z4868,Z894,Z894⟩,⟨Z1833,Z5976,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z7098 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z193,Z3875,(R (R Z7736 u28 28) u30 30),Z193⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨(R Z1991 u110 110),(R Z6490 u64 64),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2778 126),(R Z7289 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z357,(R Z4187 u78 78),Z357,Z357⟩,⟨(R u56 Z1217 56),(R Z5209 u90 90),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6786,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7363 u16 16) u30 30) u80 80),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4645,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u29 (R u27 Z1584 27) 29),Z5468,(R u29 (R u27 Z1584 27) 29),(R u29 (R u27 Z1584 27) 29)⟩,⟨(R u45 Z2311 45),(R Z6936 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3399,(R Z7467 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R Z7654 u30 30),Z87⟩,⟨(R u87 Z981 87),(R Z4911 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1866,(R (R Z6172 u16 16) u80 80),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z258,Z4020,(R Z7763 u28 28),Z258⟩,⟨Z1131,(R Z5080 u78 78),Z1131,Z1131⟩,⟨Z2035,(R Z6564 u28 28),Z2035,Z2035⟩,⟨(R u56 Z2841 56),(R (R Z7307 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z385,Z4282,Z385,Z385⟩,⟨(R Z1253 u120 120),Z5269,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2205,Z6837,Z2205,Z2205⟩,⟨(R u126 (R Z3208 u110 110) 126),(R (R Z7384 u16 16) u80 80),(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩,⟨⟨Z594,Z4741,Z594,Z594⟩,⟨Z1653,(R Z5619 u90 90),Z1653,Z1653⟩,⟨(R u45 Z2336 45),(R Z6972 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,(R Z7526 u28 28),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7675,(R u65 Z130 65)⟩,⟨Z1019,(R Z4939 u90 90),Z1019,Z1019⟩,⟨Z1887,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1887,Z1887⟩,⟨(R u60 Z2648 60),(R Z7217 u28 28),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z294 u78 78),Z4096,(R (R Z7786 u30 30) u64 64),(R Z294 u78 78)⟩,⟨Z1147,(R (R Z5120 u78 78) u90 90),Z1147,Z1147⟩,⟨(R u56 Z2057 56),(R Z6705 u64 64),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2916 u59 59),(R (R Z7328 u16 16) u80 80),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4444 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1329 u28 28) u30 30),Z5302,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,⟨(R u107 Z2235 107),(R (R Z6885 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3263,Z7408,Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4767 u78 78),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5760,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2482 u110 110),(R Z6995 u28 28),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3521,Z7573,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,(R (R Z7604 u30 30) u64 64),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),(R Z4829 u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1784,Z5818,Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z7036 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z181,Z3843,(R Z7701 u30 30),Z181⟩,⟨Z1041,Z5014,Z1041,Z1041⟩,⟨Z1967,(R Z6366 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z7258 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4158 u78 78),Z7837,(R u87 Z336 87)⟩,⟨(R u87 Z1194 87),(R Z5173 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2088,(R (R Z6766 u16 16) u80 80),Z2088,Z2088⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z7351 u16 16) u80 80),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4572,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5396,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u107 Z2273 107),(R (R Z6921 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3372,(R Z7448 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3660,Z7641,(R u1 Z44 1)⟩,⟨Z908,Z4876,Z908,Z908⟩,⟨Z1841,Z6016,Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z7112,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3883,(R Z7744 u28 28),(R u65 Z221 65)⟩,⟨Z1114,(R (R Z5060 u78 78) u90 90),Z1114,Z1114⟩,⟨Z1996,(R Z6496 u28 28),Z1996,Z1996⟩,⟨Z2787,(R (R Z7295 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z365,Z4213,Z365,Z365⟩,⟨(R u56 Z1221 56),Z5215,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2175,(R Z6796 u28 28),Z2175,Z2175⟩,⟨(R u126 Z3185 126),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4652,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1606 87),Z5480,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2321 109),(R Z6945 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,Z7480,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R Z7658 u30 30),(R u1 Z92 1)⟩,⟨Z992,(R Z4915 u78 78),Z992,Z992⟩,⟨Z1874,Z6206,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R (R Z7177 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z4048,(R Z7770 u30 30),Z265⟩,⟨Z1135,(R Z5087 u78 78),Z1135,Z1135⟩,⟨Z2044,(R Z6586 u30 30),Z2044,Z2044⟩,⟨(R u56 Z2847 56),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z392,Z4294,Z392,Z392⟩,⟨(R u29 (R u27 Z1266 27) 29),Z5276,(R u29 (R u27 Z1266 27) 29),(R u29 (R u27 Z1266 27) 29)⟩,⟨(R u43 Z2214 43),(R Z6850 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7389 u16 16) u80 80),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z611,Z4746,Z611,Z611⟩,⟨Z1660,(R Z5627 u90 90),Z1660,Z1660⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6976,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3467,(R Z7535 u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R Z7681 u64 64),Z158⟩,⟨Z1024,Z4956,Z1024,Z1024⟩,⟨(R u45 Z1904 45),(R (R Z6276 u16 16) u80 80),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R (R Z2676 u120 120) u124 124),Z7227,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4121 u78 78),(R (R Z7790 u30 30) u64 64),(R Z298 u78 78)⟩,⟨(R u87 Z1178 87),(R Z5148 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u56 Z2061 56),Z6717,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u113 Z2934 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4452 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1372 27),Z5321,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u107 Z2240 107),Z6893,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3306 126),Z7415,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4774,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1743,Z5767,Z1743,Z1743⟩,⟨(R Z2486 u80 80),(R Z6999 u28 28),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3547,(R Z7578 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3620,Z7614,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4833 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1804 43),Z5831,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2524 49),(R (R Z7056 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z185,Z3859,Z7707,Z185⟩,⟨(R u87 Z1072 87),Z5021,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1975,(R Z6456 u28 28),Z1975,Z1975⟩,⟨(R u56 Z2737 56),(R Z7262 u30 30),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4166 u78 78),(R Z7845 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1198 87),(R Z5186 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2098 u120 120),(R (R Z6771 u16 16) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R (R Z7355 u16 16) u28 28) u80 80),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4588,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z5411,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨(R u45 Z2298 45),(R (R Z6925 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3380,(R Z7454 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7646 u28 28),(R u65 Z64 65)⟩,⟨(R Z931 u90 90),Z4888,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1853,Z6058,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z7132 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3974,(R Z7754 u28 28),(R u65 Z231 65)⟩,⟨Z1123,(R Z5066 u78 78),Z1123,Z1123⟩,⟨Z2015,(R (R Z6534 u28 28) u30 30),Z2015,Z2015⟩,⟨(R u56 Z2795 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4220,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1230 87),(R Z5237 u90 90),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2179,(R Z6809 u30 30),Z2179,Z2179⟩,⟨(R u126 Z3191 126),(R (R Z7373 u16 16) u80 80),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z567,Z4675,Z567,Z567⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5608 u90 90),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6958 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3439,(R Z7492 u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,Z7663,(R u65 Z115 65)⟩,⟨Z999,(R Z4924 u90 90),Z999,Z999⟩,⟨Z1878,(R (R Z6238 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R (R Z7184 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z272,(R Z4070 u90 90),(R Z7776 u30 30),Z272⟩,⟨Z1139,(R Z5094 u78 78),Z1139,Z1139⟩,⟨Z2049,Z6610,Z2049,Z2049⟩,⟨(R u56 Z2856 56),(R (R Z7317 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4352,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1304 u90 90) u91 91),Z5285,(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨(R u107 Z2226 107),(R (R Z6855 u30 30) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3242,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z615,(R Z4753 u78 78),Z615,Z615⟩,⟨Z1669,(R Z5637 u90 90),Z1669,Z1669⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6981 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3495,Z7557,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3774,(R Z7686 u64 64),Z162⟩,⟨Z1028,Z4960,Z1028,Z1028⟩,⟨(R u109 Z1925 109),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7235,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z309,(R Z4126 u78 78),Z7809,Z309⟩,⟨(R u87 Z1182 87),(R Z5152 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u56 Z2065 56),Z6723,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u60 Z2949 60),(R (R Z7337 u16 16) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z460,(R Z4468 u90 90),Z460,Z460⟩,⟨(R (R (R u27 Z1385 27) u28 28) u59 59),(R Z5344 u90 90),(R (R (R u27 Z1385 27) u28 28) u59 59),(R (R (R u27 Z1385 27) u28 28) u59 59)⟩,⟨(R u43 Z2244 43),Z6902,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3322,(R Z7424 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z696 u30 30),Z4779,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1768,Z5774,Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7003 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3570,(R (R Z7588 u28 28) u30 30),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7596 u28 28) u64 64),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z4794,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,Z5791,Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z173,Z3827,(R Z7692 u28 28),Z173⟩,⟨Z1033,(R Z4983 u90 90),Z1033,Z1033⟩,⟨Z1955,(R Z6310 u28 28),Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R (R Z7248 u28 28) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4140 u78 78) u90 90),(R Z7817 u64 64),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R Z5160 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2076,Z6736,Z2076,Z2076⟩,⟨(R Z2971 u62 62),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z472,Z4558,Z472,Z472⟩,⟨(R (R (R Z1463 u90 90) u91 91) u124 124),Z5376,(R (R (R Z1463 u90 90) u91 91) u124 124),(R (R (R Z1463 u90 90) u91 91) u124 124)⟩,⟨(R u43 Z2249 43),Z6913,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3335,Z7432,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R Z7629 u64 64),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4862,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),(R (R Z5966 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z190,Z3864,(R Z7729 u64 64),Z190⟩,⟨Z1099,Z5035,Z1099,Z1099⟩,⟨Z1985,Z6474,Z1985,Z1985⟩,⟨(R u126 Z2769 126),Z7272,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z353,(R Z4172 u78 78),Z353,Z353⟩,⟨(R u56 Z1214 56),Z5202,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6779,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7360 u16 16) u28 28) u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u43 Z521 43),Z4626,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u27 Z1578 27),Z5465,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2307 45),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3392,(R Z7459 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,(R (R Z7651 u28 28) u64 64),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R Z4905 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1862,Z6094,Z1862,Z1862⟩,⟨(R u49 Z2579 49),(R Z7141 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z4010,(R Z7760 u28 28),Z247⟩,⟨Z1128,(R (R Z5075 u78 78) u90 90),Z1128,Z1128⟩,⟨Z2022,(R Z6552 u28 28),Z2022,Z2022⟩,⟨(R u87 Z2832 87),(R (R Z7304 u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z380,Z4254,Z380,Z380⟩,⟨Z1239,(R Z5242 u90 90),Z1239,Z1239⟩,⟨(R Z2202 u110 110),Z6826,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3202 126),(R (R Z7379 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4733 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5616 u90 90),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2331 45),Z6967,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3456,Z7520,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R Z7672 u64 64),(R u65 Z126 65)⟩,⟨Z1016,Z4932,Z1016,Z1016⟩,⟨Z1884,(R (R Z6246 u16 16) u80 80),Z1884,Z1884⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7193 u30 30),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z286,Z4084,(R Z7782 u30 30),Z286⟩,⟨Z1144,(R (R Z5117 u78 78) u90 90),Z1144,Z1144⟩,⟨Z2054,(R Z6685 u64 64),Z2054,Z2054⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R (R Z7323 u16 16) u30 30) u80 80),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z406,(R Z4432 u90 90),Z406,Z406⟩,⟨Z1317,Z5293,Z1317,Z1317⟩,⟨(R u107 Z2232 107),Z6875,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3260,(R Z7402 u30 30),Z3260,Z3260⟩⟩,⟨⟨(R u45 Z627 45),(R Z4761 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5754,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6992 u28 28) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3506,(R Z7569 u30 30),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R Z7601 u30 30),(R u65 Z24 65)⟩,⟨Z764,Z4804,Z764,Z764⟩,⟨Z1780,Z5806,Z1780,Z1780⟩,⟨(R u113 Z2516 113),(R Z7030 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z177,Z3831,(R Z7697 u30 30),Z177⟩,⟨Z1037,(R Z4990 u90 90),Z1037,Z1037⟩,⟨Z1964,Z6326,Z1964,Z1964⟩,⟨(R u113 Z2718 113),(R Z7255 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z333,(R Z4152 u78 78),Z7833,Z333⟩,⟨(R u87 Z1191 87),(R Z5167 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,(R Z6755 u30 30),Z2082,Z2082⟩,⟨(R u107 Z3037 107),(R (R Z7347 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z484,Z4566,Z484,Z484⟩,⟨(R u29 Z1484 29),Z5385,(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u107 Z2269 107),(R (R Z6918 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3352,(R Z7443 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3653,Z7635,(R u1 Z41 1)⟩,⟨Z896,Z4869,Z896,Z896⟩,⟨Z1837,Z5984,Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R Z7108 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R (R Z7737 u28 28) u30 30),(R u1 Z195 1)⟩,⟨Z1107,Z5050,Z1107,Z1107⟩,⟨(R Z1993 u110 110),(R Z6492 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2779,(R Z7291 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z359,(R Z4188 u78 78),Z359,Z359⟩,⟨Z1218,Z5212,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6788,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R (R Z7364 u16 16) u30 30) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4646,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u29 (R u27 Z1585 27) 29),Z5472,(R u29 (R u27 Z1585 27) 29),(R u29 (R u27 Z1585 27) 29)⟩,⟨(R u45 Z2312 45),(R Z6937 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3401,(R Z7473 u64 64),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R Z7655 u30 30),Z88⟩,⟨(R Z986 u91 91),(R Z4912 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1867,Z6186,Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,Z4024,(R Z7764 u28 28),Z261⟩,⟨Z1132,(R Z5081 u78 78),Z1132,Z1132⟩,⟨Z2038,(R Z6574 u30 30),Z2038,Z2038⟩,⟨(R u56 Z2843 56),(R (R Z7308 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z386,Z4286,Z386,Z386⟩,⟨Z1254,Z5270,Z1254,Z1254⟩,⟨(R Z2206 u110 110),(R Z6843 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R Z3209 u110 110) 126),(R (R Z7385 u16 16) u80 80),(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z599,Z4742,Z599,Z599⟩,⟨Z1655,(R Z5620 u90 90),Z1655,Z1655⟩,⟨(R u45 Z2338 45),(R Z6973 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R Z7532 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R Z7677 u64 64),Z139⟩,⟨Z1020,Z4942,Z1020,Z1020⟩,⟨Z1888,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1888,Z1888⟩,⟨Z2664,(R Z7218 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R Z295 u78 78),Z4100,(R Z7787 u30 30),(R Z295 u78 78)⟩,⟨(R u87 Z1175 87),(R (R Z5121 u78 78) u90 90),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2058,(R Z6708 u64 64),Z2058,Z2058⟩,⟨(R u113 Z2921 113),(R (R Z7330 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4446 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5306,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),Z6889,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3293 126),Z7411,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4768,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5761,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6996 u28 28),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3524,Z7574,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7608,(R u65 Z28 65)⟩,⟨(R Z775 u80 80),(R Z4830 u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u43 Z1789 43),Z5822,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R (R Z7037 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z182,Z3848,(R Z7702 u30 30),Z182⟩,⟨Z1042,Z5015,Z1042,Z1042⟩,⟨Z1969,Z6436,Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R Z7259 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4160 u78 78),(R Z7839 u64 64),(R u87 Z340 87)⟩,⟨(R u87 Z1195 87),(R Z5177 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2090,(R (R Z6767 u16 16) u80 80),Z2090,Z2090⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R (R Z7352 u16 16) u64 64) u80 80),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z507 u78 78),Z4585,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5397,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u107 Z2275 107),(R (R (R Z6922 u16 16) u28 28) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R Z7449 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3671,(R Z7642 u64 64),(R u1 Z45 1)⟩,⟨Z921,Z4878,Z921,Z921⟩,⟨Z1847,Z6034,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z7113,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,(R Z7746 u28 28),(R u65 Z225 65)⟩,⟨(R Z1117 u30 30),(R Z5063 u78 78),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2003,Z6506,Z2003,Z2003⟩,⟨(R u56 Z2789 56),(R (R Z7296 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z366,Z4214,Z366,Z366⟩,⟨(R Z1222 u23 23),Z5216,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2176,(R Z6797 u30 30),Z2176,Z2176⟩,⟨(R u126 Z3186 126),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4656,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1607 87),Z5487,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2322 109),Z6947,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z7482 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3718,(R (R Z7659 u30 30) u64 64),(R u1 Z100 1)⟩,⟨Z993,(R Z4916 u78 78),Z993,Z993⟩,⟨Z1875,Z6218,Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R (R (R Z7178 u16 16) u28 28) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,(R Z4050 u78 78),(R Z7772 u30 30),Z267⟩,⟨Z1136,(R (R Z5089 u78 78) u90 90),Z1136,Z1136⟩,⟨Z2046,(R Z6588 u30 30),Z2046,Z2046⟩,⟨(R u56 Z2850 56),(R (R Z7313 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z395,(R Z4320 u90 90),Z395,Z395⟩,⟨(R u29 (R u27 Z1267 27) 29),Z5279,(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨(R u43 Z2216 43),(R Z6851 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3234 u59 59) u64 64),(R (R (R Z7391 u16 16) u64 64) u80 80),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),Z4750,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1662,(R Z5631 u90 90),Z1662,Z1662⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6977,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3488,(R Z7536 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,Z3767,Z7682,Z159⟩,⟨Z1025,Z4957,Z1025,Z1025⟩,⟨(R u45 Z1905 45),(R (R Z6278 u16 16) u80 80),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2677 u120 120),(R Z7228 u28 28),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z299 u78 78),(R Z4122 u78 78),(R Z7791 u30 30),(R Z299 u78 78)⟩,⟨(R u87 Z1179 87),(R Z5149 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2062,Z6719,Z2062,Z2062⟩,⟨(R u113 Z2937 113),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4465 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5322,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u107 Z2241 107),Z6895,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R Z3315 u120 120) u124 124),Z7419,(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4775,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1754,Z5768,Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R (R Z7000 u28 28) u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3563,(R Z7579 u30 30),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7617 u64 64),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4837 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,Z5838,Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R (R Z7057 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z186,Z3860,(R Z7711 u64 64),Z186⟩,⟨(R Z1093 u93 93),Z5022,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1976,(R Z6458 u30 30),Z1976,Z1976⟩,⟨(R u56 Z2746 56),(R Z7263 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z344,(R Z4168 u78 78),(R Z7847 u64 64),Z344⟩,⟨(R u87 Z1199 87),Z5193,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R Z2099 u120 120),(R (R Z6773 u16 16) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R (R Z7356 u16 16) u28 28) u80 80),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4592,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1572,(R Z5433 u90 90),Z1572,Z1572⟩,⟨(R u45 Z2299 45),(R (R Z6926 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z7455 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R Z7647 u28 28),(R u65 Z65 65)⟩,⟨Z932,Z4889,Z932,Z932⟩,⟨Z1856,(R Z6062 u28 28),Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3976,(R Z7755 u28 28),(R u65 Z232 65)⟩,⟨Z1124,(R Z5067 u78 78),Z1124,Z1124⟩,⟨Z2017,(R Z6542 u28 28),Z2017,Z2017⟩,⟨Z2827,(R (R Z7300 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z376,Z4228,Z376,Z376⟩,⟨(R u87 Z1232 87),(R Z5238 u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2195,(R Z6819 u28 28),Z2195,Z2195⟩,⟨(R u126 Z3193 126),(R (R Z7375 u16 16) u80 80),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4676,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1625,(R Z5609 u90 90),Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6959,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z7502 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,Z7664,(R u65 Z116 65)⟩,⟨Z1001,Z4927,Z1001,Z1001⟩,⟨Z1879,(R (R Z6240 u16 16) u80 80),Z1879,Z1879⟩,⟨Z2626,(R (R Z7186 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z276,(R Z4072 u90 90),(R Z7777 u30 30),Z276⟩,⟨Z1140,(R Z5095 u78 78),Z1140,Z1140⟩,⟨Z2050,Z6638,Z2050,Z2050⟩,⟨(R u56 Z2859 56),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z402,Z4368,Z402,Z402⟩,⟨(R (R Z1305 u90 90) u93 93),Z5286,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2227 107),(R Z6862 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3244,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4755 u78 78) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1672 u80 80),(R Z5638 u90 90),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6982 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3496,Z7558,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z164,Z3810,(R Z7687 u64 64),Z164⟩,⟨Z1029,Z4961,Z1029,Z1029⟩,⟨(R u109 Z1930 109),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z7236,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4128 u78 78),Z7810,(R Z321 u23 23)⟩,⟨(R u87 Z1183 87),(R Z5156 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u56 Z2066 56),Z6724,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u60 Z2950 60),(R (R Z7338 u16 16) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z463,Z4553,Z463,Z463⟩,⟨Z1456,(R Z5346 u90 90),Z1456,Z1456⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6904,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3325,(R Z7425 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4784,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1769,Z5778,Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z7004 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,(R Z7591 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37420 ok37420)
