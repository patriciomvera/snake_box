import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s25190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810731499300290584) (lf 57349) (lf 57349)) (node (lf 59926672416811) (lf 116554675683404) (lf 59926672416811) (lf 59926672416811)) (node (lf 12322848423038629232654) (lf 765686706665242632) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 140204310388927)) (node (node (lf 1138699) (lf 92365419511836) (lf 1138699) (lf 1138699)) (node (lf 819754100241744018) (lf 1004410478438940684) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 680011) (lf 6936723447322287325198) (lf 680011) (lf 680011)) (lf 3162419)) (node (node (lf 12282159251) (lf 1116979577060327454) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136309) (lf 130856044986478) (lf 66524279136309) (lf 66524279136309)) (node (lf 15906676933) (lf 846770199171924010) (lf 15906676933) (lf 15906676933)) (lf 3408225)) (node (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672799) (lf 129756532932656) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852679219) (lf 6936777503711955402790) (lf 7852679219) (lf 7852679219)) (lf 13087014940))) (node (node (node (lf 1335443) (lf 6715389545532692463640) (lf 1335443) (lf 1335443)) (node (lf 59927477723149) (lf 139652204838996) (lf 59927477723149) (lf 59927477723149)) (node (lf 102762974726248130400632852) (lf 765699906978791436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443)) (node (node (lf 9887797121271134789636) (lf 12214255644) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 33538930286629) (lf 122605076414478) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510321693) (lf 8781505941087655018510) (lf 6510321693) (lf 6510321693)) (lf 3359035)) (node (node (lf 7969714099905612644488) (lf 100066832859176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279021593) (lf 1062965521542905892) (lf 66524279021593) (lf 66524279021593)) (node (lf 1908841) (lf 97867272749106) (lf 1908841) (lf 1908841)) (lf 3195245)) (node (node (lf 819747502366670982) (lf 1116992771199549494) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362592305) (lf 127558314950712) (lf 4362592305) (lf 4362592305)) (node (lf 136905641074869) (lf 1098971775351783466) (lf 136905641074869) (lf 136905641074869)) (lf 107213658587176))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (node (lf 3288686631) (lf 1004396184519131144) (lf 3288686631) (lf 3288686631)) (node (lf 103367511432038938879508502) (lf 7231889365801174908940) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3277077)) (node (node (lf 1155209) (lf 136347495694364) (lf 1155209) (lf 1155209)) (node (lf 134702322573461) (lf 1004393986301149204) (lf 134702322573461) (lf 134702322573461)) (node (lf 942183) (lf 6567806583544469602324) (lf 942183) (lf 942183)) (lf 3227973)) (node (node (lf 10551960982613777399830) (lf 92365419806760) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33539064504365) (lf 950367284655325222) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925227) (lf 747687701318516772) (lf 1925227) (lf 1925227)) (lf 3449251)) (node (node (lf 31339370061861) (lf 954868679756480570) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 1062972120357503038) (lf 1663171) (lf 1663171)) (node (lf 16712130791) (lf 846774590507466800) (lf 16712130791) (lf 16712130791)) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 954846690329395224) (lf 11208417415) (lf 11208417415)) (node (lf 7449403407) (lf 1071979315988381704) (lf 7449403407) (lf 7449403407)) (node (lf 8120901717) (lf 7010609501709550452748) (lf 8120901717) (lf 8120901717)) (lf 3522847)) (node (node (lf 99516071190661) (lf 9371765731446508404766) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 1071972719723921428) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876069) (lf 90170691289124) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 319523) (lf 11543199788) (lf 319523) (lf 319523)) (node (lf 35738356244511) (lf 950367284923760682) (lf 35738356244511) (lf 35738356244511)) (node (lf 13429720636300764741676) (lf 846766893926121508) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 878307490654584856)) (node (node (lf 1044928033423917192) (lf 12885491776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 1099008066416705644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1121531563521933528) (lf 1098976173398360114) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1597516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83569326391320) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898317) (lf 1144050653250650188) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1044909887320358920) (lf 1728595) (lf 1728595)) (lf 1148553160883421374)) (node (node (lf 9597722763) (lf 819749693805658140) (lf 9597722763) (lf 9597722763)) (node (lf 1089971177395601554) (lf 950340894765252622) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1007643) (lf 8781415869095107444750) (lf 1007643) (lf 1007643)) (lf 3326259)) (node (node (lf 6715326495144419672198) (lf 139648580960286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772715033) (lf 950352990869733412) (lf 31339772715033) (lf 31339772715033)) (node (lf 15369543845) (lf 1062942981286101034) (lf 15369543845) (lf 15369543845)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 12080234548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200686117023) (lf 134155384815664) (lf 140200686117023) (lf 140200686117023)) (node (lf 16846315699) (lf 7231970444888118886438) (lf 16846315699) (lf 16846315699)) (lf 878294296917508126))) (node (node (node (lf 872488965) (lf 9150359763266782461976) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 139654620758136) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704470204565) (lf 738667307924226060) (lf 134704470204565) (lf 134704470204565)) (lf 3547567)) (node (node (lf 1171471) (lf 105557948629020) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 1004407180038225934) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810644) (lf 801728704534691860) (lf 1810644) (lf 1810644)) (lf 3522875)) (node (node (lf 972865490711117960) (lf 1144006672785031208) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 94300641436780481642561560) (lf 1098994318561935396) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 13282128667113555558440) (lf 1098976176351641650) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342701)) (node (node (lf 1035927981061849222) (lf 12214403126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362543153) (lf 134154579509304) (lf 4362543153) (lf 4362543153)) (node (lf 1117027414004367540) (lf 1062942977796014122) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 1144021519011135528))) (node (node (node (lf 13221601413) (lf 10201022488) (lf 13221601413) (lf 13221601413)) (node (lf 4228259879) (lf 116007603994632) (lf 4228259879) (lf 4228259879)) (node (lf 2023641) (lf 9002776796880513089548) (lf 2023641) (lf 2023641)) (lf 3424537)) (node (node (lf 3422724115) (lf 17046683676) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 122605479002132) (lf 134702322458773) (lf 134702322458773)) (node (lf 106994141370981130044981282) (lf 81367618945044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375433)) (node (node (lf 105014166282383) (lf 1144006672785195048) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221912093) (lf 1062972118746890278) (lf 35738221912093) (lf 35738221912093)) (node (lf 16040960235) (lf 765702099828031524) (lf 16040960235) (lf 16040960235)) (lf 3416479)) (node (node (lf 57728185999397) (lf 589882) (lf 57728185999397) (lf 57728185999397)) (node (lf 55531042054213) (lf 1062965523690389572) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114783975) (lf 129749620293680) (lf 17114783975) (lf 17114783975)) (lf 1335354))) (node (node (node (lf 40134925950983) (lf 1143997876692320280) (lf 40134925950983) (lf 40134925950983)) (node (lf 4362477609) (lf 122606285062156) (lf 4362477609) (lf 4362477609)) (node (lf 6510288921) (lf 8781496932788888633356) (lf 6510288921) (lf 6510288921)) (lf 3260709)) (node (node (lf 954846693886673028) (lf 10603675678) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100617327796375) (lf 116009618112550) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 1044925284241702948) (lf 7047258149) (lf 7047258149)) (lf 3539285)) (node (node (lf 1368227) (lf 1116987273641558060) (lf 1368227) (lf 1368227)) (node (lf 69823350956087) (lf 1071972721200316458) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676909) (lf 8560136017098110894116) (lf 15906676909) (lf 15906676909)) (lf 10939990040)) (node (node (lf 3959791659) (lf 12885540928) (lf 3959791659) (lf 3959791659)) (node (lf 12101460469257547055112) (lf 6936606350433440595976) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905708339416) (lf 855787287454646328) (lf 136905708339416) (lf 136905708339416)) (lf 14228414548)))) (node (node (node (node (lf 1335429) (lf 86871619387416) (lf 1335429) (lf 1335429)) (node (lf 26941055082509) (lf 786510) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 8560136001704948105224) (lf 1728707) (lf 1728707)) (lf 8523620417)) (node (node (lf 13624270987) (lf 1116987273641295900) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 1004392886386851854) (lf 31339638579221) (lf 31339638579221)) (node (lf 2056415) (lf 6936777490517815869454) (lf 2056415) (lf 2056415)) (lf 3424567)) (node (node (lf 10330428896601853558792) (lf 810740298346299432) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 116009483042852) (lf 35737953542169) (lf 35737953542169)) (node (lf 7449927719) (lf 10737877040) (lf 7449927719) (lf 7449927719)) (lf 3228003)) (node (node (lf 8412526040113556504708) (lf 12080382004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139650863194270) (lf 1062965522482430002) (lf 139650863194270) (lf 139650863194270)) (node (lf 13724918087124272316468) (lf 8781505954281794551846) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 954870333990141982))) (node (node (node (lf 1409392645) (lf 810731500911099928) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 1004380791356112904) (lf 130304812884133) (lf 130304812884133)) (node (lf 9002984002601856041108) (lf 6272640659568023879692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449)) (node (node (lf 86871016292486) (lf 6443073564) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325524299797) (lf 1062965520066510862) (lf 64325524299797) (lf 64325524299797)) (node (lf 778271) (lf 1098966279941685268) (lf 778271) (lf 778271)) (lf 3375425)) (node (node (lf 10671579283) (lf 864783493874843688) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665770) (lf 122606686961702) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16712016103) (lf 130852622024760) (lf 16712016103) (lf 16712016103)) (lf 3195253)) (node (node (lf 22542605918217) (lf 116560447045686) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115624304800) (lf 1044957721713770556) (lf 106115624304800) (lf 106115624304800)) (node (lf 2023543) (lf 8707709972986590625834) (lf 2023543) (lf 2023543)) (lf 878301994975412276))) (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (node (lf 7449600049) (lf 950363984107126792) (lf 7449600049) (lf 7449600049)) (node (lf 1728663) (lf 855760899175481356) (lf 1728663) (lf 1728663)) (lf 3440925)) (node (node (lf 29139004497941) (lf 92369580261406) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 122605479067668) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1876163) (lf 7010564470111323176980) (lf 1876163) (lf 1876163)) (lf 3539273)) (node (node (lf 8191210140627843072142) (lf 1144006672785342504) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11658630518499183001628) (lf 116009885630506) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 16846282987) (lf 90163711967268) (lf 16846282987) (lf 16846282987)) (lf 3441023)) (node (node (lf 57727649128457) (lf 14227767354) (lf 57727649128457) (lf 57727649128457)) (node (lf 125358554259650) (lf 1062977069569114216) (lf 125358554259650) (lf 125358554259650)) (node (lf 2039929) (lf 1044938474622779440) (lf 2039929) (lf 2039929)) (lf 1116999922857476160))) (node (node (node (lf 9740205152083657170950) (lf 86867861291036) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 32439284424723) (lf 1004396184787566604) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711885013) (lf 747685508603494414) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 14966587440) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852564549) (lf 91270202916902) (lf 7852564549) (lf 7852564549)) (lf 3473751)) (node (node (lf 88253503491431971867082756) (lf 9150539918246993887276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341815) (lf 116010422517808) (lf 4228341815) (lf 4228341815)) (node (lf 17114718443) (lf 8707718976887310499876) (lf 17114718443) (lf 17114718443)) (lf 107213658325020)) (node (node (lf 128654404575394) (lf 12885688384) (lf 128654404575394) (lf 128654404575394)) (node (lf 5302231115) (lf 801728703729385480) (lf 5302231115) (lf 5302231115)) (node (lf 17114816755) (lf 1071960072789655608) (lf 17114816755) (lf 17114816755)) (lf 16644333688)))) (node (node (node (node (lf 1335431) (lf 756688305382555672) (lf 1335431) (lf 1335431)) (node (lf 59926672416781) (lf 17046683726) (lf 59926672416781) (lf 59926672416781)) (node (lf 64327672045637) (lf 6272559594774731063308) (lf 64327672045637) (lf 64327672045637)) (lf 3227907)) (node (node (lf 1155085) (lf 1116991671687872540) (lf 1155085) (lf 1155085)) (node (lf 64325524299827) (lf 1004396184921784334) (lf 64325524299827) (lf 64325524299827)) (node (lf 2056347) (lf 7231970431693979353102) (lf 2056347) (lf 2056347)) (lf 3227961)) (node (node (lf 10330573028832560971784) (lf 7084369471799921393704) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279119897) (lf 950367284521107492) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911015) (lf 127554087092272) (lf 16040911015) (lf 16040911015)) (lf 3228009)) (node (node (lf 100616656707719) (lf 864791188308705334) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356260921) (lf 122608163455032) (lf 35738356260921) (lf 35738356260921)) (node (lf 136905641320629) (lf 855777391849898026) (lf 136905641320629) (lf 136905641320629)) (lf 13087522846))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 1062952877763674276) (lf 1004392885984198664) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 680007) (lf 6567806579146423091212) (lf 680007) (lf 680007)) (lf 3293453)) (node (node (lf 10805698697) (lf 6443089948) (lf 10805698697) (lf 10805698697)) (node (lf 103915996995733) (lf 1099000914155307022) (lf 103915996995733) (lf 103915996995733)) (node (lf 843877) (lf 9002749779680795328532) (lf 843877) (lf 843877)) (lf 3522881)) (node (node (lf 10478164998020038606868) (lf 92365419773992) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548349) (lf 950362886608748582) (lf 1548349) (lf 1548349)) (node (lf 15638241449) (lf 1062952876890751036) (lf 15638241449) (lf 15638241449)) (lf 3342709)) (node (node (lf 57727649128487) (lf 136351656640566) (lf 57727649128487) (lf 57727649128487)) (node (lf 1597507) (lf 1071979319478042684) (lf 1597507) (lf 1597507)) (node (lf 8523800631) (lf 8707718980185845383210) (lf 8523800631) (lf 8523800631)) (lf 1144021519816441908))) (node (node (node (lf 9597689991) (lf 83569326784536) (lf 9597689991) (lf 9597689991)) (node (lf 7449436199) (lf 1044957718224109576) (lf 7449436199) (lf 7449436199)) (node (lf 2023575) (lf 1071933684510490636) (lf 2023575) (lf 2023575)) (lf 3408159)) (node (node (lf 83417800140907063963435012) (lf 98966650126366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772796967) (lf 950367283447365652) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 7231970434992514236436) (lf 1990891) (lf 1990891)) (lf 3457359)) (node (node (lf 12953329823) (lf 819749694074175532) (lf 12953329823) (lf 12953329823)) (node (lf 12685050028) (lf 122606955462698) (lf 12685050028) (lf 12685050028)) (node (lf 15772246187) (lf 1062939679261065252) (lf 15772246187) (lf 15772246187)) (lf 878288798956634136)) (node (node (lf 128104447402121) (lf 16643981370) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026937276495052932) (lf 1099005866588143720) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528306077753) (lf 1062953972912341040) (lf 66528306077753) (lf 66528306077753)) (lf 1335368))) (node (node (node (lf 11342520453) (lf 92362869375004) (lf 11342520453) (lf 11342520453)) (node (lf 92487031319405306755432466) (lf 950362884863918092) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 761931) (lf 1071944681774759950) (lf 761931) (lf 761931)) (lf 3260715)) (node (node (lf 10671562903) (lf 10603823134) (lf 10671562903) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 122608164274236) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16443580645) (lf 1071947981517602854) (lf 16443580645) (lf 16443580645)) (lf 3391835)) (node (node (lf 88255274414894044026257412) (lf 139649520484396) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341883) (lf 116011093688368) (lf 8523341883) (lf 8523341883)) (node (lf 1958125) (lf 846767993437683750) (lf 1958125) (lf 1958125)) (lf 10939219996)) (node (node (lf 1417261) (lf 786504) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 747672308155727880) (lf 59928551661581) (lf 59928551661581)) (node (lf 115457101795695841518534718) (lf 8707746011679214305340) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 17046986878))))) (node (node (node (node (node (lf 90119) (lf 83566776254488) (lf 90119) (lf 90119)) (node (lf 33538124898341) (lf 14227767372) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920488879339945998) (lf 6936741458422261956616) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1148555360443678942)) (node (node (lf 1006739467) (lf 1116985074618007580) (lf 1006739467) (lf 1006739467)) (node (lf 1089971177462849698) (lf 1044957718492545036) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1007699) (lf 8781397854696597929998) (lf 1007699) (lf 1007699)) (lf 3227955)) (node (node (lf 10671546503) (lf 10603986974) (lf 10671546503) (lf 10671546503)) (node (lf 35737953558569) (lf 130856850292846) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906676901) (lf 855777398426681386) (lf 15906676901) (lf 15906676901)) (lf 3440993)) (node (node (lf 125906229469349) (lf 12080185396) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341855) (lf 129757338239024) (lf 8523341855) (lf 8523341855)) (node (lf 16846332147) (lf 846767993437749286) (lf 16846332147) (lf 16846332147)) (lf 1335324))) (node (node (node (lf 1597587) (lf 774702703892070424) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 16643981408) (lf 103915460059301) (lf 103915460059301)) (node (lf 134705007239381) (lf 87970325856268) (lf 134705007239381) (lf 134705007239381)) (lf 3318163)) (node (node (lf 11610988683) (lf 105557411708956) (lf 11610988683) (lf 11610988683)) (node (lf 33538930286613) (lf 950362884998135822) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820749) (lf 738678309751390228) (lf 6241820749) (lf 6241820749)) (lf 3391803)) (node (node (lf 972865490711134356) (lf 864783491727310888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94298575369917379513745432) (lf 1062972118612672548) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 66527500509225) (lf 846774597218435122) (lf 66527500509225) (lf 66527500509225)) (lf 3244397)) (node (node (lf 1035927981128999074) (lf 12214288438) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738222010417) (lf 129756532932664) (lf 35738222010417) (lf 35738222010417)) (node (lf 134705544077493) (lf 6936777505910978658346) (lf 134705544077493) (lf 134705544077493)) (lf 107213658783784))) (node (node (node (lf 13221568645) (lf 864774695634288664) (lf 13221568645) (lf 13221568645)) (node (lf 4228259883) (lf 116007603929096) (lf 4228259883) (lf 4228259883)) (node (lf 1777875) (lf 8560054939110678544396) (lf 1777875) (lf 1777875)) (lf 3293461)) (node (node (lf 1319053) (lf 786460) (lf 1319053) (lf 1319053)) (node (lf 103915996881045) (lf 950352989795991572) (lf 103915996881045) (lf 103915996881045)) (node (lf 942187) (lf 765693304271880212) (lf 942187) (lf 942187)) (lf 3260741)) (node (node (lf 10551960982613777399822) (lf 11274911784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 33539064504349) (lf 1044951123167608870) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 747687701855387684) (lf 7449976939) (lf 7449976939)) (lf 3539321)) (node (node (lf 26940786647049) (lf 1116998268757737530) (lf 26940786647049) (lf 26940786647049)) (node (lf 1613893) (lf 1071972722542493758) (lf 1613893) (lf 1613893)) (node (lf 16712130743) (lf 103358120001584) (lf 16712130743) (lf 16712130743)) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 9150539907251877609496) (lf 13356032135) (lf 13356032135)) (node (lf 7449600015) (lf 1098994316682887176) (lf 7449600015) (lf 7449600015)) (node (lf 5973385241) (lf 7231970430594467725324) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 117108257235077) (lf 864777994169171998) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407855638) (lf 1098994317488193556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315726437) (lf 801730904363253796) (lf 7315726437) (lf 7315726437)) (lf 3424597)) (node (node (lf 352291) (lf 105564659515436) (lf 352291) (lf 352291)) (node (lf 69823350956091) (lf 1004410480452206634) (lf 69823350956091) (lf 69823350956091)) (node (lf 1639370194860736556) (lf 1044925280483213348) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 954870333587488792)) (node (node (lf 127554691580040) (lf 954868679756578880) (lf 127554691580040) (lf 127554691580040)) (node (lf 48933166948361) (lf 1099009165123027054) (lf 48933166948361) (lf 48933166948361)) (node (lf 136905708437736) (lf 7010609522600271380530) (lf 136905708437736) (lf 136905708437736)) (lf 1335374)))) (node (node (node (node (lf 1106053) (lf 10200776728) (lf 1106053) (lf 1106053)) (node (lf 59927477723179) (lf 17046683724) (lf 59927477723179) (lf 59927477723179)) (node (lf 696403) (lf 846751500763332616) (lf 696403) (lf 696403)) (lf 9408965512754617893054)) (node (node (lf 11476770955) (lf 94561892663324) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1004384090293698574) (lf 1482805) (lf 1482805)) (node (lf 104576584825608356753915930) (lf 78069084061710) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3506485)) (node (node (lf 1253401) (lf 94569274638376) (lf 1253401) (lf 1253401)) (node (lf 66524279136297) (lf 1004396186398179364) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892455) (lf 1071950180540858410) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 8412526040113757855906) (lf 9150539922645040398388) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 140200551833759) (lf 116010422566962) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224480056519836713138) (lf 8560136018197622521894) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878300893987373086))) (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (node (lf 130304812884139) (lf 116009886015530) (lf 130304812884139) (lf 130304812884139)) (node (lf 9003002018649834406084) (lf 6936714439023520940044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522823)) (node (node (lf 5301854223) (lf 105559559241756) (lf 5301854223) (lf 5301854223)) (node (lf 64325255864341) (lf 1004410478573158414) (lf 64325255864341) (lf 64325255864341)) (node (lf 794719) (lf 87970862792724) (lf 794719) (lf 794719)) (lf 3277117)) (node (node (lf 2080612379) (lf 864783492264230952) (lf 2080612379) (lf 2080612379)) (node (lf 33539064487979) (lf 950352991003951142) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751456828358694338600) (lf 103364830920760) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3285391)) (node (node (lf 1384489) (lf 12214435894) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 1004407183125233724) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9150688575524852891828) (lf 7010609518202224869418) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 1116987273641484332))) (node (node (node (lf 11074183301) (lf 7822284261949826400280) (lf 11074183301) (lf 11074183301)) (node (lf 3288653839) (lf 122604673761288) (lf 3288653839) (lf 3288653839)) (node (lf 1777815) (lf 801717702841729036) (lf 1777815) (lf 1777815)) (lf 3522841)) (node (node (lf 10403094675) (lf 756691602709479454) (lf 10403094675) (lf 10403094675)) (node (lf 846776247694688404) (lf 950357387842568212) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1892581) (lf 846758097833033748) (lf 1892581) (lf 1892581)) (lf 3408201)) (node (node (lf 8191075032088930599054) (lf 9150539916047970631720) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 1071972720931880998) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846266603) (lf 6936741473815424745508) (lf 16846266603) (lf 16846266603)) (lf 3359103)) (node (node (lf 57727112224777) (lf 622650) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 1062972120760156228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114783927) (lf 134148203675696) (lf 17114783927) (lf 17114783927)) (lf 1597498))) (node (node (node (lf 40134926082057) (lf 136349643374616) (lf 40134926082057) (lf 40134926082057)) (node (lf 1369129474381414440) (lf 1004392886252634124) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120901705) (lf 9002857861673805905932) (lf 8120901705) (lf 8120901705)) (lf 3309861)) (node (node (lf 954862087250813074) (lf 1144001175226892318) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015642742935) (lf 122606687879206) (lf 105015642742935) (lf 105015642742935)) (node (lf 7852630117) (lf 1062939682751217700) (lf 7852630117) (lf 7852630117)) (lf 3359063)) (node (node (lf 1400995) (lf 11543347244) (lf 1400995) (lf 1400995)) (node (lf 4362592287) (lf 1071979318270083114) (lf 4362592287) (lf 4362592287)) (node (lf 130307833233580) (lf 8707709969688055742500) (lf 130307833233580) (lf 130307833233580)) (lf 13087473688)) (node (node (lf 90068884532266470469812234) (lf 954868680561950784) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135754527523827993837576) (lf 6936615357632695353352) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905574121688) (lf 882808885621522488) (lf 136905574121688) (lf 136905574121688)) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 6641584554839210524696) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 139646433230926) (lf 59926672416805) (lf 59926672416805)) (node (lf 1990867) (lf 8707709954294892953608) (lf 1990867) (lf 1990867)) (lf 8120967233)) (node (node (lf 11476885643) (lf 11543085084) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 950350790370050062) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728715) (lf 8781451897892126474254) (lf 1728715) (lf 1728715)) (lf 3506487)) (node (node (lf 10330573011789929414664) (lf 9150395800859894513704) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524816023605) (lf 122606552809508) (lf 66524816023605) (lf 66524816023605)) (node (lf 16040927463) (lf 103364830920752) (lf 16040927463) (lf 16040927463)) (lf 3309923)) (node (node (lf 1368103) (lf 1144013269855109172) (lf 1368103) (lf 1368103)) (node (lf 1144019871287656606) (lf 1071972721737187378) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 112434528969722038816768052) (lf 801734195516145706) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 89620801650718))) (node (node (node (lf 2483134469) (lf 810731501045317656) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 950340894362599432) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 747674507178983436) (lf 729159) (lf 729159)) (lf 3326217)) (node (node (lf 9597722761) (lf 136347495530524) (lf 9597722761) (lf 9597722761)) (node (lf 64324987297813) (lf 1071972719321268238) (lf 64324987297813) (lf 64324987297813)) (node (lf 2089183) (lf 6567779561946705330196) (lf 2089183) (lf 2089183)) (lf 3408193)) (node (node (lf 10671579275) (lf 9150449844055423057960) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665754) (lf 950357389050527782) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257833) (lf 134151156957240) (lf 15638257833) (lf 15638257833)) (lf 3228021)) (node (node (lf 57727112241189) (lf 1116992771199860790) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624304800) (lf 1062965523153518652) (lf 106115624304800) (lf 106115624304800)) (node (lf 8523817079) (lf 8781496949281563050026) (lf 8523817079) (lf 8523817079)) (lf 107214463893556))) (node (node (node (lf 1006706695) (lf 83569326751768) (lf 1006706695) (lf 1006706695)) (node (lf 7449485327) (lf 1004407179635572744) (lf 7449485327) (lf 7449485327)) (node (lf 1827015) (lf 882782497342357516) (lf 1827015) (lf 1827015)) (lf 3490077)) (node (node (lf 46731190542357) (lf 9371702681051725103134) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098981675319459988) (lf 950362885400789012) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925351) (lf 9002812830075578630164) (lf 1925351) (lf 1925351)) (lf 3440973)) (node (node (lf 8191210140077751713934) (lf 136350717116456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557138605) (lf 122606955397162) (lf 106115557138605) (lf 106115557138605)) (node (lf 16040943819) (lf 846766893926055972) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 57728185999369) (lf 136347495694394) (lf 57728185999369) (lf 57728185999369)) (node (lf 116561454579844) (lf 1062977070374420584) (lf 116561454579844) (lf 116561454579844)) (node (lf 8121131113) (lf 1062952873400696880) (lf 8121131113) (lf 8121131113)) (lf 12886237248))) (node (node (node (lf 9740205152083657170948) (lf 10603446300) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92484965266054652776169490) (lf 122604942131212) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14564368537) (lf 87970460073998) (lf 14564368537) (lf 14564368537)) (lf 3260711)) (node (node (lf 2080579607) (lf 9371810767442782191646) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161174) (lf 10738098232) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7852564517) (lf 91270202982438) (lf 7852564517) (lf 7852564517)) (lf 3490135)) (node (node (lf 88255274414894044227608610) (lf 116559775957036) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 34638576148511) (lf 122607492284464) (lf 34638576148511) (lf 34638576148511)) (node (lf 17114718439) (lf 765703199339659302) (lf 17114718439) (lf 17114718439)) (lf 107214463729692)) (node (node (lf 1053936882281627786) (lf 136352327729216) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7181295691) (lf 846764700003172360) (lf 7181295691) (lf 7181295691)) (node (lf 17114816747) (lf 1098981670956531768) (lf 17114816747) (lf 17114816747)) (lf 16644595832)))) (node (node (node (node (lf 1597575) (lf 7822176175558769311768) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 14227865684) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327135043605) (lf 666609713886167052) (lf 64327135043605) (lf 64327135043605)) (lf 3252619)) (node (node (lf 42334217805837) (lf 12080021532) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 122605076348942) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956932425629850) (lf 8560136005003482988558) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277113)) (node (node (lf 88520954912905) (lf 819747496258879528) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953443865) (lf 1044925280483434532) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577781927) (lf 129753110380592) (lf 16577781927) (lf 16577781927)) (lf 3260777)) (node (node (lf 127005875314855) (lf 100060390441014) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260913) (lf 122608297689144) (lf 35738356260913) (lf 35738356260913)) (node (lf 134706483601589) (lf 882798990016774186) (lf 134706483601589) (lf 134706483601589)) (lf 1144021518340046878))) (node (node (node (lf 4630814725) (lf 819738698957897752) (lf 4630814725) (lf 4630814725)) (node (lf 1062944631225090188) (lf 950350789967396872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778311) (lf 765688906225369100) (lf 778311) (lf 778311)) (lf 3326221)) (node (node (lf 1171593) (lf 639004) (lf 1171593) (lf 1171593)) (node (lf 134702859460787) (lf 116009215361044) (lf 134702859460787) (lf 134702859460787)) (node (lf 876645) (lf 6272640663966070390804) (lf 876645) (lf 876645)) (lf 3547567)) (node (node (lf 10478164998020038606860) (lf 1116985074618269736) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738222026805) (lf 1004406082137194534) (lf 35738222026805) (lf 35738222026805)) (node (lf 136904835899561) (lf 1071960076145508412) (lf 136904835899561) (lf 136904835899561)) (lf 3252619)) (node (node (lf 31338833174537) (lf 139650191573046) (lf 31338833174537) (lf 31338833174537)) (node (lf 565315) (lf 1098994320172548156) (lf 565315) (lf 565315)) (node (lf 7986798647) (lf 8781505956480817807402) (lf 7986798647) (lf 7986798647)) (lf 100066497347638))) (node (node (node (lf 11208302727) (lf 10201169944) (lf 11208302727) (lf 11208302727)) (node (lf 4228210703) (lf 1062965519663857672) (lf 4228210703) (lf 4228210703)) (node (lf 9076798002143725928598) (lf 1098955282677366796) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3440927)) (node (node (lf 83418980840614172431630340) (lf 819741997492781086) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508531) (lf 1044951121959649300) (lf 65424767508531) (lf 65424767508531)) (node (lf 1925315) (lf 8707709960891962720276) (lf 1925315) (lf 1925315)) (lf 3490127)) (node (node (lf 12953329817) (lf 9150404810258172526636) (lf 12953329817) (lf 12953329817)) (node (lf 1564735) (lf 950362886877184042) (lf 1564735) (lf 1564735)) (node (lf 9224444023324234301610) (lf 801730897383931940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 756688304778575896)) (node (node (lf 128104447385737) (lf 17046683706) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 1071986467847127148) (lf 1630279) (lf 1630279)) (node (lf 8121032761) (lf 846774590507515954) (lf 8121032761) (lf 8121032761)) (lf 1597512))) (node (node (node (lf 92919001325701) (lf 864783491727163420) (lf 92919001325701) (lf 92919001325701)) (node (lf 100617462112403) (lf 1004406080392364044) (lf 100617462112403) (lf 100617462112403)) (node (lf 1007709) (lf 6936714440123032567822) (lf 1007709) (lf 1007709)) (lf 3211569)) (node (node (lf 10268893319) (lf 86867861684254) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558581) (lf 122608298491966) (lf 35737953558581) (lf 35737953558581)) (node (lf 15638241477) (lf 93469226172458) (lf 15638241477) (lf 15638241477)) (lf 3440987)) (node (node (lf 99517413531813) (lf 819754094670823476) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 122608163455024) (lf 69823216705567) (lf 69823216705567)) (node (lf 1958121) (lf 1044926379994775590) (lf 1958121) (lf 1958121)) (lf 13086703644)) (node (node (lf 26941055131685) (lf 16643981384) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052438445024641036) (lf 747672308692598792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140204578889967) (lf 8781532987974186729532) (lf 140204578889967) (lf 140204578889967)) (lf 17047249022))))) (node (node (node (node (node (lf 155655) (lf 864774695634042904) (lf 155655) (lf 155655)) (node (lf 24741897609229) (lf 786508) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920488879339913230) (lf 74770549178376) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1148555360443547838)) (node (node (lf 1812045835) (lf 11274616860) (lf 1812045835) (lf 1812045835)) (node (lf 8929043885775664726162) (lf 1071979316256817164) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1007691) (lf 6936741461720796839950) (lf 1007691) (lf 1007691)) (lf 3277107)) (node (node (lf 12282224791) (lf 1144001175227203614) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 950350791846445092) (lf 35737953558553) (lf 35737953558553)) (node (lf 16443547845) (lf 882798996190953514) (lf 16443547845) (lf 16443547845)) (lf 3473761)) (node (node (lf 99517413499013) (lf 12080218164) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691372703) (lf 130856044576816) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443662515) (lf 1044926379994841126) (lf 16443662515) (lf 16443662515)) (lf 1597468))) (node (node (node (lf 7158066364012550996100) (lf 7822194189957278826520) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1144050653250650208) (lf 95119232770189) (lf 95119232770189)) (node (lf 134704738771093) (lf 1062937482385784844) (lf 134704738771093) (lf 134704738771093)) (lf 3350935)) (node (node (lf 11610988677) (lf 6442926108) (lf 11610988677) (lf 11610988677)) (node (lf 64325524332597) (lf 1004406080526581774) (lf 64325524332597) (lf 64325524332597)) (node (lf 6241820701) (lf 765699907515662356) (lf 6241820701) (lf 6241820701)) (lf 3440955)) (node (node (lf 972861642219094152) (lf 92365419659304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94300641436780481776877608) (lf 1071972720797663268) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 13282196222757368004680) (lf 855781796473192498) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260781)) (node (node (lf 1035920284480454790) (lf 1144014369366425654) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362575929) (lf 130856044576824) (lf 4362575929) (lf 4362575929)) (node (lf 1117027414004498644) (lf 846770192461004842) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 11275624488))) (node (node (node (lf 10000375941) (lf 83567716024344) (lf 10000375941) (lf 10000375941)) (node (lf 3288686607) (lf 122604673695752) (lf 3288686607) (lf 3288686607)) (node (lf 1827033) (lf 8707628891700623392780) (lf 1827033) (lf 1827033)) (lf 3375385)) (node (node (lf 1319049) (lf 139646433230876) (lf 1319049) (lf 1319049)) (node (lf 134702859460773) (lf 1004396185324437524) (lf 134702859460773) (lf 134702859460773)) (node (lf 876611) (lf 7010528441314304147476) (lf 876611) (lf 876611)) (lf 3293509)) (node (node (lf 10551960982613777367054) (lf 92365419823144) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 33539064438813) (lf 1044957720237375526) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742763) (lf 6936723459416915230756) (lf 7315742763) (lf 7315742763)) (lf 3187075)) (node (node (lf 57727649128485) (lf 12885426234) (lf 57727649128485) (lf 57727649128485)) (node (lf 46734412161093) (lf 1071979319612260414) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114783987) (lf 107756703383600) (lf 17114783987) (lf 17114783987)) (lf 1144021519950659638))) (node (node (node (lf 7305658333200028598407) (lf 116558433779736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703017) (lf 1004380791624548364) (lf 3288703017) (lf 3288703017)) (node (lf 6510288969) (lf 8560136003903971360780) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 117110136316053) (lf 86867861520414) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407757334) (lf 1099000914557960212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852597349) (lf 90170691354660) (lf 7852597349) (lf 7852597349)) (lf 3473749)) (node (node (lf 417827) (lf 11543314476) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 1044951123436044330) (lf 4362592311) (lf 4362592311)) (node (lf 1639370194458083372) (lf 1098968476816965668) (lf 1639370194458083372) (lf 1639370194458083372)) (lf 89620398997528)) (node (node (lf 127554691563656) (lf 1116998268757835840) (lf 127554691563656) (lf 127554691563656)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905708437720) (lf 8781496953679609561138) (lf 136905708437720) (lf 136905708437720)) (lf 1597518)))) (node (node (node (node (lf 1138821) (lf 711652307900809240) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 116554675683406) (lf 59926403964941) (lf 59926403964941)) (node (lf 942163) (lf 1044909887320424456) (lf 942163) (lf 942163)) (lf 8523817057)) (node (node (lf 10403045515) (lf 94563100622876) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286643) (lf 122606285078542) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810635) (lf 846754799298150414) (lf 1810635) (lf 1810635)) (lf 3359031)) (node (node (lf 31337759301641) (lf 810740296735686696) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136281) (lf 122606552743972) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449944167) (lf 1098971778305130538) (lf 7449944167) (lf 7449944167)) (lf 3162467)) (node (node (lf 8412490009117514285188) (lf 116560312827956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105565935550622) (lf 950367285460631602) (lf 105565935550622) (lf 105565935550622)) (node (lf 2007157) (lf 8707709970787567370278) (lf 2007157) (lf 2007157)) (lf 89620801339422))) (node (node (node (lf 2483101701) (lf 6715425574329711493144) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 1004379691844468744) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117540287063797563540) (lf 7010501415318493364236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178761)) (node (node (lf 10671480971) (lf 12885426204) (lf 10671480971) (lf 10671480971)) (node (lf 33538661720085) (lf 1044951121556996110) (lf 33538661720085) (lf 33538661720085)) (node (lf 778319) (lf 846764700808478740) (lf 778319) (lf 778319)) (lf 3309885)) (node (node (lf 3959660571) (lf 864783492532666408) (lf 3959660571) (lf 3959660571)) (node (lf 34638576115755) (lf 1004396186532397094) (lf 34638576115755) (lf 34638576115755)) (node (lf 13282196222757367775272) (lf 104464342564920) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3482023)) (node (node (lf 26940786663461) (lf 100062001217590) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691421857) (lf 950367286131720252) (lf 106115691421857) (lf 106115691421857)) (node (lf 1103514964915290292) (lf 7231970447087142141994) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 11544059948))) (node (node (node (lf 13221666949) (lf 864774697781821464) (lf 13221666949) (lf 13221666949)) (node (lf 7449485351) (lf 950362884595482632) (lf 7449485351) (lf 7449485351)) (node (lf 1728711) (lf 76969572433932) (lf 1728711) (lf 1728711)) (lf 3375389)) (node (node (lf 12013707411) (lf 756691603917439006) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574692) (lf 1004400583371014164) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1925349) (lf 801722101290909716) (lf 1925349) (lf 1925349)) (lf 3424585)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95507501207548606221221916) (lf 1071979318001647654) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906726091) (lf 7010528450110397169700) (lf 15906726091) (lf 15906726091)) (lf 3383707)) (node (node (lf 31339370061833) (lf 639034) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 1071972722945146948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781943) (lf 855787287454646320) (lf 16577781943) (lf 16577781943)) (lf 105564055797824))) (node (node (node (lf 9740061028098481635332) (lf 139648178307096) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 1004393985764278284) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 8707718963693170966540) (lf 5973286937) (lf 5973286937)) (lf 3326245)) (node (node (lf 954862087049461892) (lf 7822284265248361283614) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 116009886548010) (lf 135802505322663) (lf 135802505322663)) (node (lf 7315693637) (lf 1098968479770247204) (lf 7315693637) (lf 7315693637)) (lf 3408215)) (node (node (lf 1466531) (lf 11543363628) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 1098994318964588586) (lf 8523358271) (lf 8523358271)) (node (lf 1957999) (lf 8781496945983028166692) (lf 1957999) (lf 1957999)) (lf 107212987154460)) (node (node (lf 129204227498123) (lf 116561118134336) (lf 129204227498123) (lf 129204227498123)) (node (lf 12101532535098123534344) (lf 765699906710355976) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 2056315) (lf 1044938474622779448) (lf 2056315) (lf 2056315)) (lf 1335392)))) (node (node (node (node (lf 1138823) (lf 7084306412609045069848) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 16643981390) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728659) (lf 8781496930589865377800) (lf 1728659) (lf 1728659)) (lf 3162371)) (node (node (lf 13624500363) (lf 819754091852234780) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 1004393985898496014) (lf 33538661834789) (lf 33538661834789)) (node (lf 2056403) (lf 846754799298215950) (lf 2056403) (lf 2056403)) (lf 3178809)) (node (node (lf 10330573028832560988180) (lf 98967321215016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 31339638497305) (lf 1004406082002976804) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638257831) (lf 104464342564912) (lf 15638257831) (lf 15638257831)) (lf 3178857)) (node (node (lf 3691323431) (lf 136351522422836) (lf 3691323431) (lf 3691323431)) (node (lf 139650796011678) (lf 1098994319501459506) (lf 139650796011678) (lf 139650796011678)) (node (lf 13724904574675183108148) (lf 93462246850602) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 107212987695134))) (node (node (node (lf 4630618117) (lf 7822230218754297856024) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 116009215262728) (lf 130304812884109) (lf 130304812884109)) (node (lf 974937) (lf 6936723446222775697420) (lf 974937) (lf 974937)) (lf 3195149)) (node (node (lf 10805698701) (lf 622620) (lf 10805698701) (lf 10805698701)) (node (lf 93091568025198314593337364) (lf 1071979316391034894) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826975) (lf 738671706507608084) (lf 1826975) (lf 1826975)) (lf 3440961)) (node (node (lf 86871821664394) (lf 105564391079976) (lf 86871821664394) (lf 86871821664394)) (node (lf 94905178124558541550600218) (lf 116009617260582) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136904835915945) (lf 855787294031331388) (lf 136904835915945) (lf 136904835915945)) (lf 3277173)) (node (node (lf 31339370061863) (lf 12214599734) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953567392) (lf 1062972120223285308) (lf 12953567392) (lf 12953567392)) (node (lf 8121147447) (lf 9002857878166480322602) (lf 8121147447) (lf 8121147447)) (lf 12080930868))) (node (node (node (lf 2617319431) (lf 10201137176) (lf 2617319431) (lf 2617319431)) (node (lf 4228210727) (lf 950367282642059272) (lf 4228210727) (lf 4228210727)) (node (lf 2023647) (lf 1044912086343614476) (lf 2023647) (lf 2023647)) (lf 3522845)) (node (node (lf 46732801155093) (lf 94568603549726) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1004406080929234964) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 846758097833099284) (lf 1990887) (lf 1990887)) (lf 3457357)) (node (node (lf 10805829785) (lf 139649252048936) (lf 10805829785) (lf 10805829785)) (node (lf 12886450356) (lf 950357389318963242) (lf 12886450356) (lf 12886450356)) (node (lf 16040943787) (lf 855774093315014692) (lf 16040943787) (lf 16040943787)) (lf 3506559)) (node (node (lf 92919941079177) (lf 786490) (lf 92919941079177) (lf 92919941079177)) (node (lf 125357547602052) (lf 1071984268823871592) (lf 125357547602052) (lf 125357547602052)) (node (lf 8121131097) (lf 1071960072789655600) (lf 8121131097) (lf 8121131097)) (lf 13087801408))) (node (node (node (lf 10268778631) (lf 810740295393411100) (lf 10268778631) (lf 10268778631)) (node (lf 92487031319406406334308386) (lf 1004400582834143244) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711884953) (lf 87970460139534) (lf 16711884953) (lf 16711884953)) (lf 3162411)) (node (node (lf 3691192343) (lf 10603790366) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 14161281080) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6778560549) (lf 846768000148668454) (lf 6778560549) (lf 6778560549)) (lf 3539287)) (node (node (lf 88255274378863047984037892) (lf 11543511084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705591) (lf 14160429104) (lf 69823216705591) (lf 69823216705591)) (node (lf 139654017663206) (lf 6936741474914936373286) (lf 139654017663206) (lf 139654017663206)) (lf 100066497314844)) (node (node (lf 1053936882281627786) (lf 139650862661696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302214667) (lf 882793497022201864) (lf 5302214667) (lf 5302214667)) (node (lf 139654823035114) (lf 8707718990081450033212) (lf 139654823035114) (lf 139654823035114)) (lf 1144050655733727352)))) (node (node (node (node (lf 1204363) (lf 756688306724732952) (lf 1204363) (lf 1204363)) (node (lf 59927477723173) (lf 1144030862041153620) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762974726248130400632900) (lf 6936642381429482881036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3260675)) (node (node (lf 9887652997285959254020) (lf 100060658843676) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64324987412517) (lf 950357387439915022) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510321749) (lf 8707709957593427836942) (lf 6510321749) (lf 6510321749)) (lf 3309881)) (node (node (lf 119307280490633) (lf 7822239234749645635624) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524816023593) (lf 1044951123033391140) (lf 66524816023593) (lf 66524816023593)) (node (lf 15503777959) (lf 130852622024752) (lf 15503777959) (lf 15503777959)) (lf 3309929)) (node (node (lf 127004935774343) (lf 100060793094198) (lf 127004935774343) (lf 127004935774343)) (node (lf 35738356228145) (lf 116011630624824) (lf 35738356228145) (lf 35738356228145)) (node (lf 136905641205973) (lf 1044928579018031146) (lf 136905641205973) (lf 136905641205973)) (lf 810740302842593320))) (node (node (node (lf 9463472261) (lf 7822239225953552613400) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763674252) (lf 1004393985495842824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 581655) (lf 6936741460621285212172) (lf 581655) (lf 581655)) (lf 3178773)) (node (node (lf 1319055) (lf 116554675683356) (lf 1319055) (lf 1319055)) (node (lf 99517816152213) (lf 950349691261059092) (lf 99517816152213) (lf 99517816152213)) (node (lf 942181) (lf 6567788569145960087572) (lf 942181) (lf 942181)) (lf 3178821)) (node (node (lf 1302559) (lf 11274879016) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 950363986120392742) (lf 35738222026797) (lf 35738222026797)) (node (lf 16712016041) (lf 1098981673909780540) (lf 16712016041) (lf 16712016041)) (lf 3375481)) (node (node (lf 57728185999399) (lf 105557948629050) (lf 57728185999399) (lf 57728185999399)) (node (lf 1614019) (lf 1004410481794383934) (lf 1614019) (lf 1614019)) (node (lf 16712130803) (lf 9002866885365735079978) (lf 16712130803) (lf 16712130803)) (lf 954870335600754742))) (node (node (node (lf 11208351879) (lf 83569326800920) (lf 11208351879) (lf 11208351879)) (node (lf 7449436175) (lf 1062972116733624328) (lf 7449436175) (lf 7449436175)) (node (lf 6510288981) (lf 846753699786588172) (lf 6510288981) (lf 6510288981)) (lf 3473695)) (node (node (lf 99516071190675) (lf 819742000042917918) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258023) (lf 1062965520469164052) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990851) (lf 9002857866071852417044) (lf 1990851) (lf 1990851)) (lf 3539279)) (node (node (lf 105563922088088) (lf 100067101294636) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738356244535) (lf 1004406082405629994) (lf 35738356244535) (lf 35738356244535)) (node (lf 1941613) (lf 6936777502612443775012) (lf 1941613) (lf 1941613)) (lf 878301993096364056)) (node (node (lf 92919873962120) (lf 105559559307328) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302198343) (lf 1071986468652433516) (lf 5302198343) (lf 5302198343)) (node (lf 113643491687329514818043960) (lf 855781789896474674) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 139651063988296))) (node (node (node (lf 11342651529) (lf 92364077334556) (lf 11342651529) (lf 11342651529)) (node (lf 133602945179827) (lf 950363984375562252) (lf 133602945179827) (lf 133602945179827)) (node (lf 761883) (lf 747675606690611214) (lf 761883) (lf 761883)) (lf 3244337)) (node (node (lf 12282175639) (lf 954849988864278558) (lf 12282175639) (lf 12282175639)) (node (lf 31339772813353) (lf 127558315409512) (lf 31339772813353) (lf 31339772813353)) (node (lf 15638241445) (lf 801734202898137130) (lf 15638241445) (lf 15638241445)) (lf 3318163)) (node (node (lf 95119098552453) (lf 100067638165556) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228309023) (lf 122608297689136) (lf 4228309023) (lf 4228309023)) (node (lf 1941737) (lf 1071947978161651750) (lf 1941737) (lf 1941737)) (lf 116561319460892)) (node (node (lf 33538393350187) (lf 1144050653250650184) (lf 33538393350187) (lf 33538393350187)) (node (lf 61028197556295) (lf 6936723444023752441864) (lf 61028197556295) (lf 61028197556295)) (node (lf 140204578889919) (lf 8707908141265799938108) (lf 140204578889919) (lf 140204578889919)) (lf 756688302966538264))))) (node (node (node (node (node (lf 155659) (lf 954846689523630104) (lf 155659) (lf 155659)) (node (lf 59926403964965) (lf 16643981388) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644899552838074382) (lf 846751500763267080) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1148555359906676926)) (node (node (lf 2885787659) (lf 1144006672784883740) (lf 2885787659) (lf 2885787659)) (node (lf 1089970077883973778) (lf 1099000914021089292) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 614427) (lf 7010528438015769264142) (lf 614427) (lf 614427)) (lf 3309875)) (node (node (lf 12282159239) (lf 136350046027806) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023607) (lf 1004393987374891044) (lf 66524816023607) (lf 66524816023607)) (node (lf 16443547813) (lf 1044928582776586282) (lf 16443547813) (lf 16443547813)) (lf 3490145)) (node (node (lf 125906229502117) (lf 98962489589812) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200686117047) (lf 130856849883184) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577880243) (lf 7010609516003201613862) (lf 16577880243) (lf 16577880243)) (lf 139651063988252))) (node (node (node (lf 1089541) (lf 774702705234247704) (lf 1089541) (lf 1089541)) (node (lf 130303739125925) (lf 17046683744) (lf 130303739125925) (lf 130303739125925)) (node (lf 134705007206549) (lf 6272631652368769122316) (lf 134705007206549) (lf 134705007206549)) (lf 3514795)) (node (node (lf 94567463469188) (lf 475164) (lf 94567463469188) (lf 94567463469188)) (node (lf 31339638464533) (lf 950363984509779982) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241755165) (lf 87970862727188) (lf 6241755165) (lf 6241755165)) (lf 3506491)) (node (node (lf 972865490711134344) (lf 11274764328) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94300641405253634983526424) (lf 1071979317867429924) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 13282196222757368004648) (lf 1071954578587369522) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309933)) (node (node (lf 8486322021408760414342) (lf 105565330604086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362575921) (lf 130856849883192) (lf 4362575921) (lf 4362575921)) (node (lf 1117027414004498612) (lf 855777391849963562) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 83569326637080) (lf 11074117765) (lf 11074117765)) (node (lf 7449485355) (lf 950357387037261832) (lf 7449485355) (lf 7449485355)) (node (lf 1777863) (lf 8781415867995595816972) (lf 1777863) (lf 1777863)) (lf 3408153)) (node (node (lf 87970460827784) (lf 16643981340) (lf 87970460827784) (lf 87970460827784)) (node (lf 134702859460757) (lf 116008409235476) (lf 134702859460757) (lf 134702859460757)) (node (lf 942147) (lf 801722100888240148) (lf 942147) (lf 942147)) (lf 3342661)) (node (node (lf 86441664369572064459407374) (lf 11274928168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738221977629) (lf 1062965521677123622) (lf 35738221977629) (lf 35738221977629)) (node (lf 7449960491) (lf 8560036937906308562980) (lf 7449960491) (lf 7449960491)) (lf 3219847)) (node (node (lf 31338833158153) (lf 1144019866924613690) (lf 31338833158153) (lf 31338833158153)) (node (lf 55530505183301) (lf 1044951125180874820) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577880247) (lf 127550328602672) (lf 16577880247) (lf 16577880247)) (lf 116561319460922))) (node (node (node (lf 1122313) (lf 10201333784) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 1004384090159480844) (lf 4362477613) (lf 4362477613)) (node (lf 8120967257) (lf 8707709956493916209164) (lf 8120967257) (lf 8120967257)) (lf 3227941)) (node (node (lf 810731505810817156) (lf 1116979577060016158) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 122606553661476) (lf 105015642841255) (lf 105015642841255)) (node (lf 7047258181) (lf 846766900637040676) (lf 7047258181) (lf 7047258181)) (lf 3490133)) (node (node (lf 1351843) (lf 954857684640301100) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 1062965521945559082) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906726061) (lf 7231970443788607258660) (lf 15906726061) (lf 15906726061)) (lf 107212585041944)) (node (node (lf 1400875) (lf 12885524544) (lf 1400875) (lf 1400875)) (node (lf 12101532535098123534404) (lf 630578717843881992) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1121531563521933528) (lf 9002857882564526833714) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 116561319559252)))) (node (node (node (node (lf 1204357) (lf 711652310450946072) (lf 1204357) (lf 1204357)) (node (lf 33538393350181) (lf 14227767374) (lf 33538393350181) (lf 33538393350181)) (node (lf 1745107) (lf 7231970428395444469768) (lf 1745107) (lf 1745107)) (lf 8523817025)) (node (node (lf 11476787339) (lf 94564442800156) (lf 11476787339) (lf 11476787339)) (node (lf 31339638579237) (lf 950349690858405902) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056413) (lf 1071934784022118414) (lf 2056413) (lf 2056413)) (lf 3408183)) (node (node (lf 31337759285257) (lf 7822230227550390878248) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542185) (lf 950357388916310052) (lf 35737953542185) (lf 35737953542185)) (node (lf 7047274535) (lf 97867272699952) (lf 7047274535) (lf 7047274535)) (lf 3195235)) (node (node (lf 8412526037914533249156) (lf 1116991671688233012) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650863194294) (lf 1044951123972915250) (lf 139650863194294) (lf 139650863194294)) (node (lf 66528305913909) (lf 8781496947082539794470) (lf 66528305913909) (lf 66528305913909)) (lf 107212987498526))) (node (node (node (lf 4630585349) (lf 810731500642664472) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 950337595827666952) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002018649834406036) (lf 8707601870102859120652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3227913)) (node (node (lf 10671480967) (lf 589852) (lf 10671480967) (lf 10671480967)) (node (lf 64325524299813) (lf 1044957718626762766) (lf 64325524299813) (lf 64325524299813)) (node (lf 1040479) (lf 855771900063236116) (lf 1040479) (lf 1040479)) (lf 3350935)) (node (node (lf 3959676955) (lf 7822284270745919422504) (lf 3959676955) (lf 3959676955)) (node (lf 94902964506261946789871642) (lf 116009617195046) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13282196222757233557544) (lf 127554087092280) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3178869)) (node (node (lf 31338833174565) (lf 12214452278) (lf 31338833174565) (lf 31338833174565)) (node (lf 12953567420) (lf 1044951124644003900) (lf 12953567420) (lf 12953567420)) (node (lf 1117027413064843444) (lf 8560136020396645777450) (lf 1117027413064843444) (lf 1117027413064843444)) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 9150449835259330035736) (lf 13221798021) (lf 13221798021)) (node (lf 4228259855) (lf 1004406080123928584) (lf 4228259855) (lf 4228259855)) (node (lf 2023635) (lf 846753699786522636) (lf 2023635) (lf 2023635)) (lf 3391773)) (node (node (lf 1220629) (lf 756691605259616286) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574676) (lf 116008409301012) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1990885) (lf 6936777493816350752788) (lf 1990885) (lf 1990885)) (lf 3457353)) (node (node (lf 8191210140627843104910) (lf 11275075624) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658630518499585720364) (lf 1098994318696153126) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 15906726059) (lf 8707628904894762926116) (lf 15906726059) (lf 15906726059)) (lf 3408255)) (node (node (lf 57728186064937) (lf 116554675683386) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 1098994320709419076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9372063017957968363702) (lf 882808885621522480) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 107215269396544))) (node (node (node (lf 9740205152082650513412) (lf 954849988058529820) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 32439284441139) (lf 950352989259120652) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901657) (lf 6567707501054132387854) (lf 8120901657) (lf 8120901657)) (lf 3162407)) (node (node (lf 954862087250813060) (lf 864777996316704798) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 855784546461073558) (lf 122606956314666) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7315693605) (lf 765703206855852070) (lf 7315693605) (lf 7315693605)) (lf 3424599)) (node (node (lf 1351717) (lf 954857685445673004) (lf 1351717) (lf 1351717)) (node (lf 69823350956063) (lf 1099000916034355242) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523735119) (lf 9002857874867945439268) (lf 8523735119) (lf 8523735119)) (lf 92369915805724)) (node (node (lf 94569476931722) (lf 1116998268757999680) (lf 94569476931722) (lf 94569476931722)) (node (lf 12101532535098123517960) (lf 87970057420808) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8523833403) (lf 1062952873400696888) (lf 8523833403) (lf 8523833403)) (lf 1597536)))) (node (node (node (node (lf 1204359) (lf 756688305114120216) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 1144050653250650190) (lf 59927477755949) (lf 59927477755949)) (node (lf 1744981) (lf 6936615359831718608908) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 7453250302387237781643) (lf 864790088797028380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 950352989393338382) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728667) (lf 7010609502809062080526) (lf 1728667) (lf 1728667)) (lf 3211577)) (node (node (lf 10330573028832560988168) (lf 819747495050919976) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279119913) (lf 1004407181514620964) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040911047) (lf 107762877497392) (lf 16040911047) (lf 16040911047)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 139650057355316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 116011093688376) (lf 1581121) (lf 1581121)) (node (lf 136905641320661) (lf 846770192460939306) (lf 136905641320661) (lf 136905641320661)) (lf 10940039198))) (node (node (node (lf 2483200005) (lf 810731502253277208) (lf 2483200005) (lf 2483200005)) (node (lf 846771849111306380) (lf 950349690455752712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729111) (lf 765688905688498188) (lf 729111) (lf 729111)) (lf 3244301)) (node (node (lf 1171597) (lf 139646433067036) (lf 1171597) (lf 1171597)) (node (lf 103915996995749) (lf 1098994317085540366) (lf 103915996995749) (lf 103915996995749)) (node (lf 1585320401457348696) (lf 6936714443421567451156) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3506497)) (node (node (lf 33537050976269) (lf 92364077596712) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124557991190806554) (lf 122606687027238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16712016101) (lf 1044938478381236284) (lf 16712016101) (lf 16712016101)) (lf 3309941)) (node (node (lf 26940786663433) (lf 1144014369366736950) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953551008) (lf 1071972722408276028) (lf 12953551008) (lf 12953551008)) (node (lf 7986896951) (lf 8560145027595900534826) (lf 7986896951) (lf 7986896951)) (lf 13087703092))) (node (node (node (lf 79187223900077411688054791) (lf 954846689524023320) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 2886000655) (lf 1044951121154342920) (lf 2886000655) (lf 2886000655)) (node (lf 1826967) (lf 1062926485121531916) (lf 1826967) (lf 1826967)) (lf 3359007)) (node (node (lf 46732801187861) (lf 810734800788160542) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930803) (lf 950363984912433172) (lf 34638441930803) (lf 34638441930803)) (node (lf 1892547) (lf 1098959680723943444) (lf 1892547) (lf 1892547)) (lf 3359055)) (node (node (lf 106113677910169) (lf 98967589650476) (lf 106113677910169) (lf 106113677910169)) (node (lf 12886450348) (lf 116009885696042) (lf 12886450348) (lf 12886450348)) (node (lf 16846250155) (lf 1044925280483147812) (lf 16846250155) (lf 16846250155)) (lf 107212584484888)) (node (node (lf 128104447402149) (lf 139646433230906) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276495052932) (lf 1071984269629177960) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121131065) (lf 1098981670956531760) (lf 8121131065) (lf 8121131065)) (lf 1144021520621748288))) (node (node (node (lf 10268778629) (lf 819747494782369820) (lf 10268778629) (lf 10268778629)) (node (lf 92487031301390908245950482) (lf 122604942196748) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 761939) (lf 846764700405825550) (lf 761939) (lf 761939)) (lf 3244331)) (node (node (lf 3691241495) (lf 86867861667870) (lf 3691241495) (lf 3691241495)) (node (lf 1107989974220062870) (lf 14966587448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15906709733) (lf 855775199403425830) (lf 15906709733) (lf 15906709733)) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 136350985551916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341791) (lf 14965735472) (lf 4228341791) (lf 4228341791)) (node (lf 16040960233) (lf 91263223595046) (lf 16040960233) (lf 16040960233)) (lf 107214597963804)) (node (node (lf 128654337392778) (lf 14227767368) (lf 128654337392778) (lf 128654337392778)) (node (lf 128656485138570) (lf 6936714436824497684488) (lf 128656485138570) (lf 128656485138570)) (node (lf 2089087) (lf 8560172059089269456956) (lf 2089087) (lf 2089087)) (lf 1144050657881211000)))) (node (node (node (node (lf 1597579) (lf 92369177608216) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 136353669906516) (lf 59926403915789) (lf 59926403915789)) (node (lf 102762089264516544363790356) (lf 738678309214519308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3285391)) (node (node (lf 9887797121270128132100) (lf 954863182198259740) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 116008006647822) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510321741) (lf 8781496933888400261134) (lf 6510321741) (lf 6510321741)) (lf 3326265)) (node (node (lf 720660063086346376) (lf 819747497601056808) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023577) (lf 1044957720103157796) (lf 66524816023577) (lf 66524816023577)) (node (lf 9076870068535266164902) (lf 134151156957232) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342697)) (node (node (lf 127005875298439) (lf 100062001053750) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592313) (lf 127557509644344) (lf 4362592313) (lf 4362592313)) (node (lf 136905641205941) (lf 1062942977795948586) (lf 136905641205941) (lf 136905641205941)) (lf 878307491728326696))) (node (node (node (lf 10000343173) (lf 819738701508034584) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763625100) (lf 950352988990685192) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 974871) (lf 7010528436916257636364) (lf 974871) (lf 974871)) (lf 3195157)) (node (node (lf 10805682313) (lf 14227767324) (lf 10805682313) (lf 10805682313)) (node (lf 134702322573477) (lf 950350790772703252) (lf 134702322573477) (lf 134702322573477)) (node (lf 876647) (lf 765693303735009300) (lf 876647) (lf 876647)) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 954855485617045544) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738222026781) (lf 1004407181648838694) (lf 35738222026781) (lf 35738222026781)) (node (lf 1117020816129425576) (lf 1071961175657136190) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424633)) (node (node (lf 57727112241161) (lf 105558217064506) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630403) (lf 1062965523287736382) (lf 1630403) (lf 1630403)) (node (lf 17114800375) (lf 97860293378096) (lf 17114800375) (lf 17114800375)) (lf 107214598307894))) (node (node (node (lf 13355835527) (lf 10201186328) (lf 13355835527) (lf 13355835527)) (node (lf 7449600039) (lf 1071972718918615048) (lf 7449600039) (lf 7449600039)) (node (lf 5973385289) (lf 1062926485121597452) (lf 5973385289) (lf 5973385289)) (lf 3490079)) (node (node (lf 117108257235091) (lf 100066161770526) (lf 117108257235091) (lf 117108257235091)) (node (lf 93694038668630720082395158) (lf 1062972117538930708) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929278100447367282850) (lf 765702107344224292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375445)) (node (node (lf 303139) (lf 94564442914860) (lf 303139) (lf 303139)) (node (lf 4362592315) (lf 1004407181917274154) (lf 4362592315) (lf 4362592315)) (node (lf 1639370194860933164) (lf 9002812838871671652388) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 864780748853870616)) (node (node (lf 127554691580068) (lf 1116998268757803072) (lf 127554691580068) (lf 127554691580068)) (node (lf 126457193447558) (lf 1099008065611399276) (lf 126457193447558) (lf 126457193447558)) (node (lf 136905641238745) (lf 1071954575231483954) (lf 136905641238745) (lf 136905641238745)) (lf 1335372))) (node (node (node (lf 756688309476966532) (lf 954855485616750620) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 133602810945683) (lf 1004407179904008204) (lf 133602810945683) (lf 133602810945683)) (node (lf 1007711) (lf 747675607227482126) (lf 1007711) (lf 1007711)) (lf 3260721)) (node (node (lf 10671546515) (lf 116558836432926) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813337) (lf 129757338665068) (lf 31339772813337) (lf 31339772813337)) (node (lf 16443613413) (lf 93469226237994) (lf 16443613413) (lf 16443613413)) (lf 3375457)) (node (node (lf 125905692598437) (lf 12080070708) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341879) (lf 127558314950704) (lf 8523341879) (lf 8523341879)) (node (lf 15973843176) (lf 801731996895559718) (lf 15973843176) (lf 15973843176)) (lf 10939531292)) (node (node (lf 26941055131661) (lf 17046683720) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879339946054) (lf 8560036922513145774088) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 140204578824383) (lf 8781695117560772362300) (lf 140204578824383) (lf 140204578824383)) (lf 774702701744455704))))))
set_option maxRecDepth 524288 in
private def p25190 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ac6035831b1e91197e32f8eb107553d2e7a183aa9db709a42568eda8cab1aec32a4f49894a034c0888ed11da9195e32b82690e9a3c8e35883aa9db702ac76d4ea986063c8a341c73b0d051a8e75486a29e8f170c2f44f458bde0dd477a4e7f896a0e2c73f441f8816107a753c0d31d4d3d0e32786b29db73b6c1d54ea1894a3a827a0c4750bc93cfe06b8ea09e7b16fc2f24f3b81ae04e2798c2cd1e620b3a79cc65b0d220b92310c0090dfa188279bc4f709bd3cd607981149c0b12c41c08e049e67102c06784209e63012c0c64e4d89620df470246e78e121b9a36bc74d0dad04660b58e4c8223046421b81109e5f0dfc78c45e18bc23b8c74e4f2d8d1a1ac2795c48908f604e2794c437086a0b92793c40b08c2035c2c784a508413c961ee83ec9e4709a41b283aa9afb112c22c85e498fb35cc63e825d1af93c8625985bf0c093c7e1348dc29def118c77b4f1b81f212d40aa814b024e048c0568f1a9e3b09a46884bf99af6074c5fc4f1b81ba3c2a78cc19505c93c5e0698138885f103c2174f159da20452789c12d0686034409c42f181ae12942c78ea085df0bbc22c82f09e23129406980f31d4d3c3e07e8f0d88e6048a785c07700ea0092784c2e31e0f0ccc782c68f1e071d243514f0188160f1420e468d8e9a1a32375c74d0dd6110277fc5c50b92137a77ec26d05c53bee14a8ce48d731aec35c4ef98ea61b6639686d89def034c08a4e098b6a0c047044ef584de04a2217c0e5085d3bce2e185e49de313f40c544b788ca12da330c6bb0cc13bbe6958d3d0552339a776c65b05c61a463a086909dd71c0c324c7410c911cce39d87329dd312cc1c4814d0932181275bc4ab025e12dc37f874d01e60ddc75b4eb99d72195a773c469095604bc76781409dcb17cc2f884de9dc7104c2f8858a9dc312ac25b4edf84ba375276ec40f085d3b6e35b8e9702853b6604c813a8857103c21547078e121c1a76bc0cd05013b56096833f02713b4e09c8ed18c9e191a746c12b01e63a340a04ecf9c260452766c0f31d5d3a7629b8e9c9d970e2c1794ec98b32167c26f4ec781a63a862058ea09d8b0e241d84ec384de378a760c5711d7f15cc26f4ebd88ea048a75dc2ff05c53ae63a686fe9d6f195c0a04e9b88ea3a6a75ac133015a052a753c46308163a9a759c7071d631c2435b474b8e9a1d2a757c4b106c204bc0a04ead87de1b8637087490d953a7e23a8e9e9d570aec1794ea98e921d3a753c421022a3a9637087490c8d3a8e37087490cb13a8621086e38dc61d0432881389d3f055c07c81229d3b16fc259853109be17cc2b886029d3703f40914e99881e16742a984de9d2f1c2432f4e958db604e2327c7490c9d3a4e32b874d0d613a4607e85cb05e53a3e0958e0b1d1b04e4745c6570e9a1932744c5bf1d0f1684742c4710bc93a0e23484b682eb00ec0ba4e81863e11bc08b4e2d811638b228dc51d0a36116a73fc5cb0c0939f627285d30a4d18960b4851d0c4939ee02280a69cf3192c33141f58a9e022c11681f49c5f38bc3324e538a2a394a73bc5db0a4d39d6049849a9ce70aec2f14e5d82da3972738c0e902160ca2737c475024938ee28c85551c7606a2736c5870bc939ae1fc85609ccf05b47334e698a0a169a355c72b0d55399e06682c11c6d39960af84e90bb605cc19286650e8e1a5a731c1490719388e0b682e70512388c26a801503510f3e1dd83f9079d1b1637e86c49cc30eec20d83cc9cbf05b426984d90352005c1444e5d802a00740d484d50511396e0af84f3055e05ca72cc5430abd395e041809c9cab013421480ec8e73159c26f462580c6069a2f5c6250e71178e2f184490bd51c6639d87189ca701740d446358e8e18d230ac6150011394602e81f309a606a2727c16105b209d2726c54f03e5392e39887470e2d39261dd84f108360f3a723c16700960b0c0c8468183f215aa325c7450d0118a6314864a8e6f188c39b43d9877a0f6239ac06308b51b0e2eb85908d7b1b0c30fc72b0e69185e064858102ca1af436186170c3e1a04320873504ee164c18680da9c8b059c023822f0311390e02e81a49c8318d4717c7470cf51ca60d081a3002a134c0fb467182ce38ba337c6250e51186e3a2866e809f059c0278509031d145e30d867080bf0efc02f851707bd15362a5854d093538fe0b385070b0a064400782849c7b002c00681a509a607ca139c0c904e51a1630f86848c870ef4027850907a90f5e1de804f0a120f5a311c6230c8519d63a286749c3b05940de82d91c3a001413b4e3b802a07ca71cc7270c731bf431c46c18e761b0271bc585050d38d60b3804f0a120632719c41b1049199e39d86669c6313bc01b81789c5f141c2c28287001e0642388c61b0e221322716c55503e538ae1fc89e49c531d3432b4e27811e153c0fb4e258a3215242ba46cf8e5a1b3a53eca7d14fe116a711c28909b207da710c1330049387e1d1828d0645387628781968aa7154c2a8849a9c371c04297c7490dc114b629784b90a591b6e32787490e010fee1f883fa8c4f189c36d4e198b120a1a5fccbf9180a06f46044e178aaa07da70ac1171c27195c3a686449c2311d40934e0f8cbe1c243aa4129825a0d0c199411f8252112c08f4e0d81fe04c40a94e0b896204ac7034e0984de0b8a703c3671c0b03dc0a04e03819a0a12700c15f02e9) (q (ReplayFast.packedGroup 6 0x3d413783750b723d1478282e2895712ac4b94fd586b20eba413c0d11fbd194e32986a681df3ae47e740eb81de003c07544ab9126258c255882b104e25d47ea80d312ca056446a8ff1025603cc7f2835b0b1a05042f1865b0a7a3fa27f8c0d3094a235409580f31fca0ebc2c683390bc604e429e86511fd3242c324806b02253db62df86051eda1822255c827112612944b18fe912ea25e425585cb070e18144b085ed025a25b477084a508161bfc37883f112d53fbe32487031dc13fa64ba89631126209c7f44fed9d3a178a7f5c51503513fa60ac88d5094a25744b08fe79f363e127f2c12b01a61294210872d0dbe0ce47148f6b9ed60eba751c1411d461082387c08f0e1d3f8e2aa81f29fc33de42024fdf85fe04527eec68d0c893f6e76086029faf3f5c4ba4fd98a0e16927ebc9791fab18344bb4fd3815604fa7e8c35b075d3f3e24e8ee09f9b170c79e83870bd21814304859f1f97144c7724fc98c0a182479e85e90be617c47e3c51309f2137a7e2cee50c053f0e097837702853f0602381909f7f13fc7dec54909bd3dfe1c38ee50c0925be0978f7e904f209c412846912dd209e231845d104d3eee363866c9f7314041ea4fb38c0618142b6835b1f661012702c12b1c093ede09581409f6b0f7c22d46d589460fec36a841c9f671b7433081429f0f3e1c09f4fb19c52050a7d7c50507a13eb675a87409f5704ac09c4fa987e21bc27d3c04907a53e9622c81229f4714141ec4e6587ba39927d0c4751f3f14f42f44f9d80ba06a27cdceb91dc13e6603e811e9f2f16fc3014f9580fa049a7c9c53b09bd3e4622c81268e0b1b643824f8f81f2049a7c5cf8b08413e3620f8f8b8a5e3e263808ee09f0f10f42004f8586e604bc7b84eeb9dd639427c1c0f5061a3bda7c0c38b02993ab61e284a31d5a107a7bfc37b1e993df629e85e29d073a0c21043e98d9a0fa2765c1050b963b2a7bdc19b0b9a147a305c5cb0716182a7bcc6d90cb93cce2c68f329eef171c13e84308d9f110436783ec8dc3150c27185290ac21be438b43ef87de1b8420e45538aa60f027bac0f5061a045a7b9c3dd08011bce29386f30e2d1d1e08387469ecf03cc095813e9ebb0b140f246e59df20ffa36ac6d50dc93d4e25183c51ea6107a79fc66d0d5e149a2d7c591064a17ac34f45a98b5e133c2d44f2f9c0238be717826a9d8f0fc42004eb78a3206a2752c6671c0138c625380d31dee0f1471846f58c421bd274cc5cb0c093a3627d83d49d073a940894e6587e20ffa72cc2bd03ae0bd2728c4a11e8d38f6215804d07a938ee2d085e29c633a9420f474d832e18da3a4c3091d051d1e08080248e8b165c74c474188e63d7239fc4751ea91cee2528f3e8e6312c4746472d894a3b1a30bc2930c2d1cae0e48e648e5316e4797472188d23ada38fc2b11ecd12de25584b682eb13d40ba471382d61ca2387c16b1ca11c362718e58879f13b41e7470982d638ea139c16504e51bf60b58e3c8d77057c71841438962050a13bc16504ed09d60b2827484f3059413c41eb82c607aa1e5c3bb07950f361dd83cc82e7057c0b9417982be05e2200c4ad080110862058420883b102c20e41478962051a09fc4b1027d051625881448bf312bc2fc4407895a101a202c4ad08090ffe25683fe880712b4201417782be05da0b8c15f02e1015e35d80568d531aec354461d8e121872329c7090ca5065e39d81968c5f1cec31746998e761a62379c7470de51bee3a387308d7f1d1c35f463f8e8e18fa332c7470cc91be63a387208dab1cb436a462b8e8218aa37bc7410e7d1bbe3a486ee8de31d3437846a18e9a1a82357c6af0e3d1b1e35786c68c631bf4318469b8e561a6a320c72b0c8113263a284c88c2b1d1430a44c98e1a132237ac71309911bce38784c889171bec24546f18dee122a377c6f90915110637884408ddb1bd4220462b8dde110230ec6f308811866376844080af18ac02b40098c3a00220cbc619001105860b081969ee303dc0a0c4b102813d1e2348ee09c0f12c47034ed788ea3d1a729c16d1dad392601c8e489c8705a47294e3f82d2390a716c16b1c59389e0b58e269c6f05b471b4671857e19c270cc2bf1c7d385e0b68e188b1705ac70b419182ce06420c7c167031d0f461de83d08863104c2c5418b82ce062a0c6c167031906260b38188834f05a40d341a982d206a20f7c16b03dd06960b481a4834705a40d141a182d20682216c40f08590fde207843087830f041fb43d3877a0f4a1eac3bd07a90f7e1df83de83ef05ac0fb41f182d607c20f9c16b03e5182e259860a8c0712cc30146078966181a143c16d050d0a260b68288850b05b4142428182da0a02141c16d0505380e0b68e029edf03f47084151896a05420a5c4b50295053625a814c829f12d40a7460589661812304c4b30c113b8e2e28ee283eb05ac0fa4e0d896a38327b6c5f30be215cc74e8ec90bc5054e25a81529ed70d6c7a64e8381ea11a425581171dd63a0a773c0f31dcd3da607a82e49ecf0aac1598d609ecb16fc7b1c5e50bd23d862cb8e9c9ebf3c0c32c4f5d8246049c06f8f0a9d6b12d475a4f5b820a0bca7acc5bf0bd13d5e07e81249eab16fc2f285e90b323a727a9c6e107cd3d4605680af00493d3e0728f0e9e9b12c407981409e9312940698ed49de3059c7784e1580d63852366c7410d99) (ReplayFast.packedGroup 6 0x2d4c5f08b7d04b6095454d8a871661114e516835314ba114c25984b507222994121824f04922d8a1b6c4b3096a0db41b5835f11d5299625a8b5f048a09045548a87167d114e22984550966115c25a844514e2090c1c88a7c94bb08a452e8a811509297625984b520e20e44536824914fd28b60fc8b0314ce28b41459077005a05c4331861b0cca19ec53a8a5d00ce12cc25a8a650aaa41c42ba906b0a160784135839715062a541c982d520362eae02a816096df12cc3078a998c26289a54ac3a717552a0e25984b506da0dac4694a6583f22c0c5338a2d051641dc01681710cca19ec83d8bb894bb08e411b84b514ba0224058805d016a2bac1208aee945b299c5818a75096a28b411c823714ba022405980b1148201741208a3c94bb12cc52e8e2514ca2a641208a9494cb09148304a5d96d6091455a4a2d94ce2c0c52e822d150a28b425984b51c4a29b41258a65011e2a0a52eca67160641dc53a81f9051608fc0458a5d0cca19ec5b7907920f709ac1d18ba6a0f3022c2c54e5b896a2a0a5b7c4b51772293c8388b3b04962a94541c059016129760b98a5d09de2ed2533d0771606299c5418b6e94bb057c0ba817102e6396c01b84e909de297280dcb3b07462cda1cdc39b073a2e62541c28b150607e4126825304d6406c55283a31541406e05a905715d52dbe5818b6f14cd3fa6274850d203605ca5e9c50d0a512dbe25a8247049a094c5b1cb2d15322a1e02e808901612a0e0af81f90cfa199c0ba817102e600b401b84e109d213cc2778a5d045a091c5b18ac516de10a47f44a5d94ba2f4a533cb0320ee07e453d828b14ce41f2540c24d04a629b482b8a6494cf299c83d817094cf13cc54384e9150613d4540802d006e28b483c8a66a0fb29ec145817320f7199433d83a704d52f8625984b507212c0e53a84b514e62c0c11c8b530af22e1c12e8a9b011202c402e825916612c0e539907714ea07e41168b029797016c0124b0385162e0c27781730cda19bc81e855f8a82157a56fd07103bd232e25984b511962c0c4944a5d94ba2b7c5f08bcb20f310a4821507794ea29ac0618ae6a0eb094c54850718966419e2aa9066a0d712cc2aa85130ae929d60bd906902f629d4112907102ce18344a387a712a615bc8358555150941c625a88cf128a12cc4a8856f01562a145329065811e162a581c381122d29d653a80c5160529d65818457096a111453a8353058641ca53ad06514e205ec53d9071057a29d41958926a0e329dc5168457088a41c45335073824a0572838c12520df043c40f506d8dfe3f3a835c455088a17a42f285311d9141a625989549f9f11747e750678a3215d2832c0c31605418e16c8920a0c3092c596505f96a608945394b0382f629a41128aef15e2091c5818af1048a09045468aeb20bb146471f505b806605c282bc4b520ad416625a8243049e2dac55a9057811e01740584b1f963e2e845bb81c51625415623a85e8a0a70a8c1538d6e963f2c7c5bf81c916192c7e0e081cf163d0b862e98b7e85bf0b8421f82dea0a311d403f504f811e07ca826c0331c01412e32183d50086079225cc4b9097e1582824c6c70c65411e17f8f04a08b116430186050a320bac0d4504389f6010c1ec408d819602340125041886610f47708eb90281038e239807701c6048281fcc4f1aa6087c6e9503d83e207dc045823e9c9f1604727503b80863a326fac225008e029a636c00b002e03a2630cc611bea36e41048c6c9beb082c1108c3e98c337d46d5820d18c11f1e281818c8f7b1ef43e38f850f213e2e22e8f8aa073176c62e50378bb6369281ac157029903be22e80eea0670d0c39d413f9f3604fa818c2191b713e263278f88a05707a4815502f8aaa07c2815c2651a911a2e097868b06e640aa816c0f5201b11a48064de19bc240b46af82ab196540b615482a719a537866f08ccd0566356a0c5c503031540ae3478f03065d3e7628c8f9ca053100c23cc4791dc1409e240862aa04b11bc08a4589850616242c38604a047090419a5021848a094c685501f86fe1b962b783dd07e21b942fc410381fe040a7a8c1e91b2d38866fe83e51bf1040e7a880ff02a2053c0818e20a03b3bfc304501b8a521abc33643fb878a0f7424e83fa9f0711a47c186490e063f3a80cc2131a9903fe09880ff02993eee7dd83caa02f064c172501586e603dc345812f0d263a5c0a34f2789d23cba15acf2701ae0d0c13782b4a02721041378848a02314a4037900f8c621c72752c26b09de3a9433e500d81a2128478acf151e25402e1f884029fff1a2c7ff8f84a01309bc1b98f070d15401e224844b1dd11b561c486048da70d0c4d143fb87f61b5436986cd200b174c1f346cf895a0f743674ea7894a03d4753500382563d32345c0f70d1540061e0849a9fff3a5c3494fe181563f840a3468b86e6382215ac68b05693ff64ed860d13a936866d08fff1ffa365c10d8c369fff07ec108820f18793ff61018205189d36866d08d53185208246a44da19b42309c10a8d4a9ff707ec109820f1b613fe610182071ba536860ff81fd1855316e6eb8c5b041236827fbc04b1feb141c0c84ff387060de446d4ff186fa0dc41bf88ea9d9f03cc7678f4c9fd301341ec4fe5893a1082429c45d08c6117c4294fdf896a12cc1ca46e781ea045220fc3c5083d1a2e373868a9e0b))) (q (q (ReplayFast.packedGroup 6 0x2df2355c4b30d562dbc514861114451aae25989f513e218344f9436d896612d41b688f311a50d4628c81a285c32dec46d839703da07e41458a9b0cfe28b45c389a516fe09745a9905f044e2e0c38684e30e461c9439986ab06a204dc56482bd05922dcc5c482e111c126965168b8703da19fc46d8a9b134a0e5c0d581f9051614540d2805b148a097482f8083005228e41a8809d0d5b18e43564a39945a2e1c5bb81ed0cfe11542598445026e2b241648b890bca175c5148a318ade2852516c8db153626940f681ab096a41c428c8b5303460ebc1738b730656273405588e8938f093c53049a591b607b454d8b77166206f45bf826104ae2e1c8358b5291b707b405488cb16622ddc0dd88da92932bac0da8af691d701740d048cb8356232c54d8e3f0a2a2dfc5bb81d311b7291405c8af0919706ac46588db155e14540d2805b1542073451848db839e2a82465c1ab1c7e145446580b915fa073c57b48cb91b6232c52c48db83a207345d048d386da12cc25a88e30706271a465c1cf03a2292a1cdc1ab16fa2e6c0da81cd039e0e6c59f46998cfe07b216bc51505ad19fe58f88cb0d3219fc5bb48cb963e06ac5868b13036a0734583824f14711a660d581ad0382070c59b824f149519fe0d781c703562c7c598824f1489114e02d81a48737068c0d0851500b62962131c05b034109565cc8b7b04aa06d459d425583562dec5cc81cd039e293c5d8824f80b608a628a81a483db08a40f682631196093c46984b5128e02ac468424f849e07b41db80b907360954355867f0452093c13188cb072e07e422a8445110a04dc229826b15910e6e0f6824f11960e5c0fc8b7b149e09ac33e839b0d32236a1cdc2630735236e5cc828b08aa11142e885e506520b240878ad484ab098c44288cb04c61154222825508a70b242f2839ba0d20d3e4a9860d129d0956114813704c611542228ad104aa17941cd8ae484ab08a409b88cb04aa093c1cb81f90516115422b82bf08a60d3c1958fdf158a415c17a48d3954a234c16483991515234e5508455088a2ae42f2839a9197093c1cb822903f2232c469826b051619f4333905b017a2b9a469c0bd15e1232e0f68229013208fc131824f03f20a2c4658579072e2c9c5c38e2f20b5232e0fc8099047e232c469856f128d234e25984b511a602ac4a448cb9522416c33686af0afa2abc2bc8ab511d62a82131c24f03da08a404c81f9051605ec11f823704c6236c46548eb89d2143473b48cb91d6416c332867b072e09ac465492980a601ba465ca5d119523ae5869075164d236e82b808f1cb60772465c57d03c9221e029806c84ab09541274453857e0b24566439b8bae254a1ccc1371109096e16c887684ab07b41d7424f83da2f84127892907362dec1cc8b76849f24d4229825503da08a404c84b5047e08dc127815d110e098c03e801b003e008c0ee80b11c46096a127caf1096612d41c88e2715f6093c54648878a9e05b425a815d00fa07740f284f70a2a137c13e8e5d03ed096e12d888684c715dc56f425b84b60944131425b84b62df2443cab5178a093c5c3445388a624d422989f108a612cc4fa84530c1a27cc22a84451f3d114e0f6888708a6236c46548e18b02164246dc4b511c20dbc1b4836311b5238625984b511d626941b088e091d712cc25a835d06ce23aa494c1ed11972a545be488788aa115c5f082f291030e941d38b7688a712cc25a839285af069400d84de84ab05ec49a81ed02f6095416b833f07ab2e641d48b7a85af12cc4408611110d09560bd84b3124a184449441ed88aa12cc22b84b506a60b5c0f6817b056e0b0c49a8be105e60954465836106c6234a12ac4b308ae12d4222839115f6057405c812483db07b41a984b3096a09540f68b0d048609441248b0b164e41c458342d783da0f54548835305ad0f561a9817b058a253c49a844508aa184c2f2895285af2c3425984b5049e09561c88b1683db0f540f681f9045205bc1a98099047609542298a2c84ab019c145905b0cc6192c22b84b5088a2d4c12a82d720e62bc21eac1ed051607e4114905b0cc6186c1a983d5096612d41c88b7d1fe2098c5c385550aea41c42858bab1661098e131825f1536415c59843d5851607e4114905b0cca19ec1a984b3096a0e44135836d04b62f142c59071011e2cfc1258aa884b7094c1268aa920ae2cfa0f6c22902de0d4c04c825b0aba299411d83d503da020404184b3096a0e4472d858b1552094455a43d587aa2f8452982510b1629821eac4b3096a023c5188391049e294a0f6c229013205bc12d855d06a600cc14581f920b619ac31c823b14ca0f5404f83f914e212d425983530722093c0f68bbc94e3023c55581eda07607b21eac28b20b6199433d84b3096a02ec1c8858b04d60db45548253178907b6259800d03da0f5426585750afd23ce1bb837911e5299e02d85190349096e12d8a65948a29760628af085af0a2c16382b916ee2e245b9832d05ae160413a425b845205bc1a9809908a628b411d825b17ba12cc25a839120e22f041248b4884b712cc25a825104b528b625984b5045628b45b5825107222d7a516c4b3096a0e447128b5f04922cb2229c22908a6090c04c816f03ce08ec12384b3178a09047128b3e88a70d4c5f0425b87222f0212acbe116f908a62298a7308a628b41a984b50452) (ReplayFast.packedGroup 6 0x346a776c26d1dd93e360b6816905f13e2e09580d11d9d3abe7148eae9e3303dc1be8f188a03140427f842a9e7303dc1be8e4d032a3ce27c0c04501d13de67688f349eeb0e343024f738156402a7a9c38707693d0e2ae8a77041a08646ca4f0b9ebe0cd275cc05900493ab67a1813a9d4703cc07b88409d0322fc45783c5116937ce4e48df3139539e60f281dd01f63faa03dc07b01c2047a73bc4a7013604ea71cc09f1c721582218c59b08611ffe13682d0897b09e425e81788ffb1ffc0bd87fc9cd30f741f343e987d21c0a72dc347114d393e7d886b09c4b10b47348edc9c47195436e446188c2163c09580d7068e3a82709c31d0626245220ec3c508c2128c20e4df5889e180a6f9c3c513a12f862e5860297bb1bbc32c4b0787e22c1a5ebc36f06ce26da5e2c2d309fe2aa25e0cb7909352ef6266856903ee08ea5dcc06b022d2ed60238b5c976337cc1568d648b9f135c26e85cf16452e9e0ee8e4303c92e86185897a8b8f0bdc17785c7050d0f4e1e983d10c86010c27d81e48c5715e4301448b8c56122a5cdc04b031d2e660b18165066d2d7e0258b5e971303341434b878342068c030851a812b02540fb4b839b860a5c6df4b7f8a06063a5bec44908960bca5bdc44b08920bd4589819896ef0e1c74c4b7385ce0a22190c321106e0c5c40e410185de0bdc080828696df172c3044b6b888a126a5b1c54f03e12d7e281819096bb141c0c749d787060ddc4eb432186320c844884b5984ca34420ccc19900492d4e1bb88f2969b0e1c1d745a78a0e169a5a4c16705952d160f48334967f3de42004b3b86c203cc4798e131d012cde29985391dc92cc66ac8adf1b3d2cb60bd81dc964f07cc266819096470efc208845a8147028c0528024963f1334269853e962f110c2288122962b11247d24b1382da05a417a4b0d889e104c14382f4961707fc8184b078816128c37747758eee1dd4012407381ca3e62038c071000201ca581c0fd1f292bfe16982cb0b0a0a2257ec7970f32009220fc4a3083d0b5e0b482d695f707147f4468b84de1a2a57cc12f2011209e07a882695ef117c7564af188be3d4a552c46f15492bbe1a983ae95d70a4c7274ae7893a3e2a572c2ab20a52b7e0fd8ff895ab3fcc2fb8ff095a311bc7ba4acd89423eaa548c4b315210cc62828330959303e481a4ac580c24112560c08b1be905d60828f8082bf057c0ba43cf806a0f3a55cc0d508d2127421086df1c523d3255ac45d093a3e32557c2c91fed2aae2e485c51dca3b04303455387ba0ffa048c49b0122154a554c2d3059616142d24aa58b6a0c342ee4aa182aa03e40938eb51e152a6e1f88f72952b1f5430987f2952310441df84750b7e116a546cdef18ba0fe46f54a8b8c1a1ee2543c46908c61f9a542c353076d2a0e2df90549503378466b828f197129fe29e81e294fb40f411c4a59894a296253dc4b308220efc535c5cb14d51fde6e787d7993209146d647d18fa2184c30887f68fa31f4430687d694ef313462f8201187529d609780ee94e704b43964a7188e210b2536c47508220efc2e18a6b81fa116a534c0f91d7929961a1812d0271298672886db1e25297606a80d10ef903be077814094b3035c0958ea291c30d1c4704a5381aa3332527c10505ed28f60bd81e491c3035c2528e8e885311d479e433188520f62197c33109120cba29ac5351f251cb6231872c91b7144c2a884de8d57023c7f14455818a0792170c0490a020f62101c1ed0736258c17086ab08aa2dec5868203043a2d4c0fa8b8288ab07b41cd896305c21aac22a8b1503fa085c58581f5164511560f6839b12c60b84355820f03f628f40fa8b5c85c3293c52982e111c2236a170c2c908aa11141704a5383da0e6c4b18af115f2294c0fe821715de07d457f4a4f83da0e6c4b18a4f031a011c025804111b6294e5788af9042a29a2527c455088a141c1704a3983de07c40068a38869f0d3c4aa4a4b8ab6137a522ce7904f1290626981f2947b2ed45bd821316291f1e02387c6947313340c64a2d811607ba4e3c4fd008e06324d2c1dd1215252628a81a28e4b160413c46ab8d5629cc53d820f14d51aae3558b0d042a2c52355c21104362dea33fc5eb0cd9115e4ba861112f10e6e392839b0cfe25241cb845508ae12d4222815d11c21aaa4a4c4b31103253c30889548d572204092467f87360e5c25a86ab02ba19fc0f68457088a0b0c46581248d570e5c22a84450bd21aaa479c12f1e99238625a807d02b90fee23583fa919713f446548db88ae12d422290729197076c45bc041031909560ec82548e671ccc3354881858e0b82399c63100d91c9657883a915ed1a6630688b687ab3ff44ec439b91020f521b6c2e705a10b862f286aa84ab145402d81a683db07b425984b504aa0d4c1c8836d08aa115c33f839b056e0bca12ac25505c207b40d586990736094412482430e4a2cdc5a68b2d039e41ac5a2472584a20d4482c46999fbe095617081ed04aa1a64465470d9d72394234cc1ab04a6091434c90710a322d640d281cd00b6290234cc1ab174e1c340e689c684ab07b4170869908ae115417a82bd0e4a0afc4a4825508aa12cc22285e50e6604dc469c8c71192183446147338e662cdc53b81b7017e292a399c1b5039a29b405f8a3c8e4b2b440da8ac08e1b2f5c0e78ba685c30b845f082e106da)) (q (ReplayFast.packedGroup 6 0x438c0238cfb042e34048728d0d09d6106c87786c70c6633fc087861700e233f41f282b71a0e13f47e050ef805607e48758cdf0aba346c871804719f6085c68090e51a1a13ac73083e51a0e13f40c88cff05160adc087873719f943b62ae8d1b0182438a875c213040e33ea392c0c90e4943a60218fb890af0fe420d8856a1cf176467f4c21a1ce30840fd8c1ea1cf08440ff8cdea1cb0b147fa4d1b9a3608641068cfa9a3734240ff8d1aa1c7308c61282011841384603e8e10968b0cf45a250e182ea126473f460b82ea126430550df80fa031a86ec3dd0809436e24a8f968bc316fc2f04b2f96ea2dc416c8b2ea1b30d2413383aaa1af0de43824fe9894a3fa286ac56f0bf1434e7148fb6a1a311d478d4af78bc63d042908af6a19f0e0c0a150cd80fa049206ac0d51d9d432e1bc856f0bde17e27b5c12b1ed52e6e2838b9aa04f05b40b482ee8963197436c865b09620f740559027080d2bde58a8f91019e019c57b4a6b896629aa6a5cd4b19c135ae1068d489a9733ec1028c228ddb170c74346558caa1bb266bd087205e180a377ce6508ca127c3774adf99ae3fec56f8d9699af354c6b582011a952ec623180f30256035c8428ecf054a296238fccd70e3e2ec2864c3c507dd431e82a84f908513abe21b8eaf0c993cee2528f3aa18b15ec6b74f35805613941f2841b079a3cd429550c38b860bca860ce9b1ede00fc07650bf899614542d685e69b0f06546c34fe187ba3f8285ec37716a63d7c38240598712055c07c8ac900b205427b8c5c301fa3d0482a8fa105ee0bcc29881a5002e38da382c12d068a2d12377c7051dc110e632c865d0dde1b6421c84069e2b38247ee88269bcf08f4161823a80c7018c0d24d6f9d3a17c47cb411581ea0c3408a4d5f81a20c4478a465f85f6197c7b84d5d88a2110c09243e988ca0f741f48ee099e713dc2f14cd39f521bfa667c5bf0c11291625d84c3148a05e263ac241048e09146798d3120ba31d2658c5151c7d292e20884130926125452542b1856232b469e82ab1a550ac61588cab054a32c2158c2a3056234ca35ec4fb07b1164e20d8e610d7a164a25ec6770cce1a0c25e4cb38a8a07aa312c625034e018422d4c71832a31c254aca950fdd0ace0958f38852b32cc1598ccf055e0a546694cb39966357c6b7829f1ab9357e14b82b11abd32ce6598cb7053232e2667c2b3199e0a7466e42b385660ab414d8de6a05340a443550bb8192036a85cc58104ed42de27982b3006e05da85ac4e902ed412616c9048a16706bc0bb50b18932054a373c3050dcd2a8607c8127154202ec098814a967f02ac1b5814320822cfa857c22f138d1cde064841b0b02036c39b859481b3032406c50ad82b60ed23bdc16702d207723bbc77b0eee0dcc3b650ab894e281209fc12b08ce128409f50a988ce12847c48acc9a5f07940ef805b035133a66978ce8a093186c3258bab098209da1e5c4e707ca01c482483ca96ff2dfc11e81889dd3055c07c85bf1dd101667748449024e048c02c803f0119429e02090a589fa063a851c08f03dd42867cc807d1c8e077284fc415081e03b284ec60d132d426e5cf85d717b142660ab90968b0b16141415097870a0ed20a3c12f01ee0dcc0a34b9b85922e6a84ac053208b00a4037503f811e07da21ed03f20890fb621b843d07d910be239842ea12703dc53a509184de0bf46bf508f85fa06541378d7e87630e141d84fc9870e172c2388fc8964f00540d244d9856e088c26c8287003a2c9a846c031026e0272845c3f90106027a6b1c05b03aa01fa6a8cd511ac606e46a14ce999c233940e78ce8996b32d414f8d64a07f422c81f820f0422319a81fd08b18ae086c81f508b843a087c1098c4ea08b422c8228c29044240fa822c2172089422e6ac8c2f042a35aa697d08b038a0704697508b9a32072468850898a363ed2843c55703e1421606887309f5312b424f8fa89e33103c20985ac9df316d41858f1887fb10e41fe86ee8913172c0fb85570c0505160a28143087a10fc2438489080e3be42fc44d9801e003411181f309b20a1a841c02909c60fe41f283caa1030a04141801709aa06a266bccd519ae0abc65a5033825a40ca78dcf1b02622a8283fc5bf1f4141f60698ecea0f7056c5814fd99fb20b3a83cc4f911b541de08382f2a0eb034c398507381fa170c5894ffd85f60eaa7f2c9ed0c22288272fc01503ed10ce32e8ffd0db210cc202455988ba3f9220fc45f083d02562ac80949cbb0b9c72e8e5f03ed407e2dc901e87df117c1f74e3188c638c27bfc5cb1efd3a0e2318e82a0d70afc2c285aca0d30f7423c50618a6e179a201c0ab0805417e4f0861113fd416618882ff134d415e4f990538c2228a2822c21918550a1620a841305091ca618487288e9301ac3a450358a6e178a23ec46708f93f667ec82caa063134426e85aa969305b45a44f878dae38a424484851f0d40a6306886c9e6b1afc38b447d86323cd223cc65d1c521b6437f84790801100e30186050ada0d6c7fe814308fa121c77087050805406e24f8ee0a017268c804c5cb070e18227fec65d1c521b6437f90289ff30f740978fe09fef0df40958f709fe70ce45664ff19dc63b027c8c4491f213fa606984209fc70d1473b4aab955618127d8c02d09de05da7d5c04b01d93e9605180c6866301341984f93843e) (ReplayFast.packedGroup 6 0x5641db472985fa1ca24bac07d12e707747f581e490530c14183882892db06bc6e3496b81ea09bc75d496581ca0fda4b0c5c31f3d25761c58b6e92af05a40b381de91ab129478b489399fa0e9439b482b958a1ffe39a90888f5f0c3c78f47ad82561cb2394cd5b035a36fa36ec12b159a3a2c0a046a38b7217bc7a286a30bf119860ec824e88af03f473382f4876303f42298126828f051c22b896307623f5c4bc896512da056c1da835b12d61ebc3d68475154223542b780ab1cca1b7433081448b07170429885e88763051c4ba882b08ae258c7eb8f7112f2255c1d8895d0b0623543ff87291efa0edc2c685a111260ce44b98a7312c11ca61bf80f512160c24394868f1e060edc19c8961112617bc0968d1118ea0cd23ffc15912c5160e1d8895d0b7203d43d689630702160c1db84ab0b42178c7be88930a6e242c7028f3106123bb22c1c3810672224c4b084a10256381439b87310bde19644b980cf1e0611c42d083f706663df471a87fe876311a44b185c31d0e25944b984ab07623aac46a85831f953aae033806b12163df429e8f5d076d0ec62e18e870956258c1c2810507623aac7a94fcb81e6044c3228e2912de25827e0ced102253dc60a3897510563f5c7b8890b12ca01ac18a88930942034408886490e0612da7cac0f50e513dc641584691efa14f42c688931ee225742e185e908e225cc81989609ee33bac6784f5392c6170c1c28e851ea53d8e1c283ae9e0f0bfc8164efb9a423bec69545cd89aa1734753c28705e525de0ac83b48a570dec842442f82b60eda15ac58f06020ad20a3c975085e051c4b1852b12ee1eb43d790c50bc525de4ba842f028e258c29587ad0f5e43144ba842f028e258c29585bf20aa20ac2c68ae70b07034c4494147872e105c753895d028e3c1c41584ab0b0623541c4900712c23cf41b88977061a34b22c1c4171d4e160c4ae4f07882e3a9c4ae87ad0f5e016446a85838b062582753c38714eb0e5c1da90ad0955051e4ae84171e0e16343d687af12c2051c2cf89770b06235402c882b11260c34753458381ee0dcc53a414792c2257420b849d1e0e11747b189770b4a16d42c185c50daa180c4b688d50ada02ac07b8147096225927b1c9610f5a1ebc7b6873f07123e544154f0792ae16a42df896112ca3d8c4ae858506e23c1c2d685830daa3e5c4b688d50ada03dc7fc4f0792c209bc2df8397218e20ac2558f069ec70e5c1c38f711ea712ac1da442f8f5e1eb44b98f6312c63d4c727842f0b460d645a6442f9ea63d8c4b183871faa3d8c4b18f53070e172c4b986050932123c4b0897511261284217882b102e3e5639088d49ea73d8c4b1897512e625747a988d51f2a1eb43d7805910563a244bb830d071225841b881591a593d8e4b987ad0f5e14ac2df84711ec53e564ab895d112612843d687af00b220ac7b2c4691fde33c27a9c97312ba3d4c23987ad0f5e3d94449897512ee3dfe2338e4c9ea725844ba882b11263cd63868f849e0f0bfc6904e4d894204ac7cd8e4c9d870c14759c0f51d273d247688ef69cc3056c7ca4e4f870e2dbc2b98f7e9c97006c01181091645391623885e89c0736140e28d769aff0b540ca82fd04de33fc6bf4d1f886e3b8268dc15b1ea534662df8ccf1f961812687c5bf1ade4152686c3ab1d26382a683cd791a0b323412b8d9699ff12cc1a890db170d33f6095846320f933c6234882699bf3c1c16f4ca59d2e3e12159c5b5056531ce1a182f097df393c1d546578cae050a40bc15902e91cde25290748b13162437dc35d1d851b1e76886e68d7f04ac76746b387563acc7e745939e761934327868d0d421acc16f832f04820eaa295c9750c2625da21ac4351e1114a62ce85971d81149602983e500de403c29642e9852642e20c4d0eb0312080467082e9031208043218d1685d3062410090eb05d233821e6c6fb0d850ba61748189040234641e6859303120834100855d21c607e427e8e47005e13b40238fc121ca0a2c15b8d11194e347c687810f0e6d0f36174818904020f345f781f9119634621e6d0eb0312080467042e985d20f940c4820d0402308c0608bee85d3164c0c4820d040243ac0fc82e919c2308c0238e4521ca0a2c1618d1f194e34442ec852485d3062487582e9005e08341008ce117de0754363825719e10ba62c98189041a080487581f9079a13042878ce1184633c402381d521ca34445f78d1f0d7e0a2c15582931f82329c68784cf019a380c17480ed01ce11cc09343cd8356164c2768189041a080487581f90a52338461186c7008e2fbc8728d111a3e176479a852b194e1c5c16183cc8a53062412b85290e3a18c40d58189040243ac6708cf103aa24a45f74529835614a2363cc23016631ca294c4ed0a51164e0c482010416344a292c03909da18cc2c986c509821c7429246bf8bb213b40e985911c9614b2319c0391cc114260649048879b1afc1e64189a1da2fb48758cdf0aba07e468d8cfb21c6085c0238d010a1242bc71a81891a0e341416183e503a2329467f811f021e205a284c1f921d6337c2ae8d1b21c6011c67d82171a02439468684eb21da2fb40d586331c8e0b0c27e85091a0e34141f283cd0d8a1c74873852c879b00bc1f283cd082e03b400e8e7a8c6743ac66f90ed17da329431986431a0918ce01581ab03f243ac66f855d1a36)))) (q (q (ReplayFast.packedGroup 6 0xefc2e784730072069c0ad87ef077e008c26e82890026006c30687dc8037006c26b81a902b60a6c7cc8975058610ba14dc4d709a214fc30687c50f52065418585231b09004e009802309a203b48188f99031e0a6c54543bf9a360efc1c490ac877f056c26e802305120efc3e183c90f1609bc1808d20879312842338fe6877f056c26b84d100362a141db81a9214214fc00984d1031a33a43d343bd87120ed216ec38915910a761f883dd0dfe1c2c36b86b91cca100412983aa834f00e454a40b1871639fc08290b080730b743fd81a70072004c011801f00360ef405887570f021df414e877501ea0fd4538876d0eee03ba14ec1a7016200e43ab87811aca33f4390876c816300e40d383bd09ba008c14e80b1050e0fca058c1a70fca00e41de829d070e33f40968013004603a46b2801f003602c41d7833906a629d41df83ef06ee1e541e48790885b1b6c72843ef89b6007c0fb83ef0f22034c0f48cc487df1cdc39087e6877f136c00f81f70eb20ddc05581e9190d0ef60098023077a3a24073429d825a00e40d38d650026008c07483bf053a1d8c1fa875d0eb203dc1b980ee853b00e40d38d650026008c07483bf053a034c1fa870d0f790a7601c8013004603a426e8289053a32a40d3815909b6004c01c802301d2007c00d8cc703ee02c4660824518dd0a763f58039034e359414e8013004603a41df8a8709b6007c21681f708ae1ec41b880f507de1b743c5838902b232ba1f7c32b07dd115e01184dd051204b422b832b07de1f0a22bc01309a23a842c682d10bc60b3c1a9853d031910b626b801b03510efe3b387e701a60efc3df84db003e135c00d81f703520dc41f7832b0e621e541fac38912ed0fbe65d82d919850efe01184dd0512136c00f84d700360fba14ec039034e004c26e802305160a1c07383bd07e60fd452e829d077e1efa1fac28b00461374143801301ce0ef41f984db003e135c00d875d0ec61d5c13780d707df07dc0d48cc71982090465e429d834e0a2c01184dd050e00e400980e7077a0fcc52e829d07dd0fce2df84dd09a20e1c6ad82f287df008c26e828b050e004c00f801b0eea0efe17f826f19990ef62df84b3077a11c4216848f0c0a1b541c38e4a853b3594530429b85363784149829d19690b761df82dd0fa90f260698e951f9d0ee621f85f885bb17dc26b84db0aea007c0fb87e50ade0de400d82dd01620f241dc83ef194232241d68c9f191e0cac1208c9305ce320a1f7c0ab0f310f2626d801f03ee135c00d81a9072a32846c882571b750ee62b784db003e07dc63c90211a390b762b7837902b20b741c28d3e85bb05642b784dd0046135c00d828903521f0c6988d2705b233e2138cc3f1aaa35340ff8c2c834f0efc3ea4039877e1f5401c8eab02b6135c1d887c280af3e6c7db4039877e1f540ad83b50fde0efc3ea815b077a00e402b8eab034e2a043f541a7802613440c781a70f721dcc3d98ee908ca39343c541a7876e0ce416a84d70036069c01184dd051209bc13887a90e524242138c26f06b6008c26e82d5051211d47748a9101e209c416e8d7f0ee10b7636e8ce3054e3482138c02309ba0b541448d7f0f11015e3ed83bf0faa015c16a815b09ae006c1db83391d56069c2dc87e507ba17bc2fb835b0fca136c00f84d703ee15d42b790cb0e9e1d4c78186d9066a1014054824504ae31f201cc03900af04b43c240398fde0d6c1df87d50072015c033841702b6004c011827101da1f6c1db82c715ee1f82138c45d0816056c3f28ebd162a03c482a80ef0a42115c534405782b611d47c7812701e203bc0098023003e006c57e4039877e1f5401c87fb082e004c011815b023e03b421482c7076d00e63f283bf0faa0b543f78d6502b6007c26b801b00fa069c01c87a10fba3ba43c780b1015631c201cc41700ae056c1db80670a420d6c009802318a200e436480f10d422a4475e878701da0d4c0a387a30e09015e0ad8013004641542f183b7162a0b1c076403987ba0b5426b801b00fa069c033845d0816056c1dc8c510d9e1b2436586d10b621b5c2978f410b1a0edc2ac83ef067200e41e48057090a17b42a9856d1f2e1e8a02bc6a10b7616dc25686f117320cd419983f307ea09c416d82dd0dea35dc122805688af16e436743b188ea170c74d83b108ae3bca755c4751f4211647304d659aca1fba534c15b14d21e3a6b2c4a10f0929c6097812d0ed90efe1df87ee8f4717bc3fd43bf9aca1e646b287a306c204bc3088a71077e1fea538c0ef01e22a443fd43bf952203c41df841108ea29ac2df8361072e0ef47ba87eb091e29c43c280cf067e1b723d1c7a30ed5359630887fb0f461dac591c0f915211e8e3f78d650f461e14078861116463d246afc64f0e023f3a591c4b50ff616fc59184710fd51e8e3c287a30fde11a430884a10ff6357c3f585bf1d0e1eda3d1c785067e04b43968f491d261634327831b0e02178c29e8fcf0f4535963cc8ecd1c521bfc3f7846920361f82540c5a112cb11cc4b2429b9bc22a04148829b1ac938160ed90a69ab716b46be4cfd82b2425a248c4950922116a628c4651e4930fe61f8211040a366261fcc5103f630fa63ac54f209d2a662508a60944b2a6482b8a2495332a644fa47398ad21ce25f8c50720d52fb65f68bf106562fca562c0e51e191076802841c92f3) (q (ReplayFast.packedGroup 6 0x2d6c107816f017e08dc0a3403796ca2d440e0800516b6083c0b7840f00ce07944858037046e0f941708b6080df0f944ef400595da030c002404d87ca3e9c5b04037805a010c0e081710cd618c40138b2b15f624a45b4905d152d00165a881c1006e010c0138b2b081e29bc019821102e2198c335864b0c6201340d88a3f00de00145b0800789f60f42002c033008605c433586310d8a18e433486410cc6192c01b8007021e01b40018005013e0f1406d4007867228ac2048ac3013a0b1c15c8b6d16aa001c1e7857d16cd001e1f083e308320f1404f8003000e021403690b90272043416d865480df4254038806f152e043c0028ac3058e0ae45b68b5521720b5472141b18a2a2d44537821102d205bc209841103b2242c39c823a809b29bc019804316a2070410881710cd21a6c5b282c116ca2d440e0803702de103c20a844f0886042c0628a3f03ca043c56182c701d22db42f3804d0bb22d840bbc3e51275011601280b9012d00de02180271656103c2278443008a2b0c0de8a3f006e2d440e0817716ca06c45b685e70bb2262c069889883632bb45a8816f037a28fc3c38b67042602fc3c3808882ef103c0ec890f01a621d201bc1bd147e011456180370086009c5958413081e2d440e0833103b2410c12a890f16c20b5427a841b02ee2db433484f90d3606c42d54331808a2d440e08ac3006e010c5b290b50cd21a6c5a88b650583176c1d4832885532d94227844316da179c2ec8912837b01145618043081e11442218067038e043c0928813106a06f45b6841b07a62d82024c0491d1906f602180451586043c0e380370f0e2d9c7d8866b0c6206f453780b7110e2a5a0dec78716ce05bc04c821f011308ec0a340458086103c075810b08a2110c20a80ed007e049c51f81c7009a2d8427a804514de00cc0bb866b0c621d7435e404385160a9c154828f15862db45aa804316ca07240228a6f082a39541608b61011228fa022c045213d02263c38b6700862d941f2821f0379010e27c8f18804f064c013828b0dea0222013c1af081e009c3358631008613d427784f309d22d845b38b6d16ca0b848218a6f147e00cc02a806d021e0cc45614043808629bc05b8a9704962d42021c21b00850b062078415007e0b04076461f81d2046e08d8aec864f00fc84f421b818a2bb20d8c5d1064d010e013804316c200ec33586310cd2187c0d78193081e28fc02a81b100da2b0c085821b01d60b1c15c8b6d16aa1604361421b813205bc5ad821b046e269204ec09d01061af605e8a96808719ac31886bd14de010c33686af035e103c3d88a3f20862d947d1850f1cfa2db23d8c033035e103c20a8055036201b4561810b01d1010e021804d147e2b0c02a81b08d7b19b435781af081e01243d886bd16c91ec620780490a1e149c2ec8fa316d9009e01381af081e13d42778b6116ce0b84537905b04222d42013d0b3004e00b401b8a3f15860a163d88aec81130a2c147828516a900f601e8411082a022475c47b1881e105408d80e88f53103c20a8f808f472b5c0878a508f432b4c0878a4c8f3728ec0878abe8f2b2b1c0878a428e67110c5b541b1836200b4153810f0e6642ca3c8c1fd18cd08363c8820d186e082c627420d844208346cb479198ae367c1048dd28f1f3d0c53b81ff1b511e2e3c58211043207fc6a7478b8f1630bc0fd8c448f1708041098c268f13084410c8b208f0f13fc78c4781a136176c5d4477d8ba228943b9860d13e1117e22f8f008eef27cc3b9ca250c22183c511471f8e3e1dcc5728cb7055233723bac9e1078a27b23b9c71f15ca0a841528cb88ee30e345f08390837b0fe40de476d85ce42023b3c0cd01d11d8e6108d4a887712945d843fd88760ff21e5c02f079506f601d81bc8ebb00a4443411588de0452351c3750d451d660ad90de8e4b172c66b46f5882a1bd214fc29f0e491d5e2318fe88c6713c431947538082358a39ac4a121551ca611987c68e1b38fc269904e8deb114458640619fbe06a403087348d9f170428a90548d9739142d640578942015a364c0f70db916be0f4826519f513ae27585d70b5d10f621e81bf847e051a0dec4f51f76057a0dcc2130432307a0d9c1b303722fe40e781cd17fd06e60d98bfb1aee07446c241b3836606f40db81b9181906f60d98c05037e371a0d9c1b5037a06ec60441ad836606b46a881b5037a355a0d9c1b31c0607040e48d7a8367350c6a081cf1a8d06b60d681b312d904ce85181ef0266053a2e3c1050b8d173e2e78cf9048e33ba2e7c24d0482342a2ddc2d912f916de19c83b68b6333d4689824d1a75156603e8e6e89bb11d40ab8f8e89b703b401280fb0e81134607f82811a4910d61a1826f06e604bc07b82ff210a1afc23d843488f335fc4a744578c9a3cec1a189d4880302ac1b5814287e716d407a86ea87df04ac0a143c981a23fcc7b54145815615bc1c184330289004e00987ca877f11647d0429b86b63eda144c0ab219d069e3ea86110ff500e6079812b1fa5004e01c80130fe5006e2508f1680271fbc00981a70f0a1dac2508f47094204b437f87011c52193c789860d0f6e1fec00d833906a6051c73b87e080372d343e18f850f32056476240138f0a1fbc0d380390fca0efc009812d08ce18343cd87dd07ba0ddc05584790285004e0d38cfd034e03e425a80390fde) (ReplayFast.packedGroup 6 0xa44284407188261054143404596a20734000800516120a2c15b850916a900ae0028b0909fa28fc5a881cd0002011c11790af0322391c0eb828b056e2b0c5958b550056043c28480550c5a01b2000cb51000a2c240b38b5b010a0a2c022800105920af45b68b5516ae16041d18071046605ec0c38b67021a046c51f80d9039a2d9428a8a4b06a20b54275411b808a00145848001008e0a12038c0051612021400082c916da2d5c2eb811b00e206c45ad8147068a231a08dc071000a2c24042800105922db4022840f02360b845b084f107760af45aa858102ca0a2c0b384130822113c22185d10bce14d42c881d7008615043978b2b16d21444264411b96b62d445b38217028d01c60028b09010a00045ab82c9008a2d6c5a8872900e22d9c10b811a83630014584808500020af45aa8b57089e11440d881d71cb22cac16c89a2836306ac5ad8b51000a2c24042800116ae0e8c1648b6d057a2d542c08045008e0a2c207841516ca13942ec85910bd61a7c738403d85b22562000c001008a02145ad8b51000a2c2401e8b67042e2d5c1d1896302f62d440028b0902ce104420a8935036a07345958a3f00b6028a06cca3f16a2074401d893c807b01140028b090e5200040428b5b16a2113c2288b57074600f415f8b5501b2075459582f505b2269a06ccac300022d6c5a88b57074611442218a3f024a043c428403d96b62d445ab83a3008a103c1708b61000a2c243948001158611442218b6d01b2106c4258125008a2d440028b0902ce00f2000cac3000a2c240428001057e2db406c81b116c2106c207886502b62c5a0d8c005161205de20783d681b303645ab417387ae2d8206ccaed008a043c05f8a3e80032b0c0b9800116ae01145a880051612059c0878a3f007b00f40ea8177152d00060b981ab03622b0c5aa80c916ae0e5c042828b037a2cac16c83230d2a1a5c30d864b0c7e09dc06c84c1000205820dec173035606c45aa8ac316ae02141458b51000a2c240ea81d7147e2d9401580d90c461a7416041b182e60014584808502f62b0c5ad8b5516ae01142288443028e0d140d882d9165607540eb8a3f024a2d94087803b108906c60028b09010a05ec0d58b57072e0a2c5ad8b5104e6192c34a83251c3e176c0878b65119628fa0b9cac316ae02145a88413081e113c22884431fb217a40868661147e04940e6906e821b2d545ab8b51089e114459582f5036a418a06dc0d3109101160868005161201145a88b5b14de08540b3841308222d5c08d823d02e606c40da80da83630114207817320862d845ab810d14de02145ad80051612113c22881bd158604dc43f841b16da0afc0d88b54837b0014584804500820a120d8c66116560bd412d4173800a2c240228041081e105430f8b5116ae2d940e7810d14de2d6c2278443158604dc2f485db1105046e5a880051612232c48581cf16c904360228b5116b629bc10a8085000a2c24227844302f607540ed8b5716ca0434561813702360afc5b685e70bb2224208dcb2b16ae113c2288b5505ea0b64444410d96ca2cac5ab80051612113c228844305920af45b685e716aa0bd42ec82d912b501165a88b5b14de085404280051612011404ec17b028d01165378a3f16a201145ad8215010a0014584840f082a02740c2810d15da056c074410d947e2d445ab81cd16b629bc10a8085000a2c2422884431586049409b810f0ff902765a8890b039a2d5a022cb5116b629bc10a8085000a2c24022818512c60e8c5ab4045881e105404e80e9013a2d445ad8a6f042a02140028b0902ce125c2498411082a2b0c09b8b570746258c402817b021e21ec51f8aed036a2cac02d8044813b2d6c537809d158604dc5a88215010a00145848167082610445ab83a312c608f40bd887b039e06d45b280db9656145439c409d94de046c0028b09010a2d445ad821516ae0e8c4b1817b147e073449a4085882610541438085013a2d5c5378b5516b60014584844f08a20a3417a80db147e01040ea8b7e813b2d545ad80051612113c228804702e62d5c17a828d0362075c8524085882610541438b5516b602142098415050e2d540868a6f16ae05cc51f80051612011c5a881cd037a429404e41bd82e6001458481b103ae16ec59541b1947e2d9401d898282e72d445ad80051612011c0b38e05007a2a5c0428b5702e607540bbc24b165505ce5a88b65039e00145848b5d055104362098415050e2d545ad8005161202640868a3f00822dfc0ea8b2b16ae0b641468b5b064e2b0c09b8894821b104c20a828716aa2d6c04280db80ce2d6c0028b0908a2110c5ab80db1586049409b810f1001036e20784151f5502765b280051612013c5b083e5121902161468b5680e30014584804b16da28fc22784431c6a06345b08b5709fa2d942f385d903a605da026c0c10475010e289809c8077103c026403788360fe44b340278efa1dda002cb5702de009c5958169008600145ad8b51041e070401b8515007619a434d8085152e094c5b48071013b104c20884f71f79021628a8b5b16a20e8c2078e431c7e0b540ec8323147e042c0878ac315da1ea411b84aa80772d440e0800516b6083c021817102e600ec2778b66806f2d440028b5b041e05bc01b80718472051a01bc03715d900ee207803b00662d841708a6e806f00dc51f8b51000a))) (q (q (ReplayFast.packedGroup 6 0x41741228a8e80a3010c04440058236091c00281bc80130754229400582ce0214196826d03fe021c0f381630132125c2498411082a09140cb82d5000a0b140f5809715122acc55b8031019214641748685001206040cc40099512114422181a508a601440928a2f00120734087875a83d709b4227845105e612540f58b01075a05243b841eb83fe027482e400582ce104c208840f059e2edc55185070a32417426f81ab03ae07542a48baf149a1e845d9800507ae2eb20cbc1eb032e2edc7ce8aa283d72a9c7ce8bc2832f07ac7ce8197160107ae559809d06a106f6042832d04da113c22882f50482091459c81b1967a2a4c5748197875a398a08dc11b162205a40ff84130822103c1238245159e2e5c5d28a9f058a146482e8ba9030605ec0ea84df1aba29242a4803d07ae2e7206cc4951be9021604280d90237090459a40d9810a07fc043828b01b22b3c58880310192291425e81ea81b30214567816f010a09b40ff80870062032406c824703622e9206cc0c9006207fc043816305160a7c13c8273098e130c0f58677032e03640bd8181172e43945d440d985aa01440d0408584da07fc04381630516021406c8663009e046c01880c903620a7c13c8273098e130c16a82d903d619dc0cb80511d6e01120d8c1630d0e1a1433c8cb303d6150426282410c4201440b98b39160a2d1c118814682e7104c20881690a32069426f818305a213fc590411b851607fc043808501b2198c027841308222b4c55e8167058a046c3428679196607ac56e85410482140c55f851909bd046e571858105162bac13a8abf05aa3e741228a8881b319d432581eb048a130c120827504f20b540648a891f3a2afa042c24703fe021c1458ae1176e03240428b25009e198c33a864b03d6130c13c408583fe021c209841102ce0b145f1829f0d121a143578679196607ac5ed8541097612fc120850309be2d2c28a8bd500d3073c2ec8526809f00cc0e08170808b2ce45a782c5160900ae27e8001089e1144022802b009e075c0bd80691c8e396415e8b7916e22cbc104832b12b101a65ba840f089e1144221812501b22b1c3ca82b708362cbc17a883c809f00ac0228001010e13f40b1804f03f20634025844308a20494278803507760a2c2078a4316ea0364563810f056e106c40d8b710192185c85d86330c7a01a430a404f8056011400084fd010a013c0c6804b08861144092840f16ea2b1c3ca8e32809f059c02184f10776021c0b18413082208c45bc8b850a8e036415e8b710656160402781ea81b32dd45bc840f08a2110c0928ac70f2a106c09b8806810b0114015840f08a2110c0428125158e2dd45c0879510ad0216022802b010a02646f3408589fa1144221818d0096049401b8ac7007b103c20d882512ce043c1fc8ba2806f103c52d8037146500ae02284fd0002103c0ff803d010a036452d83f9005606344b3804b083628ca015ca5b07f2026401a823d1bce0adc1a98a330056291a06cc099000207fc278840f08a2110c06c823d1bce0adc1a98125023607340b98add0836043c40d417383fe00d404383f90a8a38e208dc03517462b3c5c583f90057106c01540d9881e0634485804b039a2b3c01b8ba2810b00040bd807183fe051a01ec00103fe01140b3840f08a2110c021807103ae05ec042803d019e106c092882504821e6a01ec1d7000200f41618ae104b22afa01ec00103fe091c0bd81d70002113c2288ae1176e2d2c72c82bd17260cac01e4085974a096459a407182ce010c00080d9008a00040b3804300e2021415e810d848e2b82042c04502ce010c000807103fe021408684f10776021c27e8167082610442278451048e2edc5c9832b0b02046c2a084df0a2a0bd45a582d9122d046e123816303d6091433b824115661c445a5850b1c7d04360b384fd082610440e681b5146628ec02585150e720632042c2c304622b3c51981cd121501c60ff858d081e114422180cf083604940388231104a242c06c81cd063612ac51a4071888611440678125081e0b3c0388137048621fc403808501b3091c5d24085881e07343d181b5061228ec173889e80e3110c2288125081e2e5c52687a1039a206a022c57d0089013e33b87110a161ce2022c0451196026411e404583b6232c20782c3056e08c41a9803b008a2e2c5c88acb16662dc41fc841b036a24fa022c44f08a200ec17a81db008a106c5678ac715ba0fe455f81b505b2246a022c1db006a103c022893f13c600ac1348ac6808b076c207844f08a20fe45c08ba300760bd45a381b505b2247201dc1db049d00ae278840f127e39244f1861704d22dd2000c21b00022d5a002c3f90795000651f8001000a2c24228844300e22b0c092810f00562d94022804f14de011c117803b21ca20bc1558b6c809f0014584840f07ae2d4451f804500562d940028b09000201c4561810f0886114409281cd16c20f2c1f283f9105e2d9c155878716d901160158b65147e0014584800100e22b0c087844308a20494207844f058a2db42f385d9010a218a015ca3f000a2c2400080711586043c2218451024a2d440e6840f005629bc02281d71036013c1628b6d010b106c0b9404f94de00040028b091de2013c1188b6116ce0fe440c4071881e105402582c301d90116595805500522d440e6810f00da18b4022807116aa) (ReplayFast.packedGroup 6 0x15f40bb80090086000c10a806d1466295452d813707f2014a036c2150afa05dc004806d032e04dc0a3817b110901b610a857d02ee00240218053026e2b8456e805b15b213b401b405b80521c9c31c824d013e2afc04181d70a2a38fc544405390fa05ec4464003976629345698bb7175a086401484ed07f200dc39187270d8218bc31c83cf013e028400180d300d9014608782d9104100f61158146801300240da8043049a2e92004c009000a000401e805104322d1c2a785030d01014601e840f07ae00240288b47007a05bc55f803100862d2c5a084ed07f200dc39187270d8218e47248045026e0282028c03d000a00041138146807b002458281c1166900de2a18e6a801306ac021800500020a2c20780510062002401e8cb10a2a013c3c480370382070c524904317461aec029866b15662f3431c908a80a7103c821828b09de1aec2a1866d0cde15841fc8b9c806f14540278789035632c42078b25151e014c3938b210a86016c58c9043006d016e02d808589da1582027c16b082610440274053810600c40b58413082218e436280531632016c724809f16521e2427f854f09bd016e1fc857d1641014e2078006807b002401e8085163900f60e081c5173d00de51b81cd1621002602d800900a60014000805b010206ac043803d149a296c5318223043238d401b8a54807b014c04380050002016c04080510356114422181cd172e088c71a8ba9024a2e8c5ce82190079021e1628a4d039a2e5a029c0050002016c02881ab0086014c0b58b27010e297c71f8253145d021e208841500822f2a029c081035607340e88087026e085401882bf17162e7c0b280c9196205dc54f8b9d0106014c72b83bb0e99021e2078177173a2e8c08683f9140502060b584130822153c28184de80b7145402d81cd03a22e7a038c41b178d016e28a805b14ae073c524405b800a00040208411082a05ac02d8025011e14540388aad039e2a7a038c515008601c41298bd480e3010c0e7825317490146028851515b6073c5674051851600140008051001228cc0e68ace80a306ac0b584130822103c08d8abd042207140e18adb146632c428a904315122b6404184f502f219ac31c809f032e013e2a78f368087010c0278ace80870014000906501020ce409b808702c6014400280010132010c11f8070808705ac02182d3012e146458281c51685058e10a80510236013c1458a9f1cae18dc333905b1621021e0278086811308540a34081809e0204043c24b153d020603881f900a2046c027800500020a2c2078b9704562c4454f8b351746020c28c86bb0b1619ac00a8639034a027c1fc83d317390146002800102d615540278413082240bc0c384df0a322cd41258a9f017a2bd2027c0050002013c0fc902e809f013c002800100a2088c0a34051809e0014000855502d6104c20880510a32137c0c3902e80a3013c00280010aaa05ac20984110102137c0c1818709fa014448540818a26014402780050002113c2289065205e05ec040808902c604dc1258aad02e60afc17a808682c7092c551408984962a22043c87705b2092c54e408180a22ce455f8a93074600c409b8e571c8209aa028c1b5039e2d0a027c005000205ac2aa808105a601440388099047e025c28c81f902360a2c20a906515fe0b540b1804f0cd618e4043824b1cae2ce409b8abe810f2a8c55683a30e55020604081ab036a07340e08b0514ce28da040c005000201c41a98089082615540b584110102077c289819881030014000808105a2155428c8087092a113c3028574833314e426f4089875224d2040c005000201c48328353045607e408d855502d60a2c15d80510102077c0d6808902c72a3c1258b048113113c22882f500024194027866b0c72058c041809f011206641258b328333103c16c8b4707f22d042c58505001a0f620b1c44f08a20bd454e8a9305b202261d4891881030014000816b0aaa0aec038822b03f2046c14584130822146426f858b09c2141400a8081034a06a40d582d502c602220cbcadd07f22b620b1c0010aaa05ac208841309be1384015408982362af45908b0f163203241fc809f0c6e18ec341866f04ee130c2b04071800a40bc0004051882610447e340058132001402881e702c601c2002c00500a20adc0ff81e7011105ce221844f0bce073c44185d90f01058e2bc823c823700cc0188abc810b073c588402b87523cba002c0051596014401581ff03ce02642bc80848057079c0ff802b011302642bc80888057103c2278443058a2e2c5ca8177171a00ac20d85e7171e073c2ec894b02f625c2086cba908362e72028c051048e09045a54087882610545b940698a1a01a2028c0050486104c20a824717262dcc5e14005800a0cac028810d000a0cac04c833903ce09b40288b49059e07fc043851904822afa043c097010b08f40a34051867207fc04381e701320a2c09b888b046e05ec43c8269211a1ab41a64005810a0cb4002816f04da0b2c16881ff00a205a412381e70132058c08d8b0082c70914042832d000a05bc13682cb05a207fc0288169048e079c04c80bd1566046e28c8089012f104c2088fbe80a309b4227845105ea090412281b0800b0014028824116090146002826d00a2091c592405182d207fc0f3809900a2025c02d80890aba15240b9409783ca)) (q (ReplayFast.packedGroup 6 0x5fc0eb86ca803f0e341aa85f10be63754646825d04c2365c6bc816b091207c4173819b003e370426f828f02fe354a02dc5f31b8602246f885ff074237a2004c0510012001c1cb835500b61ebc468405b825602141b085f3010e09a402d8de90bfe37c4044c24704a6369481f8c9480b71e943d385f10622016c40f84751d3a3d62043c0850be2021c187831100b61e9c3d2881f0b7e11d42f48f4120f2343a043c3610bda37a45f783ab0bfe1ac46f886a104ba0cd2042c7af124d01c66bc805384c23752028c39706aa17c42f9849900a601442e581050716054c81f80b50026020c0388b7f001e0a1c17c905d16dd01c62e585f10be601c2041c2371b42051a038cf8d05ee0bcc0cd8b8909be01c411e814718c208341ce878e810308e456f814680e3140c27f871e80b70c3c709895280a3014c0048007072e0d542f8828300b617fc038808100a22752040c0070012014c02d85ff00e217c4141839706aa12840aa80511eca2122028c26f00a23792038c07102aa2102038c9b500db2a644d1405b8be20a0c029839706aa01b40aa80070df62104188805a80db268c17d8007072e0d5402dcde90742370a029c007072e0d5424c817500a6268c17d8d2a80a717c424c817505060024003839706aa17cc0298d2304de016c0a5814d0bfe34ec81f8d01048e344a02dc0f101f22104188900c80a717c424c81750506001c1cb83551a4609bc4da404584c20964648903f1b450026003839706aa17c44538009050622841ae826f1bc617fc6f2804510e6348c028c35d04de378c0a48c9104a609747fe832f009f1a843584045914e09bc1ae80070bda04bc1998043994a1a9a004c39706aa00f44638043114e21cc097835f000e0e5c2f680090152050c32c8f03066609b402285ff1a6a3a440ae40458bda229c1af8873025e001c00480a90286196478183350f061e141cb8d0f101605741888d3b048e2fba004c873000e229c1af87830f0a0e5c00485ff1a1e202c0ae831116a631dc69d8e2904a63c8a004c8a706be126400488ba8087229c003835f07160e5c1aa85f3093204140a9903f1b5607a40a381750f061e142f88b6f1d8215a4061823c807b184c4614009992e02ac439810502a5001e19d8e5a800b11d4779400384de376a000c003008a026400381bf000e010c002800100120e9c5db8e2700a100261458009008a000c08d804f1c5e05c2003c045000a000401e800700860a2c00480030236011402781710cda19bc002800102d6104c208805309de15fc29c85330abe137a029c00705160024001811b008a013c0b8866d0d5e010c5ed814706a6014c5e884e90a1a149c2ed8ba280a7000c0218bdb04a22efc5ed8495089e180c209840f049a0e3c5a3836d09f214f42d2400780860114027828b0012000c08d81710cda19bc0028001121608ac2bf86650cf6001c5ed824d168e32c41298ab0800f13bc0298565081e0fe40038bcc80a713bc2078037000e2e741d4826a809f011402180050002013c0a38053045615fa029c0450006051c0218b25000a000404c823f04a6389c547404f80060114027804300a6002424a844f0c06051c1a9805b00d314f4013405b926a0ea45884053813206fa027c00300860014000804f0a2a2c141268b24808b000c00280010f1200c60fc8b628007010c0028001008a000c0bd8031042a016c5db8c7500a3094c5514031813a000e0218009000601140288005000200c448582270afd00c6226844f03f2085402d8e3515a62ebc2818081175a00c40c6851f00821c34526852515450146022800300860014000844d089e014c02881f900d2016a028c00900a6242c0c385d1008a000c209840f0b4a014456d8ae30bb22b3a028c5d1081e104c2d2839900a1014e022817b00a6051c02dc21504322eca029c17b008a000c02180050002113422784510886020428f8f7b03aa04940298089172d014e2078053042a176c5d740538ba2014c4b184ab076d01465d78b970bb22eea022c003000a000411182c5008a016c5b1805117a101a62818081031a1bf428f405b8886000c162844f0bce00244a98045058a104c002800109b2088c001800900860a2c02d8bd115ba2f6c5c88bdf174603242c084e500d21c5438e861b0c9618c485c8e1d05aa2d1c38781d51562296c087875c80b70014000822316c5014e18f8829104101465ef85d91745011620783d7043215742218003058a113c2f38413000a000426c8223067200240218051008a0fe45e68bc7171a2f3c5ce85430a1a138c0b285810bb21eac37940459216110c22785e702de103c4b38969021a014c5f18bd9179e143437083e514c60754126804480a7176403840518886113c2f38adb032e2b8c56785d912d1000e0048043000a0004145841308a2110c2be81770006088c26c82c51196049402982191216075c0288ae114662b640cb854300b60212028c44f08a20bd40368a55171a2e740288b4080db103c1fc89671046106c086810f14c5014e2218451024a05dc2078add14b62f245c88bdf174600c420d810f2176206c31e81d70a122d1a001c57d02ee002400181db00a62ecc5d683f91285014e00181db0afa05dc00480530732065a029c8cb03f215f40bb80090086014c09b8ae115ba2b6455d84ed006e00d43938639013e02e40418a888007) (ReplayFast.packedGroup 6 0x17b404b88a7003e202c1ad85ff0be200244568387050622841c48873025e09bc17f8f4d0cb2196c7818691066e0b7c12c8dde803f000c3c18785114e002445680970be217cc24c82dd10e6007c1c3828311423ffc4638a8308ea14d46bf8884803f002400188ad076a000c004815b1159000e24c8003003e0b7404b8009138a0d0c1aa8003003e03e402885f10be617b424a84b312ba0a0c4d3826f1bca016c1ad85fd025201143528d810d22022416f8475060227ca02dc09700122714028801f12ba269c13785f105060d0c1aa8ccf13e60c046ed401f803e002404b8051000627c42f885f30bda4024141805b136a27543f787ed150611d429a8478803f000c0288097001217c404288f1003e0e1c14188e90bda0d6c1c388df1dea1a94348826f0f321e5c687890706020b7c6ef824d1b7d007e04b808511d21e643cb800300a217cc2478ccf120e007c46f82b511fe11cc80e85010afe13ec27c842a803f333c483846711d204b41a185f1091e172c07e82f31712007c17888fe810b000c0288097010a40240478ccf09420454326864f1c521c04770843708ce3edc4ec83731371045666785f10bda123c08a834313460df424785ed0be2333c08a8343134603dc4ec846700ad023e2f885ed091e0d6c1c3808f029a053c3e087c31a1d053e2f680430f961f24687414d822a0d0c4ec8f7f134504560958acd1e76033c00f8a1f13a22be44d8408f894219343278e290e02347c7db40858256000c0288097001217c424789c50fa61f541a18d0f13e6119c17889ed003e017e06790a88007014404b800900be000c04784a1022a271447883431e0e421404289a6822b023c001805f00a2025c0a69009022905360a684a1029e0d0c1bb9084829f333c06889d91dd611f20a6c469094203441ad8387022a1afc39882ff0da5045647480b99e0e237a047c003012e017c0688051011e27544818435201226d2047c00913e1000e02f8051012e00240478355138a0d0c4ae89c50be20a0c4d390590005023e02f8009012e0144047838913aa333c51180d1201226d408a86470c9e1cd4789408f8942023c3278f13138a3944381864919e2402a047c7011ca1017e02880970012214402f881110ce1284047884101721c044338389199e21ac08dc4671dc102e6424805f10220e24667886b056a219443384a1025a0d0c2f8848f0c9e04e40678e2508921822047c00910a20144804405f909217b4804884100870dcc0218ef480a315b405c805f1092219c09680511022217c05583770866050a028c0b900be219c2ff856d00a2385c70680a910aa023c37f86d721ba217a028c05f017217ec2ff80971eb62104809805f017201444358849012e17fc180814c80a3017c05c87690ed617ec2598051021b126424784711d0a17a4289874480a3017c05c809700a2219c0869013108217c414188490bfe03ac43280d706e23342086c849025a0d0c3b4876b0bf617fc2f885f31f920404432851901ae137c22e8ea10b1a40d202fc5ff215a014202dc9d51206288c4da834315f1014605c85fb0bfe15b404b80090be2126424a848f096627144f88851068604b4250805111e203e40a980a900b627cc23382f113da11cc00f845b019e27a41ed81391c46101202dc5fb092a12cc23a805f08b5014604b8009138a0d0c05c885113e20d542ff85f1021a016c2f885ff138a0d0c086812d091e27cc23382f113da014400f410d938a0a0c4d3826f06e6378a05cc10d01722752086c0b90fda1fbc00489f1012e17fc2f8810d0236286c7e48283136a0bfc137814d86e2377208dc7ed0fde04b41a185fb0bfe17c424c84631e76115c39686511c5216343248b53104e240c4da810502a6178c08088db0a764172086c0b9001227c40968097068617fc511846f05e2286c08d810d120505261ee89f8823712640ac8817136a09bc1b884d0821b1fb43f780d101e610d45a989b50cb63f243248a2306324092064c12d18e502e6004809701922a642ff856d093227144e680b9015623a40ac814e819302a42b680b99ca22a6437f89cd0dae43744e44097812e00244c08499017223644bf85f302b2205c0a7897d207e0dc46818d15048e090469f8f9d19ed02e644d80b910722644250872112fd02e6004898102b6025c1da409f90720276079846900ad025e44d800913020e2446c838712fa25fc4c884a11f0a38a437f84b71305023e25084b680130e5c1aa80091136264404780970bfe25fc46c84a10f6a1edc30989951a1e1c8441c4097801225fc1cb83551136264404788d906c20cfc69a815d0c26265402d847520fe25f448a8cff1b0d023e30989950b7e25fc19f87b50f6e17c474e80970bfe0e2c4be808f1a56055441c80f51d2639144c6408f8f6a1edc047409792fe0d7c3db87b5025a0cfc24c848f096634d466781550ae620e405e81531c1a112c08282810bc216343a2872d1319023e1828d0f1071022628d8060810f3afc80e408586b62dba02dc5f10b96016c07e8495096611d408081250a3601f4229405b81fa2e24179405197123a4200fc4731c49002600f85ff0011007e028801f072e0d54003805b0752373200fc36b06be23a2004c39706aa001c028805b075200242f885f30bfa007c81f8dd51b2e09646bc876d1b820a4c148828f1bae332c6a98aaf0b4e))))) (q (q (q (ReplayFast.packedGroup 6 0x167c2cc840705a20ccc4248841103e09a41af83e0880f214c00984a5081614f44ab8ec11f2e17b41688405109204b442f8ee119a6216a202c0d315cd0fbe20b85e31efa00441f1c53710a634641ad82d10666210440f826907c30c0c3594333866624844d18eb113510cce06983050dce03d43248e930d6a3aa449342d18666219a0b6c303103900460b680110042059c07482d0808b04ac02243d9a07a0202022cf3b008a1cea1ebcee51f2d0f4e19f88e8879f000c73f43cb86060bec48843bb872e0d1c15143b18256129409c8eaf1d410e8e19f89d48667275476189b485c30cfc42442d3868e236215fc347132105c61a3883881bb0c447c5407b807e0abc50d4065867e2742012c1551606111c7cc807d01fa3ad403d80dd02062dec01282e7015e01920b7c349028d00fe45f816f02e20ccc74f84dd007e11d40ab82d301da00840118aa082e3286c199816f05c20afa070c0e102e10b8600987e900b105be4e8833302b60e8c17088ff14360afc18089b1008605bc4c643a38666346c47f8a1b1362393423289f6873b056c5424399868614aa1b6c3531ec50d361ad809c866f16e479c4333917e27444328a1b06660cdc5018e510e02193c197814702b22a1219dc42d065d0cce50d8333066f2a644c64333940623fc728809d0e020d6c3278aef065e051a198c00316ed0cbe0968fe2865b193435090d6836307a40d8405b80b62aaa195d0871f2d013e0278b44864f12d48398a6d21a10b4e3f487eb21a1081623a907314f60b4a0b7cf850cb23c0c3278373025a12841db8a850672051c0d88acd02760ccc10281ff019e09b4670828f058a05ba10fc147043607a410f43019dae14f423a858307610be61c5805b1cfd0bc61aa8cac85d3128439042e18bde288216ec3710e090b6e0018f9685a70e1c23a8fcd02e50b3e2428406858309a432f42bf9442183450f42b181e60dac7db42af943e184c4f642ad9eda05ca155c46d1d9d0aa617582ed0ffd0a9e3e48783067e1f4a151c29f13010a8602390a4852b05b40b38294853f226c19f897e8537220449a42998c22265a14bcfe513d50a4e181831b1059095e1498c8b04ae35da149c241048a31fa148c6110c261fd2147c15b1f31098e4758263018d0a2e0618ce6814f002c00a80a6850f01542879010850b111c224851e84f336cc1298c8484ef306c5f3810f189909d6017852484e7373c62982091b3508761268d74842f030c1db420b828e2b7c10e820b03fa085c6a7420b9ab2082c6a4421d95be3fec10e8b30840308040a3422184e60884626821718bd088611082151b9109ce6e18c5d043237ba12dc25b06860d04447425b92be0d2c4524255811607ca128c0f30eae1b7c1d78e290535093e251845e8487004401080e91691088e11189d706f2241201cc243049e094450e89cf140223f4506856f007212bc2f7812d094e02ac1f8843884a3102c3ab84a50dbe38a480188fb11ee239448284ad07e204b42f786f0849f229445e88b910e22314097896f0bde196445884ad160d090e430885d10b2211c404880f10d2102c25284ad01560fc409685ef17ba0fba119cc5b046631ac0ff8db4846708540fe8c48841b08cc1068cc884672e0c106c20d05460a446e0420d99960a346634201841a080411981ff0f2108ce1008db1042a3112100c2170432080461e4231849635d2117c0d1086908ae008802101d9088e4eb88e4837f409c0098102833306640df421f83123422108ca2d0373087c0dc8ceb0422309210fcce11f26308a086c78b0219086e0f790a30297024c0a5420f8082232c7fa85e2840f0dec39b410d821a081c10f8d6a840f30a41038c36837f06fc6aa41fb8c9e3b620f8c4750b1a3bca0f5ce770db6406a0dfcdd9040e36620dec0fd218506c60978f0b1f0906660cc8d7103f636e20ccc201203106061e28ab482eb0bbc28c817482f3182c82e8150811f066404781791cce0602047c08f033306c40de8d2303320a841528ce3173634a20dec28f05260a341488d3d19ce2e6c65641b19a56348477d8297053232ac5cd8d328333348469182a31951065e5cd8e050bc506060c08d2b19ce0a9c6564181830233941568caa83030a841518ca282f33bbc0bc82af054a33920bccd33054233b20bbc8d1070625520bac1a3034a172c83b408f82ea0ac471b800f011d05d60258b89099e063a042c0851d3105960b2891481ff03fc08281510b8e173471f41738b7e000c302417182b601dc08f416f8bc635f416782d10a6e39bc1a988b682cb221449388d1129e24841a18f0701ee010c1b9881f0bde1b744aa80d7129a1e9c3d2816395063d84214414f82b601f485081dd09fa078a0a6c2830b0a161c7a04129801606044b9411581ee015a086c78b1ab2367c1028c5682031ffc17a40979d5a0eaa047c2bf16b9022627481cb1c01021e238845a810b17c42e58101201214640d28017020e3a9a02dc5f10be6021a022c64d086e434a004c2fd04de002200fc3730e6d00261b8819519bd000e0018009115a007c80488af118622d42b686ef1175007e0228003003e202c45380970be20a0c45082ff04de016c0428ccf0b7e1e0c3c284b30219016e04b80030be20a0c45388a104de231c7ff8873008a002402d88ac810b03ac52988be80b705641b88d2480a33ffc43940458006) (q (ReplayFast.packedGroup 6 0x16840728a811cde40ec2f14065832a3aa435886b70d1a1c1c7948ee080c301840088363034e17dc25a83bf020203e40aa8eb506d20194093436982aa0eec1cb83550bee0b541b4838f1a690efe0d3841702010d8e008806106c618441d143638c22069c23883bf07d627544c8836301a20c444b0894f04d21cd421543eb8bee049c4ea8991060a3c121dfc1a70dda0efa1e5c3c307d50efe0d385a10bee049c7be894f1f2a3cb475441a78bee0e5c0a5cfe5143501860308011072e052c22f8a27034e1fe450589db079621b41df8a9905310efe43686ed0b42049c7be83bf12a90f2e07c81551f590efe2348ea90d6e1c1c80d414b9fca2872032d07314da1d02030c5bf072e0fbc0098065081e11c4744800306aa0eec0b98f970ae601841df83cb01f2055467a814b1a020904689444d935606544a143cb88e23cf42ce83ca877f004c2388f3d0b3a0efa149c7d90dde1f8a032c011140601940018f970ada286c50786ef13ed019600883ef13620194149844d10ca2744182835d1ca227dc14e8a0e88a31c1c728444d8022286a210c0d10855105e07c815501ca3af2208c3050636247a1e5c0031f2e11c479e85971d821ed43e487691e0e1f021dfc0031f2e11c479e85970fda3b021d8c347132d0b363828653065d07c6252841082df10841664045825604b447340118022011403bc3970ee50116228807703e205bc20b861106de0afc1d8804513210ec61e5899082df07c4228816f077e184407e83a313aa001476b858d0a4227e41d880cf1cde019c22b8a04877f01dc20b845082df07c403b8451077e05bc20b844d0c2204ac4da894f0b720c0c79c43bf882e129430889b51c163a3c71480cf0d620efc754894e889b14f42264457894a4322228c01103e2117c23a84a508a2115c07e80051dae276c4ff858d0a420ec4067812500ce4324505445f867e276a22bc4a5024e382c7478e29019e1ac41df8ea912a9114600880771211113e03e8f56877f0efc2ac444d80fa28f221cc5c10b7a1ce21e8cfaf206a0f4220bc61112050f2e47089b485e30f2c48f830f12f503ee1fc8d8880ef07c4008843900ee184422e899713b640cc1af82f10b1a00144dd4077882e0e5c3f7815501f601da21cc4390c2207c43f787ed21a110e60f8847500221fe43fd8f1a886b282c3088a04886726dc0ca895088570cfc7a58a6483e300440f886110746219c4ea80d308c604b4750858d13f23ac47be894e83e30e5c4ed886d144e04b419f872d0b1a417c7be8eb112a9049e4dd8611136904063088866808b07c402240fb896a0554080406380c60bd203ac0fb00ea049a210cf330595018e22d851b00c50c9e468830311bd01de07c84751f1e3af403b822b071e040a080c0f908ea170c1938e9b21821054066810088231b8c20f440990220c6c46842fb8d9e114a178c26f025a0bec1a3859282f30fc459f402581fa172c589838b05a205540bc80130049004600882f1120e0044511845d13b204b44fd840714290bc6178840902aa4382205c33f13b110262048011081626e4483812b01ee0d9c077440b802210244dc801113b20cfc096845d05e2102c0aa8a07142a406c37f87010e163ea432786b91e563aa40678f9912a510260088a228807132c29c8d2e8743019c0c981dc873f0f74578436586be0d944d042f1802221ac1d0801105e20d6c449890685e30e5c0ae839f05e10f861b5873687430044435801107c20e2c1d043e187c20f8e0828e7f21c2126405e815287c300441d0c3a107a70c144dc43a1802226e475989d8873f0ea41cf8d1485e334441d08d2c85c307cc006818c85a3172c1c58a4e8473323476f8d9680e301c4646413d80f225ca008c13d0021052e2c59065029504f609e819980063e5c2df857b20a905c60b88d2a827b0e5c009873f054e0b8416880130e7e1f0407b83970b7e415417082d1027a3dd4009873f02d6059c25281990c120d6c7db8e290dfe3f3c3f64199825617fc2bb836b03323edc0a3865903f608ea105c23904150b86259907314da1cfa168c29300261e5c39f429388ea160c591873f00320f7c07c85bf20aa11d4248857b1f2d05c61d48d1280230044149841701d605cc1ad8397027a05744498171000616fc42982d101ae0bc2168c837080620ca149c01102e60a4c1c5839702ba204420b80eb01a632ac1d48ca68527004414942958e02193c532429387760a4c1dd839706aa0a5441c82fb10810a5620b80eb19aa035c41c429381a6214c0018f970ada1294149858d08423a8436f86e9090e04b436b86290dce26742a9899a8527178c7be83970026105c075835507c60b4414a82930f39004620b83d30022004c20d858d0b3e16641f08409067e0b84493831b1e21102620b80110026106c2c6885302561eb4433885510be101e055906908010f862df853d0bd2255c2238ec11ef60f5a008c0110b1a101c3d68013072e04f41c687691ed905b60b6883e802304f42df8397082e3dd400985f100223fb21e9c41707c21024009841b0b1a0f4c208441b802210662f185310a6e3a747728f7688232044396812d11d110261cb838d0f2e004c7b643e187de0f84203c33f05c2268c18280f5139638c44e443ef8b7e04141c58f8d0667004c15642d190a60b441998849103e0d7c13486b287c3214c00983ef0b1a) (ReplayFast.packedGroup 6 0x11241fb83c31cd22842178c1790042004418f85d31b960044309829f136a0afc4c8802106ba04b419f831f04d2253c50889f9095a03d42da846f07ba0bc456886450d1a1a8437582e50906408a178c3dd095a148403382af03260b9434786931e06189c30e848309020cd412383fe82f30044309829f136a00841ae80f50b6a04b419f846f063e163417885dd0e7a1d0c34686a10d720b941d58241066a11fc241817913f20f7450842f180320e5c01380110c261fb414f89b5057e26440108ec300f6166c2d18237152a14842bf87390b92180c2f68a050e6a03d42da812d08de0c7c50889f9095a0fc41ee85230916253c579817b08a90afe1ae802101ea00442378f14855f05ec0f0429f8022184c4ea41f182fe100a012c67f0b29008611d83a303e20a7c03b802101fa172c589802504ce09a40a3894f00fa0aba11fc3cb12c9009614f80fd0b962c4c0088397004a04ac1b589d5047e253c03e82af06ae051c3928f50855f1fbc0bd829983ca2cdc2bd8be0847f0c7414c402183e20a7c0088021004a0dac4da826704d216d418380f71c16051c4a7865b02f601f4348901703b900860128021136907c60f88025055e04ac14f8991047e09a450d894f08e6113c067873502721934714840114210abe095801113220c4c1b5829883e30a7c0128011055e0dac4da85b501ee382c010865b04d21a444a782e50326093450881f100fa078a0f8c65b0dee07c44fc85d5096107c629085dd08d627e2012c9030022183c0124073a0723192012c23b00e607c403b8025053d07c603983cf144d01ce14f8155057e00441d189b513aa0c1c09682f100e63e6450d80cf13f207c450242f19e3a253a15fc15500220abc15f839706aa34aa160c19505bd0abe189830712f501de00c8076853f00443098866804300441838020853b15a40c38a7c800f001c14f42918572394a044c02d011108fe23080108477184c00840198ba2006211bc5730ae2004c26f41df89aa42fa06ac46301a9060e0aa8aa082f311bc1f941259f3a077a091c60f0021040e0678a6481cb17147ba40e38d8e3b52022c23f046e159c0fb40118032288c14e801913b2048c022815501f22b141cb80190022048c0228155081611cc04783551ca6348c4ca826f137101160918473055e08ec16080130032102c022839700220e34250812313721fc47038e8f00b638a406786b11d52254c03e80e3219a060c73c40e3872e0d542c48994802300640088179024603f4072815501c6049400985cb07163e340814125824603940aa80fd1d6a00641cb87d105221d02072c019120e048c23980fd05e203947a780c502490bc600c8123081e11cc1608a6b07b6172c0228003142a02ac7d942c18032414a157c01913b10a76008801902f108ee00c890682f30e5c15741238246006403b404f825a013c86c4123803221ac091801902f21284483872113b105e60bc81a787160f8a0bcc01902460d940d3801910d605e400c8e51140e27ec14e8a14834f0064205417987a621aa0b6c5690475048e00c8a22811f03e40aa812280c316fc0d385a10b2e16fc0018fda80430d9c686401980c20da40108179011e0064308836f02560afc0b68991129e09a4187829997de02ac50840198256006414c89ff08ca101c50c429980320ec4095899306d605b44a8830f04d22fbc0558a12811f05e403083690042023c00c82c105320bc422c8559019e0c4418d429982560ec414c8303144d0b06030836902f2008404782c11f420bc6308812b05e2253c19b89b4858305e4095802100c20da400c83b1068e0a661b18299024e0d9c160895486c72f5c4db8993058225421a3c06106d200847d0808e83f707ec32c4327818a06ca18dc1270e6a3a3a188c34705320afa181c459094215640678e8f024d0b4e2ad848d1c7a3b720d3c4710b3a41820bcc06106d20064481861100c22422047c019011e05e43088179076221b4234829901a20c447bc8acc82f3289c433836f057e264439a9084811f0064047416d88e22582047c3eb120500861b486ed06d20084032c5a1034d00861b48061003200840328611024e21b470584691c521bfc80d8a0a80cb00641f5402180c20e5c0ae83690b420e6c00c8471081e240c0958bd70726049c7be8b87004233dc21985b91e72253a010c41102d9006623880131d1200640109073000a3d8476b402187760e5c1aa896102e60d6c0ae8065094205e4095808f122a20e4010898882f3204446c88d111d210241b14065872e0d541dd815d12c20d6c481812b011e20dc488898700430c6c76d40199d120064010812b00ca12841698347131205e44c242d380ca04ac83f817306b60b4c18189af124202ac187865686071284095835b0cbe09a44a3817912850b4e4c4897d122a02ac181865680cb04ac83f817306b60afc1788065123e3b6c4d64065a0fe0b6c2b68e0b0cba38a436c86b11d5225144a08e651271008600c907f1d1205cc1ad82db00260b4c01084a111be0c9c03288d0804311c446e88cf0f260bc475481950d621a3416f826d0a52178200cce8905b615cc00985bf096611c42078f3d0b2e16747608019004204247da43eb8c2224220d3cd7d034d0da60308011143612841b48a028477061c11d436991fe0da450743bf9d923df21b4c12b02f10d8e1348420834f))) (q (q (ReplayFast.packedGroup 6 0x313c321823d116900a610b81cf05a60c0c0758269015e00a2075c303006e073c13480290ae615c413f801320fe0efc18883ef20fe370c7be806117e203ac106889510020c1444b431182ba344a15fd05f13f10a060ca88a083c310f406081e082f302fc2ed817884ff059c0b580808147030c5424037850209a40148303006e0b4c05740378606028c14080290c8600dc10b8200806f221405a9067116a2a340da803681470a041348029039e0c4405180af82ce004c2b985710966178c7ac82bf1d92018422182010006013a051c167002615cc2df8571096614dc74e805b1dca104c0518313009d028e0b380130ae614dc7728e9d0ae2080415f82a1138e3fc47bb827f06a20e3405180af0461013e254804e8627165c7424311839e00a42b883d8850309a4009853d00520a041db8f7d12ae030c06282f1040229fc28385550a32419c7278e5f03510c3e10080b704610a0613481cf005215cc00985710a7a0f640b383bf0006190c2598f7d00c2141c78c84a9009e080406180b7018205c40be87f7017e0f94454404f812a013a134c26905c600a44698885076e2d341a8857b064d09a6171830300520c3c10088d30213004c2b984b30aaa059c1fa83af076e2d3430085ff02b607dc04a902f002a0074049817b02fe04241ef8281046e3fc420985a904d2126a187c21705c50c1e0b382af02fe0a7a178c2f101010c0e040802905e315541ec42e3915a00f601e88c685a715ec01442cf99ea092c63b427984f22a3214bc555164e07da065c0cb078a0a5a164cc990496362215fc1671d922ed205ac2251c59009605a802483e700540f942b18bb638aa157c7250e110a7e00985730ae212cc11b8eff1dca104c4154231846232141208c8084630914118428b838205e405f83a90bb624ca11ec3f91b9d06263a382f480f70fe43218dce805301ec0148dd30c86373c11e807b031215fc0b380131ade085c0e74221886a279a0c4c189005201ec3218dcf0442374c6e1828b189e0fe443e88b3061622745a6869911610a2e10b8189844200a46e188ad03120c744634221805201ec2bf86431b9e075c6bc8dd51ba6088411ecc4f07f222d2110cac1044108ee0c48934844309646cb419b8be63b9480e819b0719084e483860d121100a6014857e81f717a42f184710a0e0b242d640e9888e112428f8fc4805301ec01488cb1c0a03a40628a8481d300a406282128197417c4ee4037986a03ec6c64029806e01ec11d84fd047a059c00982010c8608846b788b5085e202c04a8029075e0edc0ac8279009642940c681ed051612a4074801d082a032c24d855703ed0a2e3768394800313f459381a50016005c852818d026a07dc0f685570936000453c422189fa14fc58f8515207e025a01bc07b002608f40b380371ade073e45680a191861844464403780f613f429f8515115a073c0c4402998ba08846058df11bde2a346f58029014213b431d866f006d09e613c810f04d909e666d8c1d07f2336211ec07b03ae08f4071c3b7017a025e04b80e31b1d08f603d81d7047a37c41268d8284db2fa460983f9181d09a6211845a847b0ea44564201847a0802133c5e31f2e16fc2f886ca847701ec56080b70291084e0b888ac83cf27c44f989ed13c227a41fd89e6839f073c5fe81d1836a302a0e7c1b7038707346c141898312254a0e0c1c1182207346f641c183a2073c60541898c26253a0becc03048a2faa0bccc95048a36920a4c279048e091464f40bf9b5e091464d407b80f6052405f843c80f705246a9807b180e071c6e14149887a030403d814917ee07346b0414980f6070c0e08c0a817f02fc689407b80f610f406180c117e5025e1268096827b0304091c25317d501ee2bf807b0879042e05b824d01c7092c64f40ad815a351203dc28b00f603740a38213018634e206ec0c31a2502b66bc82131b19025e1298c8080f7012405b802b8056354c6b6825318f500ae0fc802b018631dc03d8d12805700b46fc8deb1b9e13bc015407b89ea00b41298f2f075237c203bc557207d013e73a81f6804b062469c402183f20d6200cc00b02fa04f2008c019028e0d24008861300420c7c4ea8267025a00941af847b012e026c502402586be013a00cc23b004a0084008831f021600641cb89d5067e037403b85cb152a02b43f6835f02ba240c1f082b1167601ec71480670d620eac134894f02f62cb469681e505ce2cdc29c8431046e2f82056c5cb0716041473f90e11f1a1264009805b02a602d40c380ad1779037601089d502460094008846f144e000c73f899106be037448140258022184c4fc80110c2626d41788021063e0a7c19f812d06ba0afc4c88019072e0abc1d58ea9129e009c5088149154a05ec0bc8ec300f603d42da87ed152a11bc1ee82cf09063c24136802508ee038a012c40d0906033c0f38b1b09e6009485b41e79dc614cc59b85391fe21ce426f860308920fdc16983c303ce0f9c19a86a90da10b3e25686190882187478186d90d260b94120824d04960b3c19a4149895a03d42da846f0e7a1a3435082e504820cd424181490dd50abe1788179072e006401080110c260a7c4da82bf13223b0c03d835d01ea16d43f68a95004e11bc18f86b10d6a1a34366864905c60b9456886e704da064c0ca8067019e3b8c4a782af166e14e411b89f90c06) (ReplayFast.packedGroup 6 0xa4000802f040210f48388297205e419c0bf829f0212110c01b402f842e00a2000c029004a15fc28a802f03ae13f4023803b0a7e10bc0248201018e02540ac802503ae13f428a8b27075e08a44a4800b002e0bb4852818d026a07dc74381ed0aae12a46368001178101264e380a30541011e0eb8cb0805f00a410b843c805740243894029804a05a4015851900a601a42598571002600a41578095008e0c1c0bf84431dca016c72e802f1fe2108c02740478092014c21e80c103c900a6024802b00d2004c2b880530356009428c8029002205a4040820103aa011c32180b7011602fc0bc806f077e3df47fa81f9012609ac33e87190a5a0f943eb406f80de1fda045c08b180d01be05f817900de05f2045cc8d1b86373c6e885db04e901a60298049004a00ac014801120ce020410081d50c8602dc061802704421fdc065847112c217a422c8f91071e054463b8311048a3402029c049004a00ac28c816920ba014c0098453034a068c14b800b002a005c05880810402030c0538069030e02bc145831109b6047a034c519034a00542b883c1002e41740d180b1026a172c005801302d2063c26f8ee5053e09f439984310951014e012802b00a6419c1004053804a00ac83380250056417428c8081008e190c0d18575099a063c01382bf04421bb410687f6809315ec015c029002200940b4857f0a2a00ac21e81d709fa02d429f864303a200ec114894900164294376822101962a3413681cd1b9d00ae012857f02d201240608053002602dc5608069011606ac59b8be112e6029c0158096811701a4029808b0afe0094244894880d315fc034857f015a02dc061802501821454014801102d214fc0e889491ede0afc428806b180e048c60a40b5802614540b48ee517c22522056c537004d025e0608c07027a3052029c0250afe030428a8029002205a404081d7008e13f48528a4b0406004c06180b70a7e35bc0e882bf00a62144035809382fa301a029cf6f08ea3e44312402d899613340f981a4804b014c2e880251b1a35e40148011005a06ac056843d186a086404b8d8b04d6138c049409780a614f401640938cfa19ec38c86f90a4e025c25c4053804a00b40298d8d1af230d410c843d005200440d5809280a7085c0128d8d005200440168053015a10f461a81db1b16360c2ed809713c902b60608053804a36346bc8029002200b40d58053087a30d410c809384d619ec37c8093012f0fe43218d8880a700b40ee80b7004a35e46408245158235d2012c025063e00b402981e28127158c25d856480a700941db80bd0af6025c0298c8c811309046d9407b9b2e09646ea403588ca015a017c49b0126162a012c029005a06ac0128201087a01ec2e8853d0afe190c01780c501760b3c689402f8022038c0178035017a1aac0fc826b0cfa1c64360862f01120c7471080ad1bee143c2718526815b420c69b40899822303c28784e70a4d01ee012843d00520044016808903b6031405d8643059e01ea044c02d0112078a01ac02f002202b4164826b006a19f433d862f0c6a097c18e83e51bfa422c64d40ad8432092c64e402f98ca319c5f4802f18c502262bd8089017a16c2044c025087a190c2bd8097005200446e98c4f0606373a03dcdd31b86374462782b11b9d00960128089044a02dc03d4089805a07842bd8088804b02b45608147004a01ea056c0811c5a022608580dc805b00b418f824880f708c46834071812e01c202ac04116b900b6056807b036a00a4008813f0ba2022407d8055061e36345fe8d8b005a02d43218c351b120f941fc893681f702bc1784055836a01ec056813f0ba20224124842f0052004440f8241049609fc321828700aa0c3c2aa80b50aea132c26a850b0b820b8407d81f904d619f428b816105aa09e42264287980641945f5427f887a02dc0618c76811335e46038dd101c6143c321843d0102354c71681f90111097e1258bea849306d401481c3802224d20ddc0bd1a0104fe03d80ad036a08ec1a782f10c8604fc6c48bfd1b160f9449e413f8052038c1258249027e0ecc05e8c96827f0e1c1c488d112a6253c49080f7027d038e6e98c071ba2373c017c4e307ca00bc14340ad8afe01ee2bd807a805b35e46c680ad005a351203dc07b1af2038c0da827f005200440e881b5047501ee2bd81bb036a09fc0148327002635bc14d842f103e1cd407180291ba6301c6ea825f1b860edc0e1810f02b2313c398807b11990c9e0dd81b504fe10f400980c31ade0edc14d41d18f3e35bc14d41bb837615ec0da80e3047506ee0dd8dd3036a070c627807b1285070e05b8ac11a09042e085843c837706d421e8217047500b60168ea4836b06d40dd80c519e906ee0da8d7903862ff20dac1bb03a206d40628d2a863f03141db41d1818a344a0ddc1bb036e07420ddcc070376370a18ec05520890c6e28385e286070fe44f342978a320a5a0e5cdff04ba326a0e4cded0112302a0e3c1c71ad22fdc0e98d60838f072c0e381c91821072e6f681cb181506860d181a10996002c0c6407780ee3e5a169c1a1034600545204281a10e181a044c4e903963cfc04442699806305412e8bea810f103c043423d81b212cc5b7860908922e1a106c3c5029503ae1408884806f15cc2b88013076e0efc7be800300c2030c027820080530c0c01b8dd30052)) (q (ReplayFast.packedGroup 6 0x1f414c40c78ba200ac4e280c300e222b4250872110a1030e06385d10056119c06189ed00ee279c80d87010e0614bc36689e10eea0f7420e40c78ba200ac06381a7134d031e2e8802b10a222b44e28371061a031c49a81950052114434940c79ca21744056814702f60c3407a802b138a0dc42da86ff0e061a3432482e507422b42031c0fd0b9612cc207847314d63d5c03183db00ce0aec11f40c382aa03e456240c1817a27c205fcef71da2006a05ec011118502ce00882e2815b00ac056405987163e3417c402b86a6051c04c802b0fe21fcc0598059120d02ce01580b31372231c4ec8a23016b12847c28e290dfe12dc4fd40b39a360262015c09906a600ac4538d1b114202ec0f480eb110a0c2c13280bc805702640158d1b07ea056c85680bb0166249c05a89a281670d4c05988df03d223441858265032a02f66ca82d31aed02ee0ad8353051e01f41618ba712e6031c00a8e7a816b0c2c5ac40b386b6056c233835300be04540f480b280bf0ce402f828e816724841328cfb16c628b451c81b8805702641a989d50fda1fbc0ad8d1b136a07a4015828f00fa053c15c82c705863e444b98ee30806067411b8fc48057253c1858265032a35dc0158d94814307a4132902b1b2a06bc6b9409986a6051c04c80a107ea21ca050c0991016026419c88c3114e04bc0f48b5306ee19647148f030dfe0cd423d8f4681330d4c0a38353013221ac05083f510210286424886708ce02cc0f4837701420e1c72688408143028468140b38ed61da442483ad00b602840f483771b4e175c2ed8dbd09f236da04cc0b3013202ec1da8389016902ee1a683b4813302cc0ac8099016b23a419d88f881330d4c19c80b3075a0284095801308d202640f589ca813304ac25080b50cb2193c73b813b0fbe02640f4837700b636641388503161502d6095846903d62d4c4e540b381660fd448140b393aa04b419c8b530cb2193c73b8a04815f215400f89a8815b07e41ab40a382ea4022050d02f0501025e1848bb8812b24d418489a6812700444f3408b85ea076417d4087861201ac7ca8fdd022d02062f788a680ff21ac4838a29140e26544ec84a70a5501ee463801113e501de45d801113d101c6478801110e501a60cd80e880bb04ac079803a80a717bc19a404f88c6034c089403b88c623540698fc0806f23b4008886e805f03cc09584a501a63b4c77b40298b6a3da2012c12d1389000601480bb005e00a401b905d00ba013c1148001038e08ec14d8077007500060178029006e417402e82291c7e135c26588eb009e05a4000807b00a60be4012823b1dae02f418880690375014e0178029006e0174114804f00a501be24f874880d3091c69d4037806e00a40008e27007702dc0414037805e00042818037005201740278027152a01bc01d856b09a6152c5f081a8807705a4281856702f63bfc001862a806f00a401b80b3000200bc014803703aa389c0414037800200bc014853d03ca01ec01b804f00ba05a40378013017a412c0b8803b00d201c42b5847109a625840d4407b844e31d2038c03700d215ac269807101960882034c0370a7a05ec133807a809f00a405e83b6807702046e7402d89960222014c001005a01bc0fa80288067070c442402d80de00cc0178001005a00ec02780830e4a0b4a027c503034215ac2a58be0807701bc019802f005a08f406c800102d2004c259857d009e15a42b38eff0c063b9401d80830e2607dc154819f001a01a411d81c700fe11cc08e8bc5000501a60378001005e00cc2be8567005a05a400985691dfe00ec04181f7001a3ee43018ee50e26067c259823d01b20aa41758e5d0a3a142c0fc804f0ba2099c04390510596071c067808b00d20ea40e48d6080d324c4496892b030224ba01dc00100de089c014402d800200bc019857d009e00ec03480830a9e00b42b5408989a615aa034c0010a0606340208053804a0a6a01dc04f002600cc01781690002009c14d822108720afc01d9055004a17a43a990e908e208340298dce809f01bc019802f009e00ac014404f806600041d783b706b615f40ac815b018a009440f88d1069e221402780ab013a2512029cdf7038a359a023c011014100ce01980c1008d00ce019814700de00bc0008053008e07546d0854f0ad600dc01387250805011e000806f0066011a029c3b7018a011e2be81e50a0615ac2a78028806701bc00981ab005e05a400081f90ad2159c02381d503b243a406080c5076e05c4019807b1dfe180c772850b13ce278401983c700a619f41358d1280a7199c38c805300d2413429385db1ac101ee013822108723914065403398c6359c6fb80331b9d011e000806f005e011c1168028808f07e40d5857d03ca190c113808b008e0ea46f882471b49011e0d5808303ae190c045826b0cfa1c64317804704d201ec04084e707ca2f4c84a8c9e810337ec1238dac80f7072c6d7403380663c9a038c03707ad00be017806f8af20002034cd6902be37da029cc2b02be318a027c159110a1cd44688f6702561964327813901a2034c48a8e3b007d00be01780011c4e01c2024c2270a0606340068118808f31a461e825d182d00be01780470112363a023c247043900ee2be8000806f13fc679402f80f635e2015c297005500a60a48238804b07046e88dc303a6301a000c02502d2) (ReplayFast.packedGroup 6 0x51c0f4815901f200f405d821b1376255418580708037007c00a835302b223240a389db0ff61fe419c90d1212e21b44dd8025006e3df44aa40158c22006c00a801f011622b44788391004e019403189ed134e1174726408b86a6051c00a801f0112183446989d906f217bc1668a068113056c18083952159006e044808b011e006c2f78353028e007c050408b8112022c047c60d00f5022e00a81570079022600a808901160054047814706a61f543e990d0811f00540fc83571d3e0b1c047408b811600563088014813318344dc401b8c1a276200ac0150036214445684a108d2007c0138851134e03d404c853d1efa16342d082c5018627b204cc9a701ea24d404389e080370ce41a9814701322b54053801b114e23a40958f4d0cb2193c73b89ca80370ce41a981470132029c56a85ef0c1a006c05690bd120d006e43981e9003502b62f78353028e0ce40128f7d21ae42f435288df11a21a447ca40a795aa212440888410bde06c204cc353028e007c04c83d50bde0286469860d1372435c2dc8f030e9e432c50a409986a6051c04c80a11346229c1a9814702b200dc4938f7d0b1a1684202803e81430d4c0a38099014e22842f780a0814f0d4c0a38339004a023e0ac81e9011d028645788b5203e22ea04cc8491082202c2f785b905ba3c0c3a790cb10bd006e0978f4d1ebe014a00ac0150c1a01ec43588c706a627640a385ef06f207a485e8907070a056404c4015802a051c1a9885100361bb44f6401b938a22b419c842d0035005619c80a3014202dc37683d10952028c00a83ad1a2e02cc0f48df2802b07e42e180af05ee0bcc13d82bb056e09f47be85e50bc6110c222853704520b5c00a80a703de04d42a6810c8143214445688f1025602b41c180a0816f1bb401f80a30b86007c19c80b706b602bc17982bb1efa09940bb40b7816e17bc0f480bf10e62044196801a817f17bc09780530d4e3c0c74b874f1f86050412983b8817b21cc0698810816f229c4748737109102ce0fc8cfb012a0b147be8a388163036c45340af8896041c6be89610b060aec0d282ee814707e467e8356811703e404540a19d163d3203cc079025102660998d02812b07e467d8b630421023e7be85e31afa252410d821f0aee173c67d408b800a3b5c2e182c70576022c737408988ea1f243e58f1a80d30cbc5054063800a0aec0de403d870a03840df40258b1a1684539803e803f009405e801e805701ac4e440258056007c008802500261e0c39f4025803e004401580251016229c439812f01e60d84744803b81de22fa017c53d00d10096015803b0b7e0094017403b803e0e5c1ab802b003e00443c1878500760e2c156403b803e0044405802b072e228403b8e89117e127401d88850e9222ba01dc011117e12740bd853d03ca22bc0338e8107d100ae00f80110079007e00f803b0056018c00987ed0e7d018e01d802b003e019401f8429058a0b1c1028ee906a6117424e80130e7e018c3c687791c9a1eea031c095150608142df8fa112923ba419c815b215a3af41ad814701e2018c04480a10edd0226096814103f61d8a031c0a111a100ee059801f00261f4c39f402f88ea023a012c2c71e81007e04480250132004c00f805d070e0aec051401f804a02641fa8e89007e214c044801f00c600bc401880d1c9a20ea017ce89007e0ce4017403786122d6200fc02507ea0d4c0448147003e219c00f80991d1200fc19c894f118600ec481401f803e02640098353012a1da440f8f6d075a16ba00fc09906a60254744803f067200dc00f803b11420c240f4807184ca3652017c927114e268c01788e880c70ce44928847133e229401788e4807704bc07980af00d600ea00fc885003e248201bc33911be234443980f5061204b405f40258112018c19c8025006e27bc3e687cf109a106437680b10b1a03644f5405d8b9610646be8b12806f00940448063067200dc4e186ed0162228c421892311c6270402e89bc806f0094044806306720d5c05b89f30faa1f4c45680710dda00da05bc84f0ec21d7c40a80b71eaa01c416285df02ba33a201bc0371ca102de376841a806f1bfc3808e290c9e006c5a9803680bb01ac02e40b185a2257482e80b0804b00944f84095a05e0caa012c8510166022419c8095134e22b407a8e8913da009405f402f861200ba044c089016e026406383870b96178c2f482bb16f9031e06e80b7816e02cc06380699efa255c7ac85990b3e004c11b8068818f02cc05b80891ce63b2a05bc53d0165022619c80b701960264744803f01ba178c2c682c5018e02243c9877f0f5a1d92044c09901ba178c162859f0b320d4c04440dd8a7a026206cc8ef0f5a22aa034c0691f2d032e4f880b7816e0d4c04c853d1efa255c2cc859f058a022611b8d2f011215fa063c5bf0bd2112c36a83890932333c0928152816f02dc0598e891382210c4cc80f50a7a3df42c682c5093a228c061c1e501a6019c74140b7816621447448f7d0b1a22b419c812d0e5a27b2059c06313e5006e096801a815b04ac73b89e680c7174401580b30ba200ac03189f080e3257405882f9016e41940b640638c26174401580ad115a051c0618071018e3dfc4d380cb13ce1744015893513c2148c4e28377025a12842338339208242a477080cf0e061b34031877507cd032e3e987d502f6)))) (q (q (ReplayFast.packedGroup 6 0x1b675184a106f63edc32c864f1e06012c7a2809e80d300ac00480c2803700ac096800f08e2002447c89090f2e1e6446f85ef06ea16e40348065029a02542c1801b11b21ce41a18f4504de1a8c352856d0d9a1a442bf85210a7a23d446882fd1e120b7c6df81b707d901a600488df001e204401185a11efa234403788f4805701a4038800f0dda01b4015899680db12841bd806d01e60e6403cc035130501b625085ef06f604b441c80bd0686014e21b843f1dc21bfc71486a10e96050c029825d0bf101a600786ed0012236454c8071102100f61bd80568037022c01e801a80bf056c68d8f0f0206265a01ec05f000100ae54c886c803b39344d1401b828e007c4bf40178012051c00f88e8801f00fc00b801b001e00740018b77005611744bf89d91346163c07b837d14b100ae007801d002e006c0b9803f03320d6c4bf843b10910076007803f002e007400a80a3085e27644248f831345003e00b83d50056005c00d803f12fe035c4ed803d109210bc00790ad0672268c1ad86c8807b0e0c21d402b802e0f5400ec03f002e006c00a845d085e02841ad8849016203cc12890030b1a196c7be8649124e00ac089401b801223a200bc01d002e006c01f845d007a000c5bb80690192000c5bb845d1c9a25f2034c9951372035c1a183710d9100f609680bb0686036200ec017003600fc004806d00062ddc00e88d9056a237a00ec009120d005e00e815b002d0076066801b007e007401f845d0942028c00f814701ba028c7518015007e0ebc1ad80b31f6e196432d852f0c921a4407088411df2207c03c817b00d21d9c01e40e181a609442eb902481bb21ac79a89b8803b40a400e8a2901a6005412885d71fa23b9a066c015003600fc066842f0012028c48388111f06237a066c01b00db0024109401b80da006c0cc80cc81b73f3c70d824e819b006c0048088803701b400d803f019a05cc1ad800316ee036c06b83431d461b7206dc35b013d033601f801b00da03340008343107200744cb40cd825a0ce406680d99abe3cea066c839040e265a036c015085e01b2061c01f028e0e54577406d803600fc22e80a700da004c7b6835b070e3a8c02b40bd806a215205cc035135101b600d80a106b601b404e886c80db00740a2885e803700fc036801a80e3056c180401b8012236447a801b11f101b601f8015001210bc05e88f5030223e202fc34b028d012e4208f1312f9008e00488d90172204200ec37b0139003e23a815b00ea41ec83990c10b863a6c00e800f004603340c4805f0349006e06b81808013002400889c5003600240618015054e000200dc0090186012c004801b00ca2a542398f1a80b30194013404b8012030c02585d1001200444f680150002279c0f38775026e2ad2025c009002a000400d801100f60a9c1a1847513021f5478d40098036055c1de801b01b601340044017950a0362004c01b07aa036c03680ad0176055c00980f91d6a0edc19c8009069e01f47cc877b1cc2033c00b8741088625cc01f804b056a03b409880710352078c2908059142e27f41cf8a0880b328c43514009825a00242f787f914521d0415a803e809b055c056801301f23ad425a84751d3e13742178e1100b2065c04580dd0e8205ac3d281ad0afa013206ec4750456060a038c4b509a613542fa84a92001005e005801700e1036e84c801a81b3007c0a34099870a03fa00fc021003d01b604c89ba8037006c1fa806d0037006c06140c786960002061c011010a000415180bf86862712036ccfd017e030c03689bb1e0e276a036c15901a211a403688270b723c1c3228647139a1d2c327837f0ade17e42db8f2a818702fc67e886d10be2124420856f0d4502fe00d8997003633f44c4897f0bde25f441c84a101261d543838f46817742744ca40938b720dfc86a4059970e068c207805e803702ec061801300b2024c05f80ad0022279c0088e510dfe1b5c3468015000202cc15380cb018e016c1ad807b0052006c4f44059820a172c05980588187024c0568026812702fc05680c30b7e024c06c8e87002227b206cc0d30302032e00889e0818702fc056801101863f942d086ed1efa0a6c11082bf00de269a063c011134d030e069822103020afa05fc011015a214205dc011015a258c00a8001016f00441a289c481670054266829c815f0d444a4857e815b00544bc4029861a00a2010c0150041029e00a8242814700545a640a1802a0eba04ac5bd0625023e00a82ca811700541ac4085802a0d5201cc223007101c626d80e680d300540b74063870e021202fc5c103bd00f600a8aa8804b0c2c160401f868a000200dca9b04c21bba00ac0150182007c00a8a2713aa17bc1a981471186435c781874f0d4e3a5c0f483790036240c85e8fc31f6e219c21f806904a617e200dc01f002a289c4ea85ef06a6051c46190d71e061d3c00d85b9014626d200dd0cb1421005600f8015004a007c00a89f5003e005401e8a29003624244648353028e276c0f4806310da01a4132805f12a901a60ad8cfb012a428c51687591471018e00f801513b6006c48482e9119100f600f801500360d4c0a388c913b62424044886d16a6196432780688037007c00a801b006f27d4012c0111191006e00f80151192006c514802510da10b400f801513b60d4c0a380691191009600f89db06a6) (q (ReplayFast.packedGroup 6 0x156009873880a7004c727405180261cfa026c0131ea9012e0098ec8808b004c74e404382b600fe001808b076d00f6001856a806b00d43e9402b806a00ac3e9403580221e0a015c0170f6a000c0a3800106961e0a012c9810022226a011c3a7000100764e089bd078a26fa00dc00f19fa21cc001814700320e1c469808b114e00041a0889b0dda00fc24e80890e42202a00cc3af002f022c001c003002a005c461801b014210bc056835b10ce240c4fc90030cb214bc00c86ed007e034c20f8a048033005c4618003003602841ad80ad1206005421788672006196c32480f313f226d400e8019129d007623680968037005c51188c30006006c025836d144e240c2d9812b13aa01c4508401b802e288c4618003136a16d44ea801d025a0e74542886702b203d4237830d12063ce47678b53129e033c03440198006005400c83b6802f000c056800f0006005400b80a106b610bc439880b114e23cc71486ff00461bb400d40238046000c1ca80a08047000c00b80a106b60054217880b10e6229c4798e290dfe3a2400dcfcf007d00660bd853d08a9005e0018015001e229c43988c7025e119c469839d075e028c4058ea306b622847a6830d0b6a196c7678f390d22033c02f88848007005c4c880171186000c481815907ea0ed45138a1113aa0e142b786a31369000e00b8003144e230c09589d50bde0dec4fc8a0500462842001c0171186012c00189d5136a08bc4334017802e003c44d40178032005c00788a7003623240128cfd101621cc097837b0c1a231c7be89610b1a11c455c803e804b003c00d88c90102006440588a7114216e41ba896b11761a44015401b801e1e143c180191016229c00b83f5009621cc450803506ee04bc17f8f7d01aa018401f4019801e005c0ad807d1f223e844698003802e056c03e8f911f421dec14784b30026346c00183b70c0607c400c8291213e3fc42d48427084a037c03a8fa5011a024200bc01b1322009400d8cfd129e009402580170036230c4338a2713f201e448140258036264400b801b1186219c4da802507ea240c11789d4802f006c00b815b08ea0c04029806d1322253c4da908f13a9006e007801a805303d4043401b8052006c4bb8385116a228446488af1176020480f401b8036221444d8873101622bc453831501e611a470a8b528053005c1fa82db00c60d440b2857b00a1006e00b815b08ea160c007830103462214028801b009a022200dc57b05b5005e02a808f002e00a45118991144e219c190846f004a006c03f89028053005c047815b076a0d6c5118a2713f216cc4ea85ef14221b9450240238dca15bc21f8fe0802f023c02a83f500c601140218023005204b40498867002e00f2049c04311ae25ec79c85b5131d008e031808f07ea015402280430046056c2178093144626444da89d512061a2c80a80a904ad024e057823504c5023e007805480ff056404c405591a6018c1fa805480f304ac0688383062a0aaa00bc017120501c68658e0f051101be6e185db1ba101b636781a280bf05ec02f40698cb605ec03440438086263c17e89b280d31a4402fcefd011d009601288c280af226c007899080ab2284463889b10e63ffc45340538506161473640518bc606cc02a81ac8097028c1984045929e003c4424043862e2e8201ec9b3045e240201ac8a7118e0144450402b8ea2024a014c9d3133e0acc472400d802a00340c280a5008900964ea8a27136a26448238866804727541a18990803b27541b889b480370e0c7c5401788de26d41be8f8a801f00d4004800f0036008c00e80170052237c23988d909420dc4137890708ce3b8437f868d1c1200940788e6111a100a601a8009002e006c0154023802e00d400e801b001200ac01140178096002401a803d11be006c483801d094220441b8801708ce3b8437f87030d1a19240148ad1032606540338b2d11a100f601a80090036028c1094035803a014c02b8043006a0dcc7ff806c806b00f40ad801d00a6015c021800f0942119c239897d13520d0c1bb803521523b8407880cf0e06398409086cd1242019c29183ec80af014c00e84a100ae1834233803d001e3e2402f40578036014c4ca803d003a003c250815b13f63c3c23280cf052a3b82029c03d00970054217403d803a006c250803d00a60cc4025811b10d6265478389b88097128437f87011c52193c7c2804a80a7002405d9029068603cc806831900fd00f602b8ea3007a119c00a805280af00f43068467002a028c43680f300a70ebc1ad8056807b007400d886b08d203cc01e89b906e6015a01ec01b10d603cc234801d014600f45144043803a006c05a89b8803b006c00488e913b2119c00e804300360cc41ea404380362764233800911d2007400d80a307a900ae19882128037003c004801b1d12000c5bb802b0f2e1e644748163004500ae007801b1d12000c7cb856d002600ac0b182930fbd00ae00d800f1d12000c5bb817306b63a8c04e80bc8037002400d88e913b600ac4d180f7070200d44e4402b8012006c47484a1005625fc4e484651dc21bfc3808e290c9e0f24038884880571bb4007401b801e00ac00d806900ca010c4dd837301ee00d44ff404386f617bc0378343008617bc1bd812d0942014c05c406f92fa01b607b807880d3006c015806900da265c436822f1375) (ReplayFast.packedGroup 5 0x5e02388f0802b021400a8001054e0cca00ac01f1e4217c4001801500b6011404c831b002d005600f81670056005400b4021801222b200fcf210be2333c042801f010a000400182a70ae6015200fc1730002028404a40179e42333c2a8820b012610f2005c01f001600c403980030086008404d80170106140c03e80410006023400080c700da20c2010c003004201cc018800b005a010c0418503007a152401c402d803e00c403980030042010c0018083011a023c000806d1015007e018803f00e6000c00a80830086007c0168001101615f406285e3010e01b2016c01f0062002c0168015008600e6001800111a600e480488c711420c34405401f8016000c04d8003003e272a01cc21504123652016c073006200540418503005a000a005c0030152002c016c5490d01002e00b800b0356029c0188073000601bc03c802d003600e429e808b03ae02940008511015a017403885d7010208ca01cc0010152029c0b3802d00a6006c001803100e6002c03780571ec60244012805d1efa168476b858d007100b60018073006201e401f80a7001606ac000857d00d200b42868067018a018a033c00300de0e5c033807f00e20a340578233010e01b4194869f0d5e14b41f28643011102be14684e51cfa16041e6871680ff000c1cb807f046639f4152871b004a1a6c15e806d065102b60018063072e0a3416c8bab0ce61a6c191832500da175c0438232814b02c4618408984e607f46204079815a311a016cc43014a3192005c0a90006029c03c8089002a00b401880730006002c0d280af015a0964058cc3303fa30d2056c0ad18b102be6238c37049a30c2056c1fd18d102a628180a7806201cc0428082806300c40014073810a085a037cc3b189a07f462e406980de029c10a820900d2176c6ca406f80de01cc0ff90371b5d029e02b8c4d03fa30ea02bc0570bb602960fe8c5480af176c621402580ae0092051c3a5000100a62368028813f029c015409d819622ba046c201011a3682025c04b0bc5026600a8172810b005c0424095816e02544564097868a275204ac33d114d024e0fc8254801b00340a340038006051a016c1f9005902460fc825a811f07e4107405580aa051a046c1f916bd022e0fc88ca811307e40c5408783f22aba040c1f90ce101fe0fc8e1880fb07e40c8407983f2063203ac05d001e231a038c071189607f461c4071842a08246c9406d80da018e031821503fa2f92036c071042a0824036407184ee07f461d810f183101b66ca810f197d01a662a82091b39018e5f38209180101764e983451181004e009805c80c3004c1eb405f8026018202dc01300b5))) (q (q (ReplayFast.packedGroup 4 0x18e000814a805b0004016405f8002057202ec0010719016e00089e6806b000401a40578002025202ac0010441009e000802680a7000403d4051800223c201ec0010042004401e85d105c5010e00080c08043000401089f080830004428403f8002271201ec011118e004401e83ef114100f6000803d006a00ea01ec00700163a24008880b060a0f447408dc4807701440034033800222b2011c0010065007e000809c8037000414d4019800227c2003c001000e00c2007c0850145002e0428022800702145f64001810a0004001800f114d000e042800b0002000c1a283411136230c442801b114200ec00c838910e63e1432d8e290d221bfc77c801f1d123f3c45f403b810a0004001834511a623240058885076e000c1a288c3003622841ba8341113622bc01d815700ca21cc84988be8077230c00d88a10052202a005c0850002000c1a283411136230c00d88a1003200ec4698f7d0a7a168445f906d119216e42f7835b0e9617e42b6800b0afd00ee042800100060d1400c88c3003622841c48873025e3e1471486ff0076007c2338ee1093e22d201dc8c3003622841c4887301ee0d6c3c18f7d00be00ea01cc5f101c9003e001800f012d007e03a8002800f0a8c003801e80630214000402d90a20404436402b824e269a00fc0bf1159) (ReplayFast.packedGroup 3 0x6c016800500b2001a002c005002e00240324005803600b40318fcf0dfe38a401380651fee00ac002858d01b6015200dc465004e008400d8065008e002472880510e023934297802b12c23df4238858d0eae018a010c047004e0084015806b00523d1c3818033004a1bb4031864900ca002402780f300a100ce324806b062a04440688064805312840324021805200da00cc069004200cc01f812d00b6014401984a70032119c80d86ff0e021b5c0558f731d8e3e1c1fe4001800200e2015c0010055005e0008016806f000401b401d8002007202cc00100b100be000802e80d3000403b406780020b8a032c001039d)) (q (ReplayFast.packedGroup 2 0x2400280010016003c01e805f1a2100060028009003e001c74480150062015c04f803d00be0104026802f004601ac00085e30b32167c0098237050a0174173819f001a15fc67483d120a201245fa80030039004e00385e30b3e012c2b880608003001c2ef804500260002004c005006a00ea002c043003e) (ReplayFast.packedGroup 0 0x100ce004400c80528003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25190 : (runProg 6 (evenMask 217) (s25190,get4 s25190 0) p25190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6329 := (m.poolC false [17, 51] [40] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h62 h64 h72 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u40 := (R u104 Z2049 104)
  have u103 := (R u120 (R u104 (R u72 Z2085 72) 104) 120)
  have u102 := (R u120 (R u104 (R u72 Z2091 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2094 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2095 72) 104) 120)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4908 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1099,(R (R Z5823 u102 102) u112 112),Z1099,Z1099⟩,⟨(R Z2018 u40 40),(R Z6806 u88 88),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z3255⟩,⟨⟨Z194,(R (R Z5083 u78 78) u112 112),Z194,Z194⟩,⟨(R Z1301 u93 93),Z6076,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u45 Z2306 45),Z7086,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3553⟩,⟨⟨(R u107 Z554 107),(R Z5304 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1417,(R Z6282 u16 16),Z1417,Z1417⟩,⟨(R u113 Z2554 113),(R Z7323 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3759⟩,⟨⟨Z923,(R (R Z5615 u62 62) u126 126),Z923,Z923⟩,⟨Z1591,(R Z6478 u88 88),Z1591,Z1591⟩,⟨(R u49 Z2902 49),Z7513,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4172 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4954,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1115,(R (R Z5862 u62 62) u126 126),Z1115,Z1115⟩,⟨Z2178,(R Z6919 u16 16),Z2178,Z2178⟩,Z3325⟩,⟨⟨(R Z273 u8 8),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1318,(R Z6132 u92 92),Z1318,Z1318⟩,⟨(R u45 Z2333 45),Z7149,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3589⟩,⟨⟨Z613,(R (R Z5361 u62 62) u126 126),Z613,Z613⟩,⟨Z1433,Z6334,Z1433,Z1433⟩,⟨Z2628,(R (R Z7343 u16 16) u92 92),Z2628,Z2628⟩,Z3811⟩,⟨⟨(R Z983 u87 87),(R Z5660 u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u64 Z1634 64),(R Z6552 u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2988,(R Z7576 u88 88),Z2988,Z2988⟩,(R Z4280 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5000 u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1149 23),Z5980,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u43 Z2225 43),Z6964,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3417⟩,⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z5184 u78 78) u112 112),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1343,Z6180,Z1343,Z1343⟩,⟨(R u49 Z2496 49),Z7216,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3635⟩,⟨⟨(R Z747 u16 16),(R (R Z5392 u102 102) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1524,Z6374,Z1524,Z1524⟩,⟨Z2681,(R Z7399 u88 88),Z2681,Z2681⟩,Z3861⟩,⟨⟨Z1000,(R Z5711 u93 93),Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6616,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u107 Z3033 107),(R Z7634 u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩,(R (R Z4506 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5042 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1167 23),Z6020,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2245 43),Z7001,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3467⟩,⟨⟨Z499,Z5257,Z499,Z499⟩,⟨Z1382,Z6222,Z1382,Z1382⟩,⟨Z2522,(R (R Z7295 u16 16) u88 88),Z2522,Z2522⟩,Z3708⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5462 u62 62) u93 93) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,Z6422,Z1575,Z1575⟩,⟨(R Z2757 u56 56),(R Z7444 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4084⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z5759 u62 62) u100 100) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1841,Z6696,Z1841,Z1841⟩,⟨(R Z3099 u128 128),(R Z7695 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩,(R (R (R Z4644 u62 62) u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4916 u78 78) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,(R Z5836 u102 102),Z1103,Z1103⟩,⟨Z2102,(R Z6824 u88 88),Z2102,Z2102⟩,(R Z3262 u128 128)⟩,⟨⟨(R u65 Z221 65),(R Z5090 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1306 u93 93),Z6102,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u45 Z2311 45),Z7104,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3561⟩,⟨⟨Z559,(R (R Z5312 u62 62) u126 126),Z559,Z559⟩,⟨Z1421,Z6298,Z1421,Z1421⟩,⟨(R u113 Z2558 113),(R Z7328 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3763⟩,⟨⟨Z930,(R (R (R Z5636 u62 62) u103 103) u126 126),Z930,Z930⟩,⟨Z1608,(R Z6488 u88 88),Z1608,Z1608⟩,⟨(R u113 Z2937 113),Z7532,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4963,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1129,(R (R Z5872 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2201,(R Z6934 u88 88),Z2201,Z2201⟩,Z3339⟩,⟨⟨Z300,(R (R Z5148 u78 78) u100 100),Z300,Z300⟩,⟨Z1322,Z6140,Z1322,Z1322⟩,⟨(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),(R Z7177 u16 16),(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126),(R (R (R (R Z2381 u78 78) u102 102) u112 112) u126 126)⟩,Z3596⟩,⟨⟨(R Z617 u92 92),(R Z5372 u93 93),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1439,Z6342,Z1439,Z1439⟩,⟨(R Z2651 u56 56),(R Z7351 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3817⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5678 u62 62) u100 100) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1643 64),(R Z6562 u92 92),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2995 u126 126),(R Z7593 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5010 u62 62) u93 93) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1153 23),(R Z5990 u92 92),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u107 Z2229 107),Z6969,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3434⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,(R Z6188 u88 88),Z1353,Z1353⟩,⟨(R u49 Z2505 49),(R (R Z7228 u88 88) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3652⟩,⟨⟨Z758,(R Z5402 u103 103),Z758,Z758⟩,⟨Z1533,Z6388,Z1533,Z1533⟩,⟨(R u113 Z2708 113),(R Z7411 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3875⟩,⟨⟨Z1004,(R (R (R (R Z5723 u62 62) u93 93) u100 100) u126 126),Z1004,Z1004⟩,⟨Z1745,Z6638,Z1745,Z1745⟩,⟨(R u107 Z3042 107),(R (R Z7648 u88 88) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R (R (R Z4546 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z151,(R Z5050 u112 112),Z151,Z151⟩,⟨(R u23 Z1206 23),(R Z6040 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u43 Z2249 43),Z7006,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3493⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5266 u62 62) u93 93) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1400,(R Z6238 u16 16),Z1400,Z1400⟩,⟨(R u49 Z2526 49),(R Z7302 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3715⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5485 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1579,Z6438,Z1579,Z1579⟩,⟨(R u120 Z2773 120),Z7456,(R u120 Z2773 120),(R u120 Z2773 120)⟩,(R (R Z4114 u62 62) u126 126)⟩,⟨⟨(R u23 Z1044 23),(R (R (R Z5772 u62 62) u103 103) u126 126),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1859 u40 40),Z6722,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7733 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩,(R (R Z4686 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4935 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1107,(R (R (R (R Z5845 u62 62) u103 103) u112 112) u126 126),Z1107,Z1107⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6851,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u65 Z233 65),(R Z5099 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z6112,Z1310,Z1310⟩,⟨(R u109 Z2320 109),Z7119,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3575⟩,⟨⟨(R Z586 u16 16),(R Z5347 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1425,(R Z6310 u92 92),Z1425,Z1425⟩,⟨(R u49 Z2588 49),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3769⟩,⟨⟨Z934,(R (R (R Z5645 u62 62) u112 112) u126 126),Z934,Z934⟩,⟨(R (R Z1622 u87 87) u93 93),Z6518,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2968 u62 62),Z7543,(R Z2968 u62 62),(R Z2968 u62 62)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4983 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,Z5960,Z1139,Z1139⟩,⟨Z2205,Z6946,Z2205,Z2205⟩,Z3357⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R (R Z5167 u78 78) u102 102) u112 112),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1326,Z6154,Z1326,Z1326⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7186 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩,⟨⟨(R u109 Z657 109),(R Z5377 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1488,(R Z6356 u88 88),Z1488,Z1488⟩,⟨(R u120 Z2659 120),(R (R Z7359 u16 16) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3843⟩,⟨⟨Z992,(R (R Z5696 u62 62) u126 126),Z992,Z992⟩,⟨(R (R Z1674 u92 92) u128 128),Z6584,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨Z2999,Z7601,Z2999,Z2999⟩,Z4424⟩⟩,⟨⟨⟨Z88,(R (R Z5019 u62 62) u126 126),Z88,Z88⟩,⟨(R u23 Z1157 23),Z5998,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u107 Z2234 107),(R Z6974 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3454⟩,⟨⟨Z471,(R (R Z5206 u62 62) u126 126),Z471,Z471⟩,⟨(R Z1357 u92 92),(R Z6196 u92 92),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2509 113),Z7240,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3660⟩,⟨⟨Z775,(R Z5411 u112 112),Z775,Z775⟩,⟨(R Z1545 u62 62),(R Z6402 u88 88),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u113 Z2718 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3883⟩,⟨⟨Z1008,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1008,Z1008⟩,⟨(R (R Z1778 u100 100) u102 102),Z6674,(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨Z3052,(R Z7655 u88 88),Z3052,Z3052⟩,Z4580⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5068 u78 78) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1266,Z6052,Z1266,Z1266⟩,⟨(R u107 Z2271 107),(R Z7054 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3501⟩,⟨⟨Z512,(R (R Z5275 u62 62) u126 126),Z512,Z512⟩,⟨(R Z1408 u92 92),(R (R Z6248 u16 16) u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2530 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3721⟩,⟨⟨Z904,Z5496,Z904,Z904⟩,⟨(R u23 Z1583 23),(R Z6450 u88 88),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u120 Z2815 120),Z7464,(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z4128 u78 78)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z5781 u62 62) u112 112) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u45 Z1892 45),(R Z6768 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u109 Z3143 109),(R Z7738 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R (R Z4722 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4944 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1111,(R (R (R Z5852 u62 62) u103 103) u126 126),Z1111,Z1111⟩,⟨Z2172,Z6904,Z2172,Z2172⟩,Z3321⟩,⟨⟨Z247,(R Z5124 u78 78),Z247,Z247⟩,⟨Z1314,Z6120,Z1314,Z1314⟩,⟨(R u109 Z2327 109),Z7138,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3583⟩,⟨⟨(R Z591 u16 16),Z5353,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1429,Z6322,Z1429,Z1429⟩,⟨(R u113 Z2614 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩,⟨⟨Z970,(R Z5653 u93 93),Z970,Z970⟩,⟨Z1626,(R Z6536 u92 92),Z1626,Z1626⟩,⟨Z2976,(R Z7570 u88 88),Z2976,Z2976⟩,(R (R Z4248 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4989 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),Z5972,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2216 43),Z6960,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3378⟩,⟨⟨(R u72 Z384 72),(R (R (R Z5173 u78 78) u103 103) u112 112),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1339,Z6164,Z1339,Z1339⟩,⟨(R u49 Z2490 49),Z7200,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3619⟩,⟨⟨(R Z694 u16 16),(R (R Z5385 u100 100) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1519,Z6366,Z1519,Z1519⟩,⟨(R u120 Z2667 120),(R Z7366 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3849⟩,⟨⟨Z996,(R (R Z5705 u62 62) u126 126),Z996,Z996⟩,⟨Z1678,Z6592,Z1678,Z1678⟩,⟨(R u43 Z3018 43),Z7608,(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5031 u102 102) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1161 23),Z6012,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2240 107),(R Z6979 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3462⟩,⟨⟨Z480,(R (R Z5245 u62 62) u126 126),Z480,Z480⟩,⟨Z1362,Z6206,Z1362,Z1362⟩,⟨(R u113 Z2515 113),Z7258,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3684⟩,⟨⟨(R u72 Z811 72),(R Z5443 u93 93),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z6412 u92 92),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2726 113),(R Z7430 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4056⟩,⟨⟨Z1025,(R (R (R Z5750 u62 62) u93 93) u126 126),Z1025,Z1025⟩,⟨(R Z1782 u102 102),Z6682,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z3067,(R Z7663 u88 88),Z3067,Z3067⟩,(R (R (R Z4614 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5077 u78 78) u93 93),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1279,Z6066,Z1279,Z1279⟩,⟨(R u45 Z2299 45),(R Z7065 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3522⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5290 u62 62) u102 102) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1412,(R Z6260 u16 16),Z1412,Z1412⟩,⟨(R u113 Z2550 113),(R Z7317 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3735⟩,⟨⟨Z908,(R (R Z5508 u62 62) u126 126),Z908,Z908⟩,⟨(R u23 Z1587 23),(R Z6458 u88 88),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7503 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(R (R Z4146 u78 78) u93 93)⟩,⟨⟨Z1095,(R (R (R (R Z5809 u62 62) u100 100) u112 112) u126 126),Z1095,Z1095⟩,⟨Z1962,(R Z6794 u88 88),Z1962,Z1962⟩,⟨Z3237,Z7778,Z3237,Z3237⟩,(R (R Z4730 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4910 u78 78) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1100,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1100,Z1100⟩,⟨(R Z2020 u40 40),Z6809,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u1 Z195 1),(R Z5085 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1302 u93 93),Z6084,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u45 Z2307 45),Z7092,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3557⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5305 u62 62) u112 112) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1418,(R Z6284 u16 16),Z1418,Z1418⟩,⟨(R u113 Z2555 113),(R Z7324 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3760⟩,⟨⟨Z924,(R (R (R Z5623 u62 62) u100 100) u126 126),Z924,Z924⟩,⟨(R u23 Z1592 23),(R Z6480 u88 88),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2924 113),(R Z7522 u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩,(R (R (R Z4182 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4958 u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1126,(R (R (R Z5866 u62 62) u112 112) u126 126),Z1126,Z1126⟩,⟨Z2193,(R (R Z6920 u16 16) u88 88),Z2193,Z2193⟩,Z3326⟩,⟨⟨(R u72 Z276 72),(R (R Z5138 u78 78) u93 93),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1319,Z6134,Z1319,Z1319⟩,⟨(R u45 Z2334 45),(R Z7173 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3591⟩,⟨⟨(R Z614 u92 92),(R Z5363 u93 93),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1434,Z6336,Z1434,Z1434⟩,⟨Z2648,(R Z7344 u16 16),Z2648,Z2648⟩,Z3813⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5661 u62 62) u93 93) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1636,(R Z6554 u92 92),Z1636,Z1636⟩,⟨Z2992,Z7579,Z2992,Z2992⟩,(R Z4296 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5002 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1150 23),(R Z5982 u88 88),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u107 Z2226 107),Z6966,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3418⟩,⟨⟨(R u104 (R u72 Z394 72) 104),(R (R (R (R Z5185 u62 62) u78 78) u112 112) u126 126),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1350,Z6182,Z1350,Z1350⟩,⟨(R u49 Z2499 49),(R Z7217 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3637⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5395 u62 62) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1525,Z6382,Z1525,Z1525⟩,⟨(R u49 Z2682 49),(R Z7401 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3864⟩,⟨⟨Z1001,(R Z5714 u93 93),Z1001,Z1001⟩,⟨Z1731,Z6618,Z1731,Z1731⟩,⟨(R u107 Z3035 107),(R (R Z7643 u88 88) u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩,(R (R Z4508 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5044,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1168 23),Z6022,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2246 43),Z7002,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3488⟩,⟨⟨Z500,(R Z5258 u93 93),Z500,Z500⟩,⟨Z1383,Z6226,Z1383,Z1383⟩,⟨(R u49 Z2523 49),(R Z7296 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5471 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,Z6424,Z1576,Z1576⟩,⟨(R (R Z2758 u56 56) u62 62),(R Z7448 u92 92),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩,Z4100⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5762 u102 102),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1852,Z6702,Z1852,Z1852⟩,⟨(R (R Z3100 u92 92) u128 128),Z7697,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩,(R (R (R Z4666 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1104,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1104,Z1104⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6839 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3263⟩,⟨⟨(R u65 Z226 65),(R (R Z5091 u78 78) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z6104,Z1307,Z1307⟩,⟨(R u45 Z2312 45),(R (R Z7108 u88 88) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3569⟩,⟨⟨Z565,(R (R Z5325 u62 62) u126 126),Z565,Z565⟩,⟨Z1422,Z6300,Z1422,Z1422⟩,⟨Z2575,(R Z7329 u16 16),Z2575,Z2575⟩,Z3764⟩,⟨⟨Z931,Z5640,Z931,Z931⟩,⟨Z1617,(R Z6494 u92 92),Z1617,Z1617⟩,⟨Z2942,Z7534,Z2942,Z2942⟩,Z4204⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4964 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1130,Z5903,Z1130,Z1130⟩,⟨Z2202,Z6937,Z2202,Z2202⟩,Z3349⟩,⟨⟨(R u23 Z320 23),(R (R Z5152 u78 78) u112 112),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1323,Z6144,Z1323,Z1323⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7178 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3602⟩,⟨⟨(R u45 Z622 45),(R Z5373 u100 100),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1471,Z6350,Z1471,Z1471⟩,⟨Z2652,(R (R Z7353 u16 16) u92 92),Z2652,Z2652⟩,Z3823⟩,⟨⟨Z989,(R (R (R Z5685 u62 62) u102 102) u126 126),Z989,Z989⟩,⟨(R Z1646 u16 16),Z6572,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2996,Z7597,Z2996,Z2996⟩,Z4359⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5015,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1154 23),(R Z5992 u92 92),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u107 Z2230 107),(R Z6971 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3439⟩,⟨⟨(R u65 Z437 65),(R Z5197 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u92 92),Z6190,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2506 113),(R Z7229 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3653⟩,⟨⟨Z772,Z5405,Z772,Z772⟩,⟨Z1536,Z6390,Z1536,Z1536⟩,⟨(R u113 Z2712 113),Z7414,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3880⟩,⟨⟨Z1005,(R (R (R (R Z5730 u62 62) u93 93) u102 102) u126 126),Z1005,Z1005⟩,⟨Z1754,Z6640,Z1754,Z1754⟩,⟨(R u107 Z3044 107),(R (R Z7650 u88 88) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R (R (R Z4548 u62 62) u93 93) u126 126)⟩⟩,⟨⟨⟨Z161,(R (R Z5054 u62 62) u126 126),Z161,Z161⟩,⟨(R (R Z1227 u8 8) u56 56),Z6044,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u43 Z2250 43),Z7007,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3495⟩,⟨⟨(R Z508 u78 78),(R Z5267 u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1403,(R Z6240 u16 16),Z1403,Z1403⟩,⟨(R u49 Z2527 49),(R Z7303 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3716⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5486 u62 62) u102 102) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1580 23),Z6440,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7457,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,(R (R Z4116 u62 62) u126 126)⟩,⟨⟨Z1067,(R Z5774 u112 112),Z1067,Z1067⟩,⟨Z1861,Z6739,Z1861,Z1861⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7734 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩,(R (R Z4688 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4939,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5846 u103 103) u112 112),Z1108,Z1108⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6852,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z6114,Z1311,Z1311⟩,⟨(R u109 Z2322 109),Z7125,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3578⟩,⟨⟨(R Z587 u16 16),Z5349,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1426,(R Z6312 u92 92),Z1426,Z1426⟩,⟨(R u113 Z2602 113),(R (R Z7334 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3773⟩,⟨⟨Z936,(R Z5646 u112 112),Z936,Z936⟩,⟨(R Z1623 u87 87),Z6522,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2970,(R Z7567 u88 88),Z2970,Z2970⟩,(R Z4234 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4984 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5962,Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R Z6947 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3359⟩,⟨⟨(R u72 Z380 72),(R (R Z5169 u78 78) u102 102),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1327,Z6158,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7191,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3615⟩,⟨⟨(R u109 Z659 109),Z5379,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1489,Z6358,Z1489,Z1489⟩,⟨(R u120 Z2661 120),(R (R Z7360 u16 16) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3845⟩,⟨⟨Z993,(R Z5699 u112 112),Z993,Z993⟩,⟨(R (R Z1675 u88 88) u128 128),Z6586,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R u43 Z3005 43),Z7602,(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4436 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5024 u100 100) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1158 23),Z6000,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u107 Z2235 107),(R Z6975 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3456⟩,⟨⟨Z472,Z5207,Z472,Z472⟩,⟨(R Z1359 u92 92),Z6198,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2511 113),Z7246,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3674⟩,⟨⟨Z776,(R (R Z5415 u62 62) u126 126),Z776,Z776⟩,⟨Z1556,(R Z6404 u88 88),Z1556,Z1556⟩,⟨(R u113 Z2719 113),(R Z7425 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3884⟩,⟨⟨Z1009,(R (R Z5744 u93 93) u112 112),Z1009,Z1009⟩,⟨(R (R Z1779 u100 100) u102 102),Z6676,(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R u64 Z3063 64),(R Z7656 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (R Z4582 u62 62) u126 126)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1275,(R Z6056 u88 88),Z1275,Z1275⟩,⟨(R u107 Z2272 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3503⟩,⟨⟨(R u43 Z519 43),Z5276,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1409 u92 92),(R (R Z6253 u16 16) u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2531 49),(R (R Z7310 u16 16) u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3722⟩,⟨⟨Z905,(R (R Z5497 u62 62) u126 126),Z905,Z905⟩,⟨Z1584,(R Z6452 u88 88),Z1584,Z1584⟩,⟨(R u120 Z2818 120),(R Z7489 u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z4140 u78 78)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5786 u62 62) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u45 Z1904 45),(R Z6770 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u109 Z3145 109),(R Z7739 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R (R Z4724 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4946,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R (R (R Z5855 u62 62) u112 112) u126 126),Z1112,Z1112⟩,⟨Z2175,(R Z6905 u88 88),Z2175,Z2175⟩,Z3322⟩,⟨⟨Z267,(R (R (R Z5125 u62 62) u78 78) u126 126),Z267,Z267⟩,⟨Z1315,(R Z6124 u88 88),Z1315,Z1315⟩,⟨(R u109 Z2328 109),Z7140,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3585⟩,⟨⟨Z602,(R Z5355 u102 102),Z602,Z602⟩,⟨Z1430,Z6329,Z1430,Z1430⟩,⟨(R u113 Z2616 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3797⟩,⟨⟨Z971,(R (R Z5654 u93 93) u100 100),Z971,Z971⟩,⟨Z1627,(R Z6540 u92 92),Z1627,Z1627⟩,⟨Z2982,(R Z7571 u88 88),Z2982,Z2982⟩,Z4252⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4991 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z5974,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2219 43),(R Z6961 u92 92),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3380⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R (R (R (R Z5176 u62 62) u78 78) u103 103) u126 126),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1340,(R Z6170 u16 16),Z1340,Z1340⟩,⟨(R u49 Z2491 49),Z7202,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3620⟩,⟨⟨(R Z695 u16 16),(R Z5387 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1520,Z6368,Z1520,Z1520⟩,⟨Z2669,(R Z7367 u16 16),Z2669,Z2669⟩,Z3854⟩,⟨⟨Z997,(R (R Z5707 u62 62) u126 126),Z997,Z997⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6594,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u43 Z3019 43),Z7609,(R u43 Z3019 43),(R u43 Z3019 43)⟩,(R Z4470 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5034 u62 62) u102 102) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1162 23),Z6014,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u107 Z2241 107),(R Z6980 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3463⟩,⟨⟨Z483,(R Z5247 u93 93),Z483,Z483⟩,⟨Z1364,Z6214,Z1364,Z1364⟩,⟨(R u113 Z2516 113),Z7261,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3686⟩,⟨⟨(R u72 Z820 72),Z5451,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1572,Z6414,Z1572,Z1572⟩,⟨Z2731,(R Z7434 u92 92),Z2731,Z2731⟩,Z4059⟩,⟨⟨Z1031,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1031,Z1031⟩,⟨Z1784,Z6690,Z1784,Z1784⟩,⟨(R u64 Z3070 64),(R Z7688 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R (R (R Z4616 u62 62) u100 100) u126 126)⟩⟩,⟨⟨⟨Z181,(R Z5078 u78 78),Z181,Z181⟩,⟨Z1283,Z6068,Z1283,Z1283⟩,⟨(R u45 Z2300 45),Z7073,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3546⟩,⟨⟨(R u107 Z547 107),(R (R Z5293 u103 103) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1414,(R Z6264 u16 16),Z1414,Z1414⟩,⟨(R u113 Z2551 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3737⟩,⟨⟨Z920,(R Z5593 u112 112),Z920,Z920⟩,⟨Z1588,(R Z6460 u88 88),Z1588,Z1588⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z7507 u88 88),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R (R Z4148 u78 78) u93 93)⟩,⟨⟨Z1096,(R (R (R Z5814 u62 62) u100 100) u126 126),Z1096,Z1096⟩,⟨(R Z1965 u40 40),(R Z6796 u92 92),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z3248,Z7779,Z3248,Z3248⟩,(R (R Z4732 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4911 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1101,(R (R (R (R Z5830 u62 62) u102 102) u112 112) u126 126),Z1101,Z1101⟩,⟨(R Z2021 u40 40),(R (R Z6819 u88 88) u92 92),(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u1 Z199 1),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1304,Z6092,Z1304,Z1304⟩,⟨(R u45 Z2309 45),Z7098,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3559⟩,⟨⟨(R u107 Z557 107),(R Z5306 u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,Z6294,Z1419,Z1419⟩,⟨(R u113 Z2556 113),(R Z7325 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3761⟩,⟨⟨Z926,(R (R (R Z5630 u62 62) u102 102) u126 126),Z926,Z926⟩,⟨Z1604,(R Z6482 u88 88),Z1604,Z1604⟩,⟨(R u113 Z2928 113),(R Z7526 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R (R Z4184 u62 62) u78 78) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4960,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R Z5867 u112 112),Z1127,Z1127⟩,⟨Z2197,(R Z6928 u16 16),Z2197,Z2197⟩,Z3328⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5143 u78 78) u93 93) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1320,Z6136,Z1320,Z1320⟩,⟨(R u45 Z2336 45),(R Z7175 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3593⟩,⟨⟨(R Z615 u92 92),(R (R Z5368 u93 93) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1435,Z6338,Z1435,Z1435⟩,⟨(R Z2649 u56 56),(R Z7345 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3814⟩,⟨⟨(R Z985 u87 87),(R Z5662 u93 93),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1638 64),(R Z6558 u92 92),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2993 u126 126),(R Z7588 u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩,(R (R Z4306 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5003 u93 93) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1151 23),(R Z5984 u88 88),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u107 Z2227 107),Z6967,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3432⟩,⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z5186 u78 78) u112 112),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1351,Z6184,Z1351,Z1351⟩,⟨(R u49 Z2500 49),Z7219,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3639⟩,⟨⟨(R Z749 u16 16),(R (R Z5398 u103 103) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1527,Z6384,Z1527,Z1527⟩,⟨(R u49 Z2688 49),Z7402,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3866⟩,⟨⟨Z1002,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1002,Z1002⟩,⟨Z1742,Z6620,Z1742,Z1742⟩,⟨(R u107 Z3037 107),(R (R Z7645 u88 88) u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4512⟩⟩,⟨⟨⟨Z139,(R (R Z5045 u62 62) u126 126),Z139,Z139⟩,⟨(R u23 Z1202 23),Z6032,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u43 Z2247 43),Z7004,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3489⟩,⟨⟨Z501,(R (R Z5263 u93 93) u112 112),Z501,Z501⟩,⟨Z1385,Z6228,Z1385,Z1385⟩,⟨(R u49 Z2524 49),(R (R Z7297 u16 16) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3712⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5479 u62 62) u100 100) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1577 23),Z6430,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R (R Z2760 u56 56) u62 62),(R Z7451 u92 92),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩,(R Z4102 u112 112)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5765 u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1853,Z6718,Z1853,Z1853⟩,⟨(R (R Z3101 u92 92) u128 128),Z7702,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩,(R (R (R Z4668 u62 62) u103 103) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4926 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,(R (R Z5838 u103 103) u112 112),Z1105,Z1105⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6843 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u65 Z231 65),(R (R Z5094 u78 78) u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1308,(R Z6108 u16 16),Z1308,Z1308⟩,⟨(R u109 Z2315 109),(R Z7109 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩,⟨⟨Z573,(R Z5343 u100 100),Z573,Z573⟩,⟨Z1423,(R Z6304 u88 88),Z1423,Z1423⟩,⟨(R u49 Z2576 49),(R Z7330 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3765⟩,⟨⟨Z932,(R (R Z5641 u62 62) u126 126),Z932,Z932⟩,⟨(R (R Z1619 u87 87) u93 93),Z6506,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2946,Z7535,Z2946,Z2946⟩,(R Z4210 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4979,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1131,Z5956,Z1131,Z1131⟩,⟨Z2203,Z6938,Z2203,Z2203⟩,Z3351⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1324,Z6150,Z1324,Z1324⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7179 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3603⟩,⟨⟨(R u45 Z628 45),(R Z5374 u102 102),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1477,Z6352,Z1477,Z1477⟩,⟨(R Z2653 u56 56),(R (R Z7354 u16 16) u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3830⟩,⟨⟨Z990,(R (R Z5688 u103 103) u112 112),Z990,Z990⟩,⟨Z1654,Z6574,Z1654,Z1654⟩,⟨(R Z2997 u126 126),Z7598,(R Z2997 u126 126),(R Z2997 u126 126)⟩,(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5016 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1155 23),Z5994,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u107 Z2232 107),(R (R Z6972 u88 88) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3451⟩,⟨⟨(R u65 Z440 65),(R Z5200 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u92 92),Z6192,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2507 113),(R Z7238 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3654⟩,⟨⟨Z773,(R (R Z5406 u62 62) u126 126),Z773,Z773⟩,⟨Z1540,Z6392,Z1540,Z1540⟩,⟨(R u113 Z2713 113),Z7415,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩,⟨⟨Z1006,(R (R (R (R Z5736 u62 62) u93 93) u103 103) u126 126),Z1006,Z1006⟩,⟨Z1755,Z6642,Z1755,Z1755⟩,⟨(R u107 Z3045 107),(R Z7652 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4570 u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5056 u62 62) u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,Z6048,Z1254,Z1254⟩,⟨(R u43 Z2251 43),Z7012,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3496⟩,⟨⟨(R Z510 u78 78),Z5271,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R Z6242 u16 16),Z1404,Z1404⟩,⟨(R u49 Z2528 49),(R Z7305 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3718⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5492 u62 62) u103 103) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u23 Z1581 23),Z6442,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2787,Z7458,Z2787,Z2787⟩,(R Z4124 u78 78)⟩,⟨⟨Z1078,(R (R Z5777 u62 62) u126 126),Z1078,Z1078⟩,⟨(R Z1862 u40 40),(R Z6766 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z3105,(R Z7736 u92 92),Z3105,Z3105⟩,(R (R (R Z4702 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4942,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1109,(R (R (R Z5850 u62 62) u103 103) u126 126),Z1109,Z1109⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6853,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3317⟩,⟨⟨(R u65 Z239 65),(R Z5115 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1312,Z6116,Z1312,Z1312⟩,⟨(R u109 Z2323 109),(R Z7128 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3581⟩,⟨⟨(R Z588 u16 16),(R (R Z5350 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1427,Z6316,Z1427,Z1427⟩,⟨(R u113 Z2605 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3793⟩,⟨⟨(R u23 Z941 23),(R (R Z5650 u62 62) u126 126),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6526,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2971 u62 62),(R (R Z7568 u88 88) u92 92),(R Z2971 u62 62),(R Z2971 u62 62)⟩,(R Z4236 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4985,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,(R Z5966 u16 16),Z1141,Z1141⟩,⟨(R u43 Z2213 43),Z6950,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3373⟩,⟨⟨(R u72 Z381 72),(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1330,Z6160,Z1330,Z1330⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7192 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3616⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5380 u62 62) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1490,(R Z6362 u92 92),Z1490,Z1490⟩,⟨Z2663,(R Z7362 u16 16),Z2663,Z2663⟩,Z3847⟩,⟨⟨Z994,(R (R (R Z5700 u62 62) u112 112) u126 126),Z994,Z994⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6588,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u43 Z3009 43),Z7603,(R u43 Z3009 43),(R u43 Z3009 43)⟩,(R (R Z4462 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5027 u62 62) u100 100) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1159 23),Z6002,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u107 Z2236 107),(R Z6977 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3458⟩,⟨⟨Z475,(R (R Z5220 u62 62) u126 126),Z475,Z475⟩,⟨Z1360,Z6200,Z1360,Z1360⟩,⟨(R u113 Z2512 113),(R Z7248 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3675⟩,⟨⟨(R u72 Z808 72),(R (R Z5417 u62 62) u126 126),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),Z6406,(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2720 113),(R Z7426 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3885⟩,⟨⟨Z1018,(R (R (R (R Z5745 u62 62) u93 93) u112 112) u126 126),Z1018,Z1018⟩,⟨(R (R Z1780 u100 100) u102 102),Z6678,(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨(R u64 Z3064 64),(R Z7657 u88 88),(R u64 Z3064 64),(R u64 Z3064 64)⟩,(R (R Z4584 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5075 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1276,Z6060,Z1276,Z1276⟩,⟨(R u107 Z2278 107),(R (R Z7058 u16 16) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3517⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5283 u62 62) u100 100) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1410 u92 92),(R (R Z6254 u16 16) u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2532 49),(R Z7311 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3724⟩,⟨⟨Z906,(R (R (R Z5501 u62 62) u112 112) u126 126),Z906,Z906⟩,⟨Z1585,(R (R Z6454 u88 88) u92 92),Z1585,Z1585⟩,⟨(R (R Z2839 u87 87) u103 103),Z7492,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩,(R Z4142 u78 78)⟩,⟨⟨(R Z1093 u93 93),(R (R Z5788 u62 62) u126 126),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1905 45),(R Z6772 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z3153 u93 93) u126 126),Z7772,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩,Z4726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4947 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,(R Z5856 u112 112),Z1113,Z1113⟩,⟨Z2176,Z6908,Z2176,Z2176⟩,Z3323⟩,⟨⟨(R Z268 u8 8),(R (R Z5130 u78 78) u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1316,Z6126,Z1316,Z1316⟩,⟨(R u45 Z2330 45),Z7141,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3586⟩,⟨⟨Z606,Z5357,Z606,Z606⟩,⟨Z1431,Z6330,Z1431,Z1431⟩,⟨(R u113 Z2617 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3799⟩,⟨⟨Z972,(R (R Z5656 u93 93) u103 103),Z972,Z972⟩,⟨Z1630,(R Z6542 u92 92),Z1630,Z1630⟩,⟨Z2986,(R Z7573 u88 88),Z2986,Z2986⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4996,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z5976,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2223 43),Z6962,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3412⟩,⟨⟨(R u104 (R u72 Z388 72) 104),(R (R Z5178 u78 78) u112 112),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨Z1341,Z6174,Z1341,Z1341⟩,⟨(R u49 Z2492 49),Z7204,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3632⟩,⟨⟨Z724,(R (R (R Z5388 u62 62) u100 100) u126 126),Z724,Z724⟩,⟨Z1521,Z6370,Z1521,Z1521⟩,⟨(R u120 Z2672 120),(R Z7368 u16 16),(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3858⟩,⟨⟨Z998,(R (R Z5708 u93 93) u100 100),Z998,Z998⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6604,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u107 Z3028 107),Z7610,(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5037 u103 103) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1164 23),Z6016,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2243 43),(R Z6992 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3464⟩,⟨⟨Z488,(R Z5253 u112 112),Z488,Z488⟩,⟨Z1375,Z6218,Z1375,Z1375⟩,⟨(R u113 Z2518 113),Z7263,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩,⟨⟨(R (R Z826 u78 78) u112 112),(R (R Z5452 u62 62) u126 126),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1573,Z6416,Z1573,Z1573⟩,⟨Z2734,Z7435,Z2734,Z2734⟩,Z4076⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5756 u100 100) u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u43 Z1789 43),Z6692,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z3076,(R Z7689 u92 92),Z3076,Z3076⟩,(R Z4620 u100 100)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R Z5080 u78 78) u102 102),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1284,Z6070,Z1284,Z1284⟩,⟨(R u45 Z2301 45),(R Z7083 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3547⟩,⟨⟨(R u107 Z548 107),(R Z5298 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1415,(R Z6276 u16 16),Z1415,Z1415⟩,⟨(R u113 Z2552 113),(R Z7321 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3756⟩,⟨⟨Z921,(R (R Z5596 u62 62) u126 126),Z921,Z921⟩,⟨(R u23 Z1589 23),(R Z6464 u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7509 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R Z4168 u78 78)⟩,⟨⟨Z1097,(R Z5815 u100 100),Z1097,Z1097⟩,⟨Z2008,Z6797,Z2008,Z2008⟩,⟨Z3250,Z7787,Z3250,Z3250⟩,(R Z4905 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4915 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1102,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1102,Z1102⟩,⟨Z2022,(R Z6820 u88 88),Z2022,Z2022⟩,(R Z3261 u128 128)⟩,⟨⟨(R u1 Z200 1),(R Z5087 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1305 u93 93),Z6096,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u45 Z2310 45),Z7099,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3560⟩,⟨⟨(R u107 Z558 107),(R (R Z5310 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1420,Z6296,Z1420,Z1420⟩,⟨(R u113 Z2557 113),(R Z7327 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3762⟩,⟨⟨Z927,(R (R Z5633 u103 103) u112 112),Z927,Z927⟩,⟨Z1605,(R Z6484 u88 88),Z1605,Z1605⟩,⟨(R u113 Z2934 113),Z7531,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨Z35,(R Z4961 u112 112),Z35,Z35⟩,⟨Z1128,(R (R (R Z5868 u62 62) u112 112) u126 126),Z1128,Z1128⟩,⟨Z2200,Z6933,Z2200,Z2200⟩,Z3337⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R (R Z5146 u62 62) u78 78) u93 93) u126 126),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1321,Z6138,Z1321,Z1321⟩,⟨(R u45 Z2338 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3595⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5371 u62 62) u93 93) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1437,Z6340,Z1437,Z1437⟩,⟨(R Z2650 u56 56),(R Z7350 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3816⟩,⟨⟨Z986,(R (R Z5670 u62 62) u126 126),Z986,Z986⟩,⟨(R u64 Z1640 64),(R Z6560 u92 92),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2994 u126 126),(R Z7589 u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩,(R (R Z4308 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5007 u93 93) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1152 23),Z5986,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u107 Z2228 107),Z6968,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3433⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R (R (R Z5190 u62 62) u78 78) u126 126),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1352,(R Z6186 u88 88),Z1352,Z1352⟩,⟨(R u49 Z2502 49),(R Z7227 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3641⟩,⟨⟨Z750,(R (R (R Z5401 u62 62) u103 103) u126 126),Z750,Z750⟩,⟨Z1531,Z6386,Z1531,Z1531⟩,⟨(R u49 Z2694 49),Z7406,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3868⟩,⟨⟨Z1003,(R Z5716 u93 93),Z1003,Z1003⟩,⟨Z1743,Z6634,Z1743,Z1743⟩,⟨(R u107 Z3041 107),(R (R Z7647 u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩,(R Z4532 u93 93)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5049 u62 62) u112 112) u126 126),Z141,Z141⟩,⟨(R u23 Z1203 23),Z6036,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u43 Z2248 43),Z7005,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3491⟩,⟨⟨(R Z506 u78 78),(R Z5265 u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R Z6236 u16 16),Z1397,Z1397⟩,⟨(R u49 Z2525 49),(R Z7298 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3713⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5482 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,Z6434,Z1578,Z1578⟩,⟨(R u120 Z2764 120),Z7454,(R u120 Z2764 120),(R u120 Z2764 120)⟩,(R Z4104 u112 112)⟩,⟨⟨Z1042,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1042,Z1042⟩,⟨(R Z1858 u40 40),(R Z6719 u88 88),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R Z3102 u92 92),Z7703,(R Z3102 u92 92),(R Z3102 u92 92)⟩,(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4932 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,(R (R (R Z5841 u62 62) u103 103) u126 126),Z1106,Z1106⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6849,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u65 Z232 65),(R (R Z5097 u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1309,Z6110,Z1309,Z1309⟩,⟨(R u109 Z2316 109),(R Z7115 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3574⟩,⟨⟨Z579,Z5346,Z579,Z579⟩,⟨Z1424,Z6306,Z1424,Z1424⟩,⟨(R u49 Z2579 49),(R (R Z7332 u16 16) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩,⟨⟨Z933,(R Z5644 u112 112),Z933,Z933⟩,⟨(R (R Z1620 u87 87) u93 93),Z6514,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2962,Z7536,Z2962,Z2962⟩,(R Z4220 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4982 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,Z5958,Z1138,Z1138⟩,⟨Z2204,Z6942,Z2204,Z2204⟩,Z3353⟩,⟨⟨(R u72 Z331 72),(R (R (R (R Z5163 u62 62) u78 78) u100 100) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1325,Z6152,Z1325,Z1325⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7180 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3613⟩,⟨⟨(R u45 Z634 45),Z5376,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1487,(R Z6354 u88 88),Z1487,Z1487⟩,⟨(R Z2654 u56 56),(R (R Z7357 u16 16) u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3842⟩,⟨⟨Z991,(R (R (R Z5691 u62 62) u103 103) u126 126),Z991,Z991⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6582,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R Z2998 u126 126),Z7600,(R Z2998 u126 126),(R Z2998 u126 126)⟩,(R (R Z4364 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5018,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1156 23),Z5996,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u107 Z2233 107),(R Z6973 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3452⟩,⟨⟨Z459,(R Z5203 u112 112),Z459,Z459⟩,⟨(R Z1356 u92 92),(R Z6194 u92 92),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2508 113),Z7239,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3656⟩,⟨⟨Z774,(R (R (R Z5410 u62 62) u112 112) u126 126),Z774,Z774⟩,⟨(R Z1541 u62 62),Z6394,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u113 Z2714 113),Z7419,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3882⟩,⟨⟨Z1007,(R (R Z5738 u93 93) u112 112),Z1007,Z1007⟩,⟨Z1756,Z6646,Z1756,Z1756⟩,⟨Z3047,(R Z7653 u88 88),Z3047,Z3047⟩,(R Z4572 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5067 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1255,Z6050,Z1255,Z1255⟩,⟨(R u43 Z2252 43),Z7042,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3498⟩,⟨⟨(R Z511 u78 78),(R Z5272 u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1407 u92 92),(R Z6244 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2529 49),(R Z7307 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3719⟩,⟨⟨Z883,(R Z5494 u112 112),Z883,Z883⟩,⟨Z1582,Z6444,Z1582,Z1582⟩,⟨(R u23 Z2807 23),Z7459,(R u23 Z2807 23),(R u23 Z2807 23)⟩,(R Z4126 u78 78)⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5780 u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R Z1863 u40 40),(R (R Z6767 u16 16) u88 88),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u45 Z3121 45),(R Z7737 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R (R (R Z4704 u62 62) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4943 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1110,(R Z5851 u103 103),Z1110,Z1110⟩,⟨Z2155,Z6892,Z2155,Z2155⟩,Z3318⟩,⟨⟨Z244,(R Z5117 u78 78),Z244,Z244⟩,⟨Z1313,Z6118,Z1313,Z1313⟩,⟨(R u109 Z2324 109),Z7137,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3582⟩,⟨⟨(R Z590 u16 16),(R Z5352 u93 93),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1428,Z6320,Z1428,Z1428⟩,⟨(R u113 Z2613 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩,⟨⟨Z960,(R (R Z5652 u62 62) u126 126),Z960,Z960⟩,⟨Z1625,(R Z6534 u92 92),Z1625,Z1625⟩,⟨Z2975,(R Z7569 u88 88),Z2975,Z2975⟩,(R (R Z4246 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4986 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),Z5970,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2214 43),(R Z6959 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3375⟩,⟨⟨(R u104 (R u72 Z383 72) 104),(R (R Z5171 u78 78) u102 102),(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1338,Z6162,Z1338,Z1338⟩,⟨(R (R Z2457 u16 16) u40 40),Z7193,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3618⟩,⟨⟨Z688,(R (R Z5382 u100 100) u102 102),Z688,Z688⟩,⟨Z1492,(R Z6364 u92 92),Z1492,Z1492⟩,⟨(R u120 Z2665 120),(R Z7365 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3848⟩,⟨⟨Z995,(R Z5701 u112 112),Z995,Z995⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6590,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u43 Z3015 43),Z7607,(R u43 Z3015 43),(R u43 Z3015 43)⟩,(R (R Z4464 u62 62) u126 126)⟩⟩,⟨⟨⟨Z113,(R Z5030 u102 102),Z113,Z113⟩,⟨(R u23 Z1160 23),Z6010,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2237 107),(R Z6978 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3460⟩,⟨⟨Z478,(R Z5242 u112 112),Z478,Z478⟩,⟨Z1361,Z6202,Z1361,Z1361⟩,⟨(R u113 Z2513 113),(R Z7255 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3680⟩,⟨⟨Z809,(R (R Z5441 u62 62) u126 126),Z809,Z809⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z6410 u92 92),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2725 113),(R Z7429 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,(R Z4052 u78 78)⟩,⟨⟨Z1019,(R (R Z5746 u93 93) u112 112),Z1019,Z1019⟩,⟨(R Z1781 u100 100),Z6680,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u64 Z3065 64),(R Z7658 u88 88),(R u64 Z3065 64),(R u64 Z3065 64)⟩,Z4588⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5076 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1278,(R Z6064 u92 92),Z1278,Z1278⟩,⟨(R u45 Z2298 45),(R Z7059 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3521⟩,⟨⟨(R u43 Z531 43),(R (R Z5287 u102 102) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1411 u92 92),(R (R Z6256 u16 16) u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2549 113),(R Z7312 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3733⟩,⟨⟨Z907,(R (R Z5506 u62 62) u126 126),Z907,Z907⟩,⟨(R u23 Z1586 23),(R (R Z6456 u88 88) u92 92),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u120 Z2867 120),(R (R Z7502 u88 88) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4144 u78 78)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5805 u62 62) u100 100) u126 126),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R Z1939 u102 102) u103 103),Z6784,(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨Z3211,Z7777,Z3211,Z3211⟩,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4950 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z5860 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2177,(R Z6917 u16 16),Z2177,Z2177⟩,Z3324⟩,⟨⟨(R Z270 u8 8),(R Z5132 u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1317,(R Z6130 u92 92),Z1317,Z1317⟩,⟨(R u45 Z2331 45),Z7142,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3587⟩,⟨⟨(R Z612 u92 92),(R Z5358 u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1432,Z6332,Z1432,Z1432⟩,⟨Z2626,(R (R Z7341 u16 16) u88 88),Z2626,Z2626⟩,Z3800⟩,⟨⟨Z982,(R (R Z5658 u93 93) u112 112),Z982,Z982⟩,⟨(R u64 Z1632 64),(R Z6550 u92 92),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2987,(R Z7574 u88 88),Z2987,Z2987⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4997 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1147 u88 88),Z5978,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2224 43),Z6963,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3413⟩,⟨⟨(R u72 Z390 72),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1342,Z6178,Z1342,Z1342⟩,⟨(R u49 Z2495 49),(R Z7215 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3633⟩,⟨⟨(R Z746 u16 16),(R Z5391 u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1522,Z6372,Z1522,Z1522⟩,⟨(R Z2678 u100 100),(R Z7374 u16 16),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3860⟩,⟨⟨Z999,(R (R Z5709 u93 93) u102 102),Z999,Z999⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6614,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u107 Z3031 107),(R (R Z7633 u88 88) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5040 u62 62) u103 103) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1166 23),Z6018,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2244 43),(R Z6997 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3465⟩,⟨⟨Z489,(R (R Z5256 u62 62) u126 126),Z489,Z489⟩,⟨Z1381,Z6220,Z1381,Z1381⟩,⟨(R u113 Z2521 113),(R Z7294 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5459 u93 93) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1574 23),Z6420,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R (R Z2756 u56 56) u62 62),Z7442,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,Z4082⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5758 u100 100),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1833 u100 100) u103 103),Z6694,(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨Z3092,(R Z7694 u92 92),Z3092,Z3092⟩,(R (R (R Z4642 u62 62) u102 102) u126 126)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5082 u78 78),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1290,Z6072,Z1290,Z1290⟩,⟨(R u45 Z2304 45),(R Z7085 u92 92),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3548⟩,⟨⟨(R u107 Z551 107),(R (R Z5301 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1416,(R Z6280 u16 16),Z1416,Z1416⟩,⟨(R u113 Z2553 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3758⟩,⟨⟨Z922,(R (R (R Z5606 u62 62) u93 93) u126 126),Z922,Z922⟩,⟨(R u23 Z1590 23),(R Z6476 u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7512 u92 92),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,(R (R Z4170 u78 78) u112 112)⟩,⟨⟨Z1098,(R (R (R Z5816 u62 62) u100 100) u126 126),Z1098,Z1098⟩,⟨(R Z2017 u40 40),Z6801,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3252,Z7788,Z3252,Z3252⟩,(R Z4906 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25190 ok25190)
