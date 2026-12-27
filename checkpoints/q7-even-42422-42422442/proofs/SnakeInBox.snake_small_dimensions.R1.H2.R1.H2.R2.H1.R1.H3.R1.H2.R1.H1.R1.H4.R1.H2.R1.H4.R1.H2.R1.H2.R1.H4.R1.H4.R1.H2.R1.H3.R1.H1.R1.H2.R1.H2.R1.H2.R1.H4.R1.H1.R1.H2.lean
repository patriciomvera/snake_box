import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32213 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3375481) (lf 548869) (lf 548869)) (node (lf 1053936882281627786) (lf 819747494782418984) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 7600977402648716738632) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 114361021612046) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885787659) (lf 131954482479150) (lf 2885787659) (lf 2885787659)) (node (lf 3825623077) (lf 1144008871808335916) (lf 3825623077) (lf 3825623077)) (node (lf 1827033) (lf 122607358803980) (lf 1827033) (lf 1827033)) (node (lf 136905641205973) (lf 855780697230000164) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12416376981) (lf 116561319559252) (lf 12416376981) (lf 12416376981)) (node (lf 138001528610987) (lf 954876376337989678) (lf 138001528610987) (lf 138001528610987)) (node (lf 2089183) (lf 14161674416) (lf 2089183) (lf 2089183)) (node (lf 14093884496544365527102) (lf 1062963872678117418) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1368103) (lf 1080963973643681822) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 954865381221597242) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454227529) (lf 1062946278210371592) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440955) (lf 129756332261484) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 954855485616947240) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300559) (lf 1117002666804510792) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090831) (lf 846766899831537684) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11610988683) (lf 100066497658934) (lf 11610988683) (lf 11610988683)) (node (lf 93696104730989123407855638) (lf 1080958476085887020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 1004407180038225934) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 114361827098660) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595987) (lf 136350381604984) (lf 2080595987) (lf 2080595987)) (node (lf 35738356211743) (lf 136347764326446) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 950363987328352312) (lf 1892547) (lf 1892547)) (node (lf 2031856) (lf 104466222547006) (lf 2031856) (lf 2031856))) (node (node (lf 22542605918217) (lf 113254932676638) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 9150512904345811009594) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108608430249) (lf 1098992667415445512) (lf 128108608430249) (lf 128108608430249)) (lf 3424585))) (node (node (node (lf 13221568645) (lf 113262784528414) (lf 13221568645) (lf 13221568645)) (node (lf 34637770743847) (lf 1144006672785571880) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178579145) (lf 9150539936938691559502) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 1062946279015677972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13825597574) (lf 102265521143866) (lf 13825597574) (lf 13825597574)) (node (lf 9076653869361651925142) (lf 1144014369366392878) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 950360687451242532) (lf 1007643) (lf 1007643)) (node (lf 16712130745) (lf 855780697364217894) (lf 16712130745) (lf 16712130745))) (node (node (lf 1810581) (lf 1080956277062172702) (lf 1810581) (lf 1810581)) (node (lf 12819316918) (lf 1144014369366474806) (lf 12819316918) (lf 12819316918)) (node (lf 7852564549) (lf 1062972120357503038) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 1062977067220303976) (lf 3178773) (lf 3178773))) (node (node (lf 101716168335497) (lf 112156629106718) (lf 101716168335497) (lf 101716168335497)) (node (lf 7969930299079227113608) (lf 954873077803057216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 846770197829599244) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 94568939257900) (lf 11208351879) (lf 11208351879)) (node (lf 11879678120) (lf 8855256905078282829868) (lf 11879678120) (lf 11879678120)) (node (lf 134705007206597) (lf 1144030862041382996) (lf 134705007206597) (lf 134705007206597)) (node (lf 8892402629997261095088) (lf 9002866873271107174420) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220755) (lf 139651063988288) (lf 1220755) (lf 1220755)) (node (lf 16711622825) (lf 131948912050222) (lf 16711622825) (lf 16711622825)) (node (lf 9224371956932425629850) (lf 1004407181917274154) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615675) (lf 855780697632653354) (lf 8389615675) (lf 8389615675))) (node (node (lf 352291) (lf 102258474074142) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 9371873831031705026614) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 792723703497785352) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 882808893406216248) (lf 3326247) (lf 3326247))) (node (node (lf 8560118005452542083208) (lf 8322285598) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249052438445024641036) (lf 1117005965339246656) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930667) (lf 846777894411108364) (lf 68727060930667) (lf 68727060930667)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 1080956277062221864) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 918844283468480584) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994217999302828) (lf 1062952875682791438) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 11476770955) (lf 13087244334) (lf 11476770955) (lf 11476770955)) (node (lf 7852154917) (lf 9371846803936382615596) (lf 7852154917) (lf 7852154917)) (node (lf 1728711) (lf 122608164110348) (lf 1728711) (lf 1728711)) (node (lf 1117027414004498644) (lf 1098975077108449316) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1220745) (lf 116561319788628) (lf 1220745) (lf 1220745)) (node (lf 9224227824150620029082) (lf 113258019799086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 193520556818520) (lf 129756533489772) (lf 193520556818520) (lf 193520556818520)) (node (lf 17114816751) (lf 882803395311206450) (lf 17114816751) (lf 17114816751))) (node (node (lf 88859811084653856798556166) (lf 102258876825630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 102262903406650) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 8560117987306438590472) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375425) (lf 1071984267280367720) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 1409359877) (lf 1409359877)) (node (lf 130304812916909) (lf 1144006672785080360) (lf 130304812916909) (lf 130304812916909)) (node (lf 131405532717255) (lf 1117002667073142856) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 846767999343181844) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13758734477) (lf 1144014371850010678) (lf 13758734477) (lf 13758734477)) (node (lf 101717107957911) (lf 9372062976718496792620) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 1004392886789505044) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957968363702) (lf 1098981674178215972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1269899) (lf 139648916504700) (lf 1269899) (lf 1269899)) (node (lf 69823350956063) (lf 837769592691966006) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 1098994319904112696) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 129754989985900) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 136347495432222) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 8855392020763685584954) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835899593) (lf 6567779557548658819084) (lf 136904835899593) (lf 136904835899593)) (lf 3359055))) (node (node (node (lf 11074183301) (lf 13087014942) (lf 11074183301) (lf 11074183301)) (node (lf 61027123585067) (lf 927836086473179180) (lf 61027123585067) (lf 61027123585067)) (node (lf 131955422757064) (lf 1117005965339394126) (lf 131955422757064) (lf 131955422757064)) (node (lf 16175194321) (lf 846774596413046804) (lf 16175194321) (lf 16175194321))) (node (node (lf 18253725708) (lf 112163272884288) (lf 18253725708) (lf 18253725708)) (node (lf 1515577) (lf 927843783054671918) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1004407181514620964) (lf 1810635) (lf 1810635)) (node (lf 16712114361) (lf 936846590168416294) (lf 16712114361) (lf 16712114361))) (node (node (lf 12684796045) (lf 94561087356958) (lf 12684796045) (lf 12684796045)) (node (lf 17047216310) (lf 8855337975369133785142) (lf 17047216310) (lf 17047216310)) (node (lf 16443580645) (lf 1098994320709419076) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 846777896961245234) (lf 3473695) (lf 3473695))) (node (node (lf 97318121808009) (lf 1144026463994478622) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 109959484866624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 9002776796880513089548) (lf 7449960491) (lf 7449960491)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 107213927448620) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131953275011240) (lf 837764092986343468) (lf 131953275011240) (lf 131953275011240)) (node (lf 9003002018649834406036) (lf 1144050653250650208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 936839992964333604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1745045) (lf 109964250021960) (lf 1745045) (lf 1745045)) (node (lf 11585104751532957843482) (lf 918844280247222318) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389402717) (lf 1062965521945559082) (lf 8389402717) (lf 8389402717)) (node (lf 17114816699) (lf 1098975077511102506) (lf 17114816699) (lf 17114816699))) (node (node (lf 1400995) (lf 116553870065694) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 954863184882860086) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 792724803009429512) (lf 15638257863) (lf 15638257863)) (node (lf 3309867) (lf 1098981675520393272) (lf 3309867) (lf 3309867))) (node (node (lf 32438747504683) (lf 136347764326430) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082885) (lf 1080980466318344256) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930605) (lf 1071960074803331084) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 97318390292645) (lf 819747495453573160) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898083468) (lf 9150512912042392404040) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 936856484162600974) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624270987) (lf 100066497396790) (lf 13624270987) (lf 13624270987)) (node (lf 7852204053) (lf 9371864818334892130348) (lf 7852204053) (lf 7852204053)) (node (lf 2023647) (lf 950349690858405902) (lf 2023647) (lf 2023647)) (node (lf 8523817079) (lf 936846590034198564) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563844233) (lf 136350381572192) (lf 14563844233) (lf 14563844233)) (node (lf 12685107373) (lf 1117009263874179118) (lf 12685107373) (lf 12685107373)) (node (lf 106994141370981130044981282) (lf 1004403883919212594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17114718399) (lf 1098976177425383474) (lf 17114718399) (lf 17114718399))) (node (node (lf 127004935774343) (lf 954865381221548062) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503777927) (lf 8855337977568157040698) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 1062952875280138248) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3506497) (lf 1044949475510779966) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 107214597963806) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 9150503887250951602216) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1080976068271931468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374734) (lf 8707628896098669903892) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3154370575) (lf 918841538850160698) (lf 3154370575) (lf 3154370575)) (node (lf 135802102669479) (lf 900819985864507438) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885001) (lf 950367283447365652) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 1044949473765949476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269909) (lf 819747494782369822) (lf 1269909) (lf 1269909)) (node (lf 34638576082975) (lf 900819985864589366) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 14161674428) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1062953977476120638) (lf 3293449) (lf 3293449))) (node (node (lf 57728185999369) (lf 927851479636181022) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455598217) (lf 1080966172667281466) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 936838891842076684) (lf 136905372803241) (lf 136905372803241)) (lf 3490127))) (node (node (node (lf 1105927) (lf 136352529055774) (lf 1105927) (lf 1105927)) (node (lf 61026049777679) (lf 94566321864748) (lf 61026049777679) (lf 61026049777679)) (node (lf 1990867) (lf 1144027563506499662) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 846777894947979284) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3422724115) (lf 10939531328) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 1116994970222805038) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056415) (lf 950352991003951142) (lf 2056415) (lf 2056415)) (node (lf 16712016057) (lf 114361827115046) (lf 16712016057) (lf 16712016057))) (node (node (lf 990895282450497676) (lf 900814488306286622) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 21475369022) (lf 918834385984782390) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 846753704886501384) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 855787295239290930) (lf 3195173) (lf 3195173))) (node (node (lf 128104447385737) (lf 1144027563506122782) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 112156629106752) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 855780695619387404) (lf 15906726059) (lf 15906726059)) (lf 3473761))) (node (node (node (lf 11342520455) (lf 10939269166) (lf 11342520455) (lf 11342520455)) (node (lf 102816619585683) (lf 900814488306450476) (lf 102816619585683) (lf 102816619585683)) (node (lf 974937) (lf 122607358771208) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 846770199440212004) (lf 2007157) (lf 2007157))) (node (node (lf 2080563207) (lf 1117004870861127756) (lf 2080563207) (lf 2080563207)) (node (lf 103916399648939) (lf 1117002666804314158) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832804045) (lf 116010423550002) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 882808892466692138) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88255274378863047984037892) (lf 8321875998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377215173) (lf 100063880413238) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 846770197561163784) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 114361961513022) (lf 3277107) (lf 3277107))) (node (node (lf 90068884478223274941366282) (lf 6862963506918730334248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 131948912312384) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 8781505939988143390732) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244399)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 7527109343968265453608) (lf 103915460059301) (lf 103915460059301)) (node (lf 12322920488879339945998) (lf 9150539933640156676168) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 110621361578709332567834702) (lf 1098992667818098702) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1155085) (lf 918841538581725238) (lf 1155085) (lf 1155085)) (node (lf 1387172460662915092) (lf 954857685445673004) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 2023575) (lf 122607358820366) (lf 2023575) (lf 2023575)) (node (lf 17114800375) (lf 936849888569131044) (lf 17114800375) (lf 17114800375))) (node (node (lf 1777849) (lf 139648916504672) (lf 1777849) (lf 1777849)) (node (lf 35738356244527) (lf 136347495694382) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163)) (node (lf 17114800369) (lf 1044936280431722552) (lf 17114800369) (lf 17114800369))) (node (node (lf 8486322021408760414342) (lf 102262903357470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101532535098123534404) (lf 9150503897146556252218) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404873) (lf 936856483759947784) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195205) (lf 1098992671441977412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 13086752798) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 1080956277062631464) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781650092016033906830) (lf 1080976069077368908) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 202317723713644) (lf 855780696156258324) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 9597698182) (lf 107214866743354) (lf 9597698182) (lf 9597698182)) (node (lf 105015642742935) (lf 100062001020974) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 116010289233956) (lf 1007709) (lf 1007709)) (node (lf 16712130805) (lf 792727004045983782) (lf 16712130805) (lf 16712130805))) (node (node (lf 12684845205) (lf 918826688060915742) (lf 12684845205) (lf 12684845205)) (node (lf 69823216672815) (lf 100062001102902) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258149) (lf 130856045215854) (lf 7047258149) (lf 7047258149)) (node (lf 3375377) (lf 1098986073030033476) (lf 3375377) (lf 3375377))) (node (node (lf 128104447402149) (lf 1117002666804314142) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668971721) (lf 1116994970491748410) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063144) (lf 846767998806310924) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 139651063988254) (lf 9597689991) (lf 9597689991)) (node (lf 11142328842320922066958) (lf 7379517379178834346028) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762974726248130400632900) (lf 1144030862041153620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175145169) (lf 114361826967572) (lf 16175145169) (lf 16175145169))) (node (node (lf 7748434236364146507923) (lf 136352529055808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639529) (lf 112155286831150) (lf 8120639529) (lf 8120639529)) (node (lf 1728667) (lf 122607359049770) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 1044949473900167206) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777367054) (lf 1116987273641295902) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 7822347328837284118582) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 6567680476157833232392) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 1098981675117740082) (lf 3162407) (lf 3162407))) (node (node (lf 128105521160329) (lf 116556554731550) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634004080183119200394) (lf 1144026463994478656) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 1062946278478807052) (lf 16846250155) (lf 16846250155)) (lf 3162467))) (node (node (node (lf 13490004101) (lf 116561319460910) (lf 13490004101) (lf 13490004101)) (node (lf 1089973376620322978) (lf 94564442964012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 581655) (lf 950340894631034892) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 9002776810074652622884) (lf 8121131093) (lf 8121131093))) (node (node (lf 1499287) (lf 113262784675918) (lf 1499287) (lf 1499287)) (node (lf 138001394393259) (lf 112156629106734) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 14161510576) (lf 778319) (lf 778319)) (node (lf 1711436585663037532) (lf 1098981674580869162) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1026915284316102818) (lf 900819985864507422) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8412670172896167502018) (lf 1144014369366966326) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 828759097586679816) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 1062957276816310340) (lf 3408183) (lf 3408183))) (node (node (lf 129205167038635) (lf 8855211866882985787432) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724033677) (lf 131949717749824) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 9003074034455920082956) (lf 132507057823949) (lf 132507057823949)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 8633913990596238000266) (lf 837761893560336424) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 7822338331533634011208) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152620) (lf 1098975075632054286) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885804043) (lf 136350381572142) (lf 2885804043) (lf 2885804043)) (node (lf 3825623061) (lf 7822320301741961707564) (lf 3825623061) (lf 3825623061)) (node (lf 1777863) (lf 950357387305697292) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498644) (lf 114361021792292) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237129) (lf 1117009266760155220) (lf 1237129) (lf 1237129)) (node (lf 138001260109995) (lf 113256140750894) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348696) (lf 14966980784) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884494345342271550) (lf 8707908131370195288106) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 30239724216359) (lf 1116992771199516702) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 102261024358458) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 1098975075229401096) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506491) (lf 130855843889262) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 92365419708456) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967751) (lf 109959485063240) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 7010501419716539875348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13758472331) (lf 107214598307894) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407757334) (lf 94566322274348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 116012436537358) (lf 8120901717) (lf 8120901717)) (node (lf 17114783975) (lf 1044938478649671716) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595979) (lf 136352529088632) (lf 2080595979) (lf 2080595979)) (node (lf 69823350956087) (lf 139646433460270) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 1004407182856798264) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 107764757430340) (lf 3162371) (lf 3162371))) (node (node (lf 57727112241189) (lf 116553870213150) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 927843786141843514) (lf 128106595147973) (lf 128106595147973)) (node (lf 136905372803301) (lf 792714907673067532) (lf 136905372803301) (lf 136905372803301)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 116559171977246) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 819749693805674540) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912791199944) (lf 954876379022393422) (lf 114912791199944) (lf 114912791199944)) (node (lf 16175194345) (lf 1071953478270435348) (lf 16175194345) (lf 16175194345))) (node (node (lf 113259295359110) (lf 107214866972730) (lf 113259295359110) (lf 113259295359110)) (node (lf 9076626847213796245654) (lf 102258876825646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 1004403882979688484) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905775456441) (lf 114361021808678) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1548429) (lf 1116985074618007582) (lf 1548429) (lf 1548429)) (node (lf 139650796044470) (lf 7600959378354602573878) (lf 139650796044470) (lf 139650796044470)) (node (lf 7852564517) (lf 1071979319612260414) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 1099005864239333480) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160359) (lf 1080976068271767582) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 109957605818432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 7010528436916257636364) (lf 1925227) (lf 1925227)) (lf 3359067))) (node (node (node (lf 13355835527) (lf 94562496806956) (lf 13355835527) (lf 13355835527)) (node (lf 131953275011240) (lf 9150404810258172526636) (lf 131953275011240) (lf 131953275011240)) (node (lf 134704470204565) (lf 131949717749856) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 1098992668220751892) (lf 1990771) (lf 1990771))) (node (node (lf 14295408787) (lf 109964249792584) (lf 14295408787) (lf 14295408787)) (node (lf 136351858475176) (lf 136347495432238) (lf 136351858475176) (lf 136351858475176)) (node (lf 1810525) (lf 950367284923760682) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 882802295396925482) (lf 8523833403) (lf 8523833403))) (node (node (lf 417827) (lf 4295344158) (lf 417827) (lf 417827)) (node (lf 55531042054213) (lf 954863183003811894) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 6789140484234552836104) (lf 7449927719) (lf 7449927719)) (node (lf 3162411) (lf 114361827262520) (lf 3162411) (lf 3162411))) (node (node (lf 8560118009301034123400) (lf 139646433230878) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249124496039062568972) (lf 113258019799104) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129722712141) (lf 8707691942095406694412) (lf 62129722712141) (lf 62129722712141)) (lf 3309929)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 1116985074618056744) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707800064226900869260) (lf 7822347338732888768584) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 1098981672701820942) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 139651063988270) (lf 13624254603) (lf 13624254603)) (node (lf 7852154901) (lf 918828888426643500) (lf 7852154901) (lf 7852154901)) (node (lf 2023635) (lf 950363984375562252) (lf 2023635) (lf 2023635)) (node (lf 134706416615636) (lf 6789203550022498926628) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1515669) (lf 1144030864524427348) (lf 1515669) (lf 1515669)) (node (lf 9224227824150619963546) (lf 1144027563506122798) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 843877) (lf 130856045117550) (lf 843877) (lf 843877)) (node (lf 17114816703) (lf 1044932981896839218) (lf 17114816703) (lf 17114816703))) (node (node (lf 88859811120682653817520134) (lf 900822184887795742) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 1144016568389730362) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 882808890184990728) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408193) (lf 1071986466303623276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483101701) (lf 92369915805726) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 7822320299542938452008) (lf 130304007577741) (lf 130304007577741)) (node (lf 113813078204559) (lf 1144024264971616328) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 936839991890591764) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891447050372) (lf 102265520652346) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802102669491) (lf 1144008871808827436) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368585) (lf 950352989795991572) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 936853187104063524) (lf 2039929) (lf 2039929))) (node (node (lf 1532059) (lf 139651063988348) (lf 1532059) (lf 1532059)) (node (lf 34638576148527) (lf 9150422830154240180278) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990851) (lf 1099000916973879352) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 130854501613678) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 8322023454) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 9150539925943575281722) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 6789140486433576091660) (lf 136904835899561) (lf 136904835899561)) (lf 3408207))) (node (node (node (lf 13221666949) (lf 131952334995486) (lf 13221666949) (lf 13221666949)) (node (lf 61026049810447) (lf 954857684640055340) (lf 61026049810447) (lf 61026049810447)) (node (lf 696403) (lf 113258019946574) (lf 696403) (lf 696403)) (node (lf 16175194289) (lf 7010564470111323176980) (lf 16175194289) (lf 16175194289))) (node (node (lf 18253725704) (lf 113262784528448) (lf 18253725704) (lf 18253725704)) (node (lf 4362543159) (lf 954865381221548078) (lf 4362543159) (lf 4362543159)) (node (lf 2056413) (lf 122609506484260) (lf 2056413) (lf 2056413)) (node (lf 136905641238713) (lf 846777896155938854) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832279693) (lf 819749693805658142) (lf 14832279693) (lf 14832279693)) (node (lf 175926223028280) (lf 9150485880549023481910) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 134154580263028) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 7010591508201761865778) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289445) (lf 113256140750878) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 1144024264971190336) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 801737500090843148) (lf 16040960235) (lf 16040960235)) (lf 3375457))) (node (node (node (lf 1122313) (lf 107214597963822) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9150422824656682041388) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 139646433460320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 792727003911766052) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408773) (lf 1144024269602144328) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559987) (lf 927851479636181038) (lf 105016045559987) (lf 105016045559987)) (node (lf 6241820749) (lf 1071972721200316458) (lf 6241820749) (lf 6241820749)) (node (lf 16846315707) (lf 8707664936990316838954) (lf 16846315707) (lf 16846315707))) (node (node (lf 1466531) (lf 6442827806) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 9371900852629469298742) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257831) (lf 846767998537875464) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 936856486981173304) (lf 3359023) (lf 3359023))) (node (node (lf 25841543503883) (lf 139646433460254) (lf 25841543503883) (lf 25841543503883)) (node (lf 130306155323595) (lf 1117009263874179136) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 1098981672567603212) (lf 62129722466349) (lf 62129722466349)) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 103915728511147) (lf 819747497601056808) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 927851482723237960) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 1044949472289554446) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11476885643) (lf 100060054945846) (lf 11476885643) (lf 11476885643)) (node (lf 7852040213) (lf 9150512896649229615148) (lf 7852040213) (lf 7852040213)) (node (lf 1826967) (lf 950352989393338382) (lf 1826967) (lf 1826967)) (node (lf 8121147447) (lf 8707664933691781955620) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139157) (lf 136352529055840) (lf 14564139157) (lf 14564139157)) (node (lf 12685099180) (lf 116556554731566) (lf 12685099180) (lf 12685099180)) (node (lf 1892581) (lf 116011094655026) (lf 1892581) (lf 1892581)) (node (lf 140204578824383) (lf 103366442483768) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 819747502366670982) (lf 102261024309278) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486430125394151096454) (lf 9150485882748046737466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 1071960074534895624) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522881) (lf 1062963874020294718) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 102265520603166) (lf 4630618117) (lf 4630618117)) (node (lf 130304812884109) (lf 9371864816135868874792) (lf 130304812884109) (lf 130304812884109)) (node (lf 8191291231262545068174) (lf 1117004865827766348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788341966) (lf 801737500627714068) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 5301854223) (lf 954865386523361338) (lf 5301854223) (lf 5301854223)) (node (lf 105015642841255) (lf 918834384642424878) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777865) (lf 122609506353172) (lf 1777865) (lf 1777865)) (node (lf 13872496543863466033208) (lf 1062963872275464228) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1269901) (lf 837761893560287262) (lf 1269901) (lf 1269901)) (node (lf 69823216705583) (lf 918834384642506806) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315726437) (lf 14966980796) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 1098982774495150142) (lf 3178765) (lf 3178765))) (node (node (lf 97318121824421) (lf 954873077803057182) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906181) (lf 1116994970223116346) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 8707601870102859120652) (lf 132506789159081) (lf 132506789159081)) (lf 3539279))) (node (node (node (lf 1006706695) (lf 10939760670) (lf 1006706695) (lf 1006706695)) (node (lf 61027123585039) (lf 1144008871808188460) (lf 61027123585039) (lf 61027123585039)) (node (lf 1728659) (lf 1080980466318442580) (lf 1728659) (lf 1728659)) (node (lf 16175177937) (lf 936849887495389204) (lf 16175177937) (lf 16175177937))) (node (node (lf 12013707411) (lf 13087014976) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 102262903357486) (lf 66524279136297) (lf 66524279136297)) (node (lf 1826971) (lf 116010289250342) (lf 1826971) (lf 1826971)) (node (lf 16711884985) (lf 1044938478783889446) (lf 16711884985) (lf 16711884985))) (node (node (lf 10551960965571011592206) (lf 918828887084204062) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 8855355989767643299894) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676901) (lf 936825697433911304) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 114361827213362) (lf 3227941) (lf 3227941))) (node (node (lf 101716705222793) (lf 116554675683358) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758980235) (lf 1080976068271767616) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 882802293383659532) (lf 16846282987) (lf 16846282987)) (lf 3490145))) (node (node (node (lf 13490004103) (lf 13086752814) (lf 13490004103) (lf 13490004103)) (node (lf 133603213631667) (lf 918828887084367916) (lf 133603213631667) (lf 133603213631667)) (node (lf 729111) (lf 116011094310920) (lf 729111) (lf 729111)) (node (lf 68727329415253) (lf 7010528450110397169700) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691241495) (lf 112163273277516) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648923) (lf 109959484866606) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810645) (lf 122607493316658) (lf 1810645) (lf 1810645)) (node (lf 1711436586065756268) (lf 114361827147818) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 95119098552453) (lf 139646432821278) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 1144014369366736950) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 936842190108573704) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 1062953978281427006) (lf 3391797) (lf 3391797))) (node (node (lf 90068884532266470469812234) (lf 774711499179786280) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871693) (lf 136347495694400) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 936856484028383244) (lf 132507057873101) (lf 132507057873101)) (lf 3342703)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 837761896110571560) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339913230) (lf 954873080487510088) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 110621361578709332567834670) (lf 792723704303091732) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5167489029) (lf 927848737836482614) (lf 5167489029) (lf 5167489029)) (node (lf 1499191) (lf 8855392013067104190508) (lf 1499191) (lf 1499191)) (node (lf 9076798002143725928598) (lf 950360685974847502) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130791) (lf 8707691955289546227748) (lf 16712130791) (lf 16712130791))) (node (node (lf 14564139145) (lf 139651063988320) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244511) (lf 8322285614) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 1098994319501459506) (lf 1876131) (lf 1876131)) (node (lf 2081016) (lf 1062950678941237304) (lf 2081016) (lf 2081016))) (node (node (lf 1035927981061849222) (lf 1144016568389681182) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101460469257547055112) (lf 918836586887086138) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 132506789404841) (lf 1044949471886901256) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227973) (lf 1099008065410072684) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 109962102112286) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 1116985074618466344) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 1117004866096398412) (lf 114912858317001) (lf 114912858317001)) (node (lf 202317723713640) (lf 882802293920530452) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 113259295359110) (lf 1080971125435793466) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322663) (lf 1080963973643681838) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 122607359000612) (lf 761883) (lf 761883)) (node (lf 136905775554793) (lf 8707628905994274553894) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12684845197) (lf 927833887449874462) (lf 12684845197) (lf 12684845197)) (node (lf 69823216672799) (lf 1080963973643763766) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852630117) (lf 134154580099188) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 127557308907624) (lf 3457297) (lf 3457297))) (node (node (lf 101716705222823) (lf 109959484866590) (lf 101716705222823) (lf 101716705222823)) (node (lf 119311039013001) (lf 1144016568390221882) (lf 119311039013001) (lf 119311039013001)) (node (lf 8855486620552901755048) (lf 792727002301153292) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473749))) (node (node (node (lf 11208302727) (lf 107213658521640) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 7527091331768779194412) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762089264516544363790356) (lf 1080980467123880020) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175145137) (lf 1062952876085444628) (lf 16175145137) (lf 16175145137))) (node (node (lf 1220629) (lf 10939760704) (lf 1220629) (lf 1220629)) (node (lf 12416639145) (lf 113254932676654) (lf 12416639145) (lf 12416639145)) (node (lf 2056395) (lf 950357389318963242) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 801737502104109098) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572064459407374) (lf 94566321848350) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 927841585239539766) (lf 1630403) (lf 1630403)) (node (lf 9003074085041038983332) (lf 936826796945555464) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 9002866889763781591090) (lf 3211559) (lf 3211559))) (node (node (lf 6789194545579406164104) (lf 1144030862041055262) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 954876376337989696) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1098975075497836556) (lf 15772246187) (lf 15772246187)) (lf 3260771))) (node (node (node (lf 13490266249) (lf 10939531310) (lf 13490266249) (lf 13490266249)) (node (lf 1089971177395601554) (lf 1080958476085624876) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 974871) (lf 1004392886252634124) (lf 974871) (lf 974871)) (node (lf 68727329300565) (lf 801737501701455908) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282159251) (lf 1117005970372755534) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 1080976068271767598) (lf 105015911276715) (lf 105015911276715)) (node (lf 1040479) (lf 14966816944) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 936853187506716714) (lf 2089087) (lf 2089087))) (node (node (lf 8412490009117514285188) (lf 918834384642424862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7822338331541218279556) (lf 900822184887844922) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 103365905285128) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 1071964476071067716) (lf 3506487) (lf 3506487))) (node (node (lf 129204227498123) (lf 9150359772062875484200) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306960662733) (lf 136347764326464) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823917) (lf 936842190511226894) (lf 132507057823917) (lf 132507057823917)) (lf 3506545))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578863022218) (lf 927833887449923624) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 918844281589432392) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218401956012) (lf 855787292823371790) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 9597722763) (lf 136352529055790) (lf 9597722763) (lf 9597722763)) (node (lf 7852204083) (lf 900814489917128748) (lf 7852204083) (lf 7852204083)) (node (lf 2023641) (lf 950360685840629772) (lf 2023641) (lf 2023641)) (node (lf 136355885498596) (lf 1044931881579905060) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1515671) (lf 1117009268907638868) (lf 1515671) (lf 1515671)) (node (lf 7010609527555859234970) (lf 1080977167783411758) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1585320401457348696) (lf 127557510234216) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 9003074050948594499626) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88858040197222780681601030) (lf 100063880069150) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302198343) (lf 1080966172667019322) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 936846588155150344) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 134154378772596) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (node (lf 130304007577765) (lf 1116985074618204200) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858267791) (lf 1144024264971386952) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 936838892378947604) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11610988677) (lf 1116999922186387510) (lf 11610988677) (lf 11610988677)) (node (lf 105015777091763) (lf 1144008871808598060) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288969) (lf 1071979316391034894) (lf 6510288969) (lf 6510288969)) (node (lf 17114783927) (lf 1062952877159186468) (lf 17114783927) (lf 17114783927))) (node (node (lf 3959676955) (lf 1144050655733727352) (lf 3959676955) (lf 3959676955)) (node (lf 35738356146207) (lf 837769590544482358) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 116012436881464) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 13960183984) (lf 3252619) (lf 3252619))) (node (node (lf 31338833174537) (lf 6442975262) (lf 31338833174537) (lf 31338833174537)) (node (lf 110514274869385) (lf 9371873833230728282170) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 8707529812508821061644) (lf 132506789388489) (lf 132506789388489)) (lf 3391821))) (node (node (node (lf 11074117765) (lf 116561319460894) (lf 11074117765) (lf 11074117765)) (node (lf 61026049810471) (lf 837764092583591980) (lf 61026049810471) (lf 61026049810471)) (node (lf 131955422773452) (lf 9371900865823608832078) (lf 131955422773452) (lf 131955422773452)) (node (lf 132507192074449) (lf 1098975076034707476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1006739465) (lf 1144016570873266234) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651826838) (lf 900822184887795758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 116011094540324) (lf 1827037) (lf 1827037)) (node (lf 16712114409) (lf 1044931881714122790) (lf 16712114409) (lf 16712114409))) (node (node (lf 1810573) (lf 92367298560030) (lf 1810573) (lf 1810573)) (node (lf 139650796044470) (lf 7822320307239519846454) (lf 139650796044470) (lf 139650796044470)) (node (lf 6778560549) (lf 1099000917376532542) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 1099008063262589036) (lf 3408159) (lf 3408159))) (node (node (lf 128104447402121) (lf 1117004865827602462) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1080973869248479296) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 7231889365801174908940) (lf 7449976939) (lf 7449976939)) (lf 3391835))) (node (node (node (lf 11208417415) (lf 107213926957100) (lf 11208417415) (lf 11208417415)) (node (lf 16107577516) (lf 819749698503360556) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834406084) (lf 1144046255204073568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 792724804888477732) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 1117002671837872200) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 8322023470) (lf 1531963) (lf 1531963)) (node (lf 6510321749) (lf 116012436766762) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 1044931881982558250) (lf 17114816755) (lf 17114816755))) (node (node (lf 1351843) (lf 109955994992670) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 8855392018564662329398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 846766899026231304) (lf 16040927463) (lf 16040927463)) (node (lf 3195179) (lf 1062952878501363768) (lf 3195179) (lf 3195179))) (node (node (lf 8560118009301034107016) (lf 131949717749790) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12249124504285601153036) (lf 1144027563506122816) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68726792478765) (lf 114361826902028) (lf 68726792478765) (lf 68726792478765)) (lf 3342697)))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 92367298609192) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898132620) (lf 927851480844189768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929839) (lf 936853185627668494) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403045515) (lf 837769597188259894) (lf 10403045515) (lf 10403045515)) (node (lf 3825508373) (lf 9150503889449974857772) (lf 3825508373) (lf 3825508373)) (node (lf 1728663) (lf 1004407179904008204) (lf 1728663) (lf 1728663)) (node (lf 136355885383892) (lf 846774597486788644) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1777813) (lf 1144030866671910996) (lf 1777813) (lf 1777813)) (node (lf 9224218816401005428890) (lf 116554675683374) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 876645) (lf 134154580000884) (lf 876645) (lf 876645)) (node (lf 17114783983) (lf 1062947380406353970) (lf 17114783983) (lf 17114783983))) (node (node (lf 100616656707719) (lf 918836583665713182) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503843527) (lf 7600959380553625829434) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820872) (lf 114361826869256) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440961) (lf 1099008064067895404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 13086605342) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 900812290893873192) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 954875277631717452) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374758) (lf 792727002838024212) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1171471) (lf 107214866481210) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 837769590141796398) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885013) (lf 116010289102868) (lf 16711885013) (lf 16711885013)) (node (lf 66528306077753) (lf 8707718976887310499876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 774711497837576222) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148511) (lf 837769594571014198) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990819) (lf 116011228954686) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 134153036497012) (lf 3178761) (lf 3178761))) (node (node (lf 57728185999397) (lf 139646432968734) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013061) (lf 954865383906115642) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 846766899294666764) (lf 128108474212521) (lf 128108474212521)) (lf 3440975))) (node (node (node (lf 13221798021) (lf 131954482479134) (lf 13221798021) (lf 13221798021)) (node (lf 34637770711055) (lf 94564442816556) (lf 34637770711055) (lf 34637770711055)) (node (lf 1745107) (lf 1144027563506270286) (lf 1745107) (lf 1745107)) (node (lf 132507191877809) (lf 936846588960456724) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18253709320) (lf 116559171977280) (lf 18253709320) (lf 18253709320)) (node (lf 8120639543) (lf 102261024309294) (lf 8120639543) (lf 8120639543)) (node (lf 1810587) (lf 1098994318561935396) (lf 1810587) (lf 1810587)) (node (lf 136905641107641) (lf 936849888703348774) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14832607381) (lf 837764092583575582) (lf 14832607381) (lf 14832607381)) (node (lf 175926223028280) (lf 900819989354315830) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241445) (lf 1099008065611399276) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 936849889508655154) (lf 3522847) (lf 3522847))) (node (node (lf 101716168319113) (lf 1117005965339246622) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 927853678659469376) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 828759097855115276) (lf 16846266603) (lf 16846266603)) (lf 3408225))) (node (node (node (lf 4899282953) (lf 102265520603182) (lf 4899282953) (lf 4899282953)) (node (lf 3959873587) (lf 837764097012875308) (lf 3959873587) (lf 3959873587)) (node (lf 729171) (lf 950352988990685192) (lf 729171) (lf 729171)) (node (lf 16846315699) (lf 6567806592340562624548) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 112163273048140) (lf 14295408773) (lf 14295408773)) (node (lf 105016045559979) (lf 109957605818414) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369941) (lf 1071979318270083114) (lf 8389369941) (lf 8389369941)) (node (lf 16846250171) (lf 846777896424374314) (lf 16846250171) (lf 16846250171))) (node (node (lf 1351717) (lf 131948911902750) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1080963973644025910) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577847527) (lf 936839991085285384) (lf 16577847527) (lf 16577847527)) (node (lf 3522863) (lf 1098992670636671032) (lf 3522863) (lf 3522863))) (node (node (lf 90067113590792198824411146) (lf 774711497971826728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 116556554731584) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 936853185493450764) (lf 68726792233005) (lf 68726792233005)) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 9371765736944066543656) (lf 97318390292621) (lf 97318390292621)) (node (lf 12322920488879339946054) (lf 9371873840927309676616) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 62129856700463) (lf 1062963870799069198) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13624500363) (lf 107214598045750) (lf 13624500363) (lf 13624500363)) (node (lf 1387172460663029796) (lf 927836089560449068) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 2023623) (lf 1004396184921784334) (lf 2023623) (lf 2023623)) (node (lf 8523800631) (lf 9002812838871671652388) (lf 8523800631) (lf 8523800631))) (node (node (lf 1515657) (lf 10939760736) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 1144030862041055278) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 950367285460631602) (lf 1925349) (lf 1925349)) (node (lf 140204310388927) (lf 855785096081817656) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1035927981128999074) (lf 1080966172666970142) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 900822188377571386) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 936853185225015304) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3547567) (lf 1098992671039324222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 107214866432030) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 954855486422417448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125297806) (lf 112158508318796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 828759098391986196) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 954870335869190202) (lf 5301985295) (lf 5301985295)) (node (lf 105015642841239) (lf 927841584031383598) (lf 105015642841239) (lf 105015642841239)) (node (lf 2040025) (lf 1062965520469164052) (lf 2040025) (lf 2040025)) (node (lf 13872496543862660726840) (lf 1098992669294493732) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1548443) (lf 92363272028190) (lf 1548443) (lf 1548443)) (node (lf 69823216705567) (lf 927841584031465526) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852597349) (lf 129756533588076) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 114362364067908) (lf 3244301) (lf 3244301))) (node (node (lf 101716168335525) (lf 109957605818398) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502109321) (lf 102262903668794) (lf 119310502109321) (lf 119310502109321)) (node (lf 136904835670185) (lf 9002749775282748817420) (lf 136904835670185) (lf 136904835670185)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 13087244318) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 6863008545114027376684) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1744981) (lf 1117009263874277460) (lf 1744981) (lf 1744981)) (node (lf 16175177905) (lf 9002839851673342902292) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013723795) (lf 131954482479168) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 1144016568389681198) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 116011094556710) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 1062952877293404198) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613777399830) (lf 954857684640038942) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 21475369016) (lf 918834387863830582) (lf 21475369016) (lf 21475369016)) (node (lf 16443547845) (lf 5460875831733246869512) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 1062952878098710578) (lf 3309861) (lf 3309861))) (node (node (lf 128105521225897) (lf 1080980466318344222) (lf 128105521225897) (lf 128105521225897)) (node (lf 15772278987) (lf 1117004865827602496) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 114361021595660) (lf 16040943819) (lf 16040943819)) (lf 3514795))) (node (node (node (lf 110512261111943) (lf 109964249595950) (lf 110512261111943) (lf 110512261111943)) (node (lf 133603213598867) (lf 927836086473326636) (lf 133603213598867) (lf 133603213598867)) (node (lf 778263) (lf 116012436488200) (lf 778263) (lf 778263)) (node (lf 68727597867093) (lf 936842191987621924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 1144026468625399884) (lf 1237139) (lf 1237139)) (node (lf 138001394393267) (lf 1144024264971190318) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810637) (lf 116010826203192) (lf 1810637) (lf 1810637)) (node (lf 1711436586065756252) (lf 1062952877561839658) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 125905692598437) (lf 837769590141796382) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 1080963974449463350) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 8707628889501600137224) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 1098982775300456510) (lf 3424565) (lf 3424565))) (node (node (lf 90068884532267569981440010) (lf 7822194198753371848744) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510062301381) (lf 8322285632) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1044949472155336716) (lf 132507057873069) (lf 132507057873069)) (lf 3375473)))) (node (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 918826688061112360) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 9371900862525073948744) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110620845065368920025317422) (lf 6567779561946705330196) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5167751181) (lf 954863187500105782) (lf 5167751181) (lf 5167751181)) (node (lf 31339772796967) (lf 954857687324721196) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 116011094360078) (lf 1777753) (lf 1777753)) (node (lf 16712130743) (lf 9002839860469435924516) (lf 16712130743) (lf 16712130743))) (node (node (lf 972878684649324680) (lf 1117024662070427760) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956091) (lf 139646433230894) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 1099000916571226162) (lf 1925351) (lf 1925351)) (node (lf 2081008) (lf 1071957878195994680) (lf 2081008) (lf 2081008))) (node (node (lf 1384489) (lf 109955995140126) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123534344) (lf 7822347331036307374138) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136904835915977) (lf 1062963870396416008) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 1099009164921700462) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 109964249595934) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 92367299018792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595533) (lf 1144026463994871884) (lf 132505178595533) (lf 132505178595533)) (node (lf 202317723697256) (lf 114361021661204) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 113259295359110) (lf 1116994973108994106) (lf 113259295359110) (lf 113259295359110)) (node (lf 7010591510958326464662) (lf 1116992771199516718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 950357388916310052) (lf 1007691) (lf 1007691)) (node (lf 136905775554745) (lf 828759099599945766) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220749) (lf 954855485616750622) (lf 1220749) (lf 1220749)) (node (lf 69823216607263) (lf 1116992771199598646) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315693637) (lf 116012436930622) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 129756332163180) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824393) (lf 1144024264971190302) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035209) (lf 918844280247222336) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 6567806579146423091212) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490133))) (node (node (node (lf 13355786375) (lf 819749701120606252) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594819598) (lf 7600878308063751618604) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400632852) (lf 9372026969911710318676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 1071960075340202004) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704425491) (lf 13087244352) (lf 5704425491) (lf 5704425491)) (node (lf 136901614297257) (lf 116553870213166) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663131) (lf 950360687853895722) (lf 1663131) (lf 1663131)) (node (lf 8389615731) (lf 828759099868381226) (lf 8389615731) (lf 8389615731))) (node (node (lf 303139) (lf 1144008871808172062) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 9150512902146787754038) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 792714907404632072) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 1098992670234017842) (lf 3227943) (lf 3227943))) (node (node (lf 8560118009301034123428) (lf 131948912312350) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551661581) (lf 113256140750912) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 846774595876175884) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923))) (node (node (node (lf 900812293645844612) (lf 13087014958) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089973376418857106) (lf 1116987273641459756) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038938879508502) (lf 950352989259120652) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8389566549) (lf 828759099465728036) (lf 8389566549) (lf 8389566549))) (node (node (lf 12282159239) (lf 113262784905294) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610995) (lf 112158508154926) (lf 138001528610995) (lf 138001528610995)) (node (lf 778271) (lf 122608298623038) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 8707718980185845383210) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026913085091496068) (lf 954863182198259742) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412634141899923931268) (lf 918836583665762362) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 114361021562888) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359035) (lf 1098986073835339844) (lf 3359035) (lf 3359035))) (node (node (lf 837764100167843978) (lf 774711503206318120) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 1144050653250650176) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 103365905334286) (lf 132507057627309) (lf 132507057627309)) (lf 3539313))))) (node (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 92365419561000) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 9150503904843137646664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 114361826918414) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403029131) (lf 10939760686) (lf 10403029131) (lf 10403029131)) (node (lf 3422855189) (lf 900814491796176940) (lf 3422855189) (lf 3422855189)) (node (lf 1777815) (lf 116011094343692) (lf 1777815) (lf 1777815)) (node (lf 136355885498580) (lf 1062946280089419812) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 12416376969) (lf 116559172304980) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150620029098) (lf 1117005965339246638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 193520556818524) (lf 127558315540584) (lf 193520556818524) (lf 193520556818524)) (node (lf 17114816759) (lf 828760199782662194) (lf 17114816759) (lf 17114816759))) (node (node (lf 88859811120685952419553314) (lf 1144014369366392862) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13893181639) (lf 1116994970222854202) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642281) (lf 936849886690082824) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 1062977068025610344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3473791) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 92367298756648) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405666967695) (lf 1080973870054113352) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 9002749779680795328532) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13758472325) (lf 100066497888310) (lf 13758472325) (lf 13758472325)) (node (lf 101717107957927) (lf 1116987273910353964) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967257) (lf 1098994317085540366) (lf 8120967257) (lf 8120967257)) (node (lf 16577781943) (lf 1071960076413943844) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269907) (lf 1144050657881211000) (lf 1269907) (lf 1269907)) (node (lf 69823350956079) (lf 7822257256844736544822) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925315) (lf 122609506648120) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 127555966730344) (lf 3285391) (lf 3285391))) (node (node (lf 57728185999399) (lf 131948912050206) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035271) (lf 954865382027067450) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388457) (lf 792723703766220812) (lf 132506789388457) (lf 132506789388457)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 10939531294) (lf 13221601413) (lf 13221601413)) (node (lf 34637770743823) (lf 94562295332908) (lf 34637770743823) (lf 34637770743823)) (node (lf 131955422773448) (lf 1080977167783559246) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192074417) (lf 6789203541226405904404) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 149534520999944) (lf 109964249595968) (lf 149534520999944) (lf 149534520999944)) (node (lf 9076653868811560468630) (lf 918836583665713198) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 122608164306980) (lf 1810643) (lf 1810643)) (node (lf 16712114393) (lf 1062946280223637542) (lf 16712114393) (lf 16712114393))) (node (node (lf 1810621) (lf 1144006672784883742) (lf 1810621) (lf 1810621)) (node (lf 17047216314) (lf 900819987475267638) (lf 17047216314) (lf 17047216314)) (node (lf 15906709733) (lf 1062965523690389572) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 1099009162774216814) (lf 3440927) (lf 3440927))) (node (node (lf 101716705222821) (lf 112158508154910) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 1117002666804314176) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 936842190377009164) (lf 7315742763) (lf 7315742763)) (lf 3490139))) (node (node (node (lf 13356032135) (lf 94568939749420) (lf 13356032135) (lf 13356032135)) (node (lf 16107577512) (lf 9371765739143089799212) (lf 16107577512) (lf 16107577512)) (node (lf 8117540287063797563540) (lf 136347764326496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846332147) (lf 846768000416923684) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220741) (lf 109962102538312) (lf 1220741) (lf 1220741)) (node (lf 11585104751532957909018) (lf 139646432968750) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 1044951123436044330) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 1062946280492073002) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368227) (lf 112155286683678) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 9150539923744552026166) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 936838891573641224) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 1071960077756121144) (lf 3244331) (lf 3244331))) (node (node (lf 1400875) (lf 1144046255204073502) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 116554675683392) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68727060930637) (lf 1062952875548573708) (lf 68727060930637) (lf 68727060930637)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 1144006672784932904) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 8855365006862502707272) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856897071) (lf 8781505941087655018510) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11476787339) (lf 100059853537315) (lf 11476787339) (lf 11476787339)) (node (lf 7852204069) (lf 918828890305691692) (lf 7852204069) (lf 7852204069)) (node (lf 1827015) (lf 1098994316951322636) (lf 1827015) (lf 1827015)) (node (lf 2023543) (lf 7010564478907416199204) (lf 2023543) (lf 2023543))) (node (node (lf 12416360585) (lf 131954482479200) (lf 12416360585) (lf 12416360585)) (node (lf 9224227823600260169882) (lf 1080980466318344238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 950360688390766642) (lf 876647) (lf 876647)) (node (lf 17114783935) (lf 1071954579661111346) (lf 17114783935) (lf 17114783935))) (node (node (lf 127005875314855) (lf 927843783054671902) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893165191) (lf 900822186498523194) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487820840) (lf 1044938476770623496) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473729) (lf 936856487383826494) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 100066497314846) (lf 1409392645) (lf 1409392645)) (node (lf 130304812884133) (lf 918826689403387944) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 954875279510765644) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317913796814) (lf 846770198366470164) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080497675) (lf 900827140340645946) (lf 2080497675) (lf 2080497675)) (node (lf 101717107859607) (lf 100059853537326) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777877) (lf 116011094409236) (lf 1777877) (lf 1777877)) (node (lf 13872496543863466164312) (lf 9002866882067200196644) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12550627467) (lf 92362064068638) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705591) (lf 9371783759039157452854) (lf 69823216705591) (lf 69823216705591)) (node (lf 8929278100447367282850) (lf 122608298721342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 1044939578966605886) (lf 3211529) (lf 3211529))) (node (node (lf 57727112224777) (lf 918844280247222302) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 9371900854828492554298) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 7010501415318493364236) (lf 136905372803273) (lf 136905372803273)) (lf 3457359))) (node (node (node (lf 7231862348606289805445) (lf 136350381572126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 61027123585063) (lf 1116987273641312300) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728707) (lf 1117005965608026190) (lf 1728707) (lf 1728707)) (node (lf 16175177961) (lf 9002812830075578630164) (lf 16175177961) (lf 16175177961))) (node (node (lf 1204243) (lf 116561319460928) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1080966172666970158) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 1099000915631702052) (lf 1827019) (lf 1827019)) (node (lf 16712016089) (lf 882808892198256678) (lf 16712016089) (lf 16712016089))) (node (node (lf 14832607373) (lf 94562295316510) (lf 14832607373) (lf 14832607373)) (node (lf 175926223028280) (lf 9371846809433940754486) (lf 175926223028280) (lf 175926223028280)) (node (lf 16443613413) (lf 792710509358055432) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 9002839868166017318962) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160357) (lf 113258019799070) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893214411) (lf 954875276826345536) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 103365905317900) (lf 15906726091) (lf 15906726091)) (lf 3440993))) (node (node (node (lf 9740205152082650513412) (lf 107214866432046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92487031319406406267060242) (lf 9371783753541599313964) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 729159) (lf 116010289004552) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 6789167521225479897124) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 1237015) (lf 1237015)) (node (lf 138001528627387) (lf 1080973869248479278) (lf 138001528627387) (lf 138001528627387)) (node (lf 8389369933) (lf 1098994318964588586) (lf 8389369933) (lf 8389369933)) (node (lf 1144052310303654074) (lf 8707691958588081111082) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 3020234789) (lf 136347495284766) (lf 3020234789) (lf 3020234789)) (node (lf 112713432342661) (lf 1116992771199860790) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911047) (lf 792727002032717832) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 882809993186279486) (lf 3162419) (lf 3162419))) (node (node (lf 90068884532267570048622626) (lf 6715389554328785485864) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 130305886871749) (lf 1144030862041055296) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 8707718963693170966540) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211631)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 130304007577771) (lf 837761893963087912) (lf 130304007577771) (lf 130304007577771)) (node (lf 12322848423038629232654) (lf 954873078608461896) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 69826438094895) (lf 1071971070053826574) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7453250302387237781643) (lf 900827140072210486) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1387172460663029780) (lf 9371873825534146887724) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1630359) (lf 116010289053710) (lf 1630359) (lf 1630359)) (node (lf 16712130803) (lf 846777896021721124) (lf 16712130803) (lf 16712130803))) (node (node (lf 1777801) (lf 13087244384) (lf 1777801) (lf 1777801)) (node (lf 35738356244535) (lf 131948912312366) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 1062965522482430002) (lf 1990885) (lf 1990885)) (node (lf 9408965512754617893054) (lf 882806693846089784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035920284480454790) (lf 1116994970222805022) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259970569) (lf 918836585008037946) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 8781505937789120135176) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178821) (lf 1062963874422947908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 10939269150) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 9150539916047970631720) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092566125265038) (lf 1144026463994642508) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 103365905383444) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 102265520914490) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322675) (lf 954863182198259758) (lf 135802505322675) (lf 135802505322675)) (node (lf 761931) (lf 950352990869733412) (lf 761931) (lf 761931)) (node (lf 13872496542763149099064) (lf 9003074047650059616292) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10403094669) (lf 900812289282998302) (lf 10403094669) (lf 10403094669)) (node (lf 34638307647519) (lf 954863182198341686) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258181) (lf 129757338894444) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 1062957276011003972) (lf 3293453) (lf 3293453))) (node (node (lf 92919941079177) (lf 1080973869248479262) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 1080966173472718906) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063176) (lf 792724803277864972) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 139648916504606) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594852390) (lf 819749694476828716) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 116556554829908) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057660081) (lf 855787293226024980) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013756563) (lf 136350381572160) (lf 12013756563) (lf 12013756563)) (node (lf 8120705081) (lf 109955995140142) (lf 8120705081) (lf 8120705081)) (node (lf 2056403) (lf 116010289283114) (lf 2056403) (lf 2056403)) (node (lf 9187586568371679461560) (lf 1071960076548161574) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10551960982613777399822) (lf 94564442800158) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 9371864823832450269238) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 6051171642093026263048) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 1071960077353467954) (lf 3326245) (lf 3326245))) (node (node (lf 128104984289417) (lf 1117009263874179102) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 112158508154944) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1044931879969292300) (lf 16040943787) (lf 16040943787)) (lf 3539297))) (node (node (node (lf 11342520453) (lf 112163272884270) (lf 11342520453) (lf 11342520453)) (node (lf 837769598262853778) (lf 954857684640202796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 974919) (lf 122609506254856) (lf 974919) (lf 974919)) (node (lf 8389599349) (lf 8707628904894762926116) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237127) (lf 954876383787122766) (lf 1237127) (lf 1237127)) (node (lf 103916399583387) (lf 954875276826345518) (lf 103916399583387) (lf 103916399583387)) (node (lf 794719) (lf 122607895969848) (lf 794719) (lf 794719)) (node (lf 1711436586065690716) (lf 1071960076816597034) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 774711505958748292) (lf 100059853537310) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 117111747289221) (lf 1116992771468492854) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 801737499822407688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 114362364166212) (lf 3359031) (lf 3359031))) (node (node (lf 102815948431499) (lf 774711501327269928) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323589) (lf 139646433230912) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 1062963870664851468) (lf 130307900154029) (lf 130307900154029)) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 130303739125901) (lf 927833887450071080) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 1080973869248675912) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735787) (lf 6789140490831622602772) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9887797121270128132100) (lf 954870335600754742) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 9371900847131911159852) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 950363984509779982) (lf 6510288981) (lf 6510288981)) (node (lf 17114783987) (lf 855787294299766820) (lf 17114783987) (lf 17114783987))) (node (node (lf 1269787) (lf 131952335093872) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 131949717749806) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 116011094704184) (lf 1990887) (lf 1990887)) (node (lf 17047683312) (lf 1098979475960266808) (lf 17047683312) (lf 17047683312))) (node (node (lf 31338833174565) (lf 112155286831134) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532535098123517960) (lf 927843784262795322) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835915945) (lf 1071971069651173384) (lf 136904835915945) (lf 136904835915945)) (lf 3342661))) (node (node (node (lf 11074084997) (lf 112163272884254) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 1144006672785342504) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595529) (lf 8855392031758801862734) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194349) (lf 1044931880506163220) (lf 16175194349) (lf 16175194349))) (node (node (lf 13825597578) (lf 1116999922454822970) (lf 13825597578) (lf 13825597578)) (node (lf 9076653869361651925158) (lf 100063880069166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 1004400584444756004) (lf 614427) (lf 614427)) (node (lf 16712130793) (lf 103365905530918) (lf 16712130793) (lf 16712130793))) (node (node (lf 1548437) (lf 92365419511838) (lf 1548437) (lf 1548437)) (node (lf 140200551866551) (lf 100063880151094) (lf 140200551866551) (lf 140200551866551)) (node (lf 7315693605) (lf 1062965523287736382) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 134154378674292) (lf 3522833) (lf 3522833))) (node (node (lf 128104984289447) (lf 954875276826345502) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769540) (lf 927851479636181056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 6789167508031340363788) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3539285))) (node (node (node (lf 10134610055) (lf 94562295316515) (lf 10134610055) (lf 10134610055)) (node (lf 132503030833321) (lf 819749696624312364) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704738771141) (lf 1117009264142909524) (lf 134704738771141) (lf 134704738771141)) (node (lf 16174948529) (lf 1098981673104474132) (lf 16174948529) (lf 16174948529))) (node (node (lf 1243039678052057092) (lf 139648916504640) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622839) (lf 6442975278) (lf 16711622839) (lf 16711622839)) (node (lf 2056347) (lf 116011094589482) (lf 2056347) (lf 2056347)) (node (lf 8389615723) (lf 103365905563690) (lf 8389615723) (lf 8389615723))) (node (node (lf 319523) (lf 100059182383134) (lf 319523) (lf 319523)) (node (lf 1613893) (lf 927841587118587958) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 936830095480487944) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 855787295641944120) (lf 3309863) (lf 3309863))) (node (node (lf 8560081976655523119240) (lf 136347495694366) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285601153092) (lf 1080977167783411776) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1941613) (lf 8707664920497642422284) (lf 1941613) (lf 1941613)) (lf 3178857))) (node (node (node (lf 1138699) (lf 131952334995502) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 94566322012204) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777875) (lf 116010289037324) (lf 1777875) (lf 1777875)) (node (lf 136905641320661) (lf 103365905514532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1237141) (lf 1144027568137027662) (lf 1237141) (lf 1237141)) (node (lf 105015911211163) (lf 1144026463994478638) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 116011631509572) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902398014) (lf 8707746001783609655338) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1026915284114751620) (lf 100062001020958) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670170696942895236) (lf 927843783054721082) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 1044931879700856840) (lf 66527500754985) (lf 66527500754985)) (node (lf 3391803) (lf 127557309005928) (lf 3391803) (lf 3391803))) (node (node (lf 1053944578930204834) (lf 9371720700947792756776) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960629957) (lf 139646433460288) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 855780695753605134) (lf 130307497500845) (lf 130307497500845)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p32213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x412609f8d5ea01305dc6b38035006240246af504787e21382822c16b02ee359c13c82770cd2034c6d082931abd410e104903f8286354a80dc207203536661c580228fcf020404f460986ae115c1b3453b82d6004c13d453182ee359c2a18da10cd205dc6b385310a7240fc6cd41c385263682089c6350c0104060808d6d0fce1e5c3a781771ace00c463a8c77038636742e3853f1f3e06740cf81a31b0e366c3048da105120a4c29d8d851abe3664368854b05c60aa4155811320830e8c24d85690b7918266b681771ace1d3c018853f1f3e068c6cd819f1b0e0674365854905c603e48208d85058e0a1c35386a11abe182434484631b3141062a48669207f1b2c34246d58956126a0e1cd8d045235f2080c7970e9e05dc6b3803118ea31dc0b381011b3615ac0e18d8520823e7c0ce903f1b3218246ce90431b420a3c1498d871abe0a9c0cc8fa100ca019c335849b0daa0b8a821cd99033a19a482186511af9410e2a383570b760e541b384550d1518261ab81771ace1d3c0188f9f033a1f9c3cb85c70c120f7429d863506ca36841ca85490b7540fe2b5816702ee359c81f8da1051e361c1538194a07f152c0bb903f1acd41060bb8d670a62150c2a28da11b3240fe33486850d161b2c2318d87051a357a0e1c1011b3615ac3cb81771ace0a0414382891b0e357c6d086cb038615242de8395207e3664231868ca07f05dc6b3803106ae15141b384550d1904063f3874f02ee359c01885391f3e06740d68d7d1b0e36341148d9d020240ee31a82668203171c0b381771ace31d463b85ef0c120f6c6cc903b1b0a0a9c17184b50d7a36841498d5f1f420404360851f0936019c0cc46bd854e059c33486bd04f6004c06a8199207b15d424d503b82ee359c14382891abe36847e7c04b1f9d40e62e58602a06f04bc0968022a06b01840cd50338e2618b2391c7230009408e2b2864320450e061ac840307013e8e0b28fa2a0630ffc1f784e08edf203c3b7502f89b610320bec1650a9a05f2816c553205705940be45b98ad606642dc806500ce1b3c35f849aa053018c24d502786b20e02812c0670935408e388862c8c13171c0b0808107ba1822810c061032d407e0478632a03b155c0bcc16502f1182630481f0a0370c4c6c6501981a63fe280bc80f0eb117c60b2804d0ab205f229dc53b06ae00cc1ee83690cfa17c23aec7e70bdd1c96392875ca02b042c6af4fed9fda35ca803c5c703dd3fde3008ff58b9a173c2704fe9829a13823b8c0fd0589104600c81f704f905de0bb8d7c82ff05942ab866902fe002c13d424d8cd21a120fac6c50d0905de0b290071fea361c2088d5f05063fa414881771b0a35cc6c68da1033a06cc0e5866902c2155c6b68d9b02fe158400580451ff209ec6a982e505d60a6c6ca824d030e07d43b2c75b0c8320443b24177a00e3fc46cc816502f23fdc0bb45c38ba208020fac08103ea170c2e485c71b3e36743208602849b09041268d728e4f1c9c3b84fe782560c22126c24f049a3f9a809c16502fd40461ac804d0ab20df2807c359009a15641bf500d82ca15340bc500b901e1d8a208d00702ca01242088d9d0aa605fa208c411201304f46a94411a00e05942088fe91ae5104610680990bbe01248038ff51b0e05940bf81770a2e15342ac85570366366c6cc8da107ba1ab46c6840b151a0a146c280d31f4209f434e82eb0dae121c162440b88221324205500784423632802c3590702008c27a83d30819400e25983c68fd73f1c0a84737813e1fac3e48736a00312ac7ffc4f308d13ff639a879b8ffe1e6a7fdc013003202e27fcc66904f93fd60e381651fe236647fa81791fef01246af80451aa60094004835702ca145429885530aae36746d083dd08ae0da43cd87250e6a08046b98081041a027a7fac1c71fe705940bb4ff182ca01342ac817a8fd31fa47f7c7ff0ea53fae2ed809504053fa67f48d5f1fd6361c0e3817902ee14542ab80091b42080c1458d851fdb0bc46c64feb85060a446c68d851b420bc42ab866904fa002c0bf4fe9809205dc0bf81c70a2e155c6c38da1050a36346c282f101a609f2399c733013d3f9e6ad8d9f011e3f962eb82008c1317bc3b1880f0fcd181630285150c113f8e0b08057048606227f0c7390183208c3a140bf817e00440604fdf80aa15840c44fdd8b6e072c2a3823c9fb704a47ecc09509c13f5e04785d104093f561a98805100e1e323d1c8090b831fe43d145bf8b82144c2df4fc18cbe099a1d9c4ff1f810e8e1d983a3093532362eb862e9917322c646849a9fa717641004fd1861a0f2637686eb0a5d0f0e1e4848307853f3e1ac84630aaa0e027e6c1650ab205fa7e5c70f0e3d174e2ea85d309c13f26259811c9f8f049c09480229f8b1f342cbc8170f6d16562cb850b0b291ec640b87cc87c30f341f047078a02126c38384e08e571cac3d8447588f611d437f4fc389fe0e1c1e7843b08653f061c384369f7f0f3c20346338bae0812318c6330a3a18c27dec6a5068d3eee37f8fb98e961f544144fb78d4e14ba7dac1fd040204ac2ec8fb38bb61382183c2f70126080a182c30709be0c127d8c5490b6d3ebe16b834e9f5b09b41504fab80f60f127d4c3211f493e9e27b849f09ca14127d2c0f302a9022e27383e0810f021c04584e09f4701240bf4fa181a609ea7cfc15d02e1) (ReplayFast.packedGroup 6 0xafc40a50f3869e40f483650b389fa02c48598350a1e341bc3c54fbb89f63eea877d0e10d65420e27d9082a1db0b5c1aa49fd879e13824fbc6db13ed27ee37089f78cee41624f9c099018d1ede3db89fb13ee27cc25384f705ae27f427485050fa71f4c3ea879106a9202e253880a93e313dc27486db13e10afe40b8802857b0af424c82bea1d71b84874c6770de9432e86586ae9f773eec0aa50e78996133418450e5889619d422e50e3884e02fa81ad03506a143862cb8802a0b313dc25384e920b140062269000a1bf0a843bcc2e70ef21dfe40b877ea1bb112c1b08458a1b700ec05550d990461dda86bd08d1001435634f86a30a5d3ffe2268ffea1a7130484350d189ca19e483147938f2a1e4a405cfa70fa61f5440590cf8cf21aca7d6c8270f5f1fe43d749ff8cee1aca4fac693059a3eb24f8c6ff211e14124f6c4a90b0a1ad23dbc7b713ed24b622884e08f6f27cc4f889ff0f6e24b419484fb13fa1b6c27489f50f96208c3a1882108ea27b2866c0870045432e23b839ca1931b6c8434503894a140a4f7c7890f22208c3ea87430fa627bc0aa474d8f2a1d32863c69b0d2e14ba82ec82320b9431681f8154a187205c40a86f6a18309ac18450bf8f121e4441187d50e861f4c0aa84bb0a0942061919081211540d681a882093e327c44f950bd8c4e10c284ed09d0e8542ee37386e50a5d424e22886e50cdd1d2e3a5909306a111a62268468a1730e0c24d446989e211a285bc44d08d111961b5846493eb13dc7d3850513ea1274855c44d09e642aa85ac78906a142ce3c8904b02ad42c61e5840ea15f113423250ad8faa1f4a855c0e908d142a6069827693e327c449650a78716126a4fcc6e9062527c64f889fc93db27b40ac49f1896a13f438c89f913ee13a428387d30faa1e443fd86990a021edc1a88355062a0c6c16489f10dae1ba42bc8717214b182c31d49ef88e614123dbc4b513e619c436489fd13ee13dc274892d0a0e1f2c3e687d71046205c3ca87430f6e1cfc85289ed019601ac08e80ef01f2056419089ee93db02c44f650a581b603a44fa844b093e1172851c6d90de9428637086f4a13f187c311852ea13713ec84d509d90461f2a82ec4fb20b9426e28287cb104641763a1882120b941ee27d907aa1333e9c84bc34f212b1f4c849c7d50f21424636d8fa7210e423e3e5908d90462082845c4fb0d2a0c8c37f50898f963e9a843c4fb0d2a0cec37f508589761bd2841c6ff2103208483fc8230f120d3a83ec32909fa41ee274901920be205423888170f9a141283cc1250dc213f4079826d065a0b9c3bf88170e8a055283bc6950646417a83ac0e701c2008a839c387078d41c63d886f4a0df205c40a506d89fa0c6c0928154a0d71ef43ea881d0de941a637a90678f623e9a832c26d05cd1ee640387b8a0c7112c24f845d20c33f147d3505f89f61b6c80c86ff102a205c412505d82aa11ec37f505b8f6e205c3a250598dea14143d8c7b11029415e05980caa0ab113434085d30a5d4146190905120a70b2c1a7505189fa1e243c58823102e1d0c40a8fa9209f130437a504d8ce21bd2825c7d50e95412603580caa08b1f4c3ea880aa07f0d3c81ec743206b208c3c4501b81f21a9416050198db61bd280ac385073505c601c8170a01312ac2798466a00f13c41b584669fdb02247f245738aea15cc24d4da18bae18b2155c1671b420ac424d8575055536860b3819505c61a6c81e4d9f8a52147402d8196860f05a41838fd9040116f62a583a30b79061e14f8563030d36762b590349b0f153c30340938126138201ac0351b0e36340bb8d67051a41226cac5d103fd35ce29286029adb12d434c86d698ef05ac80c4c758b92092c04181f08fff15ac0df90208ec70244215875981721d4e02f849a8ca3020c12181f08a63192c1334369896216d436b42ab80ce065a0c3c15d033e093c0c342a9811e080201ac0351b1909d631a81c383aa099a080c35707ba0da201ac275054e35b41528d950eb209cc15582a905ca35f40b581771ace057429882f105ea0bcc6b982411fda070c6ce90070ece1ffc3a981011aa605240bb8d6702ba31d463b8d5f006a0a4c0b88da10346366c2a48d9e820305dc6b3815d1b2a35b412090070ece1ffc3a98763101e00c408081710346366c32d8264838705dc6b3815d0452070c0a48d53006240240f687670ffe1d4c0b881a31b36194413241c382ee359c63a8c771abe406c0e14fed8eb23fb481f427582ee359c13a90411b420a4c80a5043a0161d3a820c16b0cd209ea3cec7c90f393fb60bb8d6704123fb2804c07f010235cc10b85c28d9b405c3a746bd82d6145c13d42758eb205dc6b382751b1a0bc48218d7284eb36340bb8d6701a6357c01a875904ea035c00982e51afa05ac0ae8c7518ee14c417882eb05ea35cc6ca90090526368480d8d9d200e1d9c3ff875302e2067417186cb0d9a366c35e901f834635b280dc2290a9e1a1434586cd09e6119c27090310b9e181a804c2411ada06ec0c94d9f83aa1b2c8204759a03605ac0bb8d6702ba411414d82a5054e36546b690092096366c29c8561034605c43a7880f0eb2062c0c380570482093c6ad8d73203e367a825d04505560aa46be816b18ea31dc0ea904b1b4219a47fc86cb0a92034c820c68909e612bc8208466a09705dc6b382931b1a)) (q (ReplayFast.packedGroup 6 0x69424cc6c90d8a119624c8fc8834b45642598861034a0b841348464834b1c7428084b32342468c7e485a90b3a1edc13480f901ee06642dc81a51d8527d619689f4a32f036c8cb4a47948e106a8d7d0ef08b946b6023837ca2fb45f441351ab882a3eb437e51a9810a02aa8d3c26503c946963d0839aa34712c42da91a18dae467e34c871ca33b0f948aac4bd0de11266258849709320f148aa86d6a337136c2075199831e1a9c2bb51978cfa11728cad10302a5464e0598806a3231ebc3a450a780be429a8c7c4270e2d463636d86fca31711ec359518987a214ba8c3c4bd0df9461626084faa307021c05550d3818242347d2d0d31f491ca605680b30e514606297917f87aa1884218517d8f5e10628bdc6db0d221bf28bcc59708b145de0a984c10de1459e28f8682a2a3028c8b347478e8e1eb440350878676454484351758bbe18e28b9c6e322e31a4427d516f86be102a8b6c5d3085a0f628b5c2c9058945a61b0914a8d1f1a3c34c9168a2c30e0c1c39160a2d327c454051558ce245528b3c3d3081145962ef86f8a2c70e1420b5161a27229d28afc04106f5432e33a858521954576204840b07a2180c2d5915b8a9e1b5a8acc2651af9455e2a78602a2ab0d7c22c515387a21382411c0fd10454546414914fa09605628a6c0c10f9614128a5c4e50cea3f167d38fc508b1452686c89f4a28f106c7d68700a28b116c2cb87cd0a091cae39587faa2871a448a0c6db09f544fe2f38638a27b047c0958a69129e0cb40aa513b8aaa0df2870d0e108b11a361e784308d0f1a3428b8686a2730f3420b5137897e105a89ac5391f3d44ce2828fc508b944c62e9862ea25f1b2485b512d800a1f1a895c54b06f91dc60c6877087330e643574fcd809a3f32894d0450a110e6623b8398a22713cc22690eb0d6629a434784770d2204ac54085012225449e06091258f961422889c6e9067e138438b83cb0c16189c20a8a74a17f0f3420a50bd8cf21172834c04b06f90fae1f584e0a0c71a7436b50558bce40161ef84bd0ded3f7e1c383be9fbb00f402084669f6b03f46cac05d093527be1ba90ae904703ec011481780964012408c67f20a9203e7ee85be900f13e4889480589d241a23fcc4f7217d1fce27b89ee8fdb05a47da47e589ca418a3eac43f217905c62a281708f2b05a46ca465182be1942080c53d0201104600d84108dff06a47ef415789fa055a0c2c15f0309142627b850884df058c137418982be06220f8c16103e107b60b081ec83e705840f941ef82c207ba1b2c35706c90d9e1ab8366882f13e420b445d8896117222cc44b08b1141e27b850689f713ec37f415b89fa056a0a9c4fd02a5056627e81588e0313ec38046fd89f61bf2382c4fb0e09107627c841c883713e420d441589f2105220cc4f908311e163ca878489871f54261473d8faa1cf23ccc8110f311d4640887508e771fe439d47dd900e20123bac8070ee91f1640b87c48f4b205c3d24773902e1dca3e1c8230f851df6411877c8ed7208c3b547878f0e1fca3e4c7870fc91e7e3c3879e8e631f2439847d9901e1f62391c80f0e451f6e40787ec8a231f6c28847d98fb214423e3c7dd0a21130e3e384c28f871f0c26147c58f8a130a891c5610317057c0c5450389ee140a0fac54903e943f6079815589fa0552854c01904f91c0e27d87029f5313f47d4509382d642a2804c44d201136760b38d9c98eb058463a42a982d20aa2810c16720413fb60b48fec9faf05a47eb4ff982d63fe27e9c571191936160b48fd28c6705a4319437986b20de21bfc35906fd19be228866e81b3114c06c417b82ca05ea0ccc1670331066e0b3819a83fb05a40fe419782ce065a0cac1670329064e0b3819288d711342354467889a119a1ecc35d07b10dee1ac837a86fb0d641be443389fe10ca1c9c35b072508160b4820483ff05a40ff420382d2080a100c169040110d627f8434886313fc218443789fe10da21cc4ff08711c5e28087169acf05dc6b34035806a361213ec16b04f909fe0b5827e84f705ac13d427782d609da13cc16b04f13e860b58fa09fd71a7c84947ff82ce1ffa7b5c1691fd53b36020840888cb29fc53d8f3f0cfa29dc2328a730c0a179c79e4d258bbe0d7c04c83dd21fa29ca2dccd251eda16e422b8ecd1ed606847f88e98a2430d841cd511382a612fc20b47c1879a0f7a23ec7cb10461f04225847d0d2a444a88fc3cf0819435e86b86b2a23b13fc1c3849aa2371bec36d871d0dea16bc33886d6a2330a441498e96a22f0eac24d511588ae3432889c7191501444640e87a78faa1e9a887c0f90239141627b850485a70b4c34986b28f43201c3d04821904613ec41086fe865f1b8c27d832f0d2a1bfa84dd09b221b11cc2388fbaa1ff114c24d4a478c2a291a858c5df2161116e225845a8e8743fc3a1510b816629d2884c2cf06a51ca67e18a74800b00143e487289fcb05a47f25107864a290a882c32514a53e9627e833b1f49440e0588a46a2031a3c349849b01f2295a85ec387217941fe83f88088f7b1f543de473f8f2a1cfa3d4c8230f5143fe41187f48b8705a42e150fd8882102a232c44d08c9401e2269006a1f7162c254806d070a0e7287cc79306a941fe31d87f78ff21fda3bbc2a320fe1dda3b6c7950ed943de3c98352a1eb10fc1d950c589fa431240ac6b3057f) (ReplayFast.packedGroup 6 0x28c3f547338e461cca761c0b31d861062865c0b3018d428e27a84e08f3f1e7c3ab50558c5618a42974fbf8aa20df2540c393093529fe059916294fb1b843e14a7986be103a23ec47d02a529d68bc874494e315247d88a578a3e1a123c2c2e70f0a207a432c3d3081d218685685048d2f199c342456d8e7e207a24cc7dd0d650b4e3748716834b29fc5408a7d14f213a47df8a71094a14143e787a10fba0b4c0d284af089a19dc24c856d0926125c52b456d834a03a425784f3216e119c2aa835f14f229c42528697089a2184432811d00d601dc038839b1f8e0df41c1838514ea13fc21e83cf093610c427086650c4e174c2b683c90ddd3efe1698a7909d22a0453e84a70a0a1f3c3ee8a79094e01ec0d284af089a03a433b849913e604742498a5781f2440452b8f97859a1aca169c1a509e612bc07490b70ce21edc53c84e90d2e141c3e587cd0f9e1ea483787dd150229f425382d314ae0b648894a81834a12bc0748a7909d2141c3e6906f09e642dc3388a810d2d126616482db09321aca53dc387086129ce2c391b4948f12f41f243df8bce45541ef4697834a03a434b494f903a218e85685068d2f1c8453c8a7f09d2069425784f3216e19c436486c50d2e29c428187cd20de428c3908a7b034a12bc279846706be42dc36486c50d2e29c453c84a514fe13a428187cf0f42218c3db8a770e3a29ec53c84e914e2140c3e6906f0f4a1f2c3d4835f129e4154539494f929e06942798501089a21844328377148e3f1c4fe4a7780e203dc6924a4794f6291c53848638b1201b41cf4697834a12bc27990b708ce155453f8a7b200e0dcc53986052026179c34b807b234d1a5e1348e871c820a3478d466f8d2e19ba42fc55b0fb3011c1bd475d89ba103236fc0470aaa0dfa36ec0b302ad1abe272849f06c245122bec37f0aa210321cec06103350d8e21e8fbe834b29e453b849f034a29c47d3839d14fe3e5c53e867522960d8c8b487cd20de18d4272886310be253c357857d20b21be436e86df0fb21d72852c33f0e2d1abe3e787dd0f960304357847b20b213048ca4f9794f229dc1ce8fa70f9a41bc272867d15031c6480c8a809b0709cc33749f38906125c08e47298d2a45021ceca7914ee127c27285050f9a165c1ce919714fd16ae2d5852e8d1f02b4852843889331a4c52b439d929e29e40d28a7114f629dc24f84e50a0a1f443fb87d70e7e1f3c3d08a7f0e5201ac08b8103022a0e743db80770d1e29f424c8a730c0a11241bd85e706c23e5a347c7a10fba432a24cc72914ee29e424f81a514e229ec27285050f9e1e843eb873f0fa21fdc53f806b073a1edc03880770f9a1a3c4f98447079e13fc27a886110ca3f1c53c8a7f20de165c272849f093211641af8d830936114c01180a322ca103a6c1c4ff0912428c27049f394f229dc24f84f5034a29c453d84e50a0a1f3c3d087d70e7e1f443fb839d0f6e29e424f8a7f0d1e139428287d70e7e1f342cb849908b20d7c88189f322b90e762c4839f073a032c31d836107060e14056860b14e629d4534c3cf08711ca653c8a7b14fe06945388a77093e139428287cf0f421f343d287cb01821ca45348a73089245a42f3836122b229f41f383df1a4a031425f80ef02a529a653b8a79093e06945388a7b09ca14143e787a114fe1ca453487211a4b12d4170811c94d313d453c81a514e229ec53b849f09ca14143e587a9018203bc246849301f246cc52b8a69212244f454086e909c20f3c523ca7522060e1452347298f6e09a42c4806d073e35746bf84570e421b146c144658ab2409a0d2ca79034a119453b872914e629fc03d806b0966139424f81150a0a253c3e587cd0f9e1f5c06087a920de1f7439f9161221629f433a914b06be46dc1df843f14ea0f340598417018e11e46929176a36f29fc53b8a7d0cea1edc2bc91b585b21ada885c49f09ca14143eb873f0f9a41bc2cb806b096616bc34786d70e3219c454084590db60d7c37883bf1a4a10fc88580c68e53253c394806b09ca127c28291a18fae1cfc065468f8d3a1a643478a5706762a0227bc7af0fa111f623c841688cb29dc53f84b309ca127c27b894f08fa29cc28287cb0f9a1f3c3d485970fba465c2328a7d0cea452c1af916107820f1421f857914ea1abc05983cd08ee105a8b0c38722164582232c7cd0b2e1f2c3d484b30b5e119421f8a75016619f48b0845906be0f1223ec94f0e52110425984e5093e13dc28287cb0f9a1f3c06087a90b2e1f748cb846514fa19d48a5835f07820e1c8d08a7488cb1f342cb84b30b5e11941e382df0706295c079847ca36703e452b894f23630cb409290fca3471a5c13c41a594ee069439051a1892e0e0c7e488070592462a85cc41b083211e4761c4bf02a5069653c8a7b093e139428287cd20de29fc0d28a730bce126437c45b9870e111224cc67d14fd069653c849f09ca14143eb873f129e1ca48248a79129e1ca424f84e50a0a1f342cb8a7f232e12cc24c8a7508760e1c0d283c106be116a24cca79093e139428287cd0b2e1c7424c869914f229ec53f849f09ca14143e887f70f961ea406084b310c221942dc91a11f9215e42d4859d01de42ec0ac863b062a182c38b45b98d32140417082df020a09a452b80f30cfa343485c8806834b29e427a849f09ca14143e6859714fe465c53c84e5093e))) (q (q (ReplayFast.packedGroup 6 0x1a6424d52eda5da21cc1958894a5db0c6418b886aa5d73d947c6828f1d494ba624282c2a5cf19e433b8908a0d719f48355223895a488a91bc4f3246d4b968379018a5c70d642958519095e4b8634290aea5bf1bbc2704e55a4821f3483790ea9c4f387472a82811c4d4b76316843882f707240bd52db86b20d6c25983c49e9f3d3c77952d9866a4b5e27d92d588f6055217fc2ff09c14b4e1058f1aa5a312cc1ac835b0b663eaa967c501089e0d6c960c6a525811b7619a86dca59b12dc20c5237895e48da965c35d06b646526b4cd691afe3a140d08ec4a3870d641ad91c2a593072c95652c7895a13cc23352c5895a119a961c4b5089e0d6c34e92c181f2126a7abcf571ece0a047534fdf887e3f7a37cc46306fd16ae2cf85aa8de71bcc25c86f8a57f17a431c4a49816602c452452bd800e00440554a29945224d419d8a108703011c2a883809d1713fc74552bb80d6033295cc887111214ba6a1c0b31605092e1258d42a56307f40ff800925614a9605a89ce99134a9464452b782d605a4186421f8112087a37fc5dd0a5d057e0af86fea56b480c2c752b389ce426a958c51502f54abe04481fca55b1534955c04502f535063e98fa6991733242478491092612046a08c8a830b1b340c252a98a9a0744953c03f02f54a96663820f1a6d35061078d40a547140432a871ca5430ef403e529f997631c40d78d06915b140445688e1066a20e294ec33516494a5693d9295067a0ccc4c452958a0226b41988b8aa4f749ec94a529b867a2e2a94cc0b315b517be2e285eea52f0ca419d8aaea52b140494a8ad50652258294ac50106360c744b95293807a01f2943c56b250d498e02d819699db016c0c94ca580b632562b5819684a7094c93149319262251c19b8a1492630cf419c893084a713fc124c0b5016224ea123c247192a094c67642478492091c65252918d8a1a0a947c4a517814a361948323063a25d2945c5010e394a2625291b6a50f065c00b852ea50b14045618963066a2b9a941c05524e14a060de805b24ff15c40cb527d8a020d1a93dc501064e0c9418c899aa4f301540c5463189fe140431852778abe164293ac05704a249c2939c24524e3158c0c4526f89fe14044b9926d81662c2a935c635249149a62fb852ea4cf023c31950cb80d6432a932d09d02b1498e27f8a05925e02cc50252618b221f243b0525f89fe140431a8630a4bb023c061c0610185496e1468ea8a4b306bc6bc525780563e7a92ac5d1042e0aa23f4c7e90bdd494e0188f9ea24f02cc8938156a4a3185c380524d8c2a10627a6d24d1ca63a641438f4ca49f0a341418e7aa49b4934726828d1d21493614082831c49492e06a82b504f549262e58600a48f112421846258c4a0e34218524589e20f3c21e85f906ea101a921c3b70a9601041bf5241894a487a91fc4a50a1148f627a80a902a1209e41388290f5e42b420a846f0a0948ee6e78e7f041e3ca291cc1ff040a022411f523781d2119a6efc4a71bbe1422910c7f70fa1377e91087d09ad3377c0d781a31ad1377e6ef8d609e9f3a841048de49c9f3d3c7278dc1041636b2727c20d1c9d3d3e6f38ea504123bd274ac1a31cfd3a4e04680b89d170ff42224e6d8e7e1f5a727c20f1ce1391e0228ff29bbf06a47324dbd83923fca6d4cdbd1b52082c1048dde9b533a4c1068da89b7b3bac736820f1b7938767238e4f1d2a0a4470e4e4f851e0a347274e479e9e391c1498e8aa46b154c0bc439d8ae20e72919c4a70a0948c620c922f896e1412916c5b3239148ae2738504a45301240268466a44f1454317522583361a8c2b88716a44713cc85751b7a36e1412910c7f70c71487e2748504a43b0d7c1cf521b8cd248662a78684a42f1a142aa8466a42b16cc1e352138ae6066a908c3d70045401e2559006a41f12ac1e3520d81b2008a905c043008e119a8ecc04523b1482604280bca40f1bc404e8a46a40b145c13c52038f921d5a900c4db080d121e2438497078947fe33e87e4a2671394899479f8f3e0d923bcc1250dc21de24fac3cd08311dee4fa877b23611de6136832d0ef227d28fecc450c2a2c528fdc67521dd47e62f386f6a3ef179c37086f6a1df43bc22c49f581e627d23bdd04b0ef547d627491ca8987130c40e506ba0d611728f9c6e70e2d1cd67f78734a3e317b437b4fd7846a3f5c11f51cb8cee472a8f7ce7f1dbe08246e751ed84163ca28f5c04923d3155c80951e78cf22d8a8f2c04b204d478e25c8504a3c3423c28251df89d611721d3c3b9074e126a8eec5690ace126a8edc4e508b947662a982312025475e5b489d9067631828eac67909d646ba86bc6770db6435c27d51d38d66411428251d18cd23e8210fc21f0b85473e25d84b91f7547360fc852ea397205487551c9870e10fc1e351c7864203cc8e2c7f9069d440e0959102a0130dcc0769008a38712c42d783bea38341bc37a51bf811e008a8dec5e707c946ee0448200a3733e9c8dbd0d30f9546d621e8434a3670d7427051a786be10228cbc0b12341456619e9158a32b189c218517981821f2c28151779f721c0a8b2c0b10195458633e90a0a2bb0cdc8acc0b102b143f67d3832d024a1f2c06090fca2ab176c04a8200a27b0494889c33102ad426e09283350dc6426a885c045202516b62d085ad0a5d44060049100a2071ba4184510189ea) (ReplayFast.packedGroup 6 0x50c6092831b286211cc8625433879a4e5aa18c31b024a0b5c7d790c528461e32a17c125063640fe81f8156a85b049418d92fea2e33ee48b847bb82b2464420b439988b21eec2cb85c110060e62a15c5870d6150a67ea86b2a84f176c1ec542587921382a02c2d114ff03cc99747ad85ae12a427780b314fe1eb4a0294238fba462aa10c60b05a5507e05980c8a09302b48244a7f879a29fa9e2c31106aa1e3c3fb93e70c72179c9e24d9986b63662a0ed06f0de5506e1928352a833027406650c18db20c5486054178bbe1bca8cec7a520de4672a0ac7390195504e19b8ae6a8232d04a07d15d15cd50362a88547077d502e39d80caa8130ca41928ad4a80f0284411425584aa200aa02c7ab0f6641bc3a690e90982054aa01cfe1019150061988ae6a7ff185456153fd8db61b845c54fd99fb21fb29fdc69305a21aca9fcc5470b6d4fde194832116e54f8618d93e0a7bf4cbc55c477789964f7a0c1cb71163628f434981830eed4fd627785ed069e4314861c78b0982430a9f8c32927e14fce26e81508aef0c941908ab887230e442bb53f1864a2c729f7c4ef0af54fb69969378a7d71ea420e53e9867a2b7a9f3c5850c754cd605b9334a7cb18cc9d893e3825213829f0c32116514f7e26f8150a7b74f6c9eec32506362b329edcb8306622b7a9ecc04526ed295e2898a56a7af3a5c7a482871ca11e163c290a0a7ab135421c53d383360e342b88438a7a315cc0cc539d8a264e7296fc52b0a4e0d7496f4d9d86ba0f5c83a41db83b636740f252dd8a420d6c293835d25b94f3e21c864908654dce04293c887cf0f9c9b98b729eb70a1c7ad53cd81f20b129e5c2231b794f2602c80b8a78f4b9441242bd858a0af4350827ca78b17ac5434465809a11929e1c37b06f24044020854b03c94f061de85bea77f049c13f53bd810a02e29ddc04702a14ee6069827ca76f064c0ca80650ae54ed61d88fdd06f904de09b84e0a76717ac04e8dd8a763025410253af87161b529d6c16502d208d21f3c33d06762ae21f1c3e3096e0f9a97cd2f910354eae9d0855109c21bb4300512b875e44aa9d4c5591f454e9e25190e4a74b04ac374830aa74702c406453a18aa2173c3005343a2064d0c0b58022a73f1744300539d8a3a18029cdc38b00ea0f129ccc5150a4a1a129cbc0b3082d4e561128604a7270af416280fb04f94cfe0ee933f03c94e4610a937ea71f155415bc047204d0ad615b82b509354e36115860489031204270538b8cd24d2a9c4c5170a4a180253ec4fd14f9305e25184a9182d4e1e1e68617104e1c0a9c2c617016a27d29c1c38b078d48b6255922ca703154c809537f811202aa9bec1f706154dee23c841ca6f317b437953778aae40aa86bc69121ad4dd6060915ca6e70cdc58e5371871e10e29b7c4f309c14db65c7858b14354dae27f83870da94da62799217a42e3ffa9b3c58b09d60d84870536587960f343ea8b5a9f2f1a4c2538f96a6b7129c273935aa6c71ec485053458cee4d1485053618bea14ba9afc4e10c3e189c1ec5173866a45ca9aec1510132022a9adc6791f8916e61e285b907854d663558720a6af1f749a8535583ce0c2a9a9c55123c94d463498f96a69f06f49a6c05b00f93f161b08fc4a697155c34253498a9e4d1e92491f30c014d164098335211a450a9a1c5010dd23f6418553418796022a99fc05b0335481e83787a509de17b4903533d93aa4cee3389339895e42aa174c0b102ad07a60f482e8a52f13040ab4b2f86420c6c597528da51a4a5c4cd49ed824a42ca2bdc34f218a1e2c2608255a0de43a204dc0b1064a4cbc1a9847308f603cc07887890f1a1e3c060876b0fba1cec0ab86b513da032406581230b0e15ec04e809b00de1cb480b900b24f2097412a860d03e54cde1a690f10de51cae30a93350e5618e299ac61513e94cce8788350a663001c00480b8a65f02c4192903f02b14cb68788354a657049418d90c4948f12e452340ed81ca03b4011482186520d4c862878909822082994c5e70de54c9e060908d02ae13048b84f3587ba3cd2992c59b0b4e42ea991c6930d222d02990c6770cf22fb298fc35b089e126a870c4a321c14c7691b84af227642aa98dc1cf075e013a98cce891e8a082c77453179bb6115c6d14ee39e6e0834771531581ea0362989c0f700d14c460b5816705854c3e245845104fa0b0a94bc31b252d4c362a59026a19f128c86746b18d6211c435b530b8d2213bc33b905ea6131c0c7d689f4a0ff19e4251858720fe29ca870d0e10d6d29f60928a7c906320bc4188022a60f214c42a8022a1df12a427583610cf243ba982c6a50d3e09ea8fdc4ef06c247ea94bc317063a261a943c167250d47de27791f6a2d312948b4516d899245b2843c0f3210d201633e8804a1670c948595295867a4a5a942d295250949660d69258a4b70a4492d515d81e645728a5c49f22954bc628092f08df3155437c508b8db6422a6dec03f1b794c0e04781fca2a313d48a847d58a021f520b8c15d02e1040601981008cd719ac292851f0c5e19b438b5145893e13948a253018dc60c748b852ff8e96055a908c437086a0e3c90852fd8a064bee3e892f98fee18f236ac44d0da94bde1c28414a5eb10a4317516d812245b240ac691102a4062979c05d074a0e4a970c3590a56146427992e0a5e3113c1ad84b525df)) (q (ReplayFast.packedGroup 6 0x108c24d4a1b865227c240ac5ed013a291c8f847bf89de40123dac47328451eb61928b228ef30b5c875834f064a2b2a35bc31b1f5d1ad6092831b224d161e31f82d28933129c16891c68767189ca22439985b250aa151c33b2539060e1b0818285431cfc3df415b859a2cfa04dd04f0136056c150869305a20c84079932f05460e641d99435171d0e661ed812b07320c446d98b0c87330e641d9c4a928510e6661193ed15090a8e19082d105450a86150815b05ae1262150c15b05ae0a8404d815b07b60e642c382a10136056ca188b8f06c2060c9ed90f70f7d0e6604d815b033a50c45c7936d09524d9c03686b707322e9a150c15b05ae1eec19f86a50136056c1ed82a10766161e2c39443182e32145864587945a281c2548c8487671eec1d984550f761a9419f82a105b628e21d9c4550d4a0cfc16986ab0e421a1c3258f1e85431eec169860b0256026c0ad83db0b0e0c941508c4b1b664f1458d8aed0f5a42aa150d36715d9026e0ad82d70135060e25184eb08b1026e3da815b01360a840c180f3265e1dec56642a182b61ed404d93e1054203cc0ad943527de2ed2151c69310290a86a1a8b2881371ed40ad809b0ce24ce40c180f3265e19e458641838ce24ce48f3409b8f761ba4095809b0f6a14040ad83b30aee060c24c80f3265e281c586807b089a402427980e909c203cc997887d10f60d4ca14878908de030486c877902b20a8c1508b03015a0604135838707ae4c4c98a80228933060c2bb849927bd0ece3da815b094615dca14818388f61a4c9ef409b8f6a056c04d93e106a61e24060818301624574a178b2883072ae48d88acc8137056c3da84b30f760b940c180b1064a4cbc04d835308e611e423d80f316da1e243c693650f521f7420b86b516b615e431387d507ae10fc8e493c90765206607b93ae8307056c0ce87b50aee2ae407993ef03051ed60ad82d70f6a056c40c8671267219e45d3812521662c3240cc7b502b620645cf943514362e9c074943a973f056ca18815b10321ed43dd86a509664b3c07c8501116e2e9c22692370daa44741b8838307122e7c85d80b3079a105c3d9879306a60c54690871690331ed43dd881902b532161928da5265d206627584a3286a206450d943b01b63b0c5664819a86a13ac22a86a51a423e5438b8315159a321440c4f958db22ed499686f49a434f6c2c347b58f761a9407c84b30a02056c1ed86ab02561ba419f82d305ae1ed4226923709e603a4800911d09c2174c1b883d9012a1a14334830e8f6b50dc3dd833f0d4a0b4c09584b3259e056c3da8c4b146a50ec16d877101ce038409f8141161a4d0c1928d209897161c1928b0c8b0f0d4c625878d08e611bc2c34ec3a35e321623d932e98970d4ca14878d08f611dc2c3c7dd265e1de4358858721551ed625187bb067e1ba409586a509664b3c07c815b0d561ed4988901b04e2312c51c943b0ee2036c073813f027a050483a91d506164d0c23d81f7190a4cbc04e8a4c98970b4c0ce85310d0e3c7a3dac4eb09461eec19f86a505a6182c0ad82db1472312c1af845921c21ed43df85970b0e03043d4879310060d4c867832508f63b0c8554a398f760b4c172815b14720c945034a398d563e5451c809b140d3e5632486871f29312e30587bb02b6312c192907f215602cc4fa90f90f6542ae58b86271605312e0ad84eb09460d4ca14878d08f611dc3ee932f0af61de453986b10af2312c3248b16989712cc1df83871895413e3389339286d36ce91b931d09e603a49dd4da588f650a240ccba7102b128ca1447bb8d561c6a3bcc0b3079a1eea10dc21b26fd0ba6058833d264d056e40a8b3901e61a4c1748bf509de234c46886ab0cee0b343bc8b83103236945f390cf1002200c060906f15be02c419b904f02b536963748501025612cc226923709e603a485590090aaa4e6434290d50cd24c546d2831102a202846cc802301ee1b526d2c3db034a404c8c186071fb202742f68da91b4a0a1c6d94819902a2ce45fa867709de2fdc9e390c8902b03e417484b317ea1aac33b88191706205434390d70d4a0cfc39082d315be192431380b1017e386286bc81517ce128c1748bf509de2fdc8d58a2305b24fa486b51ab8db6128ca1d80db20d5205617484b301f220645c18bf50d56113491b80e921561554a1d8685144619a433282d9223a2f7440a8bf70a020cfc80d82ab058d20561e684ef0d221b6c40a846f2356185c56f48158cee205240ccbf50cee13bc355934521422fdc40985010d4a1ea440c8be7089629f41e583cd17ba1f543904819889a1b5488e838328662f72404c4f3095e4c742e0cfdd02390ba65e184a917ea0f6c33b85c114460ba459c8693059a1de435991fb1706200c5f3812b240e13cc25780e9263a069490587b9862205422e0c4a905b201b42c593670d6e2f9c1ccc809246e170490e42e997ea19dc5e184a909de0f6c35582db05d22e0ca218be70d0e0d8422c83990f72161440c8bf126f2069412f93c31f32511e38d8649288b1a9419f82d2a88713cc25780e9263a3f74a1f42e98cee13bc17281252142204c0608adf27b60ba2a20c55106f143be34982d121dd0e662548398a87f03e416d811ca87b3fb41854499869e11cc24c878ca87703e403d82db1f9147c627791f0a87313bc85054378cee19e462b543585ae) (q (ReplayFast.packedGroup 6 0x19c452b936909361a5c2968669290a047c7e3806728c60b0aa42c3830d4a140407c84e1262a0f2c1e983cf004652049798067024a27cca31c2c705920c5458681549a77287c3e580c10d5604cc3dd850128c61a1c9908d3b28ea2e22a31d339246e0dd434b9462a82f14642958688a5ef01c4a1f4a1f82560e640ad80f90f9e1f743e587a90f9a13d435587bb0d4a0cfc5ad86e90e420b4c9e2860b0c4e18fca1e840b081a0d641e583d325ee2f8ca0b86770b162f6c50f80e906ee0b6c3b8845d004551c699084a701b6476ca388beea90713a480c5473a8e62e02539ca73170952069cb8b7ea75f1554207445d84e24c521ccc7cf0fba1f3483785970f961ea4060815b094e520499093af17922fb425984e5231611741af80db2876289c16c839910162c343588bf908ee15e47ef919317c54ebe35593af0e4129ce5398a16a8cb42845c053af89d2056c3e587cd20de520499086ab0d0e03e43dd8501275e519469dc7cb09ea04cc0a190591a761b6437084e1079e11f45bf53af8d4a1aac374833f16b642946c193c50c7e50f4a0b840b119e4ebc5e0543d8256050c054943ca8cb42845bd9465170152063559339246e19c42aa836b0d2e2f2427490a116f6406482c8bcb08fa42945df947f8c4e1c82a3ec6e9067e0c14852863f0612188c30f840b04e60dd4297547b8bbe1bdaa3cced915cd51de1748ac2a8eb3b6457254739db22b72858c6e109d21f3483787cb089619d48a58a7d0de20d7c858547185d22b72a32c441282d511e1e78434a82f41bc33a914b06be505c205415b82b61264253850902b6129c3e787dd288d50d633c9350a17b139485e47b982561ee2a07cb3b034a2c9459f85e90dc213a490f87b10ded056e0ad9327894e51bc28445858cee19e45b4415b82b6503c2538b3b0a121f3483784f5167e16142748677264e435c09587b90349503e06d80e92869462e2728458a2530c6c8c54ddf879e413c21c477ba6722cda2c2c0990152129c59f8b3b034a13a490f85e90fae16146ef873f1662182c064945301662cd23a3cfa70f960304a07415ba8ca056c24c815b05ae1d1c23d932f157d1d1e253880b16d24ce433891290d65056e27a84a7167e236c0ad877b11ba03cc349880b02562fb499c80e9200e49143388bc917c64d4405983850fba1d1aa32c4a7243e5194a37c7d728db1e4c87649ff85ae27faa32c4a7243e1f3c3ee87cd20de13a4a32946ba6da4c9aa32c4a7243e1f3c3ee812b28ca511ea349447267151a69909350a8cb13d433b9465094e487c3e6906f0f964164379847d0bbe2cd4a33c3cf087a1032a32c677094e487c3e6906f0f9613a427a86ab0286406482c8b410db211f42809463166a1a1c1e78d3b09c1518e27a844d208e48daa30ced9155d517e8ae8adc8ef72cfc3bd8b88a1fb2cfc5f690fd171146d61e791b4a48b113427f83cf087a189492249fd89fe27f223ec0b30f52030426084bd08f9119e1bb8466a8bb13fc1e7843d0c4a0d8c2fc85f31259516e8ae8b22a8b313d426e8133081d29e627a80db027a29e48a251a789ea036c09e91a708b5515e3cc87e0a8ab02cc85c5357894e487c9ab87cea2eb0f3c21d9453081a182c8ba4ecd9d9a054276cc1251db1514e1e7843b14f551461e7862b125948be3a480c10f5e1f2c9178416a89f13fc312892ca6eb4dd43e5544d982a401c622542b89b6103422084df09b650ac0a8544b89ee1062a12d15d158548c627385050f9603043d49230a48b4914a1253f3887a0f3c31284ff070e45fc49685f906da0d8a496c52f079224b2918c3cd016611f28cac74901821ebc3e59230a2270f3c21e91949db302c48894eb189ea116422e835f01b64fcc2044d9b9b363ac40d08ed88b0b161497e50cd891a03dc8665449871a126aa23c67126a14e1e2739386a86b434459b51f1a3e22cdaa19c551204d50c609592b6a85f0c9455d50a58d4a4292a15c40f2847012c37c541d831a01a2a01c791215a48fa9f7c7cb247d1e1e3c38760a7db119c89d90b6945f026c51753e9a5e6126a430c8610f214f860248ff2a7bf0c941948ac0a7b703cc1908158a78f10a427053c582d6059c163518b8642462a597c329165d4f0e910863a8d6f1f5c3c986b6860b05ac0b48304a77701249bb4ac5864a2b129d7c36d213d4d5e33b9356a74f15442a790aea6db19dc9a847b38f661d340a95367870a2dfa9b2cbcb067a2b5a9a2c6270e2d4d0e05b89f4a13f1a9419f909f05a54cb628e86028b170b642c55327a1d62c92766c4f509ba3b347e3529d8a52180a90ecdcd041a3b723a9c0630ea547ee32d8720a3e30cdc56e43df89de0f7a2bec57d08111f661fc87d8a3cf0c8407990c4a3ab02c455f51d381662c228e4d40302ad46be27691ab8cea42828d2c5190045462e1928aaca24f50743e650f98f260d42530c5ed0bce298236ec1250db943de3059444a1c30c9458a50d9810e0f6286bc5e90de5433e03080b88e971d2c0aa50c9894e487a855c4ed274d162e2c586b0a0ff0dac91b504f89121382802c72524e13ebe27690a09f2b1fcc1a84ec38dc24ccc37a4da5a12a487a690d1a50f9d321625d8504989717f4054840c973f129c8e94b5ba88e1c82594c32506422afa2bdc67705ae0d3c3c687dd161a15ec25d90c4961b11cc8c54a398a021a9407c82d3145b) (ReplayFast.packedGroup 6 0x1f2aa09d29528262d02a48d49b29323e9c33e9490a9332dac1909498a9370ca4a4cc3510f861e22a4bc4e90a0e1f2c3e6906f292e19f4a48901917c9525e5f790d3166d5256252849f1815522e5b5948b18394d0e8488b34a5132cdc9448bc0a68313a409584f502b6113499c923701d241fc338835913fa524c9a08813103a0304856921f08e612949a18bbf20ee30529a0c45508d241449a0549389d2141ca48c4e90f961f34837948f88fa1bd2a46c8e711d24912a45c0f3100f02cc2528503070a1f2c91787a9100d522616591c6a90f43141a791c1898247043c5548581824234380870309824b52a3ed1e306a151e62ab868aa3c70ca43c487910ff2423485691e308e9420636d82cb21014bf62c492fca8ef08ec8168234a8e34234060833d08ea4562a37c67d21ad51ae19d94698166421c3e184b9285b1f2c2835411a2ba4dd684e8506a5cb4b943e653718a9a3e8a9afc2eb05894d6e2a7868aa6a30d741ac840e88d311a4338901911bf237c9228be4a68b235c5f5924517c1452e19e914aa6872ad48ac8b60a6832d845ac8b5d08d24c8e3389018a3bf114c228827aa367204423451938a021ba4876840d081215444964dff816e37fa8b9c6710fc9452e36d9251229620a423990ad243d452e8a59250a29f11a4338907ca29720a405b914ea23713dc20b4fbba6ea3e9a3e3c3cf26e119ee27484e518bd19ce34a8fba8c1f12c488d4469895a11a2306c5e9257e1bc4307860d0ce619ec3e351378aaa101a872c0b3210d430619e9250a17b4fcc9228c18a09f1bb431086b69c17005c00e835b017210ca6a5d08d01823e948ae8b0a8f871ea406080b30ef305640ab8479226d1ade27f83cf087a413c346429780f60a5a24cd0950a11121e84d8b2488231694a4242e9a7462aba10dc04504350a5e25984870239056e0ad84a705d2036c14b8499082203a43e187cd0b2e1adc85e8bac88230a5c17480db02b6104224cc29705d2036c0ad84a70d561de407484990f861f2c3e687a90b2e1eec37490a50e42182c31390bd185e2c4c9a18c428f8714147d384e7185d1de606d8411894e51f45eb87cd0b2e03a470591df17d90a5e17480db094e13a490f87cd0fae165c837879321ca0a5c20880e90ef1104614b84e9094e0ba406d921f0f9a165c872906f01d2382c3e1429789d2129c17480db243e1f348378773026204fc208857b21d2430416b8677052d104617484e9094e036c90f87cd0b2e43943e787dd20de04c409f814102b61aac0748e0b0d0e51a45e79379166e06948a585010dd21a9419f8b5b220642941858d830e42352c208935ea2970ba407484a7243e1f342cb94710f9537fe192815894e70cc459246b38dd204ac280830b1fb23fb424582d285d3056c35984a70d5629cc24c9173064a02c41748dff229650b45cd42e9864a129c8a582e89bff1ba419f90a50e42192c31380bf1bfd45ce3598a73094e2bf427382d70fa61412892c32906a50ba62538c3d05d2449224ccb29094e1264a028b552297139c16b90970a09126624c8abe94e7202435949f5864a27c60588dfe9013129ca37921e8e67032406580270e651ace25386ab28fa1f2c3e780c10f521f7470586b317ae2b949a882e91db202c459f8bff17121ba485287210c16189c4fa8be28d6713a470584a728fa1f3c3ee87cd20de1f2c3d480c113e251ac991917326823b64058880928e6452c9ad835f16f612cca1d8a1714e60b643598b0d0d6211dc8c985791fbe2dfa404c6a50a0203e470586ab089a12bc8d9849b0dca0e0c9ac8809161a05648c98315268a2dfa404c0f905920b64404943b142d4d068758ac293e3382c253947d0f9a1e943e587a901821aac4f887bb0dd22d6c85287210c16189c05f9411240e06949a086871c324a660589298a8232b645e680b12171382e3389339264127c6253947d0f9e1f749b684a728fa1f2c060941113e21f3483787a50d562abc33b80b126f2069418893410d0e517c8a5935b06be2cc425986771f0a382c9ac86591fbe02fa9a0c6e90a0204ac22684f3246e4d043dc5461a8ee46c4a305477a84a2c92a2fd45f166d4d06270835f01324d02a08cad922ba2cca8b9d08d018250448b99478a82351dc5c5532395b23b645be49f1894e4c8ca08929513e152162cc852e87cb17b41f2547da43e1414a31c4e717ad4d9e07b811ca56f1ba495b936728fa1a1ca315481864a15ea1bac44d0a0213d419f90a50f7218fc7ec840b061e0dd40b58273213d025e1e98096a8cb13d405485ff081a103c1b68446a8c717f4352833f0dd22d6c6c182d30816427c3258559047d4d9e352850109ea0cfc3748b5b05a60c2c31f8fd909aa1032971c6a5067e1ba4a1e82d2a36712bc9b450ed889e46ca858ced914a13ac627486f69a77189c8da415b894e14243eb879321da129c0ad8508943f48dc1b58bc889fb11fc22992f700450e66207840b079e111a0adca1f07321f3c3ee87cd20de165c3e587a90182056c27a84a70d5634ec3dd92e326421f0c272918b23b60d7c27e8eb101b60544390865328b113f635583130e4217f427e47c397da13a4a3244fd8f9a165c3e587a9094e462c1af8363081e0f2c27e9367290113f6272844b0f9613f409290b10f8611f45f152e38d4a140407c84f50d56113499c84af246e03a4971837506ee))))) (q (q (q (ReplayFast.packedGroup 6 0x13d409585010dd213a4079812105d227f4226915d01e2517a174cddf015a499428341238dd213a423485070f9603048ae8ada8243009c06386e9060e1c8434c84e908d204ac27a8315066e1c5c56d89fd089a47c4078cae110e213ea013c0c70dd20c1c390869909d211a4280812b09ea0f6c59a8b3b1122224c44789fd089a141c59b87cb0f9a1f5c3e880c120de1cfc3fb84fb05a6377c18a80ad02ae0ba455781590982048c09080f101961ccc01380050c1913ee27485070fa21fdc27a812b0dd227f422883cf0a0243b43059055257e069484485ff14f111a6059949b0a0e0c543e5871701821ea430590b886eb0c8437c4307818e056c183871909ea04ac3748e0d189e2fec27d832516410c1e063871909d22da427a812b018e1ba4706850121da056c23486a501f20cfc8528b5b278a18fc32586230c3e50f405f9193256e102c26a813f06220c1c1ba830f0d0e09cc84f855916ba2a4c620867d26312d76274949b01660c9470c867d162111a627484f502561ba47068d211a962d7423487cb018245745834e0d8c4e1ada6a5c6e9025613d4226933913fa19c48288b5c9a43526c190832515792da60638719018e1ba40ad8b69167a0cfc8528b5b293a192c57180bf17c202dc7004b6982b613d409580c70a021ba487680f316d22fac7d387cb018245745714b69825613d422a907f268a201c5e340c7818e1c72560cfa70f9603047d484c11009240e82693388f5b12ec28347479f4e2b0483f8bec8df313a4312c89d0a0d06fe0df82668c1f0e1491744fba9361f0c33d87cb20fe48fc61444699f4e487c48289031882129485e40c7825613d438d84b5018e11a407c869d05be4c4427d892b17fe183c3128c508c1f03e43078c6109ca1eb4a4d460fa46e03a483f835f023a30ac03584a5070a348491f44fb85be1a7407c9311096a04ac27a874709f62da41948d4b0c1e047487c87d71f4e310c9f98c1d28b9183e27a812b096a036c09e80e70c1e1be42d793f30dae45cc621460fa8ba310c3f286710c1d1be637c837f0b461b5a6a5d31f09fe23f260ed24300820dfc2aa86d696d323743128be289f71d1c27d8fa717da0ca4284850708e611c48e744fb8f9613ec3e5847d28e22b923a3c2df0d3a03e498884b5025613d491b80e920fe0d641af811d248a01ac3a38c1317c61294194947c8e8f1d1c5608329293612ec25c8b690e72415a5b4c32920b92b0691f8bc88e8f1f2c3e787a109f62f24252901488d304ac27a84690e8e31845bc8fa70f960304a2d47478e8e2b043e58fa7120e242462193f316b348fc60d4ac1818242348698b3f23aa0ca423ac15702b2130423a47478e8e1f2c7d38b6923ae51a23a3d0d3167e13ee19487c288d304ac27a923720fe0d6427d84690e8e434c3e587f9247e52323fcd23f18251d1e453924516bd13ee5ff8c2b16f20b2c25291c688d311a419487c30f96526c25c80b3210e48fc5a64469967e2f2486993ee818f1c6c25a812b09ea11a407c869d05be4c443a380c70ff213ec5ac8fa70fae1e4c16f869d01f24c4425a812b09ea30741e7843d209e382c5604c1d96160c941a84b59921a18946224ac1a89e168c2fc86d70aaa0d8a27dc7f906521b6c560921f08e240d427d4ac18652227687c87d68ff31c6c23480c70e8e0b7c34e80f9262213a425a812b09ea1fe424f8fa70f9a165c837889d17ca19f422c86f306be177c1b14a1b81b647fa44ec67d20311fe64678bdb0c4b13fc1e7843d209e189449685a30bf244dc36b40c78e8e0b7c34e84e9096a031c3fc889d01b604f450d849f1f4e44cc3e686710b2e1b5c22d86590c9e45ba50dc4e921c2526a44ec2df01f213a425a811d00d6227246fc2d506a9227605991a10a0d1fe627483292935031e3a384e90a0e1f2c3e6906f018e2fbc23e867d0de9031e27485070fae1cfc3e787a10f9a41bc2cb87cb0f520b7c34e84b522962b7424f80c701b604f4899845b0ce20d7c307c6d70cb2193c20540c7a2961b6c16f869d01f213a425a811d0c1e01ac27484f515ae0e1405980c70736105c04c835f079651ec207474785be1a7407c931109d212d409584f508aa4ce491b80e920fe19c41ac811d248a01aca49874720fa513458591970a051d1e2748bbf17ca2b6c28186db28e21f2a234c71b025613d456086d908d2237c3a3889d1a9603cc1908805025613d4485890d188a4fcc60e84a50ff20d4244ec4e9113a2336869942c913b0ca444e849f1f4e286c3e5847b018242340ac8701015a182c8da8e0c913b0ca409584f5113e22745ac93f3168a1294a3e4747919a2d043a38bee919b13a49a192952122233446793f325114a5659b8fa70f9651c455748df8e3611a4a4888dea1cb17f4220840ca11304ac188923c9a9720145b548df89d2504a234c4e9025613d499c923701d219c41ac949308d241f482888a9248a2d82234c12b09ea352c46f84e9025613d4869881308d1352e448924516692b0638d93410692527405f9497158238345b08c451a964222706c6db1c1a3e9c84887cb28e22ad2706cb59160202c48434ac1869213a48728e0d1f4e1f2c3e18321064a2b02706cb6b291602cc19084411c19439636d929522964394a4c8fa6a1cb439455b549d825613d41e7843d0d6e18fca1e840ca6874d0c5ed5413a826526e28394998f86) (ReplayFast.packedGroup 6 0x1f2c3eb8b5d0e7e182c38b84d709b6137c36e8b2d1186230450f46dd89ea009c30782a302a61a643e587d70e7e0c545ae860b0e2e11f43e6906f0dba201426f84db09ae0c8418a86990a0212d445a88b3164e287e07c82df058a1c1c2b98067283e42ec1c980990b520db48ad840e8dbb0c8499c8a430ce22cb427486f482a72c4c0a983079f4e141c91f84e9143e2fb20a9c60f05460c5436e832d024a02cc34c84b5004e13d43e587cd01821ea423e8b5d0b2e41bc0a9860b0e3203bc23984790e2e4bc420b84d709b6137c25b870716be51cc5d0838917460b7c98882c1060e42ec36b836d18ee153c08e83a9080d2e8e26d8891281e519485d4ba1862a009c22391a71742458487e4ba18d32140425a82df058a047402d857307252d7e99c8a430ce21bd459f46dd804e1b747d38b8120fe2e249208b7a8dbb009c30782a30f962d7438c93ff17090c1e2d4859d21750a8e01382a3060e1b747d38b5f173a311483f8c51248230525cec1250dc644342844b6997b641fc5f19241177d2d7e5ce907f247e2e3236ec02705460c1c3e587d70f261b741a887f917c91b7601382a3174a1b745d14475a11a030423a46dd804e2dfc30786db0dba20145ce46dd81d2453a183c307066a0c6c5f2430796fe0ca45d242a38c1e009c36e8fa705460c1c19a831b065a2fbc5218b4085471b747d3860f004e0a8c1838a43175e0ca45c042a3804e0a8c1834b2f82b2055c2398c848dbb1f2c06087c3165e3b6436e831b15cd2cbe01387cb165e1f0a5aec7a901825152597d4091716031c5614a4385be1a7418a80f9058a0b0425a844d246e4ce483f80e906ee19fc13e811d002601f40c78a4327d10a8e59782a317152d663a491950f5e11bc20d41238a0e142425b8122966b13a4283460f8c1e056c59a8be113da2c1a59acb130c1e056c18d833115c5183e013815b170e2e840598b350f861f2c7d38bab20fe2e4c281860f0976055a59ac32515a12c4e3e187cb060d27be34084ad13dd2c26597928c960b13748b64abb893e476a096c12d08b92a4e24f918a94f31a846c14a49894e305a1f7c3ef2741290e93d92848bb7176c9d8460f894a02cc307489389d24d8c90f488f8cd21a2a063c33d018d1fe6092908d01821b8c96c47b38cfa2eaa3a3c50128a119ce16483528c1b02cc0588b068bc3032404c917489f703cc33940c78182031ca3843078166526c28484bb096e11bc0ab9191272d096e04790ce824711cc3a340c781624a5a013c123004e0c1c12d80c70e4213ec31586290c1613d409586e913fa1144226848d079e1a6425a850121da183419f82df25c64f148c99055084e1ecc58f8b131f4e1f443fb85e08f670c940588c9e8c1b13d409586e913fa11442268489079e12d428090ed0c1a3e9c91f89071836415421d836d281a101a306cb29113913ee27a812b0dd227f4226869905a6514c18a889d1f4e2d6212dc0c7060e1c84013812309f6182c34c84f50256140437490ed04b603e419f82df278a0b140c085711fa60c2c09f91b30c1a141c2848fa7097612dc2398747188518363e5876b0f5209743068b0884b713ec30586e904b6141c2848fa7097612dc23982e90e8f02cc3d9841884b7182c34c87cb0f5218345af832104b5183605992cd08d113ee34c86e9214a0b4c18a825b0f96141c2848fa7097612dc239846f02aa1d243d7939705d31fe483f8c4284b703043e18b5f22ba2c22078c0f301e1048e01380c7060e1c8425a86e9025613d45fc825b17c60f3c4fe848d089a2fb47d387cb0fae1f44060873f0fee048c3058ae522ba02c459f80cb05be01ac08e86390bbe29e2091c6e913fa11345f684e50d32429459f80f30245096e34c86e90166096c30584690e8e12dca25425b8d320b4c18a94990e8d048e374850105a60c54174402789d2031c18387210d3212d427a812b0a021ba48768027024603e419f90a505be4f14305901b058a09cc0c0857104b60f3c4fe862920aa113497191930876141c3e587cd0fa21dac2cb906f0fee097427d85e18c7618e42bc85df275e1b5a12ec3250162097227dc4e9161e127c33e84590de60d7c2ef839884b7031c3748123214a0c1c3908699067e03e416f82c50ae2182c9e284e9004e11a425a84f5025614048768fd3061604fc18891b3023a01ac12d8c3f160a201426090b284b713a428387d70fa21cfc3fb80cb257e2922091c02709d2048c27a812b018e1ba427d89fd089a0f3c01384e9060e1c8434c82e50c1a182c44785070f961f5c3e8876b0f261cfc3fb92bf0c7618e42ef85e111260c94058941b2746097412d80cb00aa069c89180810eca07ca449cab7148629e4844488f95762d941928733913a3e9a306c4e905a60c5431244fb818e1ba418387210d3213a4013846909f6048e190812289f71be41928ab48247141c090c7d70f26414a078c2cb265d009e27480c7060e1c8434c84f50256140437490ed08d2009c07c833f214a0b7c9e2860b20360b1413981810ae203c41e789fd0c5241549719193084e141c3e587d10ed61fdc09080b11936048c95f81a504b20c449aa4123889a2fa48ff867d051a329c2ab8c90824313d409586e913fa113456e84fb15c103c62b886e90a0204ac56d8fd301620c2c05f862f0622174c1328c96804f13a49ba80c7060e1c8434c80270246)) (q (ReplayFast.packedGroup 6 0x1eda9ffd3ff14c950360ad8aa2a8132aac0638a50a2d712b47ff474d8eda1e4c3a681a50d4a0cfca22860b12b602c4192825d02b20d4c0c080ef22d54ffe8ae8a508987130c8fb53efa06a1c029f4d22923d140f6165903c9503409454053d18d3a126a7d9cfb3061d4f160428c90994b071465253b18a3e1a9c13e82c0a2f345e476c4ba389ce2e8a5b4c02d16d1090e75f8dfd04863b7a922c4f124894e8621f8a7aa6fb02fc6fe5379811a4d8e64880bea6ab0fe48955345805201ba9a1c37b27da112422184830c9a10e29a0c49b05624f42996c55f0b221f7c80b824502bd411e023904723054b9e10392e6a63f12bc85753118cbe1c82930c1a90ac20e5c016853d1b06057c2f592608fc70114304c2071fe516363f1858c806f00dc3045301840e3f3297dc0550ac206a40c552e78a9a442a971c207007e3fca96cc2071b794b361d887aaa003011c1be9001204d4b063f1873100dd05ee01f817aa56f01047df52978a4a153c189868b09e604ac7fa52958a4a1a2a946c557040e12b480984f324514a269cc86068b2b515c2ca4fa38a4a181a22fcfa323d21a2c628845f24511eae98e837a8ef31eac3a28778a50b03a4257811ca28f02742f683e288370e1420d506b8c2e451a736d40306a536966d2835099e333d4678829d19a5384e190832d17092dd62da8e1296db02c45b2c33d02ad16ee8ee85ba969339b42834b3b862a0d424c0cb7516762db45a487d70f2626041a84b5389da128483545d58baa0f624c0cb3b285e26025a4c4e91f4e305c2818b6516a641fc5a4527ba142204c40e80c1215a41b4932c473243d3f8e258911c9c2712c41e34b698a6e2da2001c5630b9209140014651a02e402c7f1850f0ca138467088e690352366a708c16d035e366a6adce131ab60e5c708522f82b6026a8fac5470c0147c697d8506a3db13c41b584069bbf13fc27a8ddea397477c7d0866d09c1452697888e0a2231c2c27047b38f662ee2874c16b02d20c3a86fc45104f91ed69bc809d22220f923c2c32d0f091e8e3d190fa8f031b8433b82d704da1a4c3c084bb21d2472c409847322911e0634982e721be1ed43c051e38c6e34228d3d2e7234d476e04880bca3af475c4f4867d13ad475e33b867913b144a689491d712ea0c644af51d7862e0c7c4b04ffd853a1b3204fcffd013d475628092c09b2b03dc6ca51cfa1b21382735c20d1cd546d6289932ca3674c845fd867d17d5469e482867d124546965618963065a2aba8cac0f90681433607a90cc8b7f197c13245678ace47741d1837f095a16fa7a4ce7f23da3b7a728d1951ca13a5e74b8285051e3a3274bce9705123d228cbd25b232b44647b451938396403281bc023206e4df28c5c62114f5461ea2b859282330464082849a8d9b00ac93c86cd1f3d0be609582f91fb142f60e390bca30b08846de42ab85564eda8bec53f041e494a8bac617016a45f437e51738f52423485f84770df92a6e2f685e7153545be07c82c0a2db144c2b5915b8d161b5a0f4c6e103d121864308350a29f0c641a7514d864215ea8a5d1530a5d42960338196a07b0c7c1a5903d21492276349889ca26f0c641a8513388a2126a3c2c6e104da1e12886c2e106d12e763c491e30fe6423423891848ff32e743fc87caa16b0ca4a4290b48bf317e429750fd9fba4fb287cc56b20411bfe227845109aa135c37f50e18a960dfa155c2af05550ade2a582b6a17b08840bc50b98022002403e4ea99eb23884754828b1d193d667ac8e490512397a7acc293050e3d62001c189000607c2852c0b701e60562848c4b31b32008c03983c0a11f0a9413b505fa0ae41762dc8448a0af12c422446bb8a921aec342505187aa10e2827c7cd0a0d41362f8902b0a9a0f1280acc171cdb39b40644fada15a3e9a70fc165234a40aa70cc66904f1312e27a83cf087a312a6c1c53702be0d943cc875a9a97023c1024d218bb2080a653cf591d520a047b44c9f9936423c9804c9b894e142220cc7a9211a1062648c431086a0e3c05c4c859fca00440cb4c518d164b143424c45807e05f2621ce1f05163a72540c573150131062ec81fe8bc33f0c05685e0982f139c28344158fea1fec3d490ad0a0e142425b846f08292ebe2268ba588a21a2a5d1d14d22b91eb635287168833106c20c8477230d048e5ae87cb0f5a048a382c15902ae11e423d84bf098210747d687048333002c003827b0a3e06625d0c00b00120bc410c82030a4a09f25b4c39706c92d7e17d8632873b0acc1ce4b27843a4e02564c27704f2004c28f819a94871f4c2834a1fa0d611c482f42a98ba20aa244ec4a723e9224602d81bd032d11d6092831b02ad0c1e194847485470c1c3e580c105463b643e6906f15ca13a485086712672458456e460f91220ba607c869d143d0a8e0138b89004e0a8c25a87d70e7e0ba430780f905be047403591651585183e3e580c1004e5182174c0db01d247fc5c042a38f960304013815b170e3b64571415382a60a8c59a8fa705d10a8e151889d0c1d287e16f9310913b0c6c44e460f8546054c30787cb1f4e2da2307c0c11db22b6a151c0270c1e0a8c0138153113a2dfa151c02702a62dfc1928ac882a7054c15186dd86362c4a151cb13004e0a8c307cfa70a0e48fc2748b9520fe2eb2151c60f05460c540a983210d32140425a802709ea) (ReplayFast.packedGroup 6 0x1262431c12509d23e5242cd1e706a612ec431879090ab1bac53c48519c5a08246d1484d89ea13cc813479f8a8a1e7c0b84849896a1c82422c0470702100c9078fbe85e714fc7cf40d785e6035c7fc446789e2119a420c845108239f40d38e84908b399475e81ad1d8921060d1895a907f145494a483d9fde20e629f92569017274c4f0867513bd1b764d589a30cea26a220ac415257d048636e8916816720e446988390242202c0598917013623b442d891b065215ea090c121117220e6059815b101520d622792de8e07185c1938702901702cc010800f002e007440588311092129c1ac9237152a2112405c849016620e440580b3024220d441e883f0d562d6ca2288950c96475c79f480b90b21a441ac923705ae202c422483f8d560d6491b9416907b4d6405946fd89da23da059c0b310a2048442088b90dfa246c41e833f10fa212445180f311a6216c4768dff0e921ebc99a8719121d20f605981211172214437e891b0d32149c29082d30e3218ba37ec0b311a602cc4248841122e0ca41ac86fd246e240237ec6db09da19f480c8813211a494443e4639813a37da20cc419285913de273847108ee141427b90be89f306b46b040b38c72214442080b30a4e14ac290851909f2215438c892b107a4ae227cc4f90dfa1c6442c46fd8e32222c4708325162513e627c8b13107a0ca443944f98db620fc27c8617105913e627383cd104e45cc37e87cb08e21412059c445002e007405d88410242149c28c860101661c7434c86e909f2385445d884d11de139c23448bb91762c4c0918315284122ee41f85e710a902ce28c85270c0222c44618835117602cc2f38e14919712c41e2483d816e185c19e8b590e0918e642888e9004e23a442d884110b220f442686111082213420a835906ba13d491b863b0c7221142bc85df1f4e232c20787d7088e026439f92bb25b520f646a883d094a13e4416861708361ea43e5921f11f513e605984f891d304840a9883491ab11048e148bf816e2d92452c4f12589216e374850106ba113c09590a290a3048445f884106b221444899237120a3e9c3e58b5d0f86216c45283371109216e3059445124e185c44246dd8cea240235ac90d0cea24aa27cc0b51059048646a812110b621040078021003a005c25384f90a121f2c3eb87930dba1ad441882d106a51b7618d87c28d6b003c010801d002e0c5c41844f9824223a442d884109664b3c64f86dd10b10486090885b108223a462189051226127c35a885089871b8427c83cd098523a647f88e3024223944fd88e891ff2354252885b0a121f5c3c9913706a20c6c41648d590b621f44f68848912b113c1ad84af23a9216e46a885b02422364420883911a6113c1ad8b1311fe0cd419687cf11c222543d091d521f612cc4634c4389564b8247fc3591f4e48dc46748d591fe23540908841188618544394c4391aa23644698ac1119e3e9c3e887f727ce231c03d92db0af218ea560c359246d23fe469812111fe4b4446388dd1caa236247fc4e911b923f605a80ca915b127c7e247c5988a3874142828918851b8e6df8e8088db04e47f4412188da0484420883911a60cb4589446d82420b9442088d3112a03e49619149115a20e4371846d054623223bcc07b0b6a4b6a236c4e7079a13e409280b30ef248c423687c491f7003c010801d002e4c1a090c121024a0c6c42080b325fd23de33e90768243212409088f710a923e6165909891ef04843fc892b25e203bc83680c10f963e9c1ac923712111fe618d87f882431b842748121063604943f988f9069e11cc90f87cb0f9a1df447b412182421b8425a8359001e008400e8017166a21643e5831d20f64234338832f10624b0c26290af100a2112090d2f101de0d6c22784b523aa003c010801d002e23e4418831702422cd247cc4e90dc20c6c09290c520da1d143bf88f7a0de0b9c14290a091970d641ae84f5080d226e13683171e951e0618b8780908323e444d88fb02b6210244dc359246e23dc465844f06b612d447e8e9d11fe475444d8ac110813a7647e8359246e23dc713c6db1009311670e8e2705060a1c74e41d183a23112815c4d709a2126a6f1c4c5098e47726dfcdd104123b826d5cdab1b7e082c6f14fb78bf64d8255dc69d0d4a1c7a01bc535072e00da555c557111d2a9e3348e191ff24e4c0108fb6954707349bb4a9d89d2419c8b04a959f4e1f3c3ee9434951f128ca1a4a87a15a2cd2536c67d1575299690f847122812946902902a92b7067c78c486989c20fb48c1486789ba101a08fc11f12b51d3635082730581047e08f8aa31f4e1f2c06093ff10ce29b408f8aa31f4e1f5c3e594090e9a2942433c11f15463e9c43387ca823f2a8c54e844d095e256c4348a8f182e1f2c06087a9023e2a543e180b3079a4e5c1c181a527b60ca453291d51555047e551895b10d22a3c60b87cb153a047c54384af089a2a9c55590d314ca03e488e869d0d4212bc0749368954f256c5518869151e305c3e580c1153a12bc08f8a87070e11348ea93fe90d32a7408f907f150d219e06090b0823f2a8c91f895b281a2a9c25787d70f260e544ad81a5154603a43e580c1094a503c53b811f28260c4c433948914c9219e0139442823f21a4433811f1f8e3ea403b943f14c9504e07487d712b613cc39f815101324e8c528540f91be))) (q (q (ReplayFast.packedGroup 6 0x1ffc0f9807f19aa337c3b28c7280ff07cc305807f0a1f0bcc13381cb04ca08f42a381ef03aa075c05f84ff0a1e15a438a8431101e05047fb480f8a8e11248fa9389273a12cc08e85290a4e46549258fd08e2b13fc44a8ff68ad307bc17982670396099411e850f0a8e02fc27f84f50bee48f44fe856906b60e3403180b9003624b485d83468ad3514c13284ff021a03fc24d91dd110a203a287c0bf09fe3a4c095806300be222203fc1f30c1607bc03f826704ca02fc27f80850172324400a801700be02a4099814509c204f421682fd0dd61bb42d585ad14e23d62286c5630d9910b61a083470d4a0e9c22441f3885a15a41a0829b068e0bcc03f826703ae067413282070ffe1c440f9450b896a47520f9cef71b263b5c6f480810a1a1d6c93c850b0a1e495c82181f28ad3099c0eb856918e6364c87188bb03de0bcc13381cb04ca02fc27f812b0e2a08f4042814510f91c5609585650a8e172c31686e92862138429784f5271115a60f782f304ce072c0ea8265017e13fc216823d0a8e04ac2b48a7909ea17dc38a862d10b61ba4a18862894f30994179842d04ce072c11e80bf040e067403f81ef00561ffc53c8395152a3bdc76b8de901020154286872f00dd2a562a3924894f3099c13281d5039608f42a381d70892492409584ff0e2a10c444ac14113e515a627f85650ad2168438a843107f6112238acd3909c20bf47ab442d827a01fc1338085028a07bc0ea80bf02662254871887d1a3e0a3465741ef85e601fc13381cb03aa075c0ce8265040e1ffc05f84ff0992135426e83cf08420f5c215842d0172001c028805f0e2a177c11e813d11120b940f788959ece0a3472e41ef8b8a22546b58d7103de09148028766912b14fc92b874f202e402c44a890f80063bca44acecb051a38a2444c341068e1a9424d86cf23f51c5613381d503ae067413282070e2a0b941a0834705361a9424d9285021a3f24870815104563b546c88f8b1ef2158c2a286cc8e2b081c38a822b1dea3b546c88f8b0ecb172412281ef0eca4a0a38ac2070e2a3e0c4448d6b24e635c2444c8891b723704122928291133bcc04088771da114363a8864124ae14340f947158eb61c547c14875872a3efa38ac6410e2a35ac6b885c903dd1c563a881710c82495c28685430e2a07cc0f780811b711c5677c8ef11f9e3bb41468e2e83df09140f742f380fe099c0ea81d7033a099410387ff017e085c10a871505e621d42ed842d05f622247b2888b85023d52444c53f111236e46a88de91bc237742b18ffc911345f43a790171f063b447b18d8d1ea6158c14e927890eb023c6488b5f1112344c1408d1e85e71c5404780b900be014413282152662085c03f826703aa075c0ce8207017e1084179843b10ea103a179d12b05e51e7e7de834085e711241ca879f005601bc397875102e20bcc7bc479f9b1636446a883dd0f3d1c5604780b900be099c0ea81d7017e132438a8c9109ea05047e484488e2b131c04780b900be018c03f80bf09fe15945af8da10e2a126c0a084b509663ec47ac488989fe10b417f926680ff099c0e581d700fe3a8243ec4ff1922159427085d3206501fe6b287ff1cce438c32e8ea704ca099c103819d10fa02e403f808f1ce221de2e4824510ed21f632e8267198e331443e85b507723f2c853487d80be001c32e826703aa067413290e31d4e35943ff8e6710ea21f2442c69d0d320d2243ec207089213d405483991b5a495473885c9048a020443bd2830eca07c243ad28521c10bfe18082fe90e70acc564486fa62e374a435cdcd1cfa082476e482d8162474a2f0c0c701625052183c307110a21bc43e43078bc202cc1ae835b003a005c183888b0c4e02e421c4307911221cc43e85e101660c1c21f8875094a10f443b922b0f96423427f908b258621aa183c5270a56148428c92b90bc21d1c445887d10e602cc1ad835d0862182c21980ad112a22148e1887524821f2c183882c912b13a425391e122f5220633a818290f3005c00e80b9121d178643e85e1110a21be0ad882c8bc3178444a886f003a005c05c80b306ba0d6c219890f10b611222f0c87d110212c453c88791f4e13943eb87d10e7e1fdc43e80b311122a5443b84f50bc12a56059835906ba0d6c2f3913f23e2182c2bc843920920f1253cc89510de21f444080b309fe22242748b350f9a1f5c3e8906f0e7e1fdc279812b0bc243b443b86d923f1225643e8359112a29e47d3923710f129e600e801701721f3483788810166149c29585210a323f0c43b91f72571225644a888510fa21d491f87d70f2621cc05984ff06a24b0c976489594f2225443c4a798a421464293852b10fa326c3e6906f09ca46ac95c489590e621f464f888b19361f5c3c98351112a4bb251cc39706cd030e0428427018527be1948b9c92b744a48d2492b805a360a48dc15b14991e7e01c879e913b023c9e442cd859a2272456c4e71159234e22988d291870074461491787aa462a35dc6650d7522ee1ae88ba921f4b7405948ff89aa2c1247dc03f154523de11192c8812b0254a1348ef89e227ba3a3d2cb016518a6314874691d3175c9f244fd889e13f2470c4cb2855235619f8a3883b3076498d43e589de0f92395c0b50e55234e246930e9187006c88048bb9c1602ca45cc4ed22c1228e0ee811503bd12663a5835108e6) (ReplayFast.packedGroup 6 0x1c4438c92468afb126c27084fd80c63a4a216c48d01f246541a4812b222110ae27f84d50ec50bce38d933103de055c98e8183017e13fc38787110e161c8432f829709aa0f5c21580b900be126c24e8315085a19ec1798505067e1f5c3c9835116ba26a2216c15b085a0d443c890ad21923e9c4ec442d82b62b2453c42f38cf614143eb879306a22d7a14bc43126f222220f7c183017e07bc38d87210e161c441e7865f26f238320f7c885017e0f3c0c1807f09fe12d40f78341068e465416f870b0e321b5c132826701520a5c69292f7037a3a4c21642978262508c270839903e7153c5d741ef896a22140c1807f03e60b7c17480f9067e1b5c14b82ef03de1c7409e865511c10a5e09580bf079e4cc427f8c43052e438c29884fd0af90a5e19f812b017e060c35b871c83e704ac25a8885017e0f3c0c1807f06921c2c38c826504ce0c4484480a905c20bcc36b830d284649541cc4157830602fc27f815706920d0438787110e1604ac44481f3052e1c6425a8449086213541eb8758852f2dbc4ef8b1901e22fca0f9c1570d261aac0f98297245e25fc4e990ef134917860959331086232443b2888886d3144c28a862c82af055c095833f030601fc998931d01f21c7438d865f0caa192c44284b505be1b5c1b480db027a04fc2f086d906021bac34585571c9e08f408f8a9916a62a122f0c0bf1112178443e82c286d303e40c180bf03de203c2f082eb05850a5e3398c2082af0d1c349879f00fe02b40ab871518ae13ac14b83688d274cc498e4157868e1e7c03f8715052e13bc0ab42978ce20a5c38c8b9f14390a5e133872110920b6c36b4157862a1c541a38157052e48bc2f38a1d0e322c5c5d889ed17e1055e998837b02ad178603090cf1d2602444448430854302148674157868e1c2c388879f030601fc05f8315015a1c5407c8297245e055c50e806b0e3212d416f82e90dae417c08e8c7702620b0c44480611b3a10c214bc9931d8626920c1c07f266202fc18a80ad09c605140a384f5028213cc349818304ca099c55d871d0e422124a1d943f03920b6c14b833f0dae3074035889d047a19c42ef82a106d2178438acaf916ca2f422f0c157136a274c1b08f7682af17840ab84c10de2207439e80ca8bc3502c3a44369976a315c4f08bf5186a308c250847506c229d2150c36923423e9c2818c0283071a4c2798141028e051427184c900fe4cc405f8315015a197c32a864b0862324453d8483092a023c0c1871905be1b5c1a3871513e62aac035823d1c9e06943128aa5149a17844ab4183890613d418a871b067e060c50e82a1174519ce91789b48543287427a8aa3173a0504339880b0542032a50ecbb31632277c4f68bf2901713cc917880b172d19ce035806d287e28ec917893e830713cc0a084f509c619cc25285050f9a1f5c2cb873f0906032c035806d13e650fc1648e6d23662a545108183143919ce0a084f50ce51a4e0a084f5028e051427184cd0996132403f8ffb266202fc18a80ad06920d043878711052e10c46488a7b0906023c186826b18e61c643498a490ce729e43398c0702b626ba339c369182e01ac3eb89f30f2619ca524c4a50a0a1f5c39f80cb00d627cc1648e6d149209840d281c71e9d292612f82e28d2713cc0a084f5028e051427181f314be01ac4f982c9160a25fc4ef880b0d262922582c4e3245e2c145f94a5f806a032c85c873904be07240608f4f034a297c9ed895698e7099c39082e120821b5a622cfe122c90da68d08c16852f050427a84c709fe109432f8fc102321124390829706d215544264b9fa45e202a524ca490d562e7ca1481f3245e2692621c44d26dd2f1e00b801d01712e8e4da922f18092e765b28af8972f48bc0c189d296cb27044f68b9696bf2a545e34b5d97aa2fac5718bf3167a127c5d14b5989424372582c3530f121e4406090ad27b6141c5b74ac9933e268c8b489aa95472e0c4d28adf17ea3b6482d931d17a222045f34a9597e626a45718bfb170e13a48bc4a7997862f1c0ad899c94e329ec83983d727912256259807b20e515f627a857c89fb021409e8133028a13f427042fd828e13820f7d33105fa0bbc16181ef219d222627f84890856138243ec4ff056a1354218480fa66204740f793c88ecb0bbc0f74715825603e4265814702820c34047889d219e4ba408e4569811e02e22b2c4f5081901fe32d807e8a1f04f4285ce5124b638841478e5e844f3a5c653407f84ca01fc188826500fe089c114826703aa075c3ff9331017e142c1a3834109fe04d409f814713e64654a1d928511a64384270840f0e26491a285c79f017e13fc26a83d7085602e402f8849093510b646984e085e704c40a084ff239507ce57c8bd1138230cca028b5083df004400d801d010a1faa03fc1f303de02fc216807f278a143a03fc2f303e601fc172834703de02fc27f85650e26142c27042f38ad207cc1798267039609940a284f5047a4924287450b84ce075403f82e506820d1c07c81f305e6072c0eb82651d2604cc0988063047a142c7e493f8885b07cc03f82e504ca02fc27f90e30a1e021405480b900be10b22b4c1f300fe0b941a081ef05e6099c0e58265017e13fc28c851b0a8e08f404280a5015204cc0a2887d104610b20f9c07f05ca0d0413381d50ffe234a03fc2f304ce075c0ce8265040e)) (q (ReplayFast.packedGroup 6 0x184c5804ce3953617ac62d4c5da3fa317266fc6170c222c3a66ec4db09ba0c2233dc31704da19ec1a64cdb94860d3c25d84b90cf719ec1734ca5896a0b7c36b811d194a0b1266bc4cb09b61022486c90d1216008a66ac4b90a0d17e62f985f899a341149fd4cc7888201ec5ba4cbd8a9a155c36b4cb7887202ca617c6990e2d2f3e1fc823e95ef0cf43099484937f2f3c57b89be985b184c85a4af7985e30b42748af7195f0c943124a65818e1f2c532921f105211cc8259158882f02d420b4caba55e48ea15dc2b905762a02444c0630912138444491da994f0a2c7834a9f953e3bbc6d582091d35327e05984ff21d9326e1498f1099270834786828b1e8910c61ad835d086202ca5acc1cf255913ae2758b5885e715c41794b97972e39f263ece331c8a0a1471a4c7b807e06dc7f94c739b4608347204ba385223cca5d0cba31742404a636d3e9215d2a965528c6d041e39aa636cda7041636ea60fcc1f18f633dc1408cf2983f33dc65d8281041e3462601cc03183e38d41438f06983f0a341408e32980739f49278e1a97670a1465e40d78c5a035a5d1c5150a2e42a41014b9f8aae442a5cec20b1c812e5e9698edc81af035c2704b678a26459a5b2c12b061528061d7942292631b9433287168a6b24c429a8a0083573c640d58e8496bf02d48354b5d89d2253c8fb4b5386be2a4a582c7cb182d2b26374830e954b3a1c77382091bb129ce1a887890f22256e84690ad14c9226e81a9142866f0b2c44d41ff840245540ff812f09c10cae894895b14e60cac19b898894e729cc4bb4aa395462a94739820d1b5d2a96107820b1b852a8e6f78ead04123bf254fcdab041a083c7374a95952a2a7c78882811d112a7e14782851cf52a5678f8e7d05123c1a542c12506361fcc1a7434b85aa0d2a2f7c6370bdd02f604780bc95072a0c193832912c92a0e57a8325137929d6325871694e314e40d78f9e94bf082466245b7983e0d8462943a38a960e8c24d85b7149312b41bf4a3789ea447a50ec4f113f9283e256849a92571b6c84348e180be02e244ecf011bee08247594155a4ca055244ac50b2772089a442c2e9114118be3178d6a90fb179c5f8480f831e0b123b2c765044d202e05a91628fb30d6c0598bc70c4e10e23b2c10b1d510aae15582c68ec70ba44534759894e127c62f46f7a6661bda317c62f1da51c7e2b783928e2b1b5c0e8850a8dd712bc90b46cb8cee19f45b34693821644ba0bec04902f91a26192831913310aae16d82aa8cf71df43c4465785be406a317c1af1ccd18b622990de8bc30b54789455d8bce4be48fb4543a5aa450229aca0f067624ba240c45108a60bec152827e885b0ec48af4421996a353422b8d46873b135422684c708ca403c1d7840c85e7077442087b684d334b466a839d193906ee0db9262831711442268549252105fe228844d28f105ee226848908fe0f141e383f908c900a666b81bb196e0bcc0dd8cb704d240740bd8c6d037632dc13491eb195600a40ce81b3038e072c6688cdd19ce01542b0842119c60e5c037872d202e062c14d829d02fe336a210c1bb1f9a32da134c17b037632dc6778269084206740d981c70396334466e8ce70a6a1ab49d48ce70ac231b402a8ce3005a0e5c9608592884306ec9f08cb684d306ec65b84d9098e108466e81c704d2339c2a692ad217a0542134ccab037632dc2108cdd038e3fc4671845702f631b4244847f0af20e5c1e282691c8e31f2134c44d150613542638099013a300c204840f0cae09a2210c17b091a11fc164811c82f706ec65b81c902f64f840dd8cb705e7088466f417b837632dc26c84c705e632ac2108cdd037632dc0e4844d091611fc0bd92a91fe2144c2ab8ce719c633bc36b84570d5a28dc0d3926319a110860dd8cb71b7a06ec65b810f09b2131c179c22304420542177c6530c0106ee1798cdd022a33940dd8cd70cba0bcc0e18cdc8377335c636802b05e633746738539035e12043ab87c9085a0e542108ce518fa03142a182ef192633a42f0862d0aba15840dd8cd08c5b135c245858f0d56197c38f918f088d178631a8637088e109c675442d99ce31b401581af09021d5c3e4853919ae178426b848b19ca10b4675855f0b22164c31a86370d5633a4115871f18fa0bbc38b41bb83764082216ccd70c9a339c636802b035e12043aa873105e6337413381bb085a334230ec65f26b1150e2268395072e338c1fb94408903178410382f319ba3e7c2a1853919de12046734421889a10822f0cce50b7e335a2bec6d123f514c61cb892a8903114422685490d961a22217c4d9098e0542216c05500dd10ae2e5862e88430e541cb8ce30fb23392179c28d19be04fc65542ef818a324c03f8cd6852f11fc24041ef8f0e18720c1cf291b9e083476f4157a43a3c6a03fc07f017e055c0c1843b03dd060e05f8157070e060c03f933109fe12cc0f784210cbe3f04216807b078a0a5c36a90270aaa44343904297910a3f2a0f7c4b3112a14c4538415783062f1c03f9331017e13fc18a81ef02ae4c741798885096a10ac2168673052e135c385902b068e0d241c68063085e0bfc17782df05d20f2405c85e10dae153c2ab808501b619c4727823d0fca047c83d8a9e852f0bcc44281ef096a02fc21584ff030610b42be84890c5a19cc14b864b0e3919ce32f84488c5b) (q (ReplayFast.packedGroup 6 0xc7419950c386a227be3c489ef0182423425d84b925ad42fe4ae815b15510cd619a87caa17b390479b84571e8942de24f928e82ab42b482581549c5f050c5524d598ce2224a673c4e919cd07a609281e89aaf13d47174815982e1ec460b87cd0f4a20525d3d339174d0cc699c8be683d30cc40f444c389de130a344c68915a535566ab8d55050e3562832c12520c942d634e80f905be0b0a20dc41b232222fa858c13513f942462769090a15f17a42f689c298ff31fc1048cb899e733cc1a84daf865236ba854c6d9061d429e9799020866b0304a3a4333866a0cca3a5c5e906a21d2c852c4bb2185428e16f910ea12f0c644b947bf8f4a41bc3df49ff86aa43c486b496f9ace357c14380348d23081c18946398bd618e21b8c37112dd0cce199896284ab1b6c348825513fd41de2779076a12313bc4df5087818e1e246ce4f958a723e5453842b181423f1c09e920c855f0abc158507387fa112251cc02d14713ff61468f628e2714043898ffca0e3035413b506d9efe36341cb8f76a0d7002c13b4ecd89ea3b32643c08921b5297e0148a5f190d39c67388ebea0bf19949a5505b9cfe35ec0d78f26990b15c46424201840e0802128c2510b8a06222cac3970b2a2da2824c241208541161ca8448a08701fc7b9502f807e4dda433c4cd10cd39c67388e7ea053132c8174e8d8996466a3aec4cd0eb939267688ef3048a3e0a39bc28f1f0917be39b85ee9c43392474682831c413926140828d1c912a9e0b58aa69acb40a47c0458f8ac214e42c7920324a518be6b2862e9b1f310c3454d659b1e068c0d48d64a07f20b44b84ea38a7206bc95a8a709b1f3a8c6c781a11da5283e2268a0ea06b3e04750820f1bc940ce6988fcaa0533bcc1058ea080670f740194e71834235ea6e7ce711b9d408608b81030935401e7a98ea1050e3962802c8c3211208127fec2ff11d13fce0a290d91f9506262b1818880bf02ec02f902891c3023c4704fe980fa12d46ca405f80be02ea001d00b00050eee02d803b07753f562af85631da53f3620986188fd314fc3f4883886fb0e541be41ef8ac607bc9414fcb828a04cc27046c38c9a099a08dc11b0d851f9e2eb8fc48e6b1f9c39a92528fcf00c43f34fc5842a46ea361cf6727821b0c6ca4fbd89ea1fb27d8c05b038a3d9a7d1d22124550ac6158849a9f2b1d5c3e483648777041c03e83a907764d027b3c03b25413d66289819686cb18dc93b409f8ca21d3c0b840338066027c1b24f57840e4e027a5c67d023d3cce10386049e0f15448d64f01853e448a77ed36513393be61ca84429def2be404d8b189de3109c64640ab840e02aa626c2d705aa28ea309c5d91a95184662686130c213136626861516393bb694c89a1016a258a517ca2f14753b7661b809b18d13b2e5e8809b17e53b162ed8093040930fe8598b1a96070d844ec4aa1933e179c4d54a8b9516318c61f8c3490fb21f45e84a8b96062a842f38a8a9d7b266419789849ae7145c6b94eb38bb21bba5cece1b173a38b2756c20704c92c0e2f485ed186118463088b0285b3145c7d1429982de0b6414c4ea7895e31b67e68c6c86730ce43944e9d867a22fc30b91769117222c7524e939d263a6e2f485eb17ad3a4e5fc85ed17a53a1e5e2836117a518862338620857b0af49d881969cab12bc72a90b69d0b031c56f44fb867613ea739c0b124d91e8e0638ae48b171e8c2c5496f887e25bc9b5480f8c2e02d498446a78d4e203a6d5d3f11b56278a675c17519d5063e0c788a29ce335ec0628dfc8f0f172402a8563048a06260c487870c350b461688fd527f539be8e0835090c70c6c43146cd83421b32218c431242117be29985ee947314dc51c4a71805629c2461c0111185119e2578466922f011c9aa48ff887e245a267c4cf11fd39b6311861f0c4e02cc2974e6b8a3e45b22b3c5130acd1ed627787b49ccb06a499642f986220be2249c4932199117e2ab845e9cbf153c9444e1180d6384272ec6a712dd395633486ea939b44144ae496f892a1a848c0412f825e0f4c49645d389c2174c97a460d8c1a25bc05a89cc8e0702d438140e381c604b2381c617064e367438193ef0f1211dc25e93ea996f02c481f441b8c2e106a310c441196e47b22eec62103f21772728c4ff0d4e5122723d20b245208e265bc3d3200e0dac22080e321210b061ad835d196d0aae15582c09c5f27f48984e2986522c8a70ece0b12d1385618f896a9a730c8442c4ce39a720c8c18f897288cf03ac2334a9b99c62a6c08f47758eea1e32705c32714e537be338907a9bd30c647614de1a12e305a543ca870f2137761e4914a9b871a6c86383c922a537064fe86ed0792431ca244dbf889a4e9c7fb4dbd81c64c526dccff50c0536be193831d12c136b617682f1058136ae193832912d5284e16582d51425368618f83509b3b0c9c1a84703a06a1c0a6c5c69d22dd329634e80f91949360e6a382c29ae31e2c59d4d6199de102c206836d2311351e24d8573214934e64c3832712bd346633e8c669a27060412e4cf78c4e43d2679d40b0f1d33be2ff926899d7144c2d3933e99d31a94374833f14e91f661ae87d899cf41c490f4ce5a1e20d2a33dc2cb0cf5337e8ff899898bb02d4926456f8ade15c424d86d305891bde2f386f6883702d420d45dd87aa177261fc5eb023d2c0662e8cdf187e) (ReplayFast.packedGroup 6 0x2d6ca2287210c963cfa42ec95714c6056c7dc47b792ae0bcc48d84e510ba22243db8957220e21823dbc4b512ae0bcc48d811f100a1b648ff80db04da0c4c0958fa70fae1e4c272885d203e03e434e82df028e04744a482c518f6252c1aa82d5051a1edca1d81bd139a32ec65c944509364f1c540494b92ae0bcc48d84e510ba21824a4cf4b12ad0bce99c867101d213cc226885d111209b480f8957023e0c4c90f8ce702561f2c3eb86d90f260bcc72a894905ae056c1a78315061e257428082f885e713cc753894b16760bca4a5c0c1246e13cc80f8a6701f20b7c34e80eb12ba11f45298a9726d61eaa42ec88904da407c4ab849d093e129c252891b089a03a491b811f062613a44a4885d14ce2a2407c82df0d3a50ec08e87b7076a0ec416a8d2690bb04ac91b835909e609b475380e912ae1404374869918860bcc19f82eb10ba29644a593151032402401183d708d22972179c6990dd21404095923706b203a416990e90e320994179494984da0c4c09580e909e6113480f8e551552298c280833f05f22b22444c95705962224239849f094a246c99c867112ae047c2748949129b0c84a43494992ae254483f895312920c7c6f0488992ae5224165811f243e1f5c3c9834f063e2522179c4ad1ffe449436486c505e50b762538cd1219109b616e8a6f111209b45ad872119d23c92444c95904da255c4a68a6305ba009c5468c170f9603044444959929a056c4ab494d84da2564860894a9113457444442dd84da255c16e894d2256256216ec26d12ae29ac08f81a510c6255a136c1a505ba29bc4ab8a4512960b2c1368e111a82246a136c1a5148a0b744a582cb12ae0c5c1368cda948b069416e8a6f12ae2914708891b093e296ca448a5494b7255c53782dd034a2914708891b1f4e1f34837849f1cde13d408f867d29121bcc52d871914c139be537895705ba06945228e11123639bc537812b12ae0b740d28a451c22246c24f84e502a21acc7a5c31510c13846280844d09e648dc0748f4b02561ba47084f4b81d24ce425a84f318da295470c82cb0d264f5a522c957148a246c99c811f0ce22a46274927a948b0c6c399895685bb06945378a45123613cc2568c6d023e2a4416e80e90e3209947898e7f051a38da548c9570f6e0b545434a4592ae3e9c3eb8793148a503c16f80f9096a255c7d387d70f2629bc38c894904ca1ccc89b8cf9062a3c944a686a711aa511464693a4948b255c7d387d70f2629bc54882c905aa1edc38c84b501f209941a88cf9062a0c6c19291d50d4e2914a2293a5191a108c7924a919a82255a537d01f12ae257489787cd0fae1e942cb906f0f2644c454884e702b62aa40d28a6f1236127c88c8f6106c22a247a587e501b65224533943b281d3d864ab849f203e116c22c8291238e3d8416f8a66a233255c48d849f203e2a44273835f08ca116c22c911905220b7c8e38a6694df255c273901f09e648dc99c80e906be19c408f943914de1bd409584bd26b944c689787cb0182294e80f8957004e294a897d01f12ae3e9c60b923f12362a4483f8a8894a729bc76c8a5294d7056c535512589e620447ff5107a20e252a860c95726ae047a84dc9ef2249407e84d901f1236255c99c8671023e1b6c8608ce7103a12948568951182e41fc4a9509b823e06944ab84e9203e246c194895b213544ae4fd811ea183255c274901f1236426e9919338a03f255c713811e9f73252c54789589a87350c3e74e6f81b63d2c3f24e11a08e0542657c2cb21e51e160928784949b39bc8594957834a255c6578a4d023e42cc1a884bb09821e2c83786f50ce219f499c891a995f255c0d2832514992a1e5438354953341ac84d495589d22a12382d47f0e3512de8608fb90e0910661938419097212dc5af847722e9246e54c891b12a9293e0138c17137d246e48d81a494970b2c69c491b823e13a46578a4a9113246c52743b5874a0ed424d44fd89fa2222155c6a50a0203e4257844d0555366e0b491cc9acf38446cd901f1acd14764cf815b17a90f6628e8e5107b110361e8840c81d712bc0754cab99563d222e0d38b24322a92075c0eb0b8144a636d8ce69a871f745474bc78162350a019c53d00650b065e382c0a22f12bc2f8922926ee4c7a27dc4b909f5444627980a5027a4fb2887c0a5280d44368ff8aca988b31148ae4d198152346491e510582b6261268cc5fd0eb91a6ea1b8d1918a9167e28f859f0d36456a880c075270543ee1ad835d01662f1c9e745bba1b616ea76ecedd13c541ae27384e5137d29468358a50a1eb035413d4bcf87ee2f3a0c9c1950326147c29d50ef93c230d404d8c66945f28bc49f50ed815248f4a3b804904692c160638b04a06f00740088009003240da74fce9f050e3d42870c54d250d40de1829036843f101c10f8408a1bf4f0c2824419816a106286ec67101b61c5408e50db8d7e445a50ec4850d3e485a2c7c44d1439106630b84188777068c2c741c183820eea86cc041259910b69da842c86cb14cc1b240fd81fa50722eec6ed0bb9362e16f8d8a9e0f100c7834dc189fe37026e1c48b1b851bde27786f6825f006c097456f8d3615ba7d9c6ed1f65434e0f992969cd71a6c7354889891e2222349c4ad0d2514360d0850ca1870ca486149ef865227ba35bc4f50d6d433633a889292b7204c4ad881c8667)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14946c7432793ca17ac4e3430f841e3d141448f0c85bb376c1448dca8583434c6c342559dc637120b3cec71e6e14c47a0400d801a20dc00682c102ce235c46d860f09d250444384167801a20dc0ad82c0801b0b74006401589d2129c12a400d86b20b0400f800d00360054187816706c6215c84089f7064e149c418436385820d640b2816b1b4a11c41b186db20f614ac841436382ce0c3c42b4167861e0b041ac81670a3227ec1b145198582059c1ac830f003e003400d801510661ad419f883126ae0d8e38c884e861f0d64160852d02ca146c0b5851906c61a2c3e282c9061e19d418a832510da1ad60b4816b02562b2233ad099069e22cc3c890ad149d0c3e0b2816b0d6a19d418746b582d205ac18a832912162314402812b21510d8e16086b506520c841b188a902b60ba449246b582d6059416083590cea0d8c187467593de41f41a7852b8ce20b243e2430f8af61ad449282cb061d0d8e27981670a5a1c643754359858214b41ac88c105ba214c295836309e61bac3b182cb10b114ae095816902d60c541948ac912510d661ac885286c70b0429681650a3605ac345890706c61f1216ec13f0a5a059428d816b05ba03a4345876485bb059c29681650a3605ac16e8ea9060e1c643424363859242620b3c2c10a56059c33a8363150d19d6160852b0cea1c043a3871c88e713a42394747825613a40b4816b06b62b241888315023e11ce3a5847310c11c0633a812b02d205ac43f871d15920cfc07889808ceb212c160852b0e3a04ac2748169003e003400d816b002a0d6c5648311062a0cfc08f8861106217a424f82cb0cea4cda35ac4e9003e003400d8015069e42643c587f3121a41bc26089028ceb4cec421452b82ce0b044608853123e14b429485230a364ae4095816902d630b44948ac9067e292c453452785d2220a0b3c2c102ca05ac0b383590a3325541648a910ce23a5c284c13f0f890d6618d82c102b624841ac876282cf1c740b3816b0a120c5418b882f0d4a03e4163450990a60b9400f800d003605ac00a872105d220c42848341066d142600a801b003e003417488310d920b8499c882b1086442487888b886c70b5c45e82e9059622321aec7d30a110d660798cae861f0ba445442c186b2234442382c102d205ac1ae88b702561ba4187833f10f629fc450435d922a0c6c2bd891120f222121adc6e928610b760b2816b05ba4f5a1acc8d112320d64193887a86b3234448c8359122a226c442891086b3420448a42c185960b0445043079d520bce364871a85bb05940b58e2085830b5c1748910846f05a40b293ad23de047a09dc2371e92047a090c513244d02ce3c48791018242b493281588043132c900401d801e05a48df40178622047a007cac1027602cc1ae812106c6003c46e88d9119e232433a88ad118e0bcc3ea871a801f0c1c059835d06b60bcc9e7813b0242003c48482f31f4e1f342cb836311e60d640568b49234e04843bc8a9307ba149a007c2f305820d8c090800f137e19d425380b3243e0b743e587cd11324234837852b235e23d41d988b0801f0bcc09082c1094e0d6409d80b306ba14649d085050f964234295800f234e04841ac84a70a0a1f3c3ee87cd20de50e49fd8017115a22d4a22889e802f22bca228896801f04840078021003a005c48686b5115a23aa295c3272285146609d87050165113e7d1913e85830d8c090813b120a248c478849f089e247491587d10fee44fc30582c0889f048409d8905093e0d8c478892301660d7490f87cb211a113c9d088e5234e22b2227c13b0166182c31389270db60c9c38043638166113c179435989ca13a4484412182761c8409084f501660d643bc8362824304ec4808913024214ac28c868301660d641ae88ed05e61c6c3ea874711c619cc1b08f388ef304ec38d86530e8d149e09d852b0a321a0c7a2871b0cbe1d1a179c13b0e4108ee19188f882770bcc05984ff258604ec1a28527047504ee05984ff25860d6491b813b0a3214ac345802104f6003c00e801725e2041407f87c50e32387c3bc84491175149e05984ff026a051c41a42f385e604ac28c852b06b248dc34580b309fe4b0c010827b096a0d74293835b003a005c97886990dd2041436b8c9f028e02e48739023087104ee28c852b06b248dc34580b309fe4b0c010827b02760d7429384f526a2102421e86030fb20c4409f8135045e20d497881050f891f6609d84f501660d741ac8409087a1f6442d871c8fb302cc27f92c3068208ee05984ff25860cac28c852b06b248dc34580b309fe4b0c010827b001e007400b87651c3e0b847a88f75050a3d7a0c1c1830476047a3dbce7b1d120a2c70d45218cfa22b2189d06b0a0d04ee189813b016621e4227c43d117504ee09d831301660d6c88980a904c904ee18988bb0166005c00e80b91f860d6c889907306ba10e41ad80b3222613fc007844f003a148428c80a91f7a047c8098f49027627e46ab431386b248dc17987d9117611243bc8267003a008400b800f0ef2387c978852b016613fc961827b0a321a2c54a81070da24b6a179d0fb10f108f611e8e4f023d09b6136896115aa0ca4561426d84da0c9494d426d93360c9c4c441a58636425a08fc1a512ae2224179891b1f4e1f3c3ee87b710ba1edc80f8957217e0bcc48d826d06261edc343811f0cfa) (ReplayFast.packedGroup 6 0x7fa4aec55312b927767748f45041a376a12ac255217916ae23f84510b55275678b8f190b2a35e24e6cbe30cfa2f6a4e1d0611525269e2568dbe932b3e9c33e912681670c9405880b306a1226e25a870120c6468a103c207113525b61038ba092bb081c81c42d9840e0b623ecc2070fb10b0610382c0823f081c655400f801e047a446c88d023d2226444811e92b3444408f4957840e31b24a9d0e5023d2546675811e9297346408f49499fae047a4a0d0ed023d24b65e7811e925340dc08f4927840e46a2492c20723690ac6158811e9247081c6424921840e4af248fc207190d247610392a69237081c9554919840e35ca48ac2071f79244e1038ea69223401408f45dd8bba047a486ce47023d21ee43d811e9217081c6dc45c3840e170a484c2071535241e1038b58920b081c9b84903840e2e7a0ffc20703fd240610392ae90db21b408f48f9840e4032154c2070551117e103845e90d3081c43448f5840e397a479c207208d23c6103919291db081c80e48eb840e442a472c20713f116fe10385be91c7081c69048dd840e310246dcc4b023d2366103915491af081c8f448d1840e455a359c2070d65233e844811e8f731ee408f48c9840e3f623cac2070f29231e103937e918b081c95448c1840e4ab245ec207256122ee91e811e916f081c7f248b5840e48d2459c207260522c610391ea9133081c7f647ed840e3fc2303c2071ed518161038d848bef17dc08f422f845e047a118c231023d0896112811e82e705cc08f4603840e404a114c229023d0886110811e846708cc08f422d845a047a111c223023d08ae115811e815302a408f40a5814a047a10ec21d023d086610c811e8423084408f4217842e047a10ac215023d07e60fc811e8427084c08f41fb83f6047a050c0a1023d05e6103817884c3081c1304263840e098a0fec20703f917d62fa811e84bf097c08f45fd8bfa047a2ffc2070c0d080e1038202847f08fc08f42398472047a2fdc5ff023d05d60ba811e8b6f17ec08f4235846a047a2b7c2070c050c4610387ec83ef07dc08f4265a2e22db20f4cbf103d2260416589dd01e64cbc58b41e981f207a408f826517620c4444c8c65067e318c5f88b170e4227741928d2d02561ba41848273274a511435285010ade22346468d57186216dc6218429141d16de6968c530cfa3dd42aa86c71ede44742db426597e22c5c4f689dc83d3081c0f48a8b0c0a30c4132809d1e52050c6ec41e99162081c13284f518c607a438e89f91166113426a8c530cfa34345d781f30aaa050c20748b389ea04ac5f889fd188e2c5c4ee80bf064a27c481e833f130122c6103826509ea07a40958b1719f21c7437489fd188e02d49be41e997622fc458b91371762318c58b87890efa07a44ee48a987a6008a453cbf110961c745fc84e90d32003425a88a71152260407c82df023a22bc5f4849f1f4e19f444987cd170a165c19f802708b20b147438e6b00b650ec0cb48af896a0b7c07c811d0d32140422684f3267203ac1d28d950d02054c4178e511062163a454c4e920f22e1409586e908d22f7c570915d01821f2c7d38c1717d2163c5e948a781b603a48ff8be8914313b433e83290db6287a44dd01302f209ec01f943e9097269c44d8721109627744f2896d1142265459a87d70f26229c4ea89dd13ca25b445089950dd204ac34c850106a236841aa831513020b2416a82d301f2195c16289410ae219f48ff80db051a3294692943b111e155c94089b7197222b46ab89c2914f04ac34c850109e64ce434983511b420c544c082d301f20b142b8881091430c641a884e90f161e4483790ad21423e9c99e489f9e7e38f41498e82913722644f3480f901e11dc5af48998df61c722d5c5ab10de1b5a44bc3c308821c82356cf650d5a3e1a187c483092e12546c14003a02e000a09bc14b026d0b7618782dc801f003c887488d801e366a444c00f1ac10dc600783708563003c1584885801e3b32310c00f0c41220e0078ddc90ff003c72e487b801e33ba43cc00f1b8521c60078dc08bf3003c2fc486f801e431a436c00f1f6d124e00784928823003c2084629801e18a242ec00f28b9216e00793f290b3003c4964857801e4912427c00f213d211e007932481db003c0764823801e208a2d5c00f0b5516b600785ac9087003c82a4835801e41d2408c00f102120ce00790d49063003c85d47eb801e1faa417c00f1f8d0f2600783c89057003c7e8452f801e14ba011c00f00451f6628d929c8d97274c04d8c548b0b1b2c2c28b768e6f1cdc75047d593022cfc2f38b32825f003c27a812e8ef30ccca0089ac8ae7003c27993a7089a003496383ef0e3a4a2c3ea83110ef238647fc80d701f61b9c38590bb0ae62a9a3bcc4f3274e4a2c3bc87d5a1a6180a3bcc22918051186226903108c24eaa3b2c54f111d1d8e34c87208e8f1d1c6608d290512343a3a3c747176633323a3c281051e346a380c4b50dad19d633a8c7c8d6b33fc88a8cac849713c4452921908d5091e1238ce10496328233ac291194d183e5418efc88af1b148fd4327a15e0c9a12ac60f1dd2095422b8e2c8c1f0834437452d8a5a3b6c1418e2c8a5b31cc10682831b9514ae2929399258e1a2a293cc731c610e9625692c727da0e94507451985224c62238cd27051a32ca1b1ce791d6e08346da43598a2a)) (q (ReplayFast.packedGroup 6 0xfae1fd83ea8a2319a4628447383be11ca238c4711995126624c8e251d6a0a4474c44998932398c1478e5289330a341498f6c88e735a420a446d8da21c8220ac2bb082a00045138a21153a285a20ac945127a2a74499434d869a3abc1458e8e869b0a4c7ad434b9c96388c1448e60857b0af475a8e910516389215ec2bd1eba0a1c73142bd85120a4c72642bb927e00045114299939600045ee4271938200045e8426f8d0e1bac91b866711e5094e7498001064d071616582d71305037e07488ae8003000406f8197824a0c6c24c40df81be00043a589ed1571048e327871c81bf048c06f81bb05be03e434e84b500020b941a385010e32094c161805b038a32546c1819720c6144c5d741c5837603e434e82df0586016c0f48501096a003403d81bd038a06dc8318c030e161c4441a826f1a1607cc8f18d0484df0aec1eb846c84a70004135812506360d443c4877d05ce1b8461f42478c5a12d47fc85bb04f9048e06f81bb05be03e434e84b500020c6c1728d8b058a18b402d81231a8e0af46918ffb05aa094c650412381f2037c16f869d058a06ec00082e51b1612d418d86a7024506ee16f80f914b9048e0dd81bd038a3a0478a9063051a31dc71c40df80020c6c06f857b05ae049465b8b1a81bf2c644f680018246091c1388c4d0246091c50180df04e204ac00b8415000228ec0b7826f18d20cfc1638b1904d60c941a58775052909be12381230002319c06f83290db6150c1a640df8ce24ce434d400184e2048c0008a3d2902281a000ca03002e05bc091824706aa1e343ee878b20de1dcc09f81470e9611cc22a93390dd619c433182950d620a64586816301a2160c2bf932f04de2c6c3b787270de61d042f280df00021442239ca03002e05bc0918247082a0d543c687dd0f161dcc095869b052a2c34135932f163615ec18a871b058f511435282c7159109c65018017048e105407c82db04e2511435287210c7e192c6d6847305ae050c0ab4473882a280c1388247288a1c143058123163211cc62442718e36091e5018415048e1c641034247882a050c501801705be03e434e8dad096a1c7413882470aee32f40bc457785be195c435424784e2048c16a8a3f147a091c19486db051e2392138ca03002e105407c82df0d3a20446d684b502464fc409f811d0286174c0de86e305d6300a123c2d51406005c20a812305be1a7407c8a3f147a091c4508a35089a03a491b84f312264a140758ca9076a3fa2123c6db06520a4447241239406005c20a80f92186048c25a869d05be09c46d68719048e195409f8143023a461454f881105aa06f42bb8a4090234d7c1614577802e009c0a1857705aa195e32a8a9e8aef205451942479406048c20a90c3002e1a7407c82df1b5a050c25a813f023a174c552802704e2091c27f8a450582418a123c0170d3a03e416f8dad0aee12d4013813f028602fc08e85d3148a300c552906305d60b04123926f1931174e01f8cbd0c0515de16f84b501f2190c31f9063027e050c08e8aa5007e235a091ca03082a1c8438d94450766182c2bb815b0166048c58345778c16056c5908c4f08e70c9423942718e3a081e34e80f905be36b425a812b002e1404374833f288a195c3a682c504e215c4756820723aa051c2e94207896a15dc09f8cbd040d15de67a8cb9027e050c1468850882b1d2c20a8b710aee2dcc9fb86db0e962044472c54306a12046338867d26722d8a2bbca030e9610545b8801714ce1c6455c857703d217a41a890a5216511ce05b835125fe1e2425f80c10f524dec6ff441594ce1d2c53584150e32260220ac8e514ce29ac34c8a030dd2005c3a5800d0bd211cc4ca8315064a1c5c3058415156a1404095862b156e03a4279881091cb1d2c55f8b2911c929ae3a58a6b21862de2535c74b27be29aa537cfa7212a237a535c4e914061d2c0958017001a11cc4c08a73102a2c4c4308b5716c2127c42b8b6a94cf1d2c5338b7116de520455c4a678e96299c0ad8b7694cf056c0598abc9407280c5308ad3064a239647290b2940729840ad8a670e9600340598a0301d22ab44578ad0940729840598a0302b61a44533874b155a03e435282db15a22b2c25a8719132a47fc56785df0bce036c563811d287602a427a8c1d0731280e5358a610166280a535c2d5150e2982533ca6114ce2eec0598ad494cf430c53045438f121e2c060908d20de42142a14a61976a4f745668a61097642ca530ca61149916ee38085170b75298e7fa85510bfd1d2e52582cb01e60c84879874b002e0b2c0798321176a431425d894d14c319c433e8ba68e97292c3a548e5897618923a5ca6311ca298407983210e961c640f44a6394c242040788b1c902312b44088ffe91cb29848a688e5210231a2472ca61229a0b2c079832111ca4fd461948e5864203cc530874b03d22394348812b229a13d47068c49207a2c623b1c76305a529860788b1a94bb12d409f811c94b7155460e8baf07692176006885d0d2129662f480168b3f144c2cf4a5589da4062529d301081d293e34888da8f071e0c17340d981b2008a522c64f0cb638ba230c4f3089a005c37482f908c2255c50fcead1549248e338933923ad0b1e07c901b058e0b6c49149f98a6615840d4859093ef38040628dd493e3154c2b749ef90f6103a4f3cf311d8e090477349e59f66) (ReplayFast.packedGroup 6 0x4132204c48908fe10241e283c10cba16b60e5826680670204019440984621364263918502a108c6244847f046223dc11192d9078908c60a18cf8843b0594229847f043a08c402287e311d615349cd876e84630874118844109aa1224263847f081e3d5c45a803f078a101e2da8720843b059426a84c70152103c01a821d0bee089426c8451091211fc4a085ad1f5508c626a8489098e11fc203840907820efc46282308ceb19d463e8f1105063c7a3dbccd919760824640478d8012170a3bac50b01a6089a27cc1430a1d06c60d884f8880b242c2028f328edf028c0114765978e25ac05a89ca8973236425c8a5289230a5c24886d68e97238c2704069891a122422980688d0339cc4e880b512e507f646c82ff0127236446e809303f9006600c800b01551826304817900161af225cc5c300122c9a132c33d04c911e641190ff0045099606387cb246612ec25c826488231a0499c41dd879a0c9405b81dd02b22cbc23c911a86e323fc22684ab26d63944350837108223f7a2d5c00d0b55174e0e685d28e6b082439a430f891e0c3a3a0c0a912b10b1e19f82c68e4f097c4a847058d322872377d2390275069e0d38f0085830b0401a466d83724382296c66d0a5917762fa85dc8dc725b410c46b1954a08e2353c8d1006919ae47a8034846b47bc11a416b82d619a42974663801a205a318c6311aad0ac605282b08923124443c44b7816e185c25b423fa47608fa2c8c5910469175628d81650a5217fc7a445c793da2bc22cad1ef0b23195411e45578256215a29ed03f105a4a92034c069004514b61818eb28a5700a469a820b1989117e02c801c85b3236445b8c9081af02940b9823e81a3075c13340259162235c4769301007e035c22f852d28f20094355819d1c82034416c86350b620f6c2954025916223b498080d708be14b45559479004a0a0c29e86ab033a3c3478480d105b218d42d883db0b2a3c2a29ec52d1556235c01f8d768a5b4a3422f452b9c7e35742ca8e3a88bf4c0491b868681af117c46b800901ad1446000897d12fe389c4c2446f968200044c3445f8bbe009448188b10a5a22c4334930128f24b1c9a5441f82be1d843e485610a6e0e5c29893b30b21059e04e816683d731c463784e082c7341468384e081af4c0445885570a560802012c16311da067446b803f00124c0448188b10aae051c91b85110d0e1aac17086c502ae22dc06b89d51e36058c9808f1712060f74012416391da067446b803f260222c4068863502c6117c48982d90d0e193c36483db0d562752068c0d11e662464452935a82c7131427a82c081a34e64468402591ae00fc6a788b11b46009400488ed2602374c1ab8dd90a7a11bc29286630cd2372c0b1828301a237340e781b51bae36dc20f80550ac208046dd85c703d644b2237c45f09e651e20e6c1cd25c5107e47d93011a9e49846e943d9970e2e0c0ad898886971a7438042f7883e1752144c2f713c909e613c828f0502347213ccccf050a32fa117c509044d08a669582891985077606087cb0e921ebc915846f2271064e4bb818fa6ae26a207dd3bb205e047206bc0d71e363c341418e4081af035c07d82831c8618dc71f40fb9e3218dc78e40d79e1e18dc7854035869617d401a818f0cd200340ee921b0e321a9c4368765095a07cc2fe8229002e13cc70c8ff90666006407d83d919fa035a0c7c1dd0cd600d41a585b70bea08bc1148193002e09e40c7871a84f30b8444d418f801a20cc31f87170cda20c40c782788b0f2e8c71c447385c21c020c9c017032508ce4198586832707743358035069616dc2fa822f04520034329863f032620cc38b866d04f24ce411983bb854e11ca119c34b006a077400685b70bea20cc38b866d277208bc24c41938e3619ac01a823303260a9c44d42338666077433582291e5e0ccc1a5871b0d56077431a822f046608a46e88e8107763b020eec03506961ac40ee82a50dc61c6417146e3806a08bc17588730cd608a445141dd806a0bac43986e3006a0bac335822f04520772371c6b1069600d499c871924351ac601a82eb068d1a9e17a86ee8cd7193c1a5465790621c5a2f2c0e90d0d00d609f8034850f38ac1438ec8806b0d2c32980348727019c9094035872608bc11480350d92300a1ebc00114f20f5c5f9809b04e10f5e0ad84a5170e224c5fd40358696160c1c986870b6e1a5c09a8c432432199452b81f3046608a40069237262a00d48048819004602441eb90a70b7727dc4b7403586960e4c3439237045e17f41198229263a4adc99889f7006a3a0c1438d5e8b07140438d457f898a126a2bdca11144e4d5c5124393845e08a41a6433384da1de41998319000225ca1a5c393002e1c841a582df06810d363db834d1c660a24722434d850e326a1a5c39306960b7c390434b845e04fc1c987210d9215ec1a5801706550d2e1a6834a8af7005c1c987210e3a04d40a382df0af511ce08a84728af709e42bf93888ae70a9c0c94393845e1c841c9813f095a15cc7ff41dd83ba210420a4393827e15ec3b2801707261c821d5c1ab035e39f21c9c62d0e3a1a642808701096a151c09a81471fee15fc07c81bb23aa32948ee83ab0e160e4a2bfc62d068209e433586e513f90e4e27a86990a0206ec8ea8fb521620e4a2bdc22f027e08a4601457789fe28b22a1cfeb10f5))) (q (q (ReplayFast.packedGroup 6 0x36f4043923709e600340e89117009a4a142d987ab01ee22a2043c08705d9053609c80250d8a1c6c0fa87210c8624c428086bb14ae1a1c0c58017246e04142de82db068104e609c86d10e4219640919339051504e609f802502f2055c3e24123804a05e411084570afa1422080c13f0a92153428a802502f21f14368857d0e4219642d285a7028600d411c8017040a352c85c85ba804b050c0bc8101036a23c401289050ce904060bc800d0202048c2a3864f12322494280846d0d223ccc0fa8747025613d4441410182720404362854903161a5c34393990b0613cc0ff4101827204040bc87c503aa0d3209cc1791b521ac432d845704120a1409c8a9e820305340bc81010cb607548fd86c50e8e08a4348871d0dd20a220eac65b02730754131410182f2082c10782dd19721b440a681390d221c6c3748100841f1b442f2420b829a04e40bc8a95183e1b142a4818b0d2e2322104c363041608241078f0482f30bac99c81790e4219648fd828b9e7e09e64918001236505e60bc85010e3209e400b8035027e18b436886cf05d60bf40e8828a85fb06ec838811c85171b4409f814722d6050c36792430206436c1cc844909310a1e14385f084f305e438c802882f30d6409182eb05160bc400b871b0e3a1b442d185b102f209e2145c28b0da21c6a145c28b02460bac17e909302921ac438d81d103750bf619983470b0e3c52145c71b0d8a1b4409a852d0dc618b414585db05f90d6632d871c84f31ac40a4827885d719a40fa4087810e0baa176c20504710bae7ed823884f309e45cb428f8726126a145c34706663324691828f1a890a1e2da900e82af08841438e350442055a143c22102ae088478f8221194d09e628c8b9c845309e41148d10850713d421742558dd2140480382bd1e9a1b24343844d09e604ac27088d9246e09bc2d090310cd5094e1438e68841b140437383d106b1059e0a28310806f022430388e31f9500a601b80291d5a058c0b380371d5a04fc60181cf8d921c820b3c03700523ab434888af1c5d058e71782f10d21055e0ab829105063c420abce45050a38ca080c501119100de7568029028604fc0128147260211ac01b81010972094a080c6911d5a00a40a1813f004a051c980846b006e0bc47a28e4105163c3201bc691260200940b689dd05da0404293803719260a441758f1b039a058c6c089e7036a059a080d3011dc6009434889dd04aa08340808e2d0f2e0a2c14890171db6055c17581cd02c63b846b78eb9039e23e43048ee505364bea0e7c1cd1ade4c047718541033a073c772841f25f6123418f932085db00944ee930104aa37646dd8da31ba6242414582911b96055c17581cd02c637446a78db7048214c46eb81b5839e23e20b1c2a7036a1822014cead0d2200a4095813f028e27c44ae8f57004a22d498086ed0b9e00fc0ce889f0cea073c9458ff50e42101c35581631a1607ac35a855f05d9227e34882eb113b1d8c38e40299e663ab4348812b028604fc0a3889d251622dc014834d05ea0fac44f48b79d5a1a440958143028e2274457c13f05e20d3244ecf3303e6153c353890b0ba21eda2d0c89d115e083c2d0448d872e15842468592806f39dc77a8f05006e04fc7184037a6023bfc148828b1dde3bac0e68d75116e23e43048f0305360a9c01b8ebb0f2e15840d4901724f122de0e38ee6841737241058df8915f36c46fb820b1b8d229604780850d610bb61cb8537230e28e20f9c4d5175e07cc9d7402998fe00a2144c2ed05e20a22451c3150f5a0caa033c06700ca4f449db48a182ca05a409d489b87fa3cca444c4f50bbe17a4054839890f31ec460b44b7867a12da439c045124d21b632f86552069147628e8bd090d726ac5fd815b17e921464cc815b177121068828b76905b197c75048238dd21c6a40cc0cd0e761f4460b4817893e139428287cd20de265420485ed0f5e0a8c5ec47af935a10244d1457b8af6288a3b7c69305be276c4ec86ffa10225f2322c00114de276a2d0ce75041a36c2246c7e10f3202745b4448b8a2e4da223fce2127ad116e22d86ee883b1ebc20e445b8bae172c09d442f8152103a204c67d14a90e7602c802284fb03e41b8931c84631a7416f80f9096a139424f8fa70f9a165c54990dd08b508b616591c4843b072413341b98366099a0bdc223038e0982019c033089a11940bd9301045a13542638035073a254c2f8855908a2122c23f868b0e420b8436b417b82f611340198559174905ee0199301006605ec226846509b2042c45d417b889a00cc23284d50916131c23f821d0dae06e4118817b12a61c82118c07b0be200ca10ec033075e1134232816508a2131c98085f10b4202a444441d9a202008a0dcd301006505fe0dc88c0809302840114033881201240ec803f0066235c0e6876e80670124118839508a2114c263821d02fe00d410c80290f7209f420386ff0066191210ec049046210ba0ecc47f09120f142a683c1009208c4246821d0c0623e40ec8fc88edf33d465682911a191bfe63c8c8f0516320a322ccb51a9a0a2c68b44079a9232c41458d14843b059423f8489078a0f042a684c7046213640248151006a0864203821d08a21114390859d0dfe210c38e44078c8a166437f4049891211fc0248109078a41342d984068813102408484090092122423f83c50396) (ReplayFast.packedGroup 6 0x276a014c02f0136064c0fa81b50e3200a40c989a5013607d40da8719004a05bc1048be7041e2ce483c8b82841f48dc28084b5028606ec035813515be1184058916517063f8489e42098136064c0fa81b50e3200940b781cf03d21a6428089a5096a112c22a84ed107e1a9c104814301f206ec52d820f0d222e0c09288b91026207453e87bd07960a0c43e8271098613ac14c8bc3070e01ec88e83bf1f823422107c0171b5a174c50f42098136064c0fa81b50e3213b44d28b390f0a00a45c1416f83d21a640fa89a502ae4ce42398b3917ce0aec27687851706005c13385e902de3d1445a8e8883eb19c433e8330836b064c5fb871d134a026c0a38143036a3a1440941b5934a1b6c37a86f3081212ec27785df17ce09c4a33907f17ba2f0c20d8ade832707d404d84e9004a064c38c8699114e06d410486710cfa055c99c8473166e2f04510907925fa29645c04209813613a40fa81930e32229c28387cd20de165c10490d70de6428499c80170bce2df45c08b53111108260c98719013607d445381b50d3213a483790d70dea1bcc85080170db2179c5be80a9026a083a0dac4e9133a084c28189a30f9a4ce4837867121ae4284104419383ea026c274871d036a088499c8671032626744d692e52481064e274800d032608645a08bcb17b203cc3c288071716155c5f242198db6086467384a51661088627490b70452088433e8b37236e2fba110d21f0f9a41bc2cb87cb0326339ca4193fd08fa2fbc5ec801702562f9454984f506be21720dac1f5013612d40128157037619c411090b7045206d467386db27fa009c5ec4229933a1ebc3d89240844303a427990fd054626744d684a5225107d604d802503ea08844bb80f902ae0b7c34e81bb00f201ec9bb8239045203a4279923720fe0e9486c8470847301e404d85010e32212c10989a301d213cc83f83a4844307d404d822109d226b41149339246e41fc338835f133e4064409881d211a1e9c1979147041108a64d190670f5d088638c8221005300a400b422183ea1c6404d884b04260884550899f13121b8443c8eb0844341fc4d14213953a3e9c3e6906f28de082600b898883eb026c27481f520f208241098719114e504459a87cd0f4a41bc110899528de179c00b8b7c84432b642f386f31d62291c338809d2672005c5c042138426088499c8671032608645ec422182022fba109c67d2372064c5ec4209813641e483f82090e32084c5c591b91701084e27a800d002e04ac42d82130432205c5f7421989d2406419d895a842719f44e6946b17dd082683f809b20f213a44539411041219f456e4209966a1f3483790d7002e2b0a0fac1f5013613a44a741f583ea026c274800d004a08240a180f902ae0b7c34e81bb0ce201cc03c807b29061bd485086f3105e4ddc36c85df041e1c645c580171b5a0984717420f813613a438e88a70bd2005c5be846909ea07cc4fe8b7e8413026c599907f166e102445c8b41164a1c6400b946f114d07d604d84e907b606d460b87cd20de07d43ea85ed0e32005c2438b4083eb1bcc4ca86710ef506d604d802502ae19c40c98719114e179c43c86f2832713a460b87cd20de481ca4190a1002e2e2a04dc02517ea26ac09f809b17fe06d45e48101167e064c151801717ae4acc5c4419397ea050c0ab81bb287640bc1518a2704c2064a0dacbff17ea48fc3d187ca83272f5c0b7809d1b4d026e38c89ab17ea003401480171712026c59f80df17da0cd47d3409ba3620cb43a280c10efe1f2c66a9064805f21ac38d8721041600bc0fa81b5002e026c59a87cd240e14740138192813706d43748135028e26945f98b3917ce026c251936d09da147440088031c1a41bca478bdc83eb082c09a8143027e051c38d85010e42003422693390dd61c1452b86e509c2083c01a8017042614742778209245e07d44d24213895e48dc22688db0c420fa41e990a714f2017c4b789f700da097c2bd420f826a11342808147027e1bac37284e10796395491b820b0d221ed4489825507d21472105c671267209e2017c147027e050c09a80870d221c6c3908025005e084c110931104be192c1058687057a126420a8573022a359a105c6a501f204fc0a385010df618d422686eb095e39548ea8d830dca351c27e811504163bb4107420b8d22003446d83710415083e6aa8dfb1c2e359c3c38252841729e409f83d7126a01b44b7402f828e04fc0a18135010e1a4401a871b0a021c84012802f0d0e113491b86eb095e39548ea86e509c20aac2ed8711121a19841d083e9227500be0a3813f028604d40438025005e4ce409f834d1c8a3a2414683bb1e3d00be99c8147027e050c09a80870d2200d438d8721004a08641058f451e863d1c6ed8ee91c8a00bc04085ef07b60f742328f388417189c77680bf1c05021e38d8721002e33a4a2282c70c7e395417880870d0e2772104cb8713521e1459e41f589d2129c28287cd0f9e41bc3ee90a11f2e2c920dac1f5036a2f9a0fac1f517062fcc59c88b9057e2a3a0faca9d1f4e2e1c6a18b24836b2fac5c082cd166d062e6c492591ac505e63b9829482af0b7c1a5414d83a6098209cc9d700022faa091c2cb06b9040646684bb09f5021e72a8278804b050c09a81390d8a0094343814d0e361c8428084f32732040434b818b024600d400b817909c2)) (q (ReplayFast.packedGroup 6 0xbec464814b1d51047e000811e84074c1453a416f800205ba0ccc00110d9009600080250406066409d820f11321982101c0010332143c17082608333000411f87190cb6098417081988127133426c812b01250666000823d11b2322428582270a5a04c40a091cb052e418a012c001004a05be436823e804b197c09e80010a160b840008ea9041e083400c813b02de142c04482030e323c8448f80ab24463cb40ab81991ad20094514832106522852106c0010419083e2d88261041d080e15282fb04fe1494101420f8b622304017c00102760224017420d8276022409f420b895e482c249418b8756062a103c39520d107d601d8085073907ce375868682cf00240b341bb87da0bda0c9ce6d10863f4a0bcc51b0a521804450416f87f2011c463416d8a9e058a0b3c83f0401058e2e8856e829f000428541498aaa1a2a0a3c1690ba9050e17f874a827f33ec67c8914827302244348649006a1c7209acd091a0a18dc685412d8cb2111a091c4f5043d026e7ac891a810f193c31f83910bf100d637488e2805f33e467d81668053081431991f2804b251433e893c802f14ec0cd40018052009438d87210002082c01789e113be005c01a897f1c2a0b5c00082d1266e128c25485ed13a626d483f8270806b1a44095820b0a0233a41d982c7017e1d9417882731c06325c2e08149029e09ba00bc00113be0b5c4f0820b002e264c3c0897f010e293c04d89d3006a3eba04dc9cb0d4a277c1058501089a4ce40749237095e41fc52b90a7136a50fc2c582ba810f00044ef89e105ae082c4e09439006b207c3c9914f12d500be0148035005e0094105871b0e42021c00b812b288a33a41d982c70c7e02fc135827302c605b404d934b0c1a380a04dc2d7219205e43e64087841620242748001132e224c850849f094a207409c89b9215a41fc60b89c4806b00bc0128001038a2a1a017c025041600044f4802f130a3e5ca36880c805f009438d80010e4200bc4ec80e909e61bac3728e55095e11344f482d70a0247540a18135070625c4155808709c20c5434883cb06aa378401a8789138e519c3d48417139d00be00089e905ae3502012c001004a00bc096871d109604fc09189e1093e00044f0809b06b9048e34c850108aa12d40a3816f09ea3eb440e946f024600d405480f902ae0b7c0dd8a5b03e607d420583a923a9048e24f800128de22e400b812312e905be33e80011f4e1f34837946f11724ca400b898c828f13b433e813f08aa00040a3881d103e1ef43c98193136a1284275845904e20d7c0fa816f12fd07d627a814302ae20fc3538398832700040b7819312fd05be000816e832750ec0c9416f9c2a414a0a3d46f1172005c4c9412d805e009438c816f027e115425a800103ea050c0ab82df0d3a06ec3388c1d028e04b410389e1137648fc104c7d70f2636744b8420780021024713881f0f2606d66ce896a825b1154000800d13c627ac32281b5093e26544a388930bbe4bdc03b899b10ca04b401141f5800207d44f189bd08de48fc16587d283eb115400081f50dfa14420fac9e1047626120dac9e313d626f429089c882df1c64017813f000205bc00b81b513d6278424f84e514de21844a28323287626120dac455000206d44f18645102a251c4e482e100f627cc66341b58002389c37e840912fe207ca1d87930327237c15d416f800205bc4f089e3132619f4276831d1d8505be000849f1f4e1f2c3eb908d0f26237c0b7867d1126389c4cd416f93d62514a1d8ebc805f05bc000802f0e3a00940c989d309d22cd452187cd05920b2c8378d6d12fa19c410390a11321064e38e800110964ce433f8411246e03a422684b5000200340c981f505aa0b2c49f897f28764bdca1f807701f2081c4b587ab105e01ac4c98319041a06d467941f5a67219c433f8411089a12d4000800d13fe0d5400b878b0f1e264c837873b0dc247dc8508271097619ec4bf80f9037601ac09a80cb041a06d63b28e510a5d064e99c86710cfe1044074844d0d3212d42748001001a18945218507062a0b5416587cd20de435c85086f5002e1b644ba89330e2e4754a1d92f710861c7a0b7c001005e1c744ec89e101d248dc04d835d1486129427389bb06d6271a04dc00113c20b541658945130a50ec103897113762664a019136805f12d40008719005e27644f089eb089a4ce407484f3246e0bcc35c835f0136261407c81bb01d601ac09a816f05aa2514a1d87ab137648fc25287cf0f420e6c1c183852056163c4e7416f82de0ed41d88d2682df00044f089bb0fa648fa04dc00113c20b2c19190531bc21e444e390ad20fe48fc4dd402f8e32009404d8691005e0ccc0ab867103760b7c07c8035000200340a3813f02de1b6c83d89d3132648dc07581930576237c7618789097613bc3be827105ce1884135934d2169064e000943b0f56236c4e5870312d505be00089e3133613a4761402f80022c241a2802f267219c41798e1902de420419b899a82df00044bf907b08dd026e0008719096a009400b8147027e050c3b7809b005e113499c923712ae064c60182f102dd064e00b80010caa338c1a48c8b05f22a8a04dc143027e005c25a80f902ae1a740dd8dad1022174c04d844d246e05bc0de826082df04ac00b8c031c5e1edc17a90310581026e00089db1c3a274a017c0010dfe) (q (ReplayFast.packedGroup 6 0x39fc7938f951af5024e0008395000639fc7918f2702e2480c1b2408580023caa036c0310b6604b4000802b007a00d405480310276025445088470a0200048194035800204ec0448501004a236401a8200807b00f40154031805600c401ec25f004a00f438c9311040500f628080891f8a236401ac605012614542928c430e321a0a018c001006234ec67b86270056228409d8089006a00f41d986e900da0b4c24284950d461a7c21b93cf20a214bc32c84c919ba077c7d09225000e004c9f6904110bd01b6000802b006200d409d88a10e1e189c280806d086e4f3c32c84d502320792036c089007a0bec1d985010906125c244838f051e077c32c82d9056100f631382050bb6414421a8495071e00a432c81df03ca0ab49e94035800204ec0448d3b0c4e140401d891f006a08142ed85d920a212247e54035800204ec4508115006900e641a9314806b00042ee86e90766189c38c872710661c5c17d822f08fe1a1428f933f0cb203842184031800200ac042803104be228409d803527920ecc12d825f03b6077c2ee85010b36169c419852f08a24ef41c78118806b0004018825f027600ac04286270bb64dcc15093630cb2077a018c001005600c44598035027500c604286270dd24cc4055812b0d6d00ae000823f02de097a00ec0312269000e00080031e510016384871c800700040018f8b000a38248718f80800b000410f802b1bce001476a80031f16015c0628f811b22193410e800100063e2c3268de71d4a08f4018801d04ce075c0e98f871eca05343a79017034e448c7b9829b053a3d5417d8711068500ae015821f00023d94111806c805700040018f8b0056191c0e1402b800200ac6c8817b1d4a000c7c587e71dea001476a8f87043e00040d48a710e9e405c328815f20923822015c00100063e2c32580011d5a088c752826703a600aa00ec00100063e2c0ce81a304ce191c7c340058002000c7c592811b22087c107864d0372001470480c51bce00040018f8b2502364432681b9000a38240298ea5037e3e1c53887550e621b0c0ce80a1015202940a2813d0376396c9a28395072e4d0c7bc4005800215c40618ef10479000e0008f8100023ca400180050b7e0842002c001000a000c77a8fc1038e07240e581b31b223e1c76a8fd500aa091400e92830ebe1d8439887c900723de429b83970b264d143568e5b11623e3201cd3010005007600080050006088c43b80811bcd0016000800504523e02002c0011e51000e0008ea5000a083c001819d003a364402c80391f8208fa01cc001033a34d469b8f671f0e068c0d680391da9007600081af0342034a001c0011e520014107801d0b7e000a00ec0010ac6157c01e40038002083c0028ea500063e1c32e87ff03863b547b2801d0eb61d440b892eb051a3de45008e5a803b00047b2800502363a92001c001000a000c11e801d1b22083c752853914e21d3c3ab90170f9203442c98395072e3de433983f507d200040478d351a6e15a486780511daa49c4891824f05363dcc17f834081a318741074003800200746c8820f000a3a942df80d1042a1d3c3ab8ef50f92000c76a87ff1f0e14e42af8fc104be057430e859282bb00041ca83971ef20fe4224401d8002001408a801c81a73ca401ecf870ffe3b5200ecf6500020164752888b051a003472d803d01a600740fa823c829b00047b28ea502e244d47bc8f8725d60a341db82128237061c821402b80563d92002c001000a3ca2068c00114e205c47c389171ef100e60e08f64800b00040688e091d4a34d469b80051b2200ec0a682151dea31d43b38fef0e4a3e0432f815d02363b547d8934f03823e1c1d88f650a723de40d680391f3d0576000819d037a076208dc0011a6a34dc93a819f03463d9408d8f86829b00040028d91029a00047b280d100db3a94015c28d027a396a002c06b000238240688ea51b2200ac029815d1f0204f472d821f042a3bd40418c750ece1da47f7879b14e23e1c48b8f7906ae15140b8800500da03741b3421f800216fc7c040d1800238246f3820f043e000411f82210cba0342110c001047e0884114c19d1f8108860008de7043e000411f8221037a3f02110c0011d4a3e1c6f38031047e3b5493a875b0ea216fc89a421f818a364210cc3952845084ea118e5a841f00047c041d9a4ea3b520c8c0010cfa3e12033c00100ce22c411a85d111a2194c2a785ff19f233ec27a88d901262324091866708c64d6a09bc0011e49019e00080671e66234467d8cf907e6173409b4087800233e2033c0010a9e194c67d8cf9042617fc10784030a3e148c04386b90d8e019c8a881d8810f000467d8cf90426083c28f921880cf148c28f80870322019a109c5cd0b9e04da107c00119f233ec2a785ff07e604dc333820d801a14ba0ecc0ed26b5052e0009006828700046fe404381ee365408e4025800205bc012814b04c2196c32f80190146029c27a804302d23f1448088d90c0a1454095821f052e1c6c28086b30286310c22981d906fd010e000803502950066000816f029600649c880358cbe359200cc00102de052c32f80191202359200cc001029605bc021850b1d52197c01288230e36140400c8203090200d2101c0011ac9006600c8202829705bc0a28001004a05bc08f813b19f633e438d86b3006b00040958089006a) (ReplayFast.packedGroup 6 0x104415c887106cd0e4e36d8805213626ca1c8d08b1f4a26ea1c2c37106c626ea1b8c15b043909961328af286a30ecc390421d936a08745e18c2318425204576421d978608741b889b4843b308c5768385171e1ba45e1812b0e3207a44da8325216603c42608351168e1bdc3c4833f180a1f0c10e84f513fa08b21c2cbc3136a04948598aec86e30dc46124049814a01221b8d08715d90d9e4da83710e3a0d8c4dc836712f213a41b885010d3a111c521862504720b2418a93cd096a03e4540437186c626e41168719137a10644b24367936a2cd43eb87931b4225921b1c809136908b660689b1045a2e341b38c12845b0d8c60a822d02b630421b1cc13004e04ac15c8e27181508b61b1822c86cf218c5df422d82560d9c19f8b43004e03cc5df82b9292a08b21b3c719181e1ba40958c2f1826182c0138c01057252542274363977e0c94575430f89120c3a01fc03b007e08fa033c06706bb0b3436482ba860f04ac9df429b860e0aea0b5c16b0535036641780d886b704f411f435981f243d21a6c3dd129e1bca06ec0dd033d092e07b902482db3ab4043416782ce08d40b6823e82cf22c4980824b02ce13c425c416791624c04125816711ad092e0c1891904964d6a1a5c4dd02a10d1603f843286870f3462e422f991a08f2033c067045d0006000906c827f000409f41478002051a0bcc00102f10cee00088a0866f00043ba4231800208c219ac0011fcd035e00080d686670004295433180021652197c0010b210cb600088ba864700045b2430d80020d6a185c00120690c1e00083068613000439b4237800208da182c00111290bfe00093a485fb00044a542f98002252217bc00112590bd60008e4885e7000449442f18002297a176c0011b9d0bae000888485cf00047ea42dd8002244216cc0010bc109a60008268830700040c142d380021c52121c00104850b360008ea8858f00048cb42c1800250c211fc001047d0afe0008776857b000418242bb800211fa15cc0011b650ace00092ea855b00047a742a780021bba11ac00104690a96000910285430004461429d80021faa14dc00110550a660008e66852b0004769428f800237aa145c0011f090a260008f7c85070004791427f80023b3a13cc0011eed09c60008e0684df00047bd426b8002364a12dc0011f1109560008ed684a70004662423d800208f209dc001027509460008f52849f000467d423b800234ca11cc0011a61089e0008f708443000472c421f8002347a10ec0011a590546000815084270004185420f80020c22100c0011a5d076e0008f2c83b300047b441d7800237920e9c0011d41070e0008d6a838300047b141bf800238120ddc001061906e60008ef2834f000476f41a3800227c42e685cf19f633e4270419f800238da0c4c0011e25061e0008f2682f7000423f8067044d04b630881e882230f4c9f140d19096384c4c04097800208d41fe813a80af04a404b4051867e1d3201ec0011d3e395a01ac0011d4200047fe40318002516445d402b80021bec001802b00a200c438c803d006a190c82d817a806b0004015805100621c6400186fb007a3cac00080030056014401887190df600f4036853f047e00d431a85c500ae198482d809524ae1fa43a783db0fb6034479383950abe3f342214095800235ea02bc0010df6025401ec0010c6a47ec3259311105a000408d8d8d0002381c0008f8304c229c43a787db0b8a157c30d80b50c3100c638c802b0062016c01e927f00ad00c600080311d7e00049888ed0807b140467692630d4a144c28f8575025a29d426b91d5000204442578b67007904b6000805b05720ab4159847f045e4a4c36a868280af00046768d9f288a1bba018c00100a21bec31a800300ae04b40bd814300623caa0bdc0010e3208fc01a80510056140430f86270e1202a4517817b193a3fca0bdc60d02b624bc05a893a825b000402886fb0c6a000c325871926223e0c00080311c0d015e02b80010cb61c64988811b034620b208dc0011efd015e0008057012b1964792405780023a547934051800201440158095114a4f2402b90f920b5025600080510cb6025411e808f04b600049e4862e812b000432d9373054218ba028c0010056025413080511f82046c1508ed08237000411e825b00b300047684051812a197c09680950df618d4001815d00b2014400085c50312093c03f8f7080b3000409680950df618d4001805924120854209815d02361fc43f787250c82243a0aec0011f0501660008059025a025437d8635000608f405e8413029a05743a787db1f06046e2e2811a82df00046c6415d800214fc8be92571aa10536000882c80b3000402c93730ad208f2096c64b012b025431380be812b000404a88a5047e00d437d863500064f2403680bf08263cac00085c50ac618646bd883d0fe1046e2b1861881a71ba43094095800204ec12d809380023afa036c0011cfd015e0008e70807b3aa4153850a8063015c128402b800200ac2808031007a04ec01a806d08b61ba406b80a9025602546218093204e0dec2d386491f9601ec24490028127000401e806d08b61ba438c8031005600d4450813b0a0202a404a812b1886190c04986870ab5024e280812b0c46187c0a2885880db00ac018803d00da198401a819d000602a42218395010a024c1d880d18002))))) (q (q (q (ReplayFast.packedGroup 6 0x69c04285331cc9053600a90110886070c12d84130b8a02540f78245034d02f600c865f05da02540c380bf087e10f49988294803304dc3258655017a0e540b780190006098431a805902ba046c29983651cca1f840dc8751061a20e40a640bd803209840af80bd05fa0a7e08581c0817b00043d580190002013432a802b0c96057417382610c6a05bc08d814d004b1eec75140198002097c0bd8019202200940238655061500968088fbf2276009200cc00104be05ec05e8465053e0e049c78018853f1194198830b0f1a50ca05ec395245a12ac88086550006192c31a80bc82bf0b2432d865f0002057c130930103c102f60b7805902ba046c1b285330fbe399480b81b924ea02f4138415f8cb6197c32a80030c960004164863504be057c1ca815d02360b9c299829f008e02a4111913b09f10a7e02c816f03ae0314138807f044e0a7c36685f103a5057e0b78059023627e43ef87e1202e1d440af883905ea0c340e940298052060a137c6530e390876617871c83ff04cc0a2821d0c9e151c945826f080a151c32781fe84df09bc043421d84de08741cdc653026d087610e826f20e604da10ec21d04de0e6c32983a91d16021c810839da33e1c821cdc26f026d087610e826f049e0e6c10e8137028a04cc1fe86530b7236fc1c0439b896212ac1c080010ca61c8210ec0151e0e08748398000852b00543d5827f872e0a0a137c26104550876327821c84d718dc0c3425b84d609bc1cb825a8387070c13f8397052900061e1800100290e661cb8014870f093c09d808711910e1625a919509350dc60e8817d02390d9e801801486c708fc9cf823486bb089420543378d9245aa199c06711b50c761c3801485270a4c14543179fc60052181c5e9000507fe0548ff6825b04b48a28b0080eb1c64343406780ce133426c84d309be05ec03a84030be64c040ff823480eb05ec03a9301047d05ee03381330caa019c2df875c80eb04cc033d30100ea0c5c32a83030662019c411879480cf019c18b80750caa0c0c19887190a5a0b840bd4317a60201d411e88d90aca01d42df823e80cf01d43f6806707ee098411f40678fda01d403383030caa0cc446c85648607093c11f80872061019e03a90290caa019a11dc4b11491019e03a90290fda08d43ca830310460d74085806680eb4c0420180250aaa01d41fc823b08c60c5a11dc403004a01d42aa86670d1501d620183f107f2011c200829704761224229844d0066021c19981690112009413080230dbe01d490a4033889a00cc807423b87e20fe4200823b09c10c5e2688baf05422454101430d84c2084215cc3c3002909ce35c86c110de156419b426580f6005212ec361002902de25b84c1016e12dc45f8e9d097a1d2423b841c845b29ec00a421d8ca60002107c1e503bb04240a7416d8b021cd200ac16d041e00540ee8719043a262c4dc84a7137608b44d98d59267108b600a821d02da1c6410789b9094e0774866898a82db083c0b689b6841f083c0b681dd17220994613831b043a049427487f3226e2bba107c21d002a1c640ad82650b8e087400a81dd02b61c645c941dd82da08740ee8aef136e309c059826483bb0054132821d02560e1438c89b915e2009c15c8c07183207747d3822d0f960ecc060915d16950056132821d002a26f461580b315e905b60b6825d0256083c139826512ca0c7c10e8317065a03a4186431784e60994107825d12ca0c7c10e812b05720c3639989b284bb0c34139898a82db09cc186898b0256097437482650c6a26ec1b385e900063ccc27a816d13f90c36132820f062e09cc10e86f91375083e107897904e708741398a4b04c909ce1078b4d041e087413280b31561097610e801504ca083c5a78a4b1379083e10782138c6a1c72107c20f06e20c741328363041f083c18e821d09d2099428387d70f26084c4c5913712c9084e18e820f043a13a413285070fa21fdc3eb879313720b7c41d86a50dd25114095833f0426182c2eb88df227e4afc49b89af05e61dc441a82dc841f0c74132821d0726218c1cc821d0d4a0c74a22860b067e1ba4095820f04e6084c18682df279a06040c98411004e099418987cb0fa21dac3fb913f04ba2ba21ccc265158a087418e84e90c4a09921c9c6350e410c7618e89bb01622bca18ec9bb01f21a94132821d02b630a418e82df1f4e1f2c060876b08ea2e54a22833f0c160b146898af2863b239c60d80df1851005618e801504c90c76132821d2186262c18e839313650c76132898b063a087499c8def13750e4e132831d043a127c6d289ba868b122426a8d3d068a34021c8c87b1d1909961c882650e3229e2132c265133a0874013821d17922cd43e887f709d22f141c88265133a2ef456b9411227e43dc59843919796267410e8bc915ae183c5324265933a2dec10e8bc909d22b5c9ba8ed8802b08741328e27043a09947d387cb211a030400a839118522d341c9839a84cb04ac37d821d04ca0ae4013883b13760e6438e4265983609948408b4484cb005460c86fb07261c7200ac015043a09944dd4015802a08721cdc21d1376309c5798af70f96305c1cd4393801a08741c989bb15e62c141cdc02718110e4e16f80f90d3a1b6c402839305aa0e6483e867126721c042d88a2a873304ac4d9836710ae0ae21c9c4b502560e4c84d821f09e6) (ReplayFast.packedGroup 6 0x1cc456830c855b2e045c4867d13120ab4186c2a316f90ab64e18fa70fae1cfc3e787a10f9a41bc3e584e5093e045c084810307b201ac4c488ab115a01e441780cd01320f740a882a90de213149fe847d0d322dfc156849a860f00940c3827685e312d485142e98bfa0092173c989053225d2162c14709350ab61c1912106390aa626384d902a10a6e054837c81770bb409b8063084a02ea0f9c1f305361994280811885330a0c525899905962a1a14ac71900490a0e5c18a61132509fe03889f301f909de0d58273863a07aa136c25f004909ae279815084c70c7421b402d889a00b212ec13b063a005212dc015261a07a212bc31d08650956277919c849f49f41c2401f803e09ca119c2bd0465064e0b48192822313d4088424589ce1f02121c91f0429030e02380c280af028c02b422f86620cba03ec39500f9087e1ca844684370e541bc41fd872a0dfa0f7c39506f500561e3801483d70efc00a41e9878200520e1c373002906c621d8014835710fc00a41a9875e00520d3c3b1002906961b5801483470ea400a4199874200520c5c5b30029061e2d7801482ff166400a417b86da00520b3c5a50029058e2ce801482c316a400a415f877200520aec3bd002905361d6801480e701cc00a407980f200520a3c38b0029050e1c48014827712c400a413985fe021419f8fa08247042414e40ed89124f5206fc5b500290346388871c816f185c05b4027885608ba012c025114e1c82012c71d03d20094390884b001a0b2c4c082d501be034458f8a09161e127c11891ff0cfa224c06d8acf004e50ec12e8afa81a30c94059873318b5009639081e910961c7401280d103d2009c076402585d21c740f4884b004a255418d909901be316a012c0f905be1a640918bb70dd2511419f860b058a0c8c0c081e7163e0c940128352824707a407680b3004e048a068c84b13020344079932b176e13a484c894d26762ea2091cb1f12aa2b3a076c1e901da30e40598afa81db03b400684b503d2139c60b8a850fae1e4c1a7832113020b7c06f821f03822ea446a844481db1a6428081e91f4e1f5c3c9941b15f607a424f84b52912260416f80f90462087c24d835f06c2070400a83a70752417206ec4d302a1035601a822080f7031403d40838d8a020a067c17b11b2048a061c3f9204d01ee6f98d531bea0f0c1cc403981d213cc0a887410142012403d803901aa047205ec8a300d9026e517893902b628c204acbdd0c2a2b7a049c4b30029023626c84c719a632e46858cff03d615142864087831606c40d58d7e810b04ac0dd406f8786356c00a406d80da1de4136406d9b5e0694136405391960052014c277068200a443d842b0e4224c433740458a020232016c4ad0ea603b2012c7890ed6095a00cc053004a197c01280190cb6000200cc02d004a09840298199033a06cc0e58018806f05bc0368270805b0094016817b1d5900b69808047118e00b410185bf004900b601680451e660ddc1fb855100de00dc30182ac81071b240f0406f8aa201140b1402d806e1544016900f06fe0de400483f70b860ab2016c045005a0fdc799406d818a075a029cead004900b62a88045005a0ffc036816300a501b626b84d109be242a029c045005a00dc012806d2546014a036c36f0252049c3ec8d990e422dd4131405f86821c5a029d30105e240c2022c655004900de201802d804a19547994025804a017c0168381089a3c1c20180471e66051c01b80450c9e2112022c653004900de2a8884d091e0e2c4178a62805f0f1400a402d805a00040128547005e009402f824f010e04cc202402f8c9e0092016c0250ca6017c44d802580be04dc0178045049e021c049817f017a057400a8025005a086c0a28037026611040fe806c804b017c017824f010e024c0bf80bd02ba00541418003030e14cc04a813710e6030c1ed8085004a2da444b855f0f3a1aac2c6402d834e058404a80bd050600b41ab805f005e093c043809302fe057400a8187008a0cec0a18053010601bc1ed8b690f2e1c8c06780a3112e3664465406f834e050c041809500a6058405e805f005e093c043809302fe248409e80dd00de067404d406f80be025402980bd050600b4017824f010e024c0bf815d00dd037604a8283005a0d5c0c3872d0e5e1c8c3cc80dd147102f6980802e812704e401780bd2602061c0498003012a00bc09b805f050605749308015048621cc21d80be817b02f4017413980be00bc0448915043500be017805e817b4b9c02f408d8dd204ac1f5405f810e04e405e813707f6194c17682a9046a093c0b3871d0e42068c48c8699011a04c4424805f084a04648ea83070ce902f609c808705da060c05e871d0a0204ea05ec18302720bb409b843d24ba02f209dc08f122904e604382ed026e04ec0c181390e421114224871d20ae1a64470911c827304ec11f818305da04dc32c80bd24ba10fc09c40bd8126025409b8659017a06a40c3413b87363cca09cc01520220572036c139113900ae2208014804b09ac04240198032197c0a680bd0ca6051409d8089004a093c0438310804b006432f86490ca605340158635012a061c036825505320b9c012406d8ac20094036414d817a006432f814d07f2110400a815d812a09fc0c3414d817a006432980030c92197c31a821b029a0e5404a8093030e)) (q (ReplayFast.packedGroup 6 0xda4390870d048504d607b813504ce017c0b2c7210e3a1a641214135818a004411f813d059903ee27f8025084e02e409a839d0ea503de062801101ca1554166865f06b5039606280110186036632f823e818b031406c84ff0aa2030c2268047109a0fdc0998ff505dd031602f80d903560fdc2a8801101ca109c062807f06c503161fb80c501d24d4a072c05f01b206ac1fb8551033218042e5905081b30fdc3298444810f017c0d481a70022067404380d8818b0afc10e40878452004402f81a703524a7c043819d033205340628d05197206bc63740d99f8235a2062c2af276d02ee22691e50551017e02f80bb01b203dc27980e5018a004411f87b90aa2081a07bc011009a086c2db823e81cb036402f801101ca015c28a85b7054d039606c805f0022194c11f40d98cbe017a068c12b04d5031602b8555267102ee02f80110cbe0bda02fc011043e41141fb83f505ee0044054823d02d2099c02f812b03ee1ee402580bb018a20d4135810b03fa145c2a581e100c206343e38fa1054a0da2062c12b00fe0c040688dde80bf099c00880a9047a02ec02f871c817705a4186405f802202a411e805f009602ec07481fc81770864008851702160c1202fc169015213fc15482bf05420b744748515017607f400380b914d2120c24a943f00bd02ee99c84af08ce06ca02dcd971be203147074057808e0a6a026c047015207ba019c50106821c4c07e805b233220c47ed40138026039414e4011809a15640b2884d00ae036405485fd002220bc14e826b01c207f40158662802305942f880d901520b0c02b825f0ab201341568033002203dc07d81fd01d24ce403e8a7720be02ec24d40fb8056062c07d40d98ab2013442682ad0be200cc0b2846506fa03a499c8265038e028407a81ff1caa417c06c85830465015e2ac804d109a0ab42f8803302ca015c232837d01d24ce413281c703c707fc39041c782ca01f414e823314ee417a02bc559009a213415685f102ca02a4161805703fa03a499c81b3839e092a02bc1650be202a41618559009a213415681a503c6089410881c7039606cc12580e106ae20d4331828700ad0d5e0a39313002a0a1e0d880be84974d9c14e41e382ca17c40548559009a21340f1829d14ee1c820f1c1a502ca17c41618559009a0ab4019810b0e420a1c1a781e30e3a1ae4a3c85010dca092c0888834869f35b438e434b8356009219dc5891e750cbe19f80388617197c01242ff8ea602e2173cef90cb200ba16ccf330615087610e87208477136c26b871d0dca1c8411d821f05b20b9a11dc4d719ae40a4025855110f607f411d856703450b9e390871d02761c1a16cc19902860e42169c25f02ea08fa162c267047d0ab604984af03f90a8e4f9802e850701e41414299892e040c00a428380e6008a121c0df08e508ce07b82c48407154c48e40f581ee03d20ffca771a4a03d607a804882a7054c0ff8ead0cbe00649e5820283ff195475641a3828600520c3c6351d59054e00c8ead0486197c067411f85fe00e207dc14700290376a228038819b16dc119407d898a037203bc18700490176264834a80b71a942808478808301040f7403980720a0a01fc0db00d60bc201dc07704ce00fa01cc03905460a6459682e705460a64156403982a603ec34e82df0072016c02e93cd11a6093a01cc153001a00e403e8109007620bc04c806b054603341308819065a286416a8a871735033607d800d007201f4084803b105e026403580cd065a0b7c151881905b22862066c7e303fe047a03ec109007203ec34e82df01f2003425a82a905a640bc06a82bb1ff2002c03e829d034615fa038c109055100e607d800d00d601c41328077247e20bc3eb873f00720332186c0a905850336006806b019a0264161898d22ca2b1a161c07700e213d4091426b81d209aa01cd23f0fae1cfc3e787a1036e506416182df001a12d401c8bac85870b7c00684b5102a00e44c89165159506de25288ad06c219c41cf857902ad03ee18680f9065e4ce407484f3095e4da472a86a1022a0b0c15d81b701f50cbe1518687022a0cec428867d03b20b5c4cb80b315a10c361518299065d054e1518299061a054c197cb2b02b625d20a9c32f01f20a8c0a98c170fae1e4c19d928505920d5219dcbab02b626420a9c32f10a20064390815302b619dc8649059131a26443e584bd11b648dc3d4898f12c2202c0d2432f8676214400c832f0cfa270c390899506be054c2ef815b006226320a9cb99132e236c0a9433b865e3e9c3eb879308aa03e41518687067622b4049811d10a20b244028191069e1b64390864901790cee22a86790f650cbe22a80db0fca43443d9430d85460a64186897501f20b7c178928501b6337c4c8431181b60bc2186c2a3061a036c0748311175a1a243994311854602cc886430d85460a641788b2d055b02cc55642a393120c345c48c170fa21fdc27383d9096a0ab44c482a305c20b7c50b8b2502022e2c38c80250bce4bf431e857906222e0427986928623305c3e6906f0f96139c33e89c30de20d7c23e802f063a2dfa151c2a307b212d41569285023a286c5c042a3931203e459282a316fa0c4460b42a385462622188c7cb01825092156c989022a0f640848117055a48dc2798fdd08220a8c216837d01aa099488b42ad93122e045c4867d055a) (q (ReplayFast.packedGroup 6 0xe20fbc8230071059e0b3802483cb0b4c01240cf819e00920f1c27700490216042803883c30ccc01241df8c6a0d8a0b5c16b0071019e033802480eb01d401241cf86a200e2028c051007105e631a8178824318d409041c784fa00920ddc45d007106ce1178024836318d44d341af864600e20d5c6351e6506a631a8326834b223401c419f85fa00920cdc2f30071066631a887c832b21fc01240e381c600e20c6c025076600e20c5c03919d200920bfc635074505ee172832a82e718d49a4416585ca1e7a0a6c2e524cd052631a8ff68287215401c413f8c6a212209cc63523e904d61608038825f233c01c412d8f7200e2095d17f0049049e46a8038824700e4427802482332d6c01c41178c6a4e72086c635268d040e31a83ee81ff18d49ca40fd8c6a4e2207dc635271903de31a8fd281cf1ba401c40e58bea0092070c65b004903663248024818b16c401240c38b6e009205ec64f004902d60dd8038814704ac01c406585f600e2027c2e5068d0116172834080631404977402b816a02c44d04029801a0194022808d012e024c0d8802b002e002400580e7009e036401888cf057e08941ce87210e3a0bc452880a3005e050c01440a382c61b142a1406581460192053c16110dd028e04b8017008a024c0468147005e13d4049802b012e005c1ce87210e3a058c280823308a213544f74065808a02340498097002e48dc0d8802b09ea0a74417810b01fe20d443285fb0bee09bc3908501017a08ec1f5848900ca00ba046c4f500e601e40068122808b13d404b80170146087c1e7840f246e00342fb85fb09fe029c41980c30262043408480e702161c8405e902d018a0114374862910b2099c2288baf0272124438b856b011a0bec67840bd812e17dc2fd80bd0b3e20c41f540c581ce40b413382f905d9030e051821f09ea025c00b83cf081e003405385fb0bee20cc27f832d119e0afc1548127018604540818117058640842bb87170e42091c18783408187025c1968127057e233c051821f09ea005c1e7840f001a029c2fd85f71066030c211838d13e61c5c43d81cf211e3faa061c097055213d400b83cf081e17ec00685f7106613fc08c80c3084e031406c8849049503660b9804e818b099c17640c38552025c27a8017079e103c2fd800d0bee20cc46782bf0e2e093c39040a78e3a028e32f8097002e17f4018843d021202fc17640978b7e025c00c409b8a021ba47e540978186028c04b813d022a029c0cf88d70135025e09f8096818713d4061812b02120542061c0c3018a060c1018096818b22f43ca823e818708dc16140bd975e16aa05dc19f0137062414881da811f00441ae408783f200e2036c06d0815020e5fa914517d901b6008823e80cb11440b1820c80c713d4a23868d079e1224031838d017214bc0948111025e1b94032806d044d01a627a80a90bee1032032c4e110b21c2c1a3406180720af41e4832280bf05fc012403d9066195a019c551089a0e0405d401fa002054200bc01f002e017c0d281c3089a03140438199034e0534008835f001a4ce402d81050d9228bc04d82e3182e00f43e687d703561e9439f803301320362019c4e707c200cc49d405b81d213cc94280f50495007e00b805f0332069c0a68011003d00f622284ff1576126a00fc4f3267203a4a1f801f04d61ee409383410656410401e401f803e003407a9284803f0b84074933909e611340f980e909e6395200bc05f0352069c008805b0186144c28b801f00c203dc12f81e503be0b6c00b401f803e016c0548099010e017c1af8a2f20d60c4c3e687d70f4a1cfc04d83e1006624ec0d587208067056c9d18a0a803f017c0d4803302ae016c061851300ca065428d80f5014202a402380c50332069c0a6813d023a007c222826709fe03ec03486c10935007e02d80c30a3603d402f8065035200cc0ab85170a2a021c0cc814d01ee1c648ef827b0a6a0d24100801f09350196019805f0352004403082e104be083a030c05b0186146c02f81a7027a078a02dc05b0022031411f865f00be05ec28b85150022031411e844500ca13fc03082bf05521ee476240618022031411f8267047a017c0d481a70106023c05c806102160782041c5170022031411f8267047a05a4019805f0332069c04181f701c220d409a80fd04f5020e02f817b088a0044062823f04ce00cc0c540658a2a0504263805f00b605ec22284ff0022031411f82670a2608f40d3814d287e01942138d4b011e02e403f87630ea629dc354406580660044062823f04ce017c0d3814d287e13240bd8445047a066421c836900ca0d0417d813480cb066426484390996131c27f823f04ce05340328359066a062a032c70d0935016e02f80c500660394008823f02ca099a019c18d006611440a44033802203142aa80c3047a039402f81a706be052428f86670cca01940198d4b040a0024094902703620cb431880db017a1c5c096805a80cb19a433286670aaa039400880c5018608fc133805f0332069c0a6833501060cfc2808065093500ce04185550186039400880c5047e099c388823d00be06a40cc8341233200cc102818d8a4a0522019c5db02d2017c0d48199034e0534004808f03f6213401984510a5d020e2aa80e50e39019639081cf01060194735819a831706c40cc823d0bb610e43198009204e) (ReplayFast.packedGroup 6 0x119400f8019022a077200fc00508ca1a1c00b805f003e14540728087200208f202fc00508ca0c2414f401f800a017c00b846501461a1c006814f0e3607dc08281150a02007c0368145014a013412d8489063a473a036c0c303ca08fc0c582e2803f001410d852f003e378c0d1405f800a119434385170a4a050c8f29001204e053c16681b30e360b8c03280cd04da035a015c005001a00942269237267213cc07484af091619c452b93991caa056c01580a302d609ac6de80892416008c055837d00e6051c00881f300b500ae4f68a91164100a60148671267200ac34d802d81f212d40ab82df018a038405e837106b6053a015c0250ce24ce4015869b052a00b433e8c6b16e21a5407982cb104100b662b8b6321023162015c9d30cfa2782014c02b000a0094016805f13be07144bf89c1001a43bc01487810a02039c051896b063e0b4499b849d0952128c2f686cb089a13cc074826b04161c1472a82330561017e02f800521de52040788b6e805b0094016805f13da01b40c6832f031602fc4fa406d800a00b402f8025210e3b7202fc0051ded00b600289c1005a278c87784ef004a25ac02f807509e603a472a82ab1bd20cba02fc005004a270401689e321de13bc4ef82d703b2076c16d818b145e43ac18c8ce4805b001487780050df600944ef89c11b564c2a015c005052a00ac4f089c113c613bc80c881f0f260a544f181b5004900ae015802d004a421c58d402d804a00ac19486db11c900ae14a802518d6001461b84ef1b56293458e4029800a27844e089e320ee25fa012c029134a009414a802b07ce2ce414a8bf717ea1ca4414904b01e60a545fb915915bd00ae0028029004a12d407c82df0d3a00ac91b933909e603a4208928501d610b41d2837d00fa09949ec80d4805700a44d2802517ce00ac56f88250e8a0a545fb8bf5067a450423d9158805700145fa867d052a2fdc36d8bd10b2e13ac0368bdd15be0cf44074029800a00a4015802d15c62b6414a84b509ce305c5728ae70f9a1f5c36d81010b2e41bc39f8aaf012e0b7c01f8add046219f4536835f06c21bc406d802100ee0a8c1ee90cb15b500fe91b80e9002e004406a402d805600a4058802d007e305c58287cb0182457459e8295168100fe0028bd516660a545eb892b17b100b6002802b0052003407c802d09e600fc5ea829505be2f6407580b7038e2f3201fc005005200ac016923706be12bc279800d09ce305c58287cb0f9a03043d28ed9014609ac04c920b07c2071c5f0829517c900b6002906b005a305c3e580c11db200fc14a86a5039e039c2348be0807f00b460b87d70e7e1f342cb8b0517de2ff425a82df17fe08c4536835f06c2036c010807705462f9403588fc805b00144df8bd51f4e0a543e580c717b100ae0ad80299356033c014923701d2005c008802b12ee00b44d482df01a900b60149237267215540678011002e03a4355824d029500ae05487cb211a258c19c89ad052a063a014c00501521f3c3ee87cd0b2e267c4d1849f007e26a436e888121562a4c06d835f0052001404980cf01521f2c3d4899f12c620dc07c805f134202fc015802d227226b41c191d508a60aa465180a1050607fa02fc4ff03c60d2c18e816700be04ac0ca808c807f001405487cf0f421f2c84687a9133e258c14a89ad270a0ce44d0897700da1abc01f81b680db12d41a5806c819f001405487cd20de1e944cf809d13560f942f684bd1d6102a60028c17133d025e83786db0bda3ac2047c00509d2518a046d1330a5d01b607c831d09fe01dc010825d0d3a0b7c8318a0f14b501a68e8808480c7001443a4025804a2692016c4e7079a185c27b8827231a4e1c19e89aa80534db44bb402792ae0042012c0051d95008609d8306803730d4002c029011e009400282e9081607840cf80bf021200da002c0290036023c81d80271c0227dc6be8005288e00b4010808c805b09245024027803640ec01480051a060094047806d0bee17ec11b8063017d006e00d80bf005a02a200dc029004a01a427a8005011e13fca23868d223e0e3c2fd80b90036018a002c005004e40ec016c08f001a0b0a013c2130e1a001492f808f005208dc09f811502120bac154804280430084014833a800b009c002839300ce023c0128021005201a416e812f046a12d4178903b02f6067469280970531009e012802100520044000400580520084002808f005a009c04981a2805b00a4010831d06cd00160028021005200040478029009607f42a88a37024100161c9800d11de113492f808f004a00a4034886f000a044401680368153023c0148036812f023c010802907b63e446f68efb02da3aaa047c0250151019e3888212804b025c0c38019012e09840e48029019e054c0124021811e00840ea809680430084106808f005202a413a806c8043023c01480210216067a010c20d09ea023c014806708160084433890703aa0e1a106c08f017a1b441c9408f812e023c10641cb8a02084a047c02911ee072c130808e841b00a40e081d306120a042a486c5049a094204bc1370053025c0548028813718d41624039813600e2013c635004d001631a800481a3034401c42078c6a0d3a102c6350b5900961988024840718d482242018c6a0b620ffc2e7004900ee31a803a83f718d422241f98c6a0872066c025019a)))) (q (q (ReplayFast.packedGroup 6 0x2cc036408f807e430c843805e8053023c01f80b709d2189418c8028811f00fc0cb89ed00bd022e16a808a807f02f404780ab014a13a4a08803e811f029404b807d0d32053c04784e9017a2cd43e587cd0ed641bc85080dd065e00fc305811f279a02c40f3818104b105b636b869900f9053e338867d2672030a04dc1c52672025c013809b0da2077a04dc6d101360454000409b811e07141648027002e0d7c1aa81910f16030c04ac0cf0f7d023e0e280970da21b4c047814f01362f9c33e81891f3605b42a881cf020a02547ce4189829e07340ef416d8cfa02940a78f9906c209cc56f811117b9026e04780a5012e026c0b6408f838a025c368809b03b2023c0b6c4f30311023e047904f012e0b840e286d103b2033c0e6808f0f4a076c510816d03be07741af81cf048a2f6a0efc1150059077608a82b883b741bc3d280cf039a19f429080f3022a0d7c01682b883b34ce40ab80c3015602f47dd803e83ab012c0cf41cf800615440cc80528313033c0e2916b0262062400141cd82fe000a0e5c0f5093504ae09881410255071e0678254838b1b2404b402d835600b2081c54f0199019e0e4815480a715440818105045900f61678d38805b069c00b831d00a500ae18e81a680430c8418f80288037006c01082cb1a7200f2010c02d00360084993802a8043019c03e803d05be1a7400d80f901ba0cbc028811f279a064c0108411064a1ccc06140678036065c01e401f80ce007a04dc1cb003d00ce04d801e800b001401941b7840e007a0dac005056d06ce102801e836346f400f41ab800a080c00f41a9803e0014100403b8076007a0d3c01f000a07ea0d1c343003d067e00281ee808300140204199800a086a0cac1f9003d061e0c3801e831f001412d418d800a4c3204ac095003d062e00f800503bd05e600f800502f1062600f8005036105fe00281ab003d05ee00281a9003d05d600290ee82e7437c00f416da5fa007a0b5c0052121059e31c801e82b74ecc00f4155a076007a0a7c0050332007a0a4c01f000a3a6a0a3d329003d050e0bf801e827f2d7400f4139803e00140b9412f8aba007a095c01f000a0522091c13f003d048600284648233001409c801e822f0014a194113803e001408b41118e56007a086c01f000a0432081c103003d03fe00f800501fd03f600280fd003d03ee00280fb003d042e89f801e820b007c002926a820347dc00f40f7800a4792079c3df003d03ae00284ce81cb1a3c00f40e3800a3f3a070c0f7003d03662f1801e81af17ac00f40cf8bce007a066c0050226007a063c005186d0316002897a818700144df40bd800a267a05dc005138902de00289c08157001459940a9800a2d42052c00517a1025e1c9801e811b00145eb408b800a24e2044c63b003d01f6109801e80ef18f400f4075800a2aca02fc00515f100fe0028ad8807b00144e3402d800a2d52015c005187500a60028966804f001400f81ab0605009605c82568043001457e401f8052001401580270042007c00680251246271c4f482d7038207646f080d90e361a1c52b9399062a00f407484af091500ae010802b0592009c00f80251a822762013c021003e00944918027059200b46a0868713ae4d5c4fd897d02320a2a016c021005748dc27980e91caa045400c8011002e052a013c021003e248c012802b005a48dc27980e9095e395401382ba805b1a1c4eb82d703b100ae010801f124600940068455093e47fc343889300be076416382d7038a0b5438d8143128605d40914021800a007c0128295096a00ac01689c9182e20543eb879311be251c06282e1007e276c33e91ff138622b406d835f004100b6002802b003e00948408e0b1c4e257c4b3896905be205401f402b800a0a5400f8025138e27ac1048c1680430994151401f800a007c14a80250056008403a8c61187a127c7d394890fae2de43c9802d0462237c338836114821f94132831080eb430c012402181660084194907b2102389c338802d156d00860598295162a001414a80b3062601b43e588050cfa11f44e188ad06be0084585406d800a2bfa015c02b003e003403a8005004a4ce4338907d09d2028c1358099246e0d7c14a8b3500da1f2c3e680c10f4a41bc37a84c1097a3ea40458b5680eb001491b801f0056028c135809906be0a54012800d218630f460b87cb0f9a03043d2806d01162de425f8fa880db001491b841109e612d4051826b24160df4074829501c6071c17881f50d02069c138402b803e00944f6802b267219c454887f9052a2c8a015c005004a27b400f829515322c8c002906b150a0b2c54c8295152219f4338802d16d5007e0028025005641ac00f8125063627b454282d716422a443708155050a1e0a00fc01f093a1214012802b29121c6c002815b20d6039c2348075189e0634420401f804a00ac00f815b00ea01b200fc0250056056c00f807581661a1c588849f0cfa522414581191579007e00280250056007c0ad906b0eb2522428288410fae03e439f811d00d64594590406d800a009483587590a0a1f5c3c982c902b601b200fc10b003d01b6a0d8b20803f001406d801f0d0e41ac0ad813d00ea01b414787e5051226fc1a68c5e80eb062418581c080db0b2c2c2871b0232062c09b405f8032042400c805f039a4b6405d405f822a053a00fc0050d0e) (ReplayFast.packedGroup 6 0x120c2aa8ffe8027005400e8055026204dc0148215006e009c009804b005e034c714404b89b6095c13581d4802704dc0aa8055028200dc0988029042a05a402c8061002610a4135804b03aa063401f4013809610c4131801303a9018600a801d026e00a401b802700fe00bc075832916521eb45914059809613fc2708c43052e122422981d50866117c0c74055826e009c0aa801b003a48bc0368b20806f00dc09b4039802a007418a83290636047c5914037805201540308217045609e40e98271006e06e403180590072027a031c1bd02a9018600d8029004e09e40e98271000602bc06c805f042a06e40f887671fde00e40b8402982fe00a202ac01500fe009c13c81d3044e0c84030800102de1ffc02c81a100aa06140b84061822a042406a4027802a0c94013802b026d014670081b300ce01ba01dc4ff007602e4003806300a500ee00481290122310c08b402f802208fc015c07f044d009e05882708043038c06a401d8036009c0678097000600ac00e809b026e070436282250611007600d802b019e000c0898027003a04dc10b8021000222440dc82f500b2007c12082268043006c00a80cf000601f404b835f0aa202546b8802e803b006c04d802b019e000c01381c1026e046c10b822b044a06e40eb81d3010206b400e874f201607b40f881010b92008440d402b8036033c0018051019a173c082802b034e10e40568097035604ec013803b005a01ac04d816d0ce2032c2b681468077006c067800300a203340d384ff0356174408980970af2037c097807d00c20c5401d40518036033c00185470a9e025c0d5813b013605b201dc01b002a033c01d80510af201dc3fe879306a613bc3fd90ad0a0e0cbc5094051812e026c05180e7036e040c2a785d10b9e0214621888e8077025c04d80e70d32009c0d78087007604e408c81b68077006c04b8027019e34fc7988f9302aa00ac8108050807306740aa401580360054034803900762fd201cc06900ca005401c8ed91349019600d8065002901a600d801515be04fc57240658e8a41bc080404988a60124038405f8036075c1ee827880a306ac06f802c807726ac76c909d182d00e600a86e10072305c00d40398036033c3e6906f1d6100be34c810c802f006c0bf8038802b005400b802717e9005e00b803b0036025c34e8015005e0b7c07c8bf517ee0144067832f01ba1b1408f93cd0bae046433682b28077006c00b8579002a2fd459c89a5019e2b7c8ae874300ed005e00d8017002a025c0178bf517ee2ce44d280cf013635b456f8671022245746228bdd0e8a1d2403587a520de1fdc016825d01e60e5c03b40178036005404b802f0d3a0b7c5fa8bf7134a0cbc06e8adf023e4f3430580b103ce060408582590eda1ff200ac01700fa025c34c801500be00ec08c801b182e1f2c060806480bf039c0bf81030272021c1978068802b005400b80fd00fa039c28085df014601d42e78c4326b6006c27385030fa21fdc3e580c100be019203ac01b09ce005428187cb0182005c03e81030232019604b8d6d02ae026c0324015802e01f404b8699027600ec08181190dae005404d808a802b005c01d8119012e04ec03e869902061b5c154809b0036005c08c8097027601f434c81030dae05fc2ef8ae502222f8c18e8317020e005201dc01b00fa005c2e580dd182e1f2c060803b00cb2b9459f915d135500ee00b807d012e00ec07380a30a02173c62180fd01364d6c6b6403b8036005c2ef857900ee00ec3fd405f8af201da01cc18702b5005e00d8017182e1f5c39f805f00e9005e00d8017007201f40738c170fa21fdc3eb873f012e0274068805f15ca020c0d5808d02aa060c052802d0af2058c0b086c5011206943058feb00ca30ba052c06b22ca26aa046c1ab00560232041c01b182e1f2c3d48ae503462f8c5f68097011e0554052808306c204ec06f8272814b05540e481b30001023e00d8f351e79023606f803e80bf006c0678002802f006c01c8c170f9a0d7c02f809d0022005c11f815501a20254041c0970106036c036c2e101a9017e00d835f182e1f343d283e30292005c0eb40398036305c3e687a5013200e41af83e3019e022a01cc01b027a051404c807d182e1f343d284e7012e4b1402f806d0072022e00d8099182e1f5c39f807595ca4e8c4d54039803604f404c80cf036210841e5803880db006c60b87d70e7e2b749d189a280bf006c0a2813d012e4b1404c8c170f9a19c436486c50d8e017c45681c717d9017e04c801b054601ac40c402b835600aa01fc09304ca005201dd0ad182d00d60d58317034d00be37d807c802b005400b802e8053006c0a9816680431fdc085401b80420234010801a8047024c0c74021807e00d401180b7018a13a428387d70f2600848294023806a02dc274805f001a00fc01480a3004e09ac3128a4301860c5416b808b100a47fc4ca80bb0db2036c2ef82f1033606ec53b803b0045017e006809b007e00d401480a3004e026409e81bb009202dc2748a431692022c056827e806b00d402f803f016603c4054405f807e017c1ba8074806b00fc04d8029004e03e4047806d0a02039c19780dd0d4a406c028819b0246025c08f93cd032606040708411197a030c0b5867d014a017c52187e5051a00d41298126814b02c419281bf04d20bfa036c03f018e)) (q (ReplayFast.packedGroup 5 0x5e4001807d012e1a6401680f500e6012401a4003803605fc06b80028013061c003831d007e0552003c00502ba001c005809702c205540c5817d001202b41764009800a025c0b086d1001a01f40b1883102ba057c003800b02aa0bb48718195062a1afc2bc84ff0552047402180ef001201dc2ef85690305002600d801d0fea1fec06090ad02b2305c4f04007800a057400c8005000e002406f931080130554003c01b003a0264002815f0af20c7427f8179000e27842738507202a1f443fb80e509aa0f5407a849b014e025a003c0990af20024003800b81be025a004c01b003a182c04487fb215a1cf460b93a31635001e003800502be057418e84ff01da414400480150036007404c90150162283401e8abf027a48bc1788b20801300740bc8175014e072a003c0150036007404c8005015a438c06490150e72278406093db08ea2dc406e807c800b002c18e8093000e07a4084801d000a002c18e8093000e07a40f5807900e60024006882f0af248dc02e8151045a138c30589e113b2127c0b9400983a204f408a80d4800f007400d800b063a001400780070132011c011806b10322782003c00f024206a4005831d000e00fc0298032800f002c2a5818d01ee001c004805d0049003e005800509e603a40098011001e017415f812d045a095c0a6803b0479003e00e801b0132002c0e193390126001442989e1038a2064035805a8017001400f800f0036007404b802700162c0c13c402781d20cdc06a400b833e075402081990016052c17886bc801f006c09b81d701fe0274008800e803f007c8ec801b026e000c06b8222803f006c091809700fa003409b823903a603ec00180d7014203d4018838f106a035411086c90525004e014817f02f63cf2007c05f0005001600d8005001e004c09e81670022007c0478dd4803f006c002800f002604f40b38011004e08440158039003d00ae09e802a802700540078005026e00a400882230422004c18d801f005701fc0d9806700a201ec0bb401f80363e3c7c983dd1bd9004e02e82bf035e01fc00f8434801f00140bf8225026d001627f8037001e00142a8812b00a9003e09b8029006e009c009823d027a00e400784db0056012a007c027002600e411e813d013204dc0148037001e00bc056807f239204940d7402f84c600bc21b400f89fe004c11e802700720d147e5813702aa04cc09e8029006e10a40078135016a06bc02284af1ffe0ad42aa866910860d22022c1b50099003e00e8027002600e41a2813702aa08f401b8047005213fc113804f02ca01143158887001e050c24d84af009b013401f404b84ae10cc017c057009a) (q (ReplayFast.packedGroup 2 0xae4007c00b04ca0552000c00d000e069c184800f000e069c00581c10afa043c000400d80fa025c34c8007034e002c0068309038205542be8472801f074c1498220801b1b24010400b800e069c09b4009803a14f2003c07d0012005c0038005063a13fc04b802d0d32003403980492041002600380050012) (ReplayFast.packedGroup 1 0x81ab000a02fc00482708003000c003800b034e0004008800f03660ae2000c097000e069c00680010d8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32213 : (runProg 6 (evenMask 217) (s32213,get4 s32213 0) p32213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h30 h40 h64 h76 h78 h80 h87 h90 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32213 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1091 u87 87),(R Z5328 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1987,Z5789,Z1987,Z1987⟩,⟨(R Z2781 u126 126),(R (R Z7112 u24 24) u40 40),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4408 u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1309 26),(R Z5472 u96 96),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2227 107),(R Z6056 u24 24),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2986,(R Z7426 u24 24),Z2986,Z2986⟩⟩,⟨⟨(R u76 Z594 76),(R Z4676 u112 112),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1507,(R Z5566 u87 87),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6470 u24 24) u40 40),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3235 u64 64),(R Z7619 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z936,(R Z5254 u79 79),Z936,Z936⟩,⟨Z1782,(R Z5711 u96 96),Z1782,Z1782⟩,⟨Z2640,(R Z6825 u24 24),Z2640,Z2640⟩,⟨Z3593,(R (R Z7783 u30 30) u40 40),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1132,(R Z5376 u96 96),Z1132,Z1132⟩,⟨Z2026,(R Z5808 u112 112),Z2026,Z2026⟩,⟨Z2816,(R Z7193 u30 30),Z2816,Z2816⟩⟩,⟨⟨(R u78 Z281 78),(R Z4494 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1383,(R Z5499 u112 112),Z1383,Z1383⟩,⟨(R u43 Z2244 43),Z6140,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3041 107),(R (R Z7455 u30 30) u40 40),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4722 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1578,(R (R Z5584 u87 87) u126 126),Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z6538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R (R Z7652 u24 24) u30 30),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128)⟩⟩,⟨⟨Z992,(R (R Z5270 u79 79) u96 96),Z992,Z992⟩,⟨Z1864,Z5735,Z1864,Z1864⟩,⟨Z2664,(R Z6872 u40 40),Z2664,Z2664⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4228 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1159,(R Z5417 u126 126),Z1159,Z1159⟩,⟨Z2087,Z5840,Z2087,Z2087⟩,⟨Z2870,(R Z7234 u24 24),Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4546 u126 126),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1409,(R Z5531 u87 87),Z1409,Z1409⟩,⟨(R u45 Z2311 45),Z6310,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3085 128),(R Z7504 u24 24),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5204 u79 79),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5671 u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2530 49),Z6616,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3412,(R Z7678 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z1023,(R (R Z5287 u79 79) u112 112),Z1023,Z1023⟩,⟨Z1885,(R Z5755 u96 96),Z1885,Z1885⟩,⟨Z2680,(R Z6962 u30 30),Z2680,Z2680⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4330 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z5450,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨Z2198,(R Z5862 u126 126),Z2198,Z2198⟩,⟨Z2889,Z7270,Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4588 u96 96),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u76 Z1459 76),(R (R Z5547 u87 87) u96 96),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2328 109),Z6420,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3115 45),(R Z7570 u24 24),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5224 u79 79) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1742,Z5692,Z1742,Z1742⟩,⟨(R u49 Z2579 49),(R Z6781 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,(R Z7734 u30 30),Z3506,Z3506⟩⟩,⟨⟨Z1039,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1039,Z1039⟩,⟨(R Z1965 u40 40),(R Z5771 u96 96),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2736,(R Z6992 u30 30),Z2736,Z2736⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,(R Z5336 u87 87),Z1101,Z1101⟩,⟨Z1991,(R Z5794 u126 126),Z1991,Z1991⟩,⟨(R Z2786 u126 126),(R Z7141 u30 30),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4416 u87 87) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u26 Z1316 26),Z5480,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2232 107),(R Z6068 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2996 u90 90),(R Z7432 u24 24),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4688 u126 126),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1515,(R (R Z5570 u87 87) u126 126),Z1515,Z1515⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6478 u24 24),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3239 128),(R Z7636 u24 24),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z959,(R (R Z5258 u79 79) u96 96),Z959,Z959⟩,⟨(R u107 Z1818 107),(R (R Z5715 u96 96) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z6843,Z2647,Z2647⟩,⟨Z3614,(R Z7788 u30 30),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1136,(R Z5381 u96 96),Z1136,Z1136⟩,⟨Z2034,(R Z5814 u126 126),Z2034,Z2034⟩,⟨Z2827,(R Z7206 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u78 Z293 78),Z4510,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1389,Z5507,Z1389,Z1389⟩,⟨(R u43 Z2250 43),Z6176,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3047,(R Z7459 u30 30),Z3047,Z3047⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4730 u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1582,(R Z5658 u112 112),Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z6562,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,(R (R Z7656 u24 24) u30 30),Z3325,Z3325⟩⟩,⟨⟨Z999,(R (R Z5274 u79 79) u96 96),Z999,Z999⟩,⟨Z1870,Z5739,Z1870,Z1870⟩,⟨Z2668,Z6935,Z2668,Z2668⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4236 u79 79) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1163,(R Z5424 u87 87),Z1163,Z1163⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5844 u112 112),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u128 Z2874 128),(R Z7239 u30 30),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R Z4560 u96 96),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨Z1413,(R Z5535 u87 87),Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6320,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3091 128),(R Z7516 u40 40),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z5208 u79 79) u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),Z5676,(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2550 113),Z6646,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,(R Z7688 u30 30),Z3464,Z3464⟩⟩,⟨⟨Z1027,(R Z5291 u79 79),Z1027,Z1027⟩,⟨Z1889,(R (R Z5759 u96 96) u126 126),Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z6969,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3756⟩⟩,⟨⟨⟨Z139,(R Z4364 u126 126),Z139,Z139⟩,⟨(R (R Z1253 u72 72) u96 96),(R Z5454 u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2204,(R Z5867 u112 112),Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R Z7405 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4616 u126 126),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R Z1490 u30 30),(R Z5551 u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2332 45),Z6434,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3147 109),(R Z7576 u24 24),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5229 u79 79) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,(R Z5696 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2604 113),(R Z6794 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3524,(R Z7739 u30 30),Z3524,Z3524⟩⟩,⟨⟨Z1044,(R (R Z5310 u79 79) u126 126),Z1044,Z1044⟩,⟨Z1970,(R Z5775 u96 96),Z1970,Z1970⟩,⟨Z2749,(R Z7006 u30 30),Z2749,Z2749⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1122,(R Z5353 u96 96),Z1122,Z1122⟩,⟨Z1995,Z5799,Z1995,Z1995⟩,⟨Z2795,(R Z7152 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z233 65),(R Z4474 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1323 26),Z5487,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2236 107),Z6110,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u43 Z3005 43),(R Z7438 u40 40),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4698 u112 112),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u78 Z1553 78),(R Z5574 u87 87),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2505 49),Z6496,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3246 128),(R Z7641 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z972,(R Z5262 u79 79),Z972,Z972⟩,⟨(R u107 Z1830 107),Z5721,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,(R Z6852 u30 30),Z2651,Z2651⟩,⟨Z3618,(R Z7803 u40 40),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4208 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5394,Z1140,Z1140⟩,⟨Z2043,(R Z5828 u112 112),Z2043,Z2043⟩,⟨(R Z2837 u87 87),Z7223,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u8 Z308 8),Z4524,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1395,(R Z5523 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2276 107),Z6206,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3074 u64 64),(R Z7474 u40 40),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5196 u79 79),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1586,(R Z5663 u96 96),Z1586,Z1586⟩,⟨Z2522,(R (R Z6578 u30 30) u40 40),Z2522,Z2522⟩,⟨Z3357,(R Z7663 u24 24),Z3357,Z3357⟩⟩,⟨⟨Z1009,(R Z5278 u79 79),Z1009,Z1009⟩,⟨Z1876,(R Z5743 u112 112),Z1876,Z1876⟩,⟨Z2672,(R Z6940 u40 40),Z2672,Z2672⟩,Z3686⟩⟩,⟨⟨⟨Z88,(R Z4244 u79 79),Z88,Z88⟩,⟨Z1167,(R (R Z5429 u87 87) u126 126),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5852 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R Z7248 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4570 u96 96) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,(R Z5539 u87 87),Z1420,Z1420⟩,⟨(R u109 Z2320 109),Z6350,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3096 128),(R (R Z7533 u30 30) u40 40),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u78 Z722 78),(R Z5213 u79 79),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5682 u112 112),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z6722 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7697 u30 30),Z3489,Z3489⟩⟩,⟨⟨Z1031,(R Z5297 u79 79),Z1031,Z1031⟩,⟨(R u109 Z1924 109),(R (R Z5763 u96 96) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z6974 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4382 u87 87) u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1292,(R Z5464 u96 96),Z1292,Z1292⟩,⟨(R u43 Z2213 43),(R Z5984 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7414 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z530 43),Z4640,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1497,(R Z5556 u87 87),Z1497,Z1497⟩,⟨(R u109 Z2360 109),(R Z6450 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3179 u64 64),(R Z7598 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z906,(R (R (R Z5233 u79 79) u87 87) u126 126),Z906,Z906⟩,⟨Z1771,(R (R Z5700 u112 112) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R Z6809 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3559,(R (R Z7770 u30 30) u40 40),Z3559,Z3559⟩⟩,⟨⟨Z1065,Z5316,Z1065,Z1065⟩,⟨Z1976,(R (R Z5779 u96 96) u112 112),Z1976,Z1976⟩,⟨Z2759,Z7013,Z2759,Z2759⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,Z5365,Z1126,Z1126⟩,⟨(R Z2020 u40 40),Z5804,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2808,(R Z7161 u40 40),Z2808,Z2808⟩⟩,⟨⟨Z247,Z4484,Z247,Z247⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5494 u112 112),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨(R u107 Z2240 107),(R Z6124 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3031 107),(R Z7447 u40 40),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z4706 u112 112),(R u80 (R u76 Z610 76) 80),(R u80 (R u76 Z610 76) 80)⟩,⟨Z1574,(R (R Z5578 u87 87) u112 112),Z1574,Z1574⟩,⟨(R u113 Z2509 113),Z6520,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3295 128),(R Z7647 u24 24),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z986,(R (R Z5266 u79 79) u126 126),Z986,Z986⟩,⟨(R Z1858 u40 40),Z5729,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2660,(R Z6863 u40 40),Z2660,Z2660⟩,⟨Z3633,(R Z7821 u40 40),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4216 u79 79) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R Z5408 u112 112),Z1144,Z1144⟩,⟨Z2048,(R Z5833 u126 126),Z2048,Z2048⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7230 u24 24),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4536 u112 112),(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1403,(R (R Z5527 u87 87) u112 112),Z1403,Z1403⟩,⟨(R u45 Z2300 45),(R Z6302 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3079 128),(R Z7489 u24 24),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5200 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1590,(R (R Z5667 u96 96) u112 112),Z1590,Z1590⟩,⟨(R u49 Z2526 49),(R Z6590 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3392,(R Z7671 u24 24),Z3392,Z3392⟩⟩,⟨⟨Z1019,(R Z5282 u79 79),Z1019,Z1019⟩,⟨Z1880,(R Z5750 u126 126),Z1880,Z1880⟩,⟨Z2676,(R Z6950 u30 30),Z2676,Z2676⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4252 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1171 u24 24),Z5445,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2176,(R Z5856 u112 112),Z2176,Z2176⟩,⟨(R u128 Z2883 128),(R (R Z7259 u30 30) u40 40),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨Z455,(R Z4580 u96 96),Z455,Z455⟩,⟨(R u26 Z1428 26),(R (R Z5543 u87 87) u96 96),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2324 109),(R Z6404 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,(R Z7552 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),(R Z5219 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5687,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),Z6737,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,(R Z7703 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z1035,(R (R Z5301 u79 79) u126 126),Z1035,Z1035⟩,⟨Z1939,(R Z5767 u96 96),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z6978 u24 24),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4400 u87 87),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1302 u90 90),(R (R Z5468 u96 96) u112 112),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u43 Z2223 43),Z6034,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u26 Z2962 26),Z7421,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4656 u112 112),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1501,(R (R Z5561 u87 87) u112 112),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6458 u24 24) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7603 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z931 u90 90),(R Z5249 u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1778,(R Z5707 u126 126),Z1778,Z1778⟩,⟨Z2628,(R Z6819 u24 24),Z2628,Z2628⟩,⟨Z3574,(R Z7778 u30 30),Z3574,Z3574⟩⟩,⟨⟨Z1077,Z5323,Z1077,Z1077⟩,⟨Z1982,(R (R Z5784 u96 96) u126 126),Z1982,Z1982⟩,⟨Z2772,Z7032,Z2772,Z2772⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1093,(R Z5329 u87 87),Z1093,Z1093⟩,⟨Z1988,Z5790,Z1988,Z1988⟩,⟨(R Z2782 u126 126),(R Z7116 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4410 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1310 26),Z5475,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2228 107),Z6058,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2993 u126 126),(R (R Z7428 u24 24) u40 40),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4682,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1510,(R (R Z5567 u87 87) u112 112),Z1510,Z1510⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6472 u24 24) u40 40),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3236 u64 64),Z7623,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z941,(R Z5255 u79 79),Z941,Z941⟩,⟨Z1784,(R (R Z5712 u96 96) u112 112),Z1784,Z1784⟩,⟨Z2643,(R Z6827 u24 24),Z2643,Z2643⟩,⟨Z3595,(R (R Z7784 u30 30) u40 40),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1133,(R (R Z5377 u96 96) u112 112),Z1133,Z1133⟩,⟨Z2028,(R (R Z5809 u112 112) u126 126),Z2028,Z2028⟩,⟨Z2818,Z7194,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z282 78),(R Z4496 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1385,(R (R Z5501 u112 112) u126 126),Z1385,Z1385⟩,⟨(R u43 Z2245 43),(R Z6146 u40 40),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3042 107),(R Z7456 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4724 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1579,(R (R Z5586 u87 87) u126 126),Z1579,Z1579⟩,⟨(R u113 Z2514 113),Z6540,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3317,(R (R Z7653 u24 24) u30 30),Z3317,Z3317⟩⟩,⟨⟨Z993,(R (R Z5271 u79 79) u96 96),Z993,Z993⟩,⟨Z1866,(R Z5736 u126 126),Z1866,Z1866⟩,⟨Z2665,(R Z6905 u24 24),Z2665,Z2665⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4230 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,(R Z5419 u87 87),Z1160,Z1160⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z5841 u126 126),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R u128 Z2871 128),(R Z7235 u24 24),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4548 u126 126),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1410,(R (R Z5532 u87 87) u96 96),Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z6312,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3087,(R (R Z7506 u24 24) u40 40),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5205 u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5673,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u49 Z2531 49),Z6620,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R Z7680 u24 24),Z3460,Z3460⟩⟩,⟨⟨Z1024,(R Z5288 u79 79),Z1024,Z1024⟩,⟨Z1886,(R (R Z5756 u96 96) u112 112),Z1886,Z1886⟩,⟨Z2681,Z6963,Z2681,Z2681⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4331 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5451,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2201,(R (R Z5864 u112 112) u126 126),Z2201,Z2201⟩,⟨Z2893,(R Z7281 u40 40),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z489 76),(R Z4604 u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R Z5548 u87 87) u96 96),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨(R u45 Z3121 45),(R Z7571 u24 24),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1745,(R Z5693 u112 112),Z1745,Z1745⟩,⟨(R u49 Z2588 49),Z6783,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3517,(R (R Z7735 u30 30) u40 40),Z3517,Z3517⟩⟩,⟨⟨Z1040,(R (R Z5306 u79 79) u112 112),Z1040,Z1040⟩,⟨(R Z1966 u40 40),(R (R Z5772 u96 96) u126 126),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨Z2737,Z6997,Z2737,Z2737⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R Z5337 u87 87),Z1102,Z1102⟩,⟨Z1992,Z5796,Z1992,Z1992⟩,⟨Z2787,(R Z7143 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),(R Z4420 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1317 26),(R Z5483 u112 112),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2233 107),Z6070,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7434,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4690,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1516,(R Z5571 u87 87),Z1516,Z1516⟩,⟨(R u49 Z2490 49),(R Z6482 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3241 128),(R Z7638 u24 24),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z960,(R Z5259 u79 79),Z960,Z960⟩,⟨(R u107 Z1819 107),(R Z5716 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,(R Z6849 u30 30),Z2648,Z2648⟩,⟨Z3615,(R Z7791 u30 30),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4190 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1137,Z5384,Z1137,Z1137⟩,⟨Z2035,(R Z5816 u126 126),Z2035,Z2035⟩,⟨Z2830,(R Z7209 u40 40),Z2830,Z2830⟩⟩,⟨⟨(R Z296 u72 72),(R Z4514 u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1390,(R Z5508 u126 126),Z1390,Z1390⟩,⟨(R u107 Z2270 107),Z6182,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3052,(R Z7462 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4732 u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1583,Z5660,Z1583,Z1583⟩,⟨(R u113 Z2518 113),Z6564,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R (R Z7657 u24 24) u30 30),Z3337,Z3337⟩⟩,⟨⟨Z1003,(R (R (R Z5275 u79 79) u96 96) u126 126),Z1003,Z1003⟩,⟨Z1873,Z5740,Z1873,Z1873⟩,⟨Z2669,Z6936,Z2669,Z2669⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4238 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1164,(R Z5425 u87 87),Z1164,Z1164⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5845 u112 112) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u128 Z2875 128),Z7240,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R Z4564 u96 96),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1414 26),(R Z5536 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2316 109),(R Z6328 u40 40),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3093,(R Z7522 u30 30),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z715 78),(R Z5210 u79 79),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),Z5677,(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u113 Z2551 113),(R Z6666 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,Z7689,Z3465,Z3465⟩⟩,⟨⟨Z1028,(R (R Z5293 u79 79) u112 112),Z1028,Z1028⟩,⟨Z1890,(R Z5760 u96 96),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z6971 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3758⟩⟩,⟨⟨⟨Z141,(R Z4376 u87 87),Z141,Z141⟩,⟨Z1254,Z5461,Z1254,Z1254⟩,⟨Z2206,(R (R Z5868 u112 112) u126 126),Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R Z7411 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z500 76),Z4620,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1493,(R Z5552 u87 87),Z1493,Z1493⟩,⟨(R u45 Z2334 45),Z6438,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3150 109),Z7584,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,Z5697,Z1768,Z1768⟩,⟨(R u113 Z2605 113),(R Z6797 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,(R Z7748 u40 40),Z3536,Z3536⟩⟩,⟨⟨Z1045,(R (R Z5312 u79 79) u126 126),Z1045,Z1045⟩,⟨Z1972,(R Z5776 u96 96),Z1972,Z1972⟩,⟨Z2750,(R Z7007 u30 30),Z2750,Z2750⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1123,(R Z5358 u112 112),Z1123,Z1123⟩,⟨Z1996,(R Z5800 u126 126),Z1996,Z1996⟩,⟨Z2796,(R Z7158 u40 40),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z237 65),(R Z4475 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1327 26),Z5491,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2237 107),Z6118,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3009 43),Z7440,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4700 u112 112),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5575 u87 87) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2506 113),(R Z6498 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3252,(R (R Z7643 u24 24) u30 30),Z3252,Z3252⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z5263 u79 79) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1833,Z5722,Z1833,Z1833⟩,⟨Z2652,(R Z6853 u30 30),Z2652,Z2652⟩,⟨Z3619,(R Z7804 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4210 u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1141,Z5396,Z1141,Z1141⟩,⟨Z2044,(R Z5829 u112 112),Z2044,Z2044⟩,⟨(R Z2838 u87 87),(R Z7227 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u8 Z309 8),Z4530,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1397,(R Z5524 u87 87),Z1397,Z1397⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6212 u40 40),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3075 u64 64),(R Z7475 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z5197 u79 79),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1587,(R Z5664 u96 96),Z1587,Z1587⟩,⟨(R u49 Z2523 49),(R (R Z6580 u30 30) u40 40),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,(R Z7665 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z1016,(R Z5279 u79 79),Z1016,Z1016⟩,⟨Z1877,(R Z5744 u112 112),Z1877,Z1877⟩,⟨Z2673,Z6942,Z2673,Z2673⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4246 u79 79) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1168,(R Z5430 u87 87),Z1168,Z1168⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5853 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u128 Z2880 128),(R Z7251 u40 40),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4572 u96 96) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1422,(R (R Z5540 u87 87) u126 126),Z1422,Z1422⟩,⟨(R u109 Z2321 109),(R Z6354 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3097 128),(R Z7534 u30 30),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z5214 u79 79),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5683,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6725 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R (R Z7699 u30 30) u40 40),Z3491,Z3491⟩⟩,⟨⟨Z1032,(R (R Z5298 u79 79) u112 112),Z1032,Z1032⟩,⟨(R u109 Z1925 109),(R Z5764 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z6975 u24 24),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4384 u87 87) u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1293,(R Z5465 u96 96),Z1293,Z1293⟩,⟨(R u43 Z2214 43),(R Z5994 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2952,Z7415,Z2952,Z2952⟩⟩,⟨⟨(R u43 Z531 43),(R Z4644 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1498,(R (R Z5557 u87 87) u126 126),Z1498,Z1498⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6452 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7599 u30 30) u40 40),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z921,(R (R Z5234 u79 79) u87 87),Z921,Z921⟩,⟨Z1772,(R Z5701 u112 112),Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z6812 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3564,(R Z7772 u30 30),Z3564,Z3564⟩⟩,⟨⟨Z1067,(R Z5317 u96 96),Z1067,Z1067⟩,⟨Z1979,(R (R Z5780 u96 96) u112 112),Z1979,Z1979⟩,⟨Z2763,(R Z7016 u40 40),Z2763,Z2763⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,(R Z5368 u112 112),Z1127,Z1127⟩,⟨(R Z2021 u40 40),(R Z5805 u126 126),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2809,(R Z7190 u24 24),Z2809,Z2809⟩⟩,⟨⟨(R u8 Z260 8),Z4488,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1360,Z5495,Z1360,Z1360⟩,⟨(R u107 Z2241 107),Z6130,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3033 107),Z7449,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4708 u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1575,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1575,Z1575⟩,⟨(R u113 Z2510 113),Z6526,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R (R (R Z3313 u96 96) u112 112) u126 126) 128),(R Z7648 u24 24),(R u128 (R (R (R Z3313 u96 96) u112 112) u126 126) 128),(R u128 (R (R (R Z3313 u96 96) u112 112) u126 126) 128)⟩⟩,⟨⟨(R Z988 u87 87),(R Z5267 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1859 u40 40),(R Z5730 u126 126),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2661,(R Z6869 u40 40),Z2661,Z2661⟩,⟨Z3635,(R Z7838 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4218 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R Z5409 u112 112),Z1145,Z1145⟩,⟨Z2076,(R Z5835 u126 126),Z2076,Z2076⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7231 u24 24),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4540,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1404,(R Z5528 u87 87),Z1404,Z1404⟩,⟨(R u45 Z2301 45),(R Z6304 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3080,Z7497,Z3080,Z3080⟩⟩,⟨⟨(R u78 Z705 78),(R Z5201 u79 79),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1591,(R Z5668 u96 96),Z1591,Z1591⟩,⟨(R u49 Z2527 49),(R Z6594 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3395,(R (R Z7673 u24 24) u40 40),Z3395,Z3395⟩⟩,⟨⟨Z1020,(R (R Z5283 u79 79) u126 126),Z1020,Z1020⟩,⟨Z1881,(R Z5752 u126 126),Z1881,Z1881⟩,⟨Z2677,(R Z6959 u24 24),Z2677,Z2677⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4276 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),Z5446,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2177,(R Z5858 u126 126),Z2177,Z2177⟩,⟨(R u128 Z2884 128),(R Z7261 u30 30),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z459,(R (R Z4582 u96 96) u126 126),Z459,Z459⟩,⟨(R u76 Z1447 76),(R (R Z5544 u87 87) u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2325 109),Z6406,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),(R Z7567 u24 24),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z750,(R (R Z5220 u79 79) u126 126),Z750,Z750⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5688 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2574,(R Z6742 u40 40),Z2574,Z2574⟩,⟨Z3500,Z7710,Z3500,Z3500⟩⟩,⟨⟨Z1036,(R Z5302 u79 79),Z1036,Z1036⟩,⟨Z1943,(R Z5768 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6980 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u76 Z187 76),(R (R Z4402 u87 87) u112 112),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1304 u90 90),(R Z5469 u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2224 43),Z6044,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2963,(R Z7423 u24 24),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z554 107),Z4664,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1503,(R Z5562 u87 87),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6460 u24 24) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R Z7606 u40 40),Z3211,Z3211⟩⟩,⟨⟨Z932,(R Z5250 u79 79),Z932,Z932⟩,⟨Z1779,(R Z5708 u96 96),Z1779,Z1779⟩,⟨Z2633,(R (R Z6820 u24 24) u30 30),Z2633,Z2633⟩,⟨Z3578,(R Z7779 u30 30),Z3578,Z3578⟩⟩,⟨⟨Z1078,Z5324,Z1078,Z1078⟩,⟨Z1983,(R (R Z5786 u96 96) u126 126),Z1983,Z1983⟩,⟨Z2773,(R Z7101 u40 40),Z2773,Z2773⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1094 u87 87),(R Z5333 u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,(R Z5791 u112 112),Z1989,Z1989⟩,⟨(R Z2784 u126 126),(R Z7137 u30 30),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4412 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1311 26),(R Z5476 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2229 107),Z6062,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z7429 u24 24),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4684,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1513,(R Z5568 u87 87),Z1513,Z1513⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6474 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3237,Z7628,Z3237,Z3237⟩⟩,⟨⟨Z957,(R (R Z5256 u79 79) u126 126),Z957,Z957⟩,⟨(R u43 Z1789 43),(R Z5713 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2645,(R Z6833 u40 40),Z2645,Z2645⟩,⟨Z3596,(R (R Z7785 u30 30) u40 40),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z35,Z35⟩,⟨Z1134,(R Z5379 u96 96),Z1134,Z1134⟩,⟨Z2029,(R Z5810 u112 112),Z2029,Z2029⟩,⟨Z2819,(R Z7196 u40 40),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z290 78),Z4504,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1387,(R Z5502 u112 112),Z1387,Z1387⟩,⟨(R u43 Z2247 43),Z6160,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3044 107),(R Z7457 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4726,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1580,(R Z5653 u96 96),Z1580,Z1580⟩,⟨(R u113 Z2515 113),(R Z6546 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3322,(R (R (R Z7654 u24 24) u30 30) u40 40),Z3322,Z3322⟩⟩,⟨⟨Z997,(R (R (R Z5272 u79 79) u96 96) u112 112),Z997,Z997⟩,⟨Z1867,Z5737,Z1867,Z1867⟩,⟨Z2666,Z6913,Z2666,Z2666⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4232 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1161,(R Z5420 u87 87),Z1161,Z1161⟩,⟨(R (R Z2099 u72 72) u112 112),Z5842,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2872,(R Z7236 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z354 8),Z4550,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1411,(R Z5533 u87 87),Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z6314 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3089 128),(R Z7507 u24 24),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z5206 u79 79) u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1621 u79 79) u96 96),Z5674,(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u49 Z2532 49),Z6624,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,(R Z7683 u24 24),Z3462,Z3462⟩⟩,⟨⟨Z1025,(R Z5289 u79 79),Z1025,Z1025⟩,⟨Z1887,(R Z5757 u96 96),Z1887,Z1887⟩,⟨(R u49 Z2682 49),Z6964,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4332 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R Z5452 u126 126),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2202,(R Z5865 u112 112),Z2202,Z2202⟩,⟨(R u113 Z2921 113),(R Z7399 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4612,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1466,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2330 45),(R Z6426 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R Z7573 u24 24),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5226 u79 79) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z5694,Z1754,Z1754⟩,⟨(R u113 Z2602 113),(R Z6784 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3519,(R Z7737 u30 30),Z3519,Z3519⟩⟩,⟨⟨Z1041,(R (R Z5308 u79 79) u126 126),Z1041,Z1041⟩,⟨(R Z1967 u40 40),(R Z5773 u96 96),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨Z2743,(R (R Z7003 u30 30) u40 40),Z2743,Z2743⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1105,(R (R Z5338 u87 87) u126 126),Z1105,Z1105⟩,⟨Z1993,(R Z5797 u112 112),Z1993,Z1993⟩,⟨Z2791,(R Z7146 u40 40),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z231 65),Z4470,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u26 Z1321 26),Z5485,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2234 107),Z6072,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z7435 u30 30),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),Z4692,(R u80 (R u76 Z604 76) 80),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1517,(R (R Z5572 u87 87) u112 112),Z1517,Z1517⟩,⟨(R u49 Z2491 49),(R Z6486 u24 24),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3242 128),(R Z7639 u24 24),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z970,(R Z5260 u79 79),Z970,Z970⟩,⟨(R u107 Z1827 107),Z5718,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2649,(R (R Z6850 u30 30) u40 40),Z2649,Z2649⟩,⟨Z3616,(R Z7792 u30 30),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4200 u79 79) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1138,(R Z5385 u112 112),Z1138,Z1138⟩,⟨Z2038,(R Z5823 u112 112),Z2038,Z2038⟩,⟨(R Z2835 u87 87),(R Z7215 u24 24),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z300,(R Z4516 u96 96),Z300,Z300⟩,⟨Z1391,(R Z5521 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2271 107),(R Z6186 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3067,Z7464,Z3067,Z3067⟩⟩,⟨⟨(R u109 Z663 109),(R Z5193 u79 79),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1584,(R Z5661 u126 126),Z1584,Z1584⟩,⟨(R u113 Z2519 113),(R Z6570 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R (R Z7658 u24 24) u30 30),Z3351,Z3351⟩⟩,⟨⟨Z1004,(R (R Z5276 u79 79) u96 96),Z1004,Z1004⟩,⟨Z1874,(R Z5741 u126 126),Z1874,Z1874⟩,⟨Z2670,(R Z6937 u30 30),Z2670,Z2670⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4240 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1165,(R (R Z5426 u87 87) u112 112),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5846 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2876,(R Z7242 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R Z4566 u96 96),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1417 26),(R (R Z5537 u87 87) u112 112),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2317 109),Z6342,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3094,(R Z7525 u40 40),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z716 78),(R Z5211 u79 79),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5678 u126 126),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),Z6694,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7691 u40 40),Z3467,Z3467⟩⟩,⟨⟨Z1029,(R Z5295 u79 79),Z1029,Z1029⟩,⟨(R u45 Z1892 45),(R Z5761 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z6972 u24 24),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4378 u87 87),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u26 Z1255 26),(R Z5462 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2210 43),Z5978,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2937 113),Z7412,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4632 u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1494,(R (R Z5554 u87 87) u112 112),Z1494,Z1494⟩,⟨(R u45 Z2335 45),Z6440,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3151 109),(R Z7588 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z883,(R (R Z5231 u79 79) u87 87),Z883,Z883⟩,⟨Z1769,(R Z5698 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2612 113),(R Z6800 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3543,(R Z7757 u40 40),Z3543,Z3543⟩⟩,⟨⟨Z1063,(R Z5313 u87 87),Z1063,Z1063⟩,⟨Z1973,(R (R Z5777 u96 96) u126 126),Z1973,Z1973⟩,⟨Z2754,(R Z7010 u40 40),Z2754,Z2754⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1124,Z5362,Z1124,Z1124⟩,⟨(R Z2017 u40 40),Z5801,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2797,(R Z7159 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z239 65),(R Z4476 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u26 Z1329 26) u30 30),(R Z5492 u126 126),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u107 Z2238 107),Z6120,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3018 43),Z7442,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4702 u112 112) u126 126),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1572,(R Z5576 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2507 113),Z6506,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3255,(R Z7644 u24 24),Z3255,Z3255⟩⟩,⟨⟨(R Z984 u87 87),(R Z5264 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,(R Z5723 u126 126),Z1837,Z1837⟩,⟨Z2653,(R Z6857 u40 40),Z2653,Z2653⟩,⟨Z3620,(R Z7806 u40 40),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4212 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,(R Z5403 u112 112),Z1142,Z1142⟩,⟨Z2046,(R (R Z5830 u112 112) u126 126),Z2046,Z2046⟩,⟨Z2840,(R Z7228 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z310 8),Z4532,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1398,(R Z5525 u87 87),Z1398,Z1398⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6218,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R Z3077 u64 64),(R Z7477 u40 40),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R Z5198 u79 79) u96 96),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1588,(R Z5665 u96 96),Z1588,Z1588⟩,⟨(R u49 Z2524 49),(R Z6586 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7667 u24 24) u40 40),Z3375,Z3375⟩⟩,⟨⟨Z1017,(R (R Z5280 u79 79) u112 112),Z1017,Z1017⟩,⟨Z1878,(R (R Z5745 u112 112) u126 126),Z1878,Z1878⟩,⟨Z2674,Z6944,Z2674,Z2674⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4248 u79 79) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1169 u24 24),Z5443,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2155,(R Z5854 u112 112),Z2155,Z2155⟩,⟨(R u128 Z2881 128),Z7255,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4576 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1424 26),(R Z5541 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2322 109),(R Z6366 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R Z7535 u30 30),Z3098,Z3098⟩⟩,⟨⟨(R Z747 u16 16),(R Z5216 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5685 u126 126),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u113 Z2556 113),Z6731,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,(R Z7701 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z1033,(R Z5299 u79 79),Z1033,Z1033⟩,⟨(R u109 Z1930 109),(R Z5765 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),(R (R Z6976 u24 24) u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3763⟩⟩,⟨⟨⟨Z177,(R Z4388 u87 87),Z177,Z177⟩,⟨Z1299,(R Z5466 u96 96),Z1299,Z1299⟩,⟨(R u43 Z2221 43),(R Z6006 u40 40),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2958,(R Z7417 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4648,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1499,(R Z5558 u87 87),Z1499,Z1499⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6454 u24 24),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7601 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z922,(R Z5247 u79 79),Z922,Z922⟩,⟨Z1774,(R Z5703 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2617 113),Z6814,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3566,(R Z7774 u30 30),Z3566,Z3566⟩⟩,⟨⟨Z1068,Z5321,Z1068,Z1068⟩,⟨Z1980,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1980,Z1980⟩,⟨Z2764,(R Z7022 u40 40),Z2764,Z2764⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,(R Z5374 u96 96),Z1128,Z1128⟩,⟨Z2022,Z5806,Z2022,Z2022⟩,⟨Z2810,Z7191,Z2810,Z2810⟩⟩,⟨⟨(R u8 Z263 8),Z4490,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1362,(R Z5497 u126 126),Z1362,Z1362⟩,⟨Z2242,(R Z6134 u30 30),Z2242,Z2242⟩,⟨(R u107 Z3035 107),Z7451,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u76 Z615 76),Z4712,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1576,(R (R Z5580 u87 87) u112 112),Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z6528,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R Z7649 u24 24),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128),(R u128 (R (R (R Z3314 u96 96) u112 112) u126 126) 128)⟩⟩,⟨⟨Z989,(R (R Z5268 u79 79) u96 96),Z989,Z989⟩,⟨(R Z1862 u40 40),Z5732,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2662,(R Z6870 u40 40),Z2662,Z2662⟩,⟨Z3639,(R Z7840 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4220 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R (R Z5410 u112 112) u126 126),Z1146,Z1146⟩,⟨Z2078,(R Z5837 u126 126),Z2078,Z2078⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R Z7232 u24 24) u40 40),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4542,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1407,(R Z5529 u87 87),Z1407,Z1407⟩,⟨(R u45 Z2309 45),Z6306,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3082,(R Z7502 u24 24),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5202 u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1592,(R Z5669 u96 96),Z1592,Z1592⟩,⟨(R u49 Z2528 49),(R Z6606 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3397,(R (R Z7674 u24 24) u40 40),Z3397,Z3397⟩⟩,⟨⟨Z1021,(R Z5284 u79 79),Z1021,Z1021⟩,⟨Z1882,(R Z5753 u96 96),Z1882,Z1882⟩,⟨Z2678,Z6960,Z2678,Z2678⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4322,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1173 u24 24),Z5447,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2178,Z5859,Z2178,Z2178⟩,⟨Z2885,(R Z7262 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4584 u96 96) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1448,(R (R Z5545 u87 87) u96 96),Z1448,Z1448⟩,⟨(R u109 Z2326 109),Z6410,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3111 45),(R Z7568 u24 24),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5221 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5690,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,(R Z6752 u24 24),Z2575,Z2575⟩,⟨Z3501,(R Z7721 u40 40),Z3501,Z3501⟩⟩,⟨⟨Z1037,(R (R Z5303 u79 79) u112 112),Z1037,Z1037⟩,⟨Z1962,(R (R Z5769 u96 96) u112 112),Z1962,Z1962⟩,⟨Z2731,(R Z6983 u30 30),Z2731,Z2731⟩,Z3773⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4404 u87 87) u112 112),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1305 u90 90),(R Z5470 u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2225 43),Z6050,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2965 26),(R Z7424 u24 24),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4668 u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1505,(R (R Z5564 u87 87) u126 126),Z1505,Z1505⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6464 u24 24),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),Z7608,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5252 u79 79),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1780,(R Z5709 u96 96),Z1780,Z1780⟩,⟨Z2636,(R (R Z6823 u24 24) u40 40),Z2636,Z2636⟩,⟨Z3589,(R Z7780 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R Z1089 u87 87),(R Z5325 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1985,(R Z5787 u96 96),Z1985,Z1985⟩,⟨Z2776,(R (R Z7109 u24 24) u30 30),Z2776,Z2776⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1095,(R (R Z5335 u87 87) u112 112),Z1095,Z1095⟩,⟨Z1990,Z5793,Z1990,Z1990⟩,⟨(R Z2785 u126 126),(R (R Z7139 u30 30) u40 40),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4414 u87 87) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 Z1315 26),(R Z5479 u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2230 107),(R Z6066 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z7430 u24 24),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4686 u126 126),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1514,(R Z5569 u87 87),Z1514,Z1514⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6476 u24 24),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u128 Z3238 128),(R Z7633 u24 24),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨Z958,(R Z5257 u79 79),Z958,Z958⟩,⟨(R u107 Z1815 107),(R Z5714 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2646,(R Z6842 u40 40),Z2646,Z2646⟩,⟨Z3613,(R Z7787 u30 30),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1135,(R (R Z5380 u96 96) u126 126),Z1135,Z1135⟩,⟨Z2032,(R Z5812 u126 126),Z2032,Z2032⟩,⟨Z2821,Z7200,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z291 78),(R Z4506 u126 126),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1388,(R Z5506 u126 126),Z1388,Z1388⟩,⟨(R u43 Z2248 43),Z6162,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3045 107),(R Z7458 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4728,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1581,Z5657,Z1581,Z1581⟩,⟨(R u113 Z2516 113),(R Z6548 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3324,(R (R Z7655 u24 24) u30 30),Z3324,Z3324⟩⟩,⟨⟨Z998,(R (R Z5273 u79 79) u96 96),Z998,Z998⟩,⟨Z1869,(R Z5738 u112 112),Z1869,Z1869⟩,⟨Z2667,(R Z6934 u24 24),Z2667,Z2667⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4234 u79 79) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1162,(R (R Z5421 u87 87) u96 96),Z1162,Z1162⟩,⟨(R (R Z2100 u72 72) u112 112),(R Z5843 u112 112),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2873,Z7238,Z2873,Z2873⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z4556 u96 96),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1412,(R Z5534 u87 87),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z6316 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3090 128),(R Z7508 u24 24),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5207 u79 79),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),(R Z5675 u112 112),(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2549 113),Z6638,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,(R Z7685 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z1026,(R (R Z5290 u79 79) u126 126),Z1026,Z1026⟩,⟨Z1888,(R Z5758 u96 96),Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z6965 u40 40),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4362 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z5453,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2203,(R (R Z5866 u112 112) u126 126),Z2203,Z2203⟩,⟨(R u113 Z2924 113),(R Z7402 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4614 u126 126),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R Z1489 u30 30),(R (R Z5550 u87 87) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R Z7574 u24 24),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5227 u79 79) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5695,Z1755,Z1755⟩,⟨(R u113 Z2603 113),(R Z6787 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3521,(R Z7738 u30 30),Z3521,Z3521⟩⟩,⟨⟨Z1042,(R Z5309 u79 79),Z1042,Z1042⟩,⟨(R Z1969 u40 40),(R (R Z5774 u96 96) u112 112),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2748,(R Z7005 u30 30),Z2748,Z2748⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R Z5339 u87 87),Z1114,Z1114⟩,⟨Z1994,Z5798,Z1994,Z1994⟩,⟨Z2794,Z7149,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z232 65),(R Z4473 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1322 26),(R Z5486 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2235 107),Z6094,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2999,Z7436,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z605 76),(R Z4696 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1518,(R Z5573 u87 87),Z1518,Z1518⟩,⟨(R u49 Z2495 49),Z6494,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3244 128),(R Z7640 u24 24),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z971,(R Z5261 u79 79),Z971,Z971⟩,⟨(R u107 Z1828 107),(R Z5720 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2650,(R Z6851 u30 30),Z2650,Z2650⟩,⟨Z3617,(R Z7797 u40 40),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4206 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1139,(R Z5392 u112 112),Z1139,Z1139⟩,⟨Z2041,(R Z5826 u126 126),Z2041,Z2041⟩,⟨(R Z2836 u87 87),(R Z7218 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u8 Z302 8),Z4520,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1394,(R (R Z5522 u87 87) u96 96),Z1394,Z1394⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6198 u30 30),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3073 u64 64),Z7466,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z5194 u79 79) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1585,Z5662,Z1585,Z1585⟩,⟨(R u113 Z2521 113),(R Z6572 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z7662 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z1005,(R Z5277 u79 79),Z1005,Z1005⟩,⟨Z1875,Z5742,Z1875,Z1875⟩,⟨Z2671,Z6938,Z2671,Z2671⟩,Z3684⟩⟩,⟨⟨⟨Z87,(R Z4242 u79 79),Z87,Z87⟩,⟨Z1166,(R Z5428 u87 87),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5850 u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u128 Z2877 128),Z7246,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨Z406,(R Z4568 u96 96),Z406,Z406⟩,⟨Z1418,(R Z5538 u87 87),Z1418,Z1418⟩,⟨(R u109 Z2319 109),Z6344,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3095 128),(R Z7532 u30 30),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u78 Z717 78),(R (R Z5212 u79 79) u96 96),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5679,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6719 u24 24),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7695,Z3488,Z3488⟩⟩,⟨⟨Z1030,(R (R Z5296 u79 79) u126 126),Z1030,Z1030⟩,⟨(R u109 Z1918 109),(R Z5762 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R (R Z6973 u24 24) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4380 u87 87),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1280,Z5463,Z1280,Z1280⟩,⟨(R u43 Z2212 43),(R Z5982 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,Z7413,Z2942,Z2942⟩⟩,⟨⟨Z512,Z4636,Z512,Z512⟩,⟨Z1496,(R Z5555 u87 87),Z1496,Z1496⟩,⟨(R u45 Z2337 45),Z6442,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3153 u126 126),Z7593,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z5232 u79 79) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1770,(R Z5699 u112 112),Z1770,Z1770⟩,⟨(R u113 Z2613 113),(R Z6806 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3553,(R Z7769 u30 30),Z3553,Z3553⟩⟩,⟨⟨Z1064,Z5315,Z1064,Z1064⟩,⟨Z1975,(R Z5778 u96 96),Z1975,Z1975⟩,⟨Z2757,Z7012,Z2757,Z2757⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R Z5363 u96 96),Z1125,Z1125⟩,⟨(R Z2018 u40 40),(R Z5802 u112 112),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2807,(R Z7160 u40 40),Z2807,Z2807⟩⟩,⟨⟨Z244,Z4480,Z244,Z244⟩,⟨(R (R u26 Z1330 26) u30 30),Z5493,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2239 107),(R Z6122 u24 24),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3028 107),(R Z7444 u30 30),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R (R Z4704 u112 112) u126 126),(R u80 (R u76 Z609 76) 80),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1573,(R (R Z5577 u87 87) u112 112),Z1573,Z1573⟩,⟨(R u113 Z2508 113),Z6518,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3263,(R Z7645 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R Z985 u87 87),(R Z5265 u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1853,(R Z5727 u112 112),Z1853,Z1853⟩,⟨Z2654,Z6860,Z2654,Z2654⟩,⟨Z3632,(R Z7819 u40 40),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4214 u79 79) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,Z5405,Z1143,Z1143⟩,⟨Z2047,(R Z5831 u112 112),Z2047,Z2047⟩,⟨Z2841,(R (R Z7229 u24 24) u30 30),Z2841,Z2841⟩⟩,⟨⟨Z320,(R Z4534 u112 112),Z320,Z320⟩,⟨Z1399,(R Z5526 u87 87),Z1399,Z1399⟩,⟨(R u45 Z2299 45),Z6298,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3078 u64 64),Z7484,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R Z5199 u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1589,(R Z5666 u96 96),Z1589,Z1589⟩,⟨(R u49 Z2525 49),(R Z6588 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,(R Z7669 u24 24),Z3378,Z3378⟩⟩,⟨⟨Z1018,(R Z5281 u79 79),Z1018,Z1018⟩,⟨Z1879,(R Z5748 u126 126),Z1879,Z1879⟩,⟨Z2675,(R Z6947 u24 24),Z2675,Z2675⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4250 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1170 u24 24),(R Z5444 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2175,(R (R Z5855 u112 112) u126 126),Z2175,Z2175⟩,⟨Z2882,(R Z7257 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z449 65),(R Z4578 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1426 26),(R (R Z5542 u87 87) u96 96),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2323 109),(R Z6402 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3102,(R Z7536 u30 30),Z3102,Z3102⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5217 u79 79) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5686,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),Z6733,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,(R Z7702 u30 30),Z3496,Z3496⟩⟩,⟨⟨Z1034,(R Z5300 u79 79),Z1034,Z1034⟩,⟨(R u109 Z1931 109),(R (R Z5766 u96 96) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),(R Z6977 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4392 u87 87),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1301 u90 90),(R Z5467 u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u43 Z2222 43),(R Z6008 u40 40),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u26 Z2959 26),Z7419,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4652,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1500,(R Z5560 u87 87),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6456 u24 24),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7602 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z5248 u79 79) u96 96),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1775,(R Z5705 u126 126),Z1775,Z1775⟩,⟨Z2626,(R Z6818 u24 24),Z2626,Z2626⟩,⟨Z3572,(R (R Z7776 u30 30) u40 40),Z3572,Z3572⟩⟩,⟨⟨Z1076,(R Z5322 u112 112),Z1076,Z1076⟩,⟨Z1981,(R (R Z5782 u96 96) u112 112),Z1981,Z1981⟩,⟨Z2770,(R Z7023 u40 40),Z2770,Z2770⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1131,(R Z5375 u96 96),Z1131,Z1131⟩,⟨Z2025,(R Z5807 u112 112),Z2025,Z2025⟩,⟨Z2815,Z7192,Z2815,Z2815⟩⟩,⟨⟨(R Z272 u14 14),Z4492,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1365,Z5498,Z1365,Z1365⟩,⟨(R u43 Z2243 43),Z6138,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3037 107),(R Z7453 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z618,(R Z4714 u126 126),Z618,Z618⟩,⟨Z1577,(R (R Z5582 u87 87) u126 126),Z1577,Z1577⟩,⟨(R u113 Z2512 113),(R Z6534 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z7650 u24 24),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨Z991,(R (R Z5269 u79 79) u96 96),Z991,Z991⟩,⟨(R Z1863 u40 40),(R Z5733 u112 112),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2663,(R Z6871 u40 40),Z2663,Z2663⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4224 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,(R Z5411 u112 112),Z1147,Z1147⟩,⟨Z2081,Z5839,Z2081,Z2081⟩,⟨(R u128 Z2868 128),(R Z7233 u24 24),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4544,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1408,(R (R Z5530 u87 87) u126 126),Z1408,Z1408⟩,⟨(R u45 Z2310 45),Z6308,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3083 128),(R (R Z7503 u24 24) u30 30),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5203 u79 79) u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1611,(R (R Z5670 u96 96) u126 126),Z1611,Z1611⟩,⟨(R u49 Z2529 49),Z6614,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3399,(R (R Z7676 u24 24) u40 40),Z3399,Z3399⟩⟩,⟨⟨Z1022,(R Z5286 u79 79),Z1022,Z1022⟩,⟨Z1884,(R Z5754 u96 96),Z1884,Z1884⟩,⟨Z2679,Z6961,Z2679,Z2679⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4329 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1240,(R Z5449 u112 112),Z1240,Z1240⟩,⟨Z2195,(R Z5860 u126 126),Z2195,Z2195⟩,⟨(R u128 Z2886 128),(R Z7263 u30 30),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4586 u96 96),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u76 Z1449 76),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2327 109),(R Z6414 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3113 45),(R (R Z7569 u24 24) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5223 u79 79) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1731,(R Z5691 u126 126),Z1731,Z1731⟩,⟨(R u49 Z2576 49),(R Z6758 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3505,(R Z7733 u30 30),Z3505,Z3505⟩⟩,⟨⟨Z1038,(R (R Z5304 u79 79) u112 112),Z1038,Z1038⟩,⟨(R Z1964 u40 40),(R Z5770 u96 96),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2734,Z6988,Z2734,Z2734⟩,Z3793⟩⟩,⟨⟨⟨Z194,(R Z4406 u87 87),Z194,Z194⟩,⟨Z1306,(R (R Z5471 u96 96) u126 126),Z1306,Z1306⟩,⟨(R u107 Z2226 107),(R Z6054 u24 24),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2975,(R (R Z7425 u24 24) u30 30),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4672,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1506,(R Z5565 u87 87),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6466 u24 24),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3234 u64 64),Z7614,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z5253 u79 79) u112 112),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1781,(R Z5710 u96 96),Z1781,Z1781⟩,⟨Z2637,(R Z6824 u24 24),Z2637,Z2637⟩,⟨Z3591,(R (R Z7782 u30 30) u40 40),Z3591,Z3591⟩⟩,⟨⟨(R Z1090 u87 87),Z5326,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(R (R Z5788 u96 96) u126 126),Z1986,Z1986⟩,⟨Z2779,(R Z7110 u24 24),Z2779,Z2779⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32213 ok32213)
