import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s44017 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3408153) (lf 8707691942095406694412) (lf 155655)) (node (lf 10671579283) (lf 139650057355299) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 105564660367400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696389844098957338) (lf 116008006582286) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 40134926016521) (lf 3293515) (lf 1098979474886524984) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 837753103238496272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 139650460385406) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564549) (lf 1004407181514620964) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3375485) (lf 8560172060188781084734) (lf 43432789811215)) (node (lf 130303739125925) (lf 774706007527112728) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 954868686333313078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 134155384815664) (lf 15906726093) (lf 15906726093))) (node (node (lf 5704425477) (lf 98966650249246) (lf 5704425477) (lf 5704425477)) (node (lf 1098979476296204436) (lf 774711505487986718) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 64327135043605) (lf 950340894362599432) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 8560036922513145774088) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597587) (lf 3178789) (lf 6567779558648170446862) (lf 1597587)) (node (lf 105014166282395) (lf 1144021519950659638) (lf 105014166282395) (lf 105014166282395)) (node (lf 864796144299327646) (lf 9371765736944066543656) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305045) (lf 1098994317085540366) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111941) (lf 3539285) (lf 936838887815643172) (lf 110512261111941)) (node (lf 26940786663461) (lf 6715371526736136437776) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 1144030865128407124) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944167) (lf 1004410480183771174) (lf 7449944167) (lf 7449944167))) (node (node (lf 927828394321764490) (lf 756683904920084496) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 4228259855) (lf 98967590469656) (lf 4228259855) (lf 4228259855)) (node (lf 131405532684431) (lf 9371954895824997842998) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 936856480203276356) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957927) (lf 927836091842150430) (lf 101717107957927) (lf 101717107957927)) (node (lf 974937) (lf 936823494854443016) (lf 974937) (lf 974937)) (node (lf 17114816747) (lf 7674674271766769500168) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 9002947934765865107470) (lf 13221568645)) (node (lf 123708011454623) (lf 112163273834572) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042054213) (lf 8265042157312772997160) (lf 55531042054213) (lf 55531042054213)) (node (lf 193520556818520) (lf 1062965520469164052) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 10403029131) (lf 3514795) (lf 8781478932684030279718) (lf 10403029131)) (node (lf 31339370061833) (lf 1008900884195442704) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 139650460450942) (lf 15772262603) (lf 15772262603)) (node (lf 1908841) (lf 950363986388828202) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605750796) (lf 900827137522073616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 167129056083984) (lf 1144013271600185368) (lf 167129056083984) (lf 167129056083984)) (node (lf 53331750363153) (lf 1144030866067931220) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 5239505895649074839560) (lf 1990771) (lf 1990771))) (node (node (lf 6715326495144419672198) (lf 1008913530189774888) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 7527091324072197799966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023635) (lf 1004393985764278284) (lf 2023635) (lf 2023635)) (node (lf 17114816751) (lf 720654015100207116) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 10134560903) (lf 3277113) (lf 1098968479770247204) (lf 10134560903)) (node (lf 1466531) (lf 954875282128011340) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 123157383315552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 122607895838776) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 3342701) (lf 1071957873766367280) (lf 95117487743115)) (node (lf 828755251310133384) (lf 105565599694864) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124497688531386380) (lf 954876382780489806) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315742795) (lf 101160640249904) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155233932) (lf 107214867202072) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8929061900174174208146) (lf 918839887301017624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027432081) (lf 1144037463540351072) (lf 14027432081) (lf 14027432081)) (node (lf 134705544077493) (lf 828750301493657608) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715631349909) (lf 12483723299) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115288604825) (lf 1008911880251244574) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288921) (lf 1062965519932293132) (lf 6510288921) (lf 6510288921)) (node (lf 3285391) (lf 936836692819181580) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 8560226075896518934540) (lf 1138821)) (node (lf 12550627467) (lf 102266796531766) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 1008900885806055464) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056413) (lf 1004403881503293454) (lf 2056413) (lf 2056413))) (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 1071961175657136190) (lf 79791760605869319544422404)) (node (lf 3691323431) (lf 9371630615761105649680) (lf 3691323431) (lf 3691323431)) (node (lf 44535120437257) (lf 116561118855252) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 1044957720103157796) (lf 15906709733) (lf 15906709733))) (node (node (lf 43432789794823) (lf 3506557) (lf 9003083069142965534782) (lf 43432789794823)) (node (lf 129753983303844) (lf 864778000074522648) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028197523471) (lf 7822320307239519846454) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676909) (lf 950373882933149752) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 819741998096760862) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796951) (lf 864783498035396638) (lf 31339772796951) (lf 31339772796951)) (node (lf 102762974708232082422267924) (lf 950350789967396872) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693418338862825560) (lf 7010528434717234380808) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 828740400520232974) (lf 1409359877)) (node (lf 105014032031887) (lf 13087801530) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196298398) (lf 927843789094633512) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1826911) (lf 1004393986301149204) (lf 1826911) (lf 1826911))) (node (node (lf 110512261243017) (lf 3473751) (lf 8560118002699601379364) (lf 110512261243017)) (node (lf 31339370061863) (lf 7527028265980833103888) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 900819993112412214) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 1044957720237375526) (lf 7449927719) (lf 7449927719))) (node (node (lf 9346855575561) (lf 98965710725136) (lf 9346855575561) (lf 9346855575561)) (node (lf 2886000655) (lf 918828892184739864) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125265038) (lf 116561118969940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 1098994320709419076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 2080563207) (lf 94569275613224) (lf 2080563207) (lf 2080563207)) (node (lf 101717107859607) (lf 819754098831573022) (lf 101717107859607) (lf 101717107859607)) (node (lf 679959) (lf 1062965519663857672) (lf 679959) (lf 679959)) (node (lf 1144052310303654074) (lf 7674701293364533772296) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 11074183301) (lf 3162419) (lf 936836693356052500) (lf 11074183301)) (node (lf 864779649745617040) (lf 116561118781524) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 8265060171711282511912) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304993) (lf 122606553661476) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476787339) (lf 3260771) (lf 8560226090190170095654) (lf 11476787339)) (node (lf 89462576903014139050622984) (lf 105565197041680) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 15772246155) (lf 116561118920788) (lf 15772246155) (lf 15772246155)) (node (lf 7047258153) (lf 950373881993625642) (lf 7047258153) (lf 7047258153))) (node (node (lf 88520417992845) (lf 1008913528579162128) (lf 88520417992845) (lf 88520417992845)) (node (lf 1378164161560985618) (lf 7600878297068635340824) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 114912858316945) (lf 954873085050912840) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577896691) (lf 7231754255613330292744) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759301641) (lf 12886310947) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825655833) (lf 9371765731446508404766) (lf 3825655833) (lf 3825655833)) (node (lf 1826967) (lf 122604942131212) (lf 1826967) (lf 1826967)) (node (lf 17114718399) (lf 7010402336126691033100) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 936839992696242214) (lf 11208351879)) (node (lf 10773348921001831055364) (lf 1008919579315667022) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528711) (lf 900819992575541302) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 114359947386960) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3391859) (lf 1098982770468175920) (lf 112709673787525)) (node (lf 1044936279962452104) (lf 1008908580776837136) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 1144030865665278036) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 104459980488752) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 1144019868669952024) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206673) (lf 7822347340931912024140) (lf 15101206673) (lf 15101206673)) (node (lf 1103514964915290292) (lf 1098966279136378888) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119307817394313) (lf 12886376611) (lf 119307817394313) (lf 119307817394313)) (node (lf 864792845495894168) (lf 9371846796239801221150) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15101272277) (lf 1098994316951322636) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 7231862344203410636812) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 87970460073998) (lf 1138823)) (node (lf 156132396138508) (lf 900827140072210486) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200686117051) (lf 1008905283852566568) (lf 140200686117051) (lf 140200686117051)) (node (lf 1826971) (lf 936826793389326350) (lf 1826971) (lf 1826971))) (node (node (lf 92919001325703) (lf 3440975) (lf 1098992669026058320) (lf 92919001325703)) (node (lf 127005875314855) (lf 6715326490739862650896) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 1008916279237279816) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 116009617195046) (lf 16443613413) (lf 16443613413))) (node (node (lf 87420906365063) (lf 3441023) (lf 87420906365063) (lf 87420906365063)) (node (lf 129753983254668) (lf 774711505085333528) (lf 129753983254668) (lf 129753983254668)) (node (lf 100949364644900102929432590) (lf 7822338321638029361206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1062972119954849848) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 102265185132574) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 8264898036627138740254) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470204565) (lf 116007603929096) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338057388088) (lf 855758700152225800) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483134469) (lf 3227943) (lf 1098956382188994574) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 116560716128340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953526433) (lf 900825489865244712) (lf 12953526433) (lf 12953526433)) (node (lf 778271) (lf 122605479002132) (lf 778271) (lf 778271))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 6789167522324991524902) (lf 7379454317793297612932)) (node (lf 57728185999399) (lf 9371702673355143708688) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 1008906384169500726) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 1071979318001647654) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361898505) (lf 878301992559493136) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228177935) (lf 819754098428919832) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412365) (lf 1008916280176803912) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958121) (lf 1062977069569114216) (lf 1958121) (lf 1958121))) (node (node (lf 10671562903) (lf 105564390883363) (lf 10671562903) (lf 10671562903)) (node (lf 135801968418983) (lf 918833290633904158) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 1004380791624548364) (lf 974871) (lf 974871)) (node (lf 958573) (lf 9002866866674037407752) (lf 958573) (lf 958573)))) (node (node (node (lf 1105927) (lf 3309875) (lf 828743699055116308) (lf 1105927)) (node (lf 1008911880453030032) (lf 123158390112352) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 117111478853765) (lf 8265096200508301541416) (lf 117111478853765) (lf 117111478853765)) (node (lf 942181) (lf 116009886548010) (lf 942181) (lf 942181))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 936842186350526506) (lf 7453250302387237781643)) (node (lf 128104447402149) (lf 1008905282241953808) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 927851486481334344) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257833) (lf 1062965521945559082) (lf 15638257833) (lf 15638257833))) (node (node (lf 114909770817679) (lf 94568200822808) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816485367955) (lf 105565599760408) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101206735) (lf 954875284074168396) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 6789041405042750504968) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573028832560988180) (lf 116561320181844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974313) (lf 927843788423544862) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076798002143725928598) (lf 1004403881369075724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114603713) (lf 7674512144379207122956) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 104464342564912) (lf 7305658333200028598407)) (node (lf 125905692598437) (lf 1144030862041055267) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 1008906383632629814) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 130852622024787) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918813498284261508) (lf 3408249) (lf 1062963868517138480) (lf 918813498284261508)) (node (lf 129205167038635) (lf 927847086018904080) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 918836590779400246) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943819) (lf 116012436029488) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 1144021517937393688) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 8265060162915189489688) (lf 101716973625493) (lf 101716973625493)) (node (lf 942163) (lf 9371900865823608832078) (lf 942163) (lf 942163)) (node (lf 1040503) (lf 7231862342004387381256) (lf 1040503) (lf 1040503))) (node (node (lf 7969714099905612644488) (lf 112162266964044) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610995) (lf 8265069173412979130398) (lf 138001528610995) (lf 138001528610995)) (node (lf 15101272217) (lf 87970460360718) (lf 15101272217) (lf 15101272217)) (node (lf 3293453) (lf 8781397853597086302220) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204363) (lf 3440927) (lf 1044923084010487822) (lf 1204363)) (node (lf 10551960982613777399822) (lf 1008906383028650038) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911309471) (lf 7527091329569755938856) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056395) (lf 1062965520066510862) (lf 2056395) (lf 2056395))) (node (node (lf 92918464454789) (lf 3391829) (lf 7674593222366639472676) (lf 92918464454789)) (node (lf 1035920284480454790) (lf 8264852992934283558928) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 1144026467081896012) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 950360687585460262) (lf 16443547813) (lf 16443547813))) (node (node (lf 113810124955783) (lf 878285499884830736) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449485355) (lf 7527028270378879615000) (lf 7449485355) (lf 7449485355)) (node (lf 131405666967695) (lf 8265069186607118663734) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 1099000916973879352) (lf 8523735119) (lf 8523735119))) (node (node (lf 954862087049461892) (lf 900827138461597726) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104703966975552176150) (lf 102266125402142) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 828737104602660872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 1062924286098276360) (lf 1007723) (lf 1007723)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 7674701296663068655630) (lf 4630814725)) (node (lf 106113677910169) (lf 139650460008483) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 1008911880922333224) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 1004407180440879124) (lf 1826975) (lf 1826975))) (node (node (lf 1006739467) (lf 3408225) (lf 1044926379994775590) (lf 1006739467)) (node (lf 57727649128485) (lf 105564660170768) (lf 57727649128485) (lf 57727649128485)) (node (lf 7181295691) (lf 112162669756492) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 122606955397162) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 105562780229648) (lf 44533509398541) (lf 44533509398541)) (node (lf 11142328842870677880846) (lf 918833290231250968) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 53331750412305) (lf 954876383183142990) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906709713) (lf 1071986467847127148) (lf 15906709713) (lf 15906709713))) (node (node (lf 12282159251) (lf 900827139132686376) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 1144013272002838558) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777863) (lf 116009215295500) (lf 1777863) (lf 1777863)) (node (lf 14093884496544902398014) (lf 8560226073697495678984) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1543626759) (lf 3506487) (lf 855774099891798052) (lf 1543626759)) (node (lf 417827) (lf 927851487487967304) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 12483723436) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 10738196528) (lf 1925349) (lf 1925349))) (node (node (lf 1140957189) (lf 3178861) (lf 9003083058147849257002) (lf 1140957189)) (node (lf 101716168319113) (lf 7600878292670588829712) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 927853685504589900) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 1098994318964588586) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114909770817673) (lf 98966986489880) (lf 114909770817673) (lf 114909770817673)) (node (lf 133603213631667) (lf 954865385785163800) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027432137) (lf 1008919579114340430) (lf 14027432137) (lf 14027432137)) (node (lf 958579) (lf 6789068426640514777096) (lf 958579) (lf 958579))) (node (node (lf 88520954929289) (lf 100067638165539) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107875993) (lf 900825489194156062) (lf 101717107875993) (lf 101717107875993)) (node (lf 729173) (lf 950373879980359692) (lf 729173) (lf 729173)) (node (lf 3187075) (lf 87970325856268) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 3408201) (lf 134151156957232) (lf 13745036271621)) (node (lf 125906229502117) (lf 5829855753602429288464) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 112162669690956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 950352990869733412) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401540) (lf 3506553) (lf 1099009158747635760) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 8265096187314162008080) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8707854109071898132676) (lf 1144016572148334646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 129756532932656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5704425491) (lf 94568603738142) (lf 5704425491) (lf 5704425491)) (node (lf 828761849185206420) (lf 9371873814539030609944) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1990867) (lf 14160748592) (lf 1990867) (lf 1990867)) (node (lf 17114783987) (lf 747672308155727880) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822190145161560200) (lf 123157382692899) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1126004372998078634) (lf 9371954882630858309662) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 679963) (lf 950350790370050062) (lf 679963) (lf 679963)) (node (lf 3457297) (lf 936825693676109836) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155659) (lf 3424537) (lf 9002839847275296391180) (lf 155659)) (node (lf 10671579275) (lf 139650057658494) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 900814494748966952) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 122605076348942) (lf 1827037) (lf 1827037))) (node (node (lf 40134926082057) (lf 3375437) (lf 882809991307231294) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 864774701002719248) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453641) (lf 109964049088584) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564517) (lf 936838888017231908) (lf 7852564517) (lf 7852564517))) (node (node (lf 5301739535) (lf 3391869) (lf 8560226103384309628990) (lf 5301739535)) (node (lf 130303739125901) (lf 810734804546076696) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 1008911881861857334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726061) (lf 1062965522482430002) (lf 15906726061) (lf 15906726061))) (node (node (lf 99516071190675) (lf 107214464598046) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 810740302506950686) (lf 1499191) (lf 1499191)) (node (lf 12544308436063486623812) (lf 116009215262728) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1144050111280365750) (lf 8781397851398063046664) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 6789149494732342476814) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 12886425635) (lf 88521357582479) (lf 88521357582479)) (node (lf 1144019871287689398) (lf 105565599891496) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15101305037) (lf 116009215361044) (lf 15101305037) (lf 15101305037))) (node (node (lf 92919001391241) (lf 3359063) (lf 1044925280483147812) (lf 92919001391241)) (node (lf 31338833174565) (lf 837761899331649552) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 1144037462198173792) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 950373881725190182) (lf 7986815079) (lf 7986815079))) (node (node (lf 927828394321764486) (lf 878294295977984016) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449600049) (lf 819749700382408728) (lf 7449600049) (lf 7449600049)) (node (lf 8781650092566125297862) (lf 109964049203272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718415) (lf 950373883738456132) (lf 17114718415) (lf 17114718415))) (node (node (lf 1677910023) (lf 1008913529518686238) (lf 1677910023) (lf 1677910023)) (node (lf 105015777091751) (lf 954857689606422558) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 950373879711924232) (lf 729111) (lf 729111)) (node (lf 17114816699) (lf 8560117987306438590472) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 738678309751390228) (lf 10000375941)) (node (lf 106113677861009) (lf 113262583898190) (lf 106113677861009) (lf 106113677861009)) (node (lf 97926090784102505085681668) (lf 9371846801737359360040) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 193520556818512) (lf 1062972117538930708) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11476770955) (lf 3539297) (lf 7674701309857208188966) (lf 11476770955)) (node (lf 57728186064937) (lf 1144008873016803344) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 109964049154120) (lf 13758980235) (lf 13758980235)) (node (lf 7047274569) (lf 1004407181917274154) (lf 7047274569) (lf 7047274569))) (node (node (lf 10035389090457605750792) (lf 918841536031588368) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 837769596450029592) (lf 1466419) (lf 1466419)) (node (lf 114912858317001) (lf 1144037463137697888) (lf 114912858317001) (lf 114912858317001)) (node (lf 7852679219) (lf 720652915320127496) (lf 7852679219) (lf 7852679219))) (node (node (lf 1253401) (lf 12081004707) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 7600878300367170224158) (lf 1515577) (lf 1515577)) (node (lf 1728663) (lf 950352989259120652) (lf 1728663) (lf 1728663)) (node (lf 17114816703) (lf 6124958620587021942796) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 11208302727) (lf 3309881) (lf 91270202916902) (lf 11208302727)) (node (lf 1351717) (lf 954875284275494988) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 139650057732222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 104464342736958) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 3285391) (lf 1098979471933243440) (lf 112709673787531)) (node (lf 1044936279962468516) (lf 900822189719748624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249124496039062568972) (lf 1008919578309034062) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315742763) (lf 116010825220144) (lf 7315742763) (lf 7315742763))) (node (node (lf 936836693155233928) (lf 107215269855256) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 927847086555775000) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101206729) (lf 8265096218100487585864) (lf 15101206729) (lf 15101206729)) (node (lf 134706416615636) (lf 855771899257929736) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 119307817394325) (lf 12483723427) (lf 119307817394325) (lf 119307817394325)) (node (lf 864792845495992488) (lf 1144019869072605214) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 729161) (lf 1062972117002059788) (lf 729161) (lf 729161)) (node (lf 3293443) (lf 1044923083876270092) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 9002947933666353479692) (lf 1204357)) (node (lf 1812111373) (lf 107214867447862) (lf 1812111373) (lf 1812111373)) (node (lf 8523341855) (lf 1144008874627416104) (lf 8523341855) (lf 8523341855)) (node (lf 1810587) (lf 950363984509779982) (lf 1810587) (lf 1810587))) (node (node (lf 84122371432583) (lf 3539277) (lf 936856485370658884) (lf 84122371432583)) (node (lf 6912663591) (lf 6198817656675055681552) (lf 6912663591) (lf 6912663591)) (node (lf 57729259970569) (lf 123158188621920) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 1071979317867429924) (lf 16443580645) (lf 16443580645))) (node (node (lf 5301854223) (lf 3359103) (lf 8781587035567761784900) (lf 5301854223)) (node (lf 1062944631225090188) (lf 7822131139562495524888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 8265042165009354391606) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 1044951124375568440) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235077) (lf 878301993499017246) (lf 117108257235077) (lf 117108257235077)) (node (lf 65424767508531) (lf 7527028273677414498334) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704738771093) (lf 1004393985495842824) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862825528) (lf 7674611221371986198536) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 855761998687109134) (lf 2483101701)) (node (lf 105014031999119) (lf 109964250529864) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691389089) (lf 954865386858905640) (lf 106115691389089) (lf 106115691389089)) (node (lf 794719) (lf 950352989795991572) (lf 794719) (lf 794719))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 7674728330355460833316) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 7600815242275805528080) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 918834391621926966) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 1062965521677123622) (lf 6912794663) (lf 6912794663))) (node (node (lf 26939175854093) (lf 107214464483344) (lf 26939175854093) (lf 26939175854093)) (node (lf 7449436199) (lf 954857689203769368) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092016033906830) (lf 123158188736608) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960233) (lf 1062963868517163088) (lf 16040960233) (lf 16040960233))) (node (node (lf 3691241495) (lf 98967322124328) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 102266662273054) (lf 135802102669479) (lf 135802102669479)) (node (lf 778311) (lf 1062972116733624328) (lf 778311) (lf 778311)) (node (lf 8255348845) (lf 8560145008904202862600) (lf 8255348845) (lf 8255348845)))) (node (node (node (lf 13221666949) (lf 3195187) (lf 1098966279941685268) (lf 13221666949)) (node (lf 1008894837821472912) (lf 116561118134339) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 9371864816135868874792) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272225) (lf 116009618112550) (lf 15101272225) (lf 15101272225))) (node (node (lf 13624270987) (lf 3309923) (lf 8707800042780114944038) (lf 13624270987)) (node (lf 89464347826477860678582280) (lf 900818891184865296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8634004080183119200394) (lf 123158188687456) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047028777) (lf 1004417077522071594) (lf 7047028777) (lf 7047028777))) (node (node (lf 114908697059469) (lf 1144021517400522768) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 7822239225953552613400) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085573321) (lf 1008916280579457096) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 7674476113383164837896) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 12886311075) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 105565599809566) (lf 3825541145) (lf 3825541145)) (node (lf 2023623) (lf 828739302820610060) (lf 2023623) (lf 2023623)) (node (lf 9408965512754617893054) (lf 7674485122781442850828) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1071947981517602854) (lf 13355835527)) (node (lf 1315106069256880132) (lf 1144027568137027662) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 98531217785703672605851654) (lf 918834391085056054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 116012436684880) (lf 1990851) (lf 1990851))) (node (node (lf 112711552868493) (lf 3424627) (lf 936856480001851440) (lf 112711552868493)) (node (lf 1400875) (lf 1144016569598197776) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1144037462735044704) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726091) (lf 122608297689136) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 954852741401444376) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 7822320290746845429784) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 8265096220299510841420) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 134705476960436) (lf 6125057697579801018376) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 119309428072601) (lf 12886376515) (lf 119309428072601) (lf 119309428072601)) (node (lf 864792845361676440) (lf 7822338308443889827870) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 14564368585) (lf 1099000914021089292) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 9002749775282748817420) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 855771899660582926) (lf 1204359)) (node (lf 1302559) (lf 918841538581725238) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 1144013272673927208) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728715) (lf 950373880114577422) (lf 1728715) (lf 1728715))) (node (node (lf 110511187370119) (lf 3457359) (lf 1099008062188847212) (lf 110511187370119)) (node (lf 127005875298439) (lf 837756401773428752) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527523827993837576) (lf 1144024268058640456) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 122606686961702) (lf 15906676933) (lf 15906676933))) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (node (lf 3288686631) (lf 810740302104297496) (lf 3288686631) (lf 3288686631)) (node (lf 100949364644899552838074382) (lf 8265060179407863906358) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960527) (lf 1071972722139840568) (lf 7449960527) (lf 7449960527))) (node (node (lf 954846693886673028) (lf 107214867251230) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93694038668630720082395158) (lf 9371702681051725103134) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406084) (lf 122604673695752) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693417238545760312) (lf 882780298319101960) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630618117) (lf 3326247) (lf 7010591488410552565774) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 116561320296532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624272032) (lf 918839888374759464) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843423) (lf 950357387842568212) (lf 1843423) (lf 1843423))) (node (node (lf 7379454317793767399558) (lf 3440987) (lf 828753594659766310) (lf 7379454317793767399558)) (node (lf 57727112241161) (lf 98967590404112) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1144014372990861366) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 1098994318696153126) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398543) (lf 102264245346320) (lf 44533509398543) (lf 44533509398543)) (node (lf 7449600039) (lf 102266662223896) (lf 7449600039) (lf 7449600039)) (node (lf 44535523155985) (lf 1144024268998164552) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040927441) (lf 1062977070374420584) (lf 16040927441) (lf 16040927441))) (node (node (lf 10268893319) (lf 105564391890984) (lf 10268893319) (lf 10268893319)) (node (lf 105015642742935) (lf 927840489888661534) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 950340894631034892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 208915397509228) (lf 7674728314962298044424) (lf 208915397509228) (lf 208915397509228)))) (node (node (node (lf 1006706695) (lf 3326259) (lf 7674674278363839266836) (lf 1006706695)) (node (lf 303139) (lf 139650862964862) (lf 303139) (lf 303139)) (node (lf 125907571875973) (lf 9371900844932887904296) (lf 125907571875973) (lf 125907571875973)) (node (lf 942187) (lf 122606956314666) (lf 942187) (lf 942187))) (node (node (lf 1155085) (lf 3211625) (lf 1098971775351783466) (lf 1155085)) (node (lf 101716168335497) (lf 1144013271063314448) (lf 101716168335497) (lf 101716168335497)) (node (lf 42336231399437) (lf 954873084245606472) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608430249) (lf 1062972119015325738) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88520417976457) (lf 94568201084952) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213615283) (lf 900822190256619544) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573265) (lf 1008918479602712652) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315699) (lf 7674485120582419595272) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054252196339615170568) (lf 123156846370912) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107974297) (lf 954865386187816990) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 1004407179904008204) (lf 1777753) (lf 1777753)) (node (lf 1843393) (lf 738678309214519308) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1122313) (lf 3162439) (lf 114359947362352) (lf 1122313)) (node (lf 99517145063557) (lf 1144030862041055299) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 1144014372453990454) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 130856850292846) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 3424633) (lf 1071971067906097200) (lf 7527046280383705464964)) (node (lf 129204227498123) (lf 954868683783176208) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323533) (lf 927843790034157622) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 122609505796144) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 756691601501478942) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 9371864807339775852568) (lf 134702591025317) (lf 134702591025317)) (node (lf 679955) (lf 9371954909019137376334) (lf 679955) (lf 679955)) (node (lf 974951) (lf 7674584199774221926408) (lf 974951) (lf 974951))) (node (node (lf 7969822190145161576596) (lf 112163273736268) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 9371873817837565493278) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564270233) (lf 116009215311886) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 828739301008605196) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335435) (lf 3473695) (lf 1062937482520002574) (lf 1335435)) (node (lf 10551960982613777367054) (lf 1008913531129298998) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551866551) (lf 7600878305864728363048) (lf 140200551866551) (lf 140200551866551)) (node (lf 1663131) (lf 1062972117136277518) (lf 1663131) (lf 1663131))) (node (node (lf 110510650499205) (lf 3424597) (lf 8560036937906308562980) (lf 110510650499205)) (node (lf 8486322021408760414342) (lf 9371657637358869921808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 1008919577772163150) (lf 128106595147913) (lf 128106595147913)) (node (lf 15369543845) (lf 1004403883113906214) (lf 15369543845) (lf 15369543845))) (node (node (lf 711647915559436422) (lf 711647908310794256) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 4228259879) (lf 7600815246673852039192) (lf 4228259879) (lf 4228259879)) (node (lf 131405532717255) (lf 9371873831031705026614) (lf 131405532717255) (lf 131405532717255)) (node (lf 17114718443) (lf 1044957721847988286) (lf 17114718443) (lf 17114718443))) (node (node (lf 954862087250813060) (lf 918841536971112478) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407757334) (lf 105564660285470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 1004403881100640264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523833459) (lf 1071931485487235080) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 9463472261) (lf 3244331) (lf 8560226076996030562318) (lf 9463472261)) (node (lf 123705863954585) (lf 139651064479870) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 1144019869743693864) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 950367283447365652) (lf 1843297) (lf 1843297))) (node (node (lf 2885787659) (lf 3440993) (lf 7010591501604692099110) (lf 2885787659)) (node (lf 31338833158153) (lf 900814493138354192) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302214667) (lf 113262181384270) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 950357389318963242) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 105564056190992) (lf 44533509398537) (lf 44533509398537)) (node (lf 11142328850567661928462) (lf 927840489486008344) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 53331750395977) (lf 1008919578711687246) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941713) (lf 1099008065611399276) (lf 1941713) (lf 1941713))) (node (node (lf 10671546503) (lf 927848736896958504) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651925142) (lf 837769596852682782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023641) (lf 122606285062156) (lf 2023641) (lf 2023641)) (node (lf 14093884496544365527102) (lf 8707800026287440527368) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3522871) (lf 882795697656070180) (lf 4764852231)) (node (lf 1351843) (lf 954873085252239432) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 12886376620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 14966587440) (lf 1990885) (lf 1990885))) (node (node (lf 5167521805) (lf 3195245) (lf 855785088431358000) (lf 5167521805)) (node (lf 128105521160357) (lf 7822239221555506102288) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 954875283268862028) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 1099000916034355242) (lf 15638012073) (lf 15638012073))) (node (node (lf 720655664502898824) (lf 98966247596056) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133602945163411) (lf 1008908581313708056) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912724066449) (lf 1144027567935701070) (lf 114912724066449) (lf 114912724066449)) (node (lf 958565) (lf 7674512142180183867400) (lf 958565) (lf 958565))) (node (node (lf 101715631349911) (lf 100067639058486) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115288703145) (lf 918839887703670814) (lf 106115288703145) (lf 106115288703145)) (node (lf 5973385241) (lf 1004417075508805644) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 828750301762093068) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 882806692772347960) (lf 40133852209157)) (node (lf 125905692565637) (lf 6198790635077291409424) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 113262181318734) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1004396186398179364) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3539321) (lf 8707746009480191049784) (lf 1171471)) (node (lf 1053936882281627786) (lf 9371900831738748370960) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8117504253868195217548) (lf 900825490804768822) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 129757338239024) (lf 1941613) (lf 1941613))) (node (node (lf 1677893637) (lf 107213927727134) (lf 1677893637) (lf 1677893637)) (node (lf 1098979476296319140) (lf 8265096191712208519192) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728659) (lf 950336496316022792) (lf 1728659) (lf 1728659)) (node (lf 16577880247) (lf 6789149491433807593480) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269787) (lf 123157383241824) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 98967590600744) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1007691) (lf 1004393985898496014) (lf 1007691) (lf 1007691)) (node (lf 3490065) (lf 1071933684510490636) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473689) (lf 7674728317161321299980) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 139650057355331) (lf 12550660251) (lf 12550660251)) (node (lf 4228309023) (lf 918828893258481704) (lf 4228309023) (lf 4228309023)) (node (lf 1810643) (lf 1004400582968360974) (lf 1810643) (lf 1810643))) (node (node (lf 79790579942186610048679940) (lf 3391821) (lf 936853186835775550) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 7822104113566684741648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 112163072344140) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 1004417077119418404) (lf 6778560549) (lf 6778560549))) (node (node (lf 2080497675) (lf 3416479) (lf 8781587032269226901566) (lf 2080497675)) (node (lf 130303739076749) (lf 6715326495137909162008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1144019870683217974) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 1071972721737187378) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117108257235091) (lf 819741997224189982) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930803) (lf 6715371534432717832222) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544182333624451366932) (lf 122606285029384) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 7986815033) (lf 765686706665242632) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1089541) (lf 3227941) (lf 8781397854696597929998) (lf 1089541)) (node (lf 105014166282383) (lf 12886425763) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019871287689374) (lf 900822191330361384) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 14832804045) (lf 950349691261059092) (lf 14832804045) (lf 14832804045))) (node (node (lf 110511187435657) (lf 3408215) (lf 1098968476816900132) (lf 110511187435657)) (node (lf 22542605918217) (lf 864783497095872528) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 102266796671030) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 1004417077253636134) (lf 7047274567) (lf 7047274567))) (node (node (lf 927828394254614662) (lf 98965710462992) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7449485327) (lf 102266125352984) (lf 7449485327) (lf 7449485327)) (node (lf 8191291231262545068174) (lf 112163072458828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 1062965523690389572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 1144003926154002462) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091735) (lf 1008900885134966814) (lf 105015777091735) (lf 105015777091735)) (node (lf 680007) (lf 1004417075240370184) (lf 680007) (lf 680007)) (node (lf 16846315707) (lf 9002839845076273135624) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 747685509006147604) (lf 11074117765)) (node (lf 123705863905425) (lf 113262785462350) (lf 123705863905425) (lf 123705863905425)) (node (lf 97926681079912863791333380) (lf 7600977385056530694184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305049) (lf 1071972719723921428) (lf 15101305049) (lf 15101305049))) (node (node (lf 13624254603) (lf 3162467) (lf 7674728331454972461094) (lf 13624254603)) (node (lf 57727649128457) (lf 819754097892048912) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772278987) (lf 112163072409676) (lf 15772278987) (lf 15772278987)) (node (lf 7047274537) (lf 950367284923760682) (lf 7047274537) (lf 7047274537))) (node (node (lf 10035389090457605734408) (lf 954852740864573456) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1378131176212152338) (lf 864791194214252568) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 123709085573325) (lf 918844288031883336) (lf 123709085573325) (lf 123709085573325)) (node (lf 8255332403) (lf 630578717843881992) (lf 8255332403) (lf 8255332403))) (node (node (lf 13745439023113) (lf 107214598930486) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 7822239229252087496734) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 1004396184787566604) (lf 1827015) (lf 1827015)) (node (lf 17114783983) (lf 639588116121894924) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 828753601639153702) (lf 13355786375)) (node (lf 1315073083908046852) (lf 1144026468625399884) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1630279) (lf 102266796605494) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 104464342835262) (lf 1892547) (lf 1892547))) (node (node (lf 112711552835723) (lf 3482023) (lf 936853181466918960) (lf 112711552835723)) (node (lf 1044928033423917192) (lf 927843787484020752) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124497688531337228) (lf 1144027567130394702) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449960523) (lf 122607894986800) (lf 7449960523) (lf 7449960523))) (node (node (lf 936836693155217544) (lf 900827138058944536) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 101716973740197) (lf 954868684320047128) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 9371900862525073948744) (lf 123709085524113) (lf 123709085524113)) (node (lf 134706416615604) (lf 936836692550746120) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101715094446217) (lf 12483723331) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 7822320294045380313118) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973286937) (lf 1071972719187050508) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 1071944681640542220) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 747685508603494414) (lf 1335429)) (node (lf 221205) (lf 105565331415094) (lf 221205) (lf 221205)) (node (lf 106115691405495) (lf 105565197238312) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827019) (lf 1004407180038225934) (lf 1827019) (lf 1827019))) (node (node (lf 92918464454791) (lf 3359055) (lf 1044949473497514064) (lf 92918464454791)) (node (lf 88859811120682653817520134) (lf 774706006990241808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 139650863038590) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 950352991003951142) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365067) (lf 3383707) (lf 8781695121958818873412) (lf 87420906365067)) (node (lf 129753983303820) (lf 8264852997332330070040) (lf 129753983303820) (lf 129753983303820)) (node (lf 100948774286038799349235726) (lf 9371846809433940754486) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 1044957721445335096) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 102265184870430) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 7600815249972386922526) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206597) (lf 950352988990685192) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693418338862694456) (lf 8781415865796572561416) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 936826793187737614) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 112163273785420) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575609) (lf 1008908582387449896) (lf 12953575609) (lf 12953575609)) (node (lf 778319) (lf 1004396185324437524) (lf 778319) (lf 778319))) (node (node (lf 7379382255801213173892) (lf 3539287) (lf 8560172045895129923620) (lf 7379382255801213173892)) (node (lf 57727649128487) (lf 7822176171160722800656) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 927841590876684342) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 1062972118746890278) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361898509) (lf 819734300642795536) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449600043) (lf 1008900884732313624) (lf 7449600043) (lf 7449600043)) (node (lf 1712209) (lf 139650863153278) (lf 1712209) (lf 1712209)) (node (lf 1958125) (lf 1062965524495695952) (lf 1958125) (lf 1958125))) (node (node (lf 3691175943) (lf 878301994170105896) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841255) (lf 105565197156382) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 1071979315988381704) (lf 974919) (lf 974919)) (node (lf 1007733) (lf 8707718961494147710984) (lf 1007733) (lf 1007733)))) (node (node (node (lf 13221798021) (lf 3227955) (lf 7674584206371291693076) (lf 13221798021)) (node (lf 1008911880453079192) (lf 116561320345684) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 112713432342661) (lf 8265069178910537269288) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101206689) (lf 122606687879206) (lf 15101206689) (lf 15101206689))) (node (node (lf 11476885643) (lf 3342691) (lf 8781587019075087368230) (lf 11476885643)) (node (lf 101716168335525) (lf 927840488949137424) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 139650863104126) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 1044951123436044330) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 88520417992841) (lf 878288798956634136) (lf 88520417992841) (lf 88520417992841)) (node (lf 100617462112403) (lf 8264961083723387158552) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027448521) (lf 1144024269400817736) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 720654014831771656) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428896601853558792) (lf 12886310979) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405154423445192728) (lf 900822190659272734) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1630359) (lf 950360685840629772) (lf 1630359) (lf 1630359)) (node (lf 2089185) (lf 8781289767206029213708) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 855777398426681386) (lf 11208417415)) (node (lf 99517413531813) (lf 1008922875703066708) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 927841590339813430) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 122609506451536) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835717) (lf 3252619) (lf 1044942872669356080) (lf 112711552835717)) (node (lf 1342130965958639626) (lf 900825488254631952) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 105565600006198) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 116011630624816) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 954870333587488792) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 9371846792941266337816) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 9371900864724097204300) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 738665108900970504) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007049) (lf 13087801524) (lf 119309428007049) (lf 119309428007049)) (node (lf 105015911276715) (lf 9371864810638310735902) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368537) (lf 950340894765252622) (lf 14564368537) (lf 14564368537)) (node (lf 3227913) (lf 747674507178983436) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3359007) (lf 882793497424855054) (lf 1335431)) (node (lf 10551960965571011592206) (lf 927848737836482614) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117047) (lf 837769597523771432) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056403) (lf 1004417075643023374) (lf 2056403) (lf 2056403))) (node (node (lf 110512261111943) (lf 3539279) (lf 747687701318516772) (lf 110512261111943)) (node (lf 819747502366670982) (lf 864777999537651728) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 99135754527527676485877768) (lf 954875282731991116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 950357389050527782) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259883) (lf 837761899868520472) (lf 4228259883) (lf 4228259883)) (node (lf 114912858300559) (lf 9371864823832450269238) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 1071979319209607224) (lf 8523735143) (lf 8523735143))) (node (node (lf 954862087250813074) (lf 105564056305694) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407855654) (lf 98967590518814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8117540287063797563540) (lf 828737103797354504) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 936823494652854280) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 7674674275065304383502) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 123157785895008) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 927847087629516840) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 950360686377500692) (lf 1827023) (lf 1827023))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 855775192826642470) (lf 7379454317793767399556)) (node (lf 31339370061861) (lf 819749699845537808) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 12886425780) (lf 5302231115) (lf 5302231115)) (node (lf 16577847527) (lf 1099000915765919782) (lf 16577847527) (lf 16577847527))) (node (node (lf 26939175837705) (lf 102264245608464) (lf 26939175837705) (lf 26939175837705)) (node (lf 7449403407) (lf 105565197107224) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412361) (lf 954875283671515212) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958097) (lf 1071984269629177960) (lf 1958097) (lf 1958097))) (node (node (lf 12282175639) (lf 105564391104552) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322663) (lf 954862087652933662) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 1004384090159480844) (lf 1777875) (lf 1777875)) (node (lf 2089087) (lf 8560172030501967134728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 9002839851673342902292) (lf 2617319431)) (node (lf 319523) (lf 139651064529022) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 9371954888128416448552) (lf 125908377247941) (lf 125908377247941)) (node (lf 106994141370981130044981282) (lf 10738098224) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140957195) (lf 3309929) (lf 8560118005998136262698) (lf 1140957195)) (node (lf 128105521160359) (lf 837769595913158672) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 1008916279774150728) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 1071972721200316458) (lf 15638241481) (lf 15638241481))) (node (node (lf 114908697043081) (lf 107213927677976) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602810945683) (lf 918836588766134296) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027448465) (lf 1144026468424073292) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 8707502788712033533960) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 123158389948512) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288719529) (lf 1008908581716361246) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288981) (lf 950367282910494732) (lf 6510288981) (lf 6510288981)) (node (lf 17047486656) (lf 747685508469276684) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 13745036271623) (lf 3342663) (lf 127554087092272) (lf 13745036271623)) (node (lf 125906229469349) (lf 1144030866671910996) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893165191) (lf 12886425772) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 134154579869812) (lf 7315726437) (lf 7315726437))) (node (node (lf 918828891648401546) (lf 3449251) (lf 1098992666072973360) (lf 918828891648401546)) (node (lf 129205167022219) (lf 1008911879311720464) (lf 129205167022219) (lf 129205167022219)) (node (lf 130305886822541) (lf 954865387798429750) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 127558314950704) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 756691603313459230) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 7822347312344609701912) (lf 134702591025301) (lf 134702591025301)) (node (lf 1745107) (lf 9371954912317672259668) (lf 1745107) (lf 1745107)) (node (lf 974903) (lf 8560027915313891016712) (lf 974903) (lf 974903))) (node (node (lf 7969822186296669536392) (lf 113262785364046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 138001528610987) (lf 8265096195010743402526) (lf 138001528610987) (lf 138001528610987)) (node (lf 680011) (lf 122606285078542) (lf 680011) (lf 680011)) (node (lf 3408145) (lf 855760899175481356) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 1071944681774759950) (lf 1597579)) (node (lf 86441664369572064459407374) (lf 1144014369366392867) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866527) (lf 7822239234749645635624) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056347) (lf 1071972719321268238) (lf 2056347) (lf 2056347))) (node (node (lf 92919001325701) (lf 3473749) (lf 828752495148138532) (lf 92919001325701)) (node (lf 1035927981061849222) (lf 774711504548462608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1144027566593523790) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074085041038983332) (lf 1004407181648838694) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7600770206283894702214) (lf 711647910458277904) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288653839) (lf 8264898033328603856920) (lf 3288653839) (lf 3288653839)) (node (lf 113813078204559) (lf 8265096208204882935862) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1071979319612260414) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 927848736225869854) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 900814494077878302) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778329) (lf 950363984107126792) (lf 778329) (lf 778329)) (node (lf 8523833451) (lf 7674647250169005228040) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 8707800029585975410702) (lf 10000343173)) (node (lf 106113677910161) (lf 109964049014856) (lf 106113677910161) (lf 106113677910161)) (node (lf 1613893) (lf 7527172394363048755240) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 950373880517230612) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 2885804043) (lf 3473761) (lf 7674674288259443916838) (lf 2885804043)) (node (lf 57728185999397) (lf 927836090902626320) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 116560716267604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 950360687853895722) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035244958226898321416) (lf 105562780491792) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11142328850567259275278) (lf 954862087250280472) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 44535388905489) (lf 1144027567533047886) (lf 44535388905489) (lf 44535388905489)) (node (lf 1908945) (lf 1099008066416705644) (lf 1908945) (lf 1908945))) (node (node (lf 12282224791) (lf 954870334661230632) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 864791194616905758) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777815) (lf 1004392886252634124) (lf 1777815) (lf 1777815)) (node (lf 14093884494345342271550) (lf 8781587002582412951560) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4765048839) (lf 3178809) (lf 936838893184614436) (lf 4765048839)) (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 109963243782216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 101165807853624) (lf 1876163) (lf 1876163))) (node (node (lf 5167489029) (lf 3244397) (lf 936849882931986480) (lf 5167489029)) (node (lf 128104447385737) (lf 8264961079325340647440) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124497688531386436) (lf 1008918478797406284) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1049465172316979368) (lf 116010422517808) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674566190327676371080) (lf 107214464548888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 1144016570135068696) (lf 133603213598867) (lf 133603213598867)) (node (lf 15101206733) (lf 1008922877649223764) (lf 15101206733) (lf 15101206733)) (node (lf 958549) (lf 738678308946083848) (lf 958549) (lf 958549))) (node (node (lf 101715094462601) (lf 100067638272054) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288703129) (lf 927847086958428190) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510288969) (lf 1044951121422778380) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 855771899526365196) (lf 3227907) (lf 3227907)))) (node (node (node (lf 22541666230281) (lf 3457353) (lf 936849888300892216) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 810731505474273296) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 116560716202068) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 122606552743972) (lf 7315693637) (lf 7315693637))) (node (node (lf 17043571204107) (lf 3187075) (lf 8781695115361749106744) (lf 17043571204107)) (node (lf 1053944578863022218) (lf 9371954874934276915216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707800064226900869260) (lf 918839889314283574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 130856849883184) (lf 7315742797) (lf 7315742797))) (node (node (lf 5704458261) (lf 98966649987102) (lf 5704458261) (lf 5704458261)) (node (lf 1098979476296319124) (lf 9371900836136794882072) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1744981) (lf 1004379691844468744) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 7010510420318724866056) (lf 17114783975) (lf 17114783975))) (node (node (lf 253979) (lf 123157382692931) (lf 253979) (lf 253979)) (node (lf 1126004372998013082) (lf 819749701456150568) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 950352989393338382) (lf 614427) (lf 614427)) (node (lf 3522833) (lf 7231952416195958210572) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 1106053) (lf 3490073) (lf 8560172032700990390284) (lf 1106053)) (node (lf 12550627475) (lf 139651064430718) (lf 12550627475) (lf 12550627475)) (node (lf 8523341879) (lf 954857690277511208) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 950360685974847502) (lf 1810635) (lf 1810635))) (node (node (lf 79791760605864921497911300) (lf 3440973) (lf 1044939577892864062) (lf 79791760605864921497911300)) (node (lf 1368103) (lf 8264825971336519286800) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 113262583971918) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304034852) (lf 1044951123033391140) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 2080497671) (lf 3441021) (lf 9002947961154144174142) (lf 2080497671)) (node (lf 95119165653132) (lf 837756402310299672) (lf 95119165653132) (lf 95119165653132)) (node (lf 61028197556295) (lf 7527172402059630149686) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906676941) (lf 1004407182856798264) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 819744752982736926) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 837761900271173662) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308436063486623764) (lf 1004392885984198664) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852597305) (lf 6789167505832317108232) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 872488965) (lf 3260709) (lf 7010528438015769264142) (lf 872488965)) (node (lf 87421577519247) (lf 12886425667) (lf 87421577519247) (lf 87421577519247)) (node (lf 1144019871287656606) (lf 918836589839876136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123160135106764) (lf 950350790772703252) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 110512261177481) (lf 3424599) (lf 7674674287159932289060) (lf 110512261177481)) (node (lf 57727112241189) (lf 7379454313390888255504) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 105565331554358) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 1044951123167608870) (lf 7047274535) (lf 7047274535))) (node (node (lf 1187857) (lf 98966986424336) (lf 1187857) (lf 1187857)) (node (lf 4228210727) (lf 105564660236312) (lf 4228210727) (lf 4228210727)) (node (lf 8781650092566125297806) (lf 113262584086606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 1062972120760156228) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563219) (lf 1144021518340046878) (lf 2080563219) (lf 2080563219)) (node (lf 135802505339063) (lf 1144008873956327454) (lf 135802505339063) (lf 135802505339063)) (node (lf 974931) (lf 1044957718224109576) (lf 974931) (lf 974931)) (node (lf 16846250171) (lf 7231979435594699227144) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 87970862727188) (lf 13221601413)) (node (lf 123708011454617) (lf 116561118134307) (lf 123708011454617) (lf 123708011454617)) (node (lf 97926681115941660810297348) (lf 7822338313941447966760) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961569) (lf 1098994317488193556) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403045515) (lf 3228003) (lf 8560172046994641551398) (lf 10403045515)) (node (lf 57728185999369) (lf 102266662158352) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 113262584037454) (lf 13893197963) (lf 13893197963)) (node (lf 7047258185) (lf 1004410480452206634) (lf 7047258185) (lf 7047258185))) (node (node (lf 79724190736521) (lf 954870333050617872) (lf 79724190736521) (lf 79724190736521)) (node (lf 1378164161762451490) (lf 7527091320773662916632) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 14027448525) (lf 927851487286640712) (lf 14027448525) (lf 14027448525)) (node (lf 111830139851395719213236274) (lf 6789032397843495747592) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 31337759301653) (lf 12483657891) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655849) (lf 8264961087021922041886) (lf 3825655849) (lf 3825655849)) (node (lf 2023647) (lf 116007872364556) (lf 2023647) (lf 2023647)) (node (lf 17114783935) (lf 6789041407241773760524) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 855775199403425830) (lf 10134610055)) (node (lf 1315106069458231330) (lf 954876383787122766) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 5302198343) (lf 105565331488822) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 122608298491966) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3359091) (lf 1044939574134423600) (lf 95117487743109)) (node (lf 1044936279962468488) (lf 954865385248292880) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 114912724082829) (lf 1008922876843917396) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 104459175182384) (lf 16040960235) (lf 16040960235))) (node (node (lf 1204243) (lf 918841536568459288) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 1008911879848591384) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027399313) (lf 9371954905720602493000) (lf 14027399313) (lf 14027399313)) (node (lf 134706416484532) (lf 1044923083607834632) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 101715631349897) (lf 12886376483) (lf 101715631349897) (lf 101715631349897)) (node (lf 833265998702641304) (lf 8265042151815214858270) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 729113) (lf 1071979316256817164) (lf 729113) (lf 729113)) (node (lf 3350935) (lf 1098966279404814348) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 765699907113009166) (lf 1597573)) (node (lf 172045) (lf 107215270101046) (lf 172045) (lf 172045)) (node (lf 106115691405471) (lf 900818892795478056) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056415) (lf 950367283044712462) (lf 2056415) (lf 2056415))) (node (node (lf 110510650499207) (lf 3408207) (lf 1062963872007028816) (lf 110510650499207)) (node (lf 100616656707719) (lf 810734804009205776) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877828) (lf 927851485944463432) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 1004396186532397094) (lf 15638241445) (lf 15638241445))) (node (node (lf 113809185431691) (lf 3408255) (lf 113809185431691) (lf 113809185431691)) (node (lf 1062944631225090188) (lf 9371657641756916432920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465358) (lf 7600977392753112088630) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 1062965522885083192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136283269) (lf 102265521422366) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638441930775) (lf 7822176178857304195102) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510330671253) (lf 1004396184519131144) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872483031964266987576) (lf 828737101985349640) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 1409392645) (lf 3211559) (lf 1062927584633159694) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 113262785413198) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575585) (lf 1144016571208810536) (lf 12953575585) (lf 12953575585)) (node (lf 1040479) (lf 116008409235476) (lf 1040479) (lf 1040479))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 8560226089090658467876) (lf 7379454313395251101828)) (node (lf 31338833174537) (lf 8264898028930557345808) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 954863188640956470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1071972720931880998) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175854089) (lf 819734301515366416) (lf 26939175854089) (lf 26939175854089)) (node (lf 7449436175) (lf 1144008873553674264) (lf 7449436175) (lf 7449436175)) (node (lf 44535523156041) (lf 954873084648259656) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960209) (lf 1098994321514725456) (lf 16040960209) (lf 16040960209))) (node (node (lf 10268893331) (lf 102265857007656) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322675) (lf 900818892124389406) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 1098994316682887176) (lf 581655) (lf 581655)) (node (lf 1007725) (lf 8781505937789120135176) (lf 1007725) (lf 1007725)))) (node (node (node (lf 7231862348606289805445) (lf 3277107) (lf 747678905225494548) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 123158188548192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377215173) (lf 9371873823335123632168) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 93469226459178) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 13624500363) (lf 3506533) (lf 828755793683021866) (lf 13624500363)) (node (lf 92919941079177) (lf 954862086713409552) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162635) (lf 918844287226576968) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257865) (lf 1044957720505810986) (lf 15638257865) (lf 15638257865))) (node (node (lf 114908697059465) (lf 878294296514854936) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945179827) (lf 9371765728147973521432) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858284177) (lf 927853686309896268) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846348531) (lf 639585917098639368) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573011789929414664) (lf 13087801516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 918836589168787486) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023575) (lf 828739303625916428) (lf 2023575) (lf 2023575)) (node (lf 2089153) (lf 720657313635139596) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 101165807632432) (lf 13356032135)) (node (lf 95119098552453) (lf 1008922877850550356) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 954863188104085558) (lf 15503794375) (lf 15503794375)) (node (lf 1597603) (lf 127558315409512) (lf 1597603) (lf 1597603))) (node (node (lf 774698310208405636) (lf 3375481) (lf 1044949469739221040) (lf 774698310208405636)) (node (lf 102815948431499) (lf 918839886764146704) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912724033677) (lf 900822192269885494) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846282987) (lf 122608700391472) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 7822338305145354944536) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 9371954907919625748556) (lf 696403) (lf 696403)) (node (lf 974963) (lf 6789140484234552836104) (lf 974963) (lf 974963))) (node (node (lf 6789122479188201341064) (lf 109963243708488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015911276699) (lf 7822347315643144585246) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 1004384090293698574) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 6789149493632830849036) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3408159) (lf 936836692953399310) (lf 1597575)) (node (lf 10551960982613777399830) (lf 954870335600754742) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 864791195287994408) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 1044957718626762766) (lf 1728667) (lf 1728667))) (node (node (lf 84122371432581) (lf 3375445) (lf 6789149506826970382372) (lf 84122371432581)) (node (lf 1035927981128999074) (lf 7822131135164449013776) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485861384) (lf 1008918478260535372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 1004400584578973734) (lf 16443547845) (lf 16443547845))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 3288686607) (lf 864783497632743448) (lf 3288686607) (lf 3288686607)) (node (lf 131405666967751) (lf 7822347328837284118582) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927759) (lf 1098994319904112696) (lf 7449927759) (lf 7449927759))) (node (node (lf 7822230218758660702340) (lf 107215269904414) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 819749700785061918) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 950360685572194312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040507) (lf 1044909887320358920) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 8560117990604973473806) (lf 4630683653)) (node (lf 88521357598865) (lf 123158390063200) (lf 88521357598865) (lf 88521357598865)) (node (lf 1614019) (lf 954868685393788968) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 950363984912433172) (lf 2089183) (lf 2089183))) (node (node (lf 1138699) (lf 3375457) (lf 936839987327270950) (lf 1138699)) (node (lf 26940786647049) (lf 102266125287440) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996939) (lf 109963646500936) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 116009885630506) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 107214867136528) (lf 44531361882121) (lf 44531361882121)) (node (lf 7449600015) (lf 900818891721736216) (lf 7449600015) (lf 7449600015)) (node (lf 44535523123217) (lf 1144026468021420108) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941737) (lf 1099005866588143720) (lf 1941737) (lf 1941737))) (node (node (lf 10671546515) (lf 107215269986344) (lf 10671546515) (lf 10671546515)) (node (lf 7010591510958326464662) (lf 1008905283181477918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827033) (lf 87970326142988) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902529118) (lf 9002893888271801679880) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 90170691289124) (lf 4764803079)) (node (lf 352291) (lf 918844288233209928) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 100067639132214) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 14161281072) (lf 1892581) (lf 1892581))) (node (node (lf 5167489035) (lf 3342697) (lf 9002866885365735079978) (lf 5167489035)) (node (lf 128104447402121) (lf 864791193677381648) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1144024268595511368) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 1071979318270083114) (lf 15638241449) (lf 15638241449))) (node (node (lf 114909770817677) (lf 98966247333912) (lf 114909770817677) (lf 114909770817677)) (node (lf 102816619585683) (lf 927843788020891672) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 954876383585796174) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 720657313366704136) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 139651064365182) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 1144016570537721886) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973385289) (lf 936825693877698572) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 765699906978791436) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852209159) (lf 3375433) (lf 130852622024752) (lf 40133852209159)) (node (lf 99517413499013) (lf 1144037463741677664) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 109963646435400) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 1004393987374891044) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3473785) (lf 1099005860212703280) (lf 918828891447050372)) (node (lf 837764100167843978) (lf 1144019868133081104) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960629901) (lf 1008908583326974006) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 129749620514864) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677893651) (lf 94568603475998) (lf 1677893651) (lf 1677893651)) (node (lf 134702322458773) (lf 8265069170114444247064) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 122605076635662) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 6272640657369000624136) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161576584) (lf 116561320247380) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855786745484361882) (lf 9371900839435329765406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1007699) (lf 1004392886386851854) (lf 1007699) (lf 1007699)) (node (lf 3440913) (lf 882782497342357516) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1335443) (lf 3522847) (lf 1098966279539032078) (lf 1335443)) (node (lf 88521357615247) (lf 1144014369366499382) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551833759) (lf 8264961092519480180776) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956932425629850) (lf 1071979316391034894) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370117) (lf 3490133) (lf 855774093315014692) (lf 110511187370117)) (node (lf 1384489) (lf 810740301567426576) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 1008922876307046484) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 950367284655325222) (lf 1892455) (lf 1892455))) (node (node (lf 927820697673220230) (lf 878288798419763216) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 7449485351) (lf 9371702677753190219800) (lf 7449485351) (lf 7449485351)) (node (lf 131405532717199) (lf 9371900852629469298742) (lf 131405532717199) (lf 131405532717199)) (node (lf 17114718439) (lf 1099000917376532542) (lf 17114718439) (lf 17114718439))) (node (node (lf 1677910035) (lf 954852741804097566) (lf 1677910035) (lf 1677910035)) (node (lf 105015777091763) (lf 918828892587393054) (lf 105015777091763) (lf 105015777091763)) (node (lf 729159) (lf 1004407179635572744) (lf 729159) (lf 729159)) (node (lf 17114816755) (lf 7010591485112017682440) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11074084997) (lf 3457327) (lf 8781587005880947834894) (lf 11074084997)) (node (lf 123705863954577) (lf 109964250579016) (lf 123705863954577) (lf 123705863954577)) (node (lf 46734412161093) (lf 7600959370658021179432) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457315920) (lf 1044951121959649300) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9597722763) (lf 3490145) (lf 8560118003799113007142) (lf 9597722763)) (node (lf 57727112224777) (lf 954857688666898448) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 123157786034272) (lf 13893214411) (lf 13893214411)) (node (lf 9076870068535266164902) (lf 1004403883382341674) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389073414974177288) (lf 107215269789712) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 1008905282778824728) (lf 3288670225) (lf 3288670225)) (node (lf 53331750395921) (lf 1008922877246570580) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 1099009165123027054) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12282159239) (lf 1008898686447255592) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 7379517371482252951582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728711) (lf 950350790235832332) (lf 1728711) (lf 1728711)) (node (lf 115457101795695841518534718) (lf 9002947931467330224136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 1044925284241702948) (lf 9597689991)) (node (lf 1400995) (lf 927853686511222860) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 116560313548884) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 116010826072120) (lf 1876131) (lf 1876131))) (node (node (lf 9887797105876965343236) (lf 3309933) (lf 1044936275599491120) (lf 9887797105876965343236)) (node (lf 128105521160329) (lf 9371765723749927010320) (lf 128105521160329) (lf 128105521160329)) (node (lf 12248998395249496195084) (lf 1144026467618766924) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449976939) (lf 122607492284464) (lf 7449976939) (lf 7449976939))) (node (node (lf 936828446616682632) (lf 878301993096364056) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929043885775664726162) (lf 900825488791502872) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 1144030866470584404) (lf 123709085556881) (lf 123709085556881)) (node (lf 134706483601589) (lf 87970057420808) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88520954912905) (lf 107214598996022) (lf 88520954912905) (lf 88520954912905)) (node (lf 101716973658265) (lf 954868684722700318) (lf 101716973658265) (lf 101716973658265)) (node (lf 794713) (lf 1044957718492545036) (lf 794713) (lf 794713)) (node (lf 3252619) (lf 882793497290637324) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3539273) (lf 1044936279357980728) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 6715299469142098378768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 123157785968736) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1004403882979688484) (lf 7315693605) (lf 7315693605))) (node (node (lf 2080514063) (lf 3219847) (lf 7674728344649111994430) (lf 2080514063)) (node (lf 95119232770189) (lf 6198817661073102192664) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 927847088569040950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639370194860933196) (lf 134154579509296) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 46730922074117) (lf 98966986539038) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098977826827436180) (lf 9371954879332323426328) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 1004380791356112904) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783927) (lf 7674593206973476683784) (lf 17114783927) (lf 17114783927))) (node (node (lf 221195) (lf 123158390014048) (lf 221195) (lf 221195)) (node (lf 1126002723126591642) (lf 102266125484072) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007643) (lf 1004396184921784334) (lf 1007643) (lf 1007643)) (node (lf 3375385) (lf 7674674273965792755724) (lf 3375385) (lf 3375385)))))))
set_option maxRecDepth 524288 in
private def p44017 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2c12b84b1060a3d2c05d82ed10761f7c42683470f0e1d043b28fbe8963078c7c58f95062a3ea413f882f04da1f642588cb48fb309fc323882d051e0a440f191a11f163e5418b8f53062a3ea4417826d04de09c412d840d13da1f6405f919522b51f660f18f8b1f2a09fc32382d11f723eec33a8257053e3d2c05d82ed10721f6442088d90682036c37f482f8c8e212c8ce882f1f5120b632381e31f163e5412d882ca33b078c7c583151f29212e4258f9503c63e2c18a8fa904fe09d4139864703c63e2c7ca825b06320c5c7de8f530d7201a414e919d096231d28cec40d139e456c8cdc209232b081c011484b9f2a191c0f18f8b04b6316c4258c5907ee1034416484b9f2a078c7c591950c8e20be0f18f8b1f2a096c1d6882d86320c5c7de87db9ea61ae43ebc0690539191e0f1916887231f5c00241e383c63e5412d86471f520e447bf87db0022030c0648f4b02be3d4c0958ab9064a3ef437986b905f2103414e47db87223dfc13f82d103c6096c17d86ed0de61cfa328c06905f6198414e46478c8e3e5406491a48c8f3e5432386f306463ef2323d1c303c709fc7ca82ff04da3d2c0f180c90c8d078e7ca82ff1e9609fc13681e30c8f3d4c0af812b15920c847d484b1885e3d920f1c30104fe0e447bf82d105fe09b4323826f04e2096c6d18da50e7e01a435c86f3224e0a740f1867106b212c2323cf4b1f7610dc7d984fd09b627ca258c66b0f4a008c1d2c20707f5078e03486b9053a449c37983ed07ea0fcc20683b3076a10644f6811b024a19c401181650a421d540b985d10b16078c0cd4391872209fc14382e70e6212c47ca43918c8e0e447ce827f059a3dfc1d2827f059a3dfc7ca825b01924674893439184fe0b347bf864707220e92323cf9504fe0b347bf84b1863e3ef21d2cf95063a3d4a1c8c27f059a3dfc1d283911f520e0c21687c9084e08947b243a5874a09fc16d8fb9059a3dfc3538255053e096c1a3884f068a194432987431eb600047df804906ee0a3434c8285105a0c0417f87d91f7646a47a543a584fe0b347bf8f95233609fc14f82cd1efe0b6c7dc884b0fb620bc12a8f9504b6368c6d291a307060f641ea83a5074e12c48d8831d063e01441fa83f308323d4c7de80c90de6046c09282fb0a3e148417f861f0ba20594323824ca34709fc1668f7f1f2a096c18e831f1ea63ef406486f305f60bfc1368f4b041e468c7ad51c384b60bea8e0c6f50c3d462647688dc91c310dc231c4f508c509fe13f80492311212647e8848901307543f4c7e9101109fe470827ea37f186427f48e184b61a544708280a37b195446c88fd118909fe13f8fbf0f623eea8ddc43708c5238618088e0a37301bc2e851b7899a03c28dac069053146ce47f8842a3633e5412d831f063a461e7de8f530192449a13fc8e104fe0bfc7a5869904b646c41418377230d46c67a58049230d09fe34c825b04fe0a041bb9189808a4622470cf8b1f2a45a418b88e100d23d4a470cf8b1f2a096c8b4831905321ae47de47e78fce23828d7c8fd105946b612d804d0d360a0a418c7df106146ae32a87e7119946a646c86ff099a136c8a88fb2a34710b48d1458b8b1616442e884ab234f10e403585210d6e11e28d2c3211ea5468e7b281e107c91bae37486eb0c3d46867c58f9522d20c541d68fa8852719c401182930ce2008c3c0919f837e0efa8cec3ed23370c6c7d4519984b61a643a6828500160d7a8cbc74d0ec9465618a8fa8a327001c00482990cc20bea8c8c6ed05f5213e0b483448fc31f84427518f886e013434d845ea31b10dc026869b08c1462e1f69126a3133d2c8c3c20f1eb5461647e88388a07004417d44fd8a06181c27e5183898613fa8c0c5f3095d1fc645a87f0a2ff23b4436517d8e9a0d828bdc25b009a1a6c140517991ba20964768824918f1f7c4638654a2ef03248bac6f305f545ce31085e90c9d3e363f98123921a2052090c1210022048a7c4c3c707962d127c2cf851f123e441968f9a9f130c6418a8fae9f0b3e147c683231f113dde8b98f771f0a0c6c7c45173a2e63df418a8f78a2e70c9c1898f90a2e31d343458762a2df032437682fca2db1ae43738728a2d7239443e51699efe3e541898f8aa2cf18cc2f785650c9d459631985750bd217428b1c2ad05423dd28b0c6330a8a12fc292512f8c6a44ba777ceef1dda17428afc6f505f545762e8861f0e9e19c43d08782a2b70ffc8acc7a70f4a19c28abd11f046a45561018022a2a711bc238829c89631a9c14644ab896216e42555151886e164434b8462a29f1bc4377861ea29b17cc0fa514b8be607da8a4c8b9228f241444c51458b0a450e1089141913623d4407513f842218fc89ec80d120a22e289dc4b509bd44e6263852aa26f17bc2a5846d226b1b6c257513387be06340fa51318c6a11b425f85430a4944be2368528a25b11b4319854b0a4944ae25f84f8a2533de47c782b11f2d449e37982fca24b0754891c815121a1ffa890c7b907f32074460891483f31bdc30f41ef83f216f40f743f787f218741fb511f836e080411a511d840a08ba88dc5e707921e322cec56f0b3a161a88cc62b0baa190288bc1ab042d18f629f84de818b178431e40c18182031430f511586660c8c7bc511382de0d7a888c25304d13fa67f4803100563d227f4cfe9004e3dc2887c04301e1) (q (ReplayFast.packedGroup 6 0x1dc4922834b135149d62b7817d24e94a4e947837d25231d7c3b08670a51f063c0c38022a51b18e40de8205046926a620183f7153a26a42058b810c7206f410283fb046a03248af528b8b9a172c1dd528981b60842943c4bf0c3d4a16069813ea48b18ac3cb9244a50707443eb878c8773241447843b7876e173c1dc5233a4661e22890d121042d49f693e8bfea50306d493fc5ed03e549f66008a9d081a2fec93dc3cf086549e6304860b07f549de2b792758eba161a8eac63923a949ce28c8120a4e30d2c20d8fbca3ff03ec8ff526f8836476a936c0a5229549ae8a388f0a4d3025c045802290ab243442a526791e21e32932c1bb017e008a931d1dd11dd496623388a3921a228c2d951a58ef21df43384c078bfe475a602c7570f19300e47a88bb0c812ff6489889391ca224a54ecbfd234a300454e8b8103fa496254ec775047a090411c8a9d18122c4431585df0c8206941e488b9117e22ec90c8905118223d40ba817d110a23e44018c070f1a07542ba875700fe300c2f58f530b32301421e926181b614fc92fc7b109c9496e06d807f1e8d46965fe91a524b62e02929c1fd0c62494a92ec17d03a1496e0fe8c0124b3495c60492130fa2302a909c6310812484a92bc1fd24ab18c42ef92538c8222dc486881524a3101488b524f87ba07ba926c72308da12fc29152478bbe19028d2d2472349492e0d283c9249305f43ae91c2a48f16f4600922717fd49163dc91df0c81469660091a524871f3c6055177a2ee0ff28d2cbfd1802490c6048797234a2434485921ea34b2ffc3ff88ef0c721dd4913840f1f2a06742e18b110bce0f2488d81d10eae4692921c62f0bbe190445b890d10aa242c203862f0eea1ee43ca8bff040a489c207819d03620fec588834307920e5a920c5691f1548fe31c841d223948f60c68596a4770d2c1be52398af2187a91bc0c1004548d62aa8528a46716b424a52318f2e475a8d2c17502fa4694603521f8c5e1ddc90f522f887e422a913c639244d48b631c84132456017c119522b8c72104c8f48f7f2453080401152138f2e484c88b5227881e4472912c5752349488e8e981a11186085c40fc867103d4886311855f0c9d487e20387b8a43b0e5c90dc8f510ad48662f091d303a2485e45d921591ea200a909c3f923ad48462d987ff121a228a907c7230a4547ae8f58814a41b1e843cf8670a41715e43cf8754a41318dc3d1841d0f95481e08a8524a40b15d43128596a40715d42cb52018892164a8ffc0d302b547f60ba81d0a3f715d42c951f9918222fa8fbd12303a147d60dd80b588e21742059c0b3000e02d28f9c63101fe086a8f8c34b07ed47be1a583faa3db1c6c38f8670a3cf18bc8f351eb921a22da8d0c62f234147a631c8413037a08ba8f3c641116e24348d0c815121646828f2c203021a08b28e1c5db0ade470a42dc86710b5478e0ba8378a38b471444c51e18f2e44648eb91df916e4776486890aa3b70d2c1dd51d9825208428ebc62f0eee10243dc51d5883206f488e51d38bc219028e8c46d095d473e4828902a39b036c03f8f42a39722648e4c90510f1226e47a889aa38f15bc2ea8587229244628e2c905121d470e2c381d1236722644828800a343085c2d887b8a30f06d40f9481d918220728b9c403042d45a6482880ca25b22fc46088f89f7b06d43bf83ba9f772054486880a9f2b06c488e44c98992187a7c5c63322e53dfe101822e84d300e41344f538c4a11242ca482d898e44b23edc0c322e91f6635e86bb0ba112c612e86bd09611f5e47c88c1100d118e41684630fb209840f187db1f520eb4420882f1efe0bf47a98f8b065e3ef435c87d7052d3dfe03487c705d20a523edcf950fb60c547c54839a366208a3edc4631f2a09841918321230d118e3ec81e31f2a09842318fa906360c8c1908f7f1f7a3d4c35c91b50faf1cc417447c78d661f5a231cf9507da3e2c23183191f79118e3ec8fa103c63dcc7ca8f8b056a118c41088fd10721f1c371872d1f751f1e0f18f731f16098412982ed017a45a48d087da81f3033430f40f581ea002407c45038d721bcc281829c875f1abc3a883af0f8e1e0a7dfc6970ec9118e0f18f7304a6099c3ef82650cfe3efc2318fbaa363046c8d4c0670ba1217e41188ff10bd46963108596a347032417d519d800e046a437c26106d21d341af44f7916a21ba275c4eb09ee187a8cac46f095d462e1538f7ea2a3010c0c84f5b89d2187a6d2c6af0ce1368e2388022909710d42c084468fb33e5441687d907420984425829d0d723ef418c8f8b07da0c8c7d4484b80d23d4c18b8f8b07da0c847d447d9905a0e843ec8f94908309843308667053a004c1b1482f84c220ba3ecc2610fb220be0088019053a198c1b147d984c220bc14e801300d20d8c7a98667062e1f62417c6610d720bf47de83191f1520b67ca82611efe0c748b4831f06363d4c7de8fa90192462a231c69103c63dcc0128039006a00c47d98f5b1e9610dc2c884628fbf094c34182668fb30bf47c546478bd617422c5c7030ce112c6037829a84ff012c8a841e383c620b43238f8b1f2a0c547d483b507660c5c7a983191f7a09fc417826d04e20b447dc82cd1f42368c6d284b10dc63eec1828f4b0f0e083c7df8f5b0b161daa258c1e3105a46847ce838304fe20bc13682710c8e0b447dc82cd1f42) (ReplayFast.packedGroup 6 0x41341058600a60318ac0ba8187031e48640ce823525ff04340888022a5fb203420e8641164e18ac8e988b9120a226493a8c890aea26a445f88c111f222ec47a8803102a320c31b89cb0eda1dd48fa920918ce1c7c0de829918b60d2c1e052d1a5a231d27a9cf5319094b463208b270c56474c45c8905113249d464489a9117e230447c88bb11ea200c40a8c830bce0f2c40692bb25fe48640ea817525a201f42b38ab8a5a315d44d48b27102a320c7a98c850bce0f2c968878d0eae316c97e8596a5ff06740d0923f17354bf64d48b27079618dc303920f190e14c483e83e908364bde1a59278a5a31b042f389a9079616c40ea8073058a0afc255917b20ad4aee3d1862b23a622e4482889924ea32242ba88bf118223e445d88f51006205464185e7079618dc4e589cf0f224b243c9876d0b62319c3ab92190836316c0ba87cb0696166438d871f2416113c33852758bce49d240ac5e70796020c36592ba8c8320344d488150ba617c42f98c8b19061b2c3158c750c8222fc46088f925924b4240ac81525c71f344065271836248fa40ac815191549863158640902b26a44068c7524e22052601d12918cd20562ef862b0c8222e44828885116e243440a8c03191215d497b92e30eae316c0c69129240a16646338c85087a4bf49308ab8a5fb08dc97dcb9b25f307f492852e38bbe18ac32088bf118223e4971878ca5ef177c3158641117e230447c88b9120a22146018c890aea4b8c3c687910eae1b043658c5b190606349028599190a10f49788ab9253a14fc06d854d25eb44ec64352f18ace02940f885cd095d4b8e3ba92d198ce44a462d4c038bbe18ac3ae8641117e230447c8c5b18ea44a46338903878e1dd43c6480d93523234317877118062c9c1e585e7252a322440685e90bd6322c64192d123a520366468c030faa31d43b88b2713520f2c94a8c890c4218cc2ba85e725c64bc455c824900fa08149798c8312061e343ab85930b2e480421e8175190a073406d8801120a2034442890b842217f43d884e2920715d43cb862f11de23c447988f9121a241447a88c1115e242c48187f7100e1ee40ea81cd080606742d48175046a165c7a980fb0eae32143d980db041a04fc2678600a5e715d42f383cb0d964bac3c885af11ee23e447288c110fa201c24981cd087a05d42ca52f193521dc41e5929519124b8c3cb823f173607f40d092ef88164482975c5e70796020c36581d50fae1e42971cf8b0ad215742b1873d1572321407a8c8301b61b2c7f14c03991a1dc431789a925c6174c2f885ed0be6322c6448c830eba1b2c6018788a5c732349708c8b25c631d2974c6230a8a13e2971c9a925c60f0c1e38c5b18ce0d2c97585750c42063497452eb93524b8c1e38c6725ce2e6c0fe81b518b60d2c1e187710f2e32242ec875d25d61924326890188162402976c61b0df1468634b8762920315bc3cb862f0f724684487890d120a225c48088b10b061ecc300843d09a21bec25984f919094bae2ec856f03fa18cc3b881f302ea161c44c8897120a243447891a10f12100c36592791906158c32752e784764752971c63325c632242ba862125ce178c64185630c9e08ec5cd81fd2426319c62d818d07a60d2c974c59522f60de2973c6210aea1dc43cb862f18b606342cb85950eae45ec3c688ef121a242c3dc84031f2a2e6c0fe921318ce4b961e9834b06f13e56319823b1f294b8e3b887970c5e15bc2ec875d0f1a23bc478890d120a22bc44c89030b0e160c3d9820d087a1bec30084b309a23214311855d09f14b8631d87d4a5bf0f4c0c69280a5bb18c40d08216a5b705d4901487b82ea07ca433c8f510f5204e4338812a5b3083c09e52bba576075296bc1b1046e02940f852d58f2223bc969c90d0c5e242c3dc52d18d964b3a426c8ed10994b3e8968790a59b48540e651e7a3ce168c2d09120a53b4a7455c52cb84024552903c63908da153c90352c9878e4b1e3ba8790a58b034c27052c3911a21da960c141058204fa95fc0e9004516162b785849807300c47952bd82fa470a95dc5b10f21215e40c88f510ae302295cc46709294ade44687f2a56b036c7f947e3800a22d43f15129883644a2959c1fd244718c491152b1841245d612f9174a55f1a2433852ad834207428b9c63122e54aae05292a98ace058a8b9c76d0b6245cc1dd52a781a6057a952c07d03a94a8e55a80db18d54a861a5837aa22f18c42049116a53f15bc0ba8586a53b321407a80db0a7e3f82926c52d0a7214fc643924d190949c61e183c718b649c463352518c624942907c46d241d4a6e2f980a502ca058c05f80f7008e010c25492998b9a07c294bc0db1fd9227e460889e8ffb219c3fe488d921a22328c8c25f2321075e20c91ee839b075c2d181cca4fb101c60452018aea480292ec5751ea548f636585e30102119c29b8494a2ef069490c512986962e0254ec77f153a48227dec5db24b9302e85c82c722513026144839a980315348974bff922620fe472883e97f706941cc82b303a92e061e98fbc962315d491e43b98772240a4d4c9a918161f346044a9d8f46106c1029177251926a65ff8c0924fa30041208b8103fa091c58881a10ee22a743cb8bfb069626a4890c62f22414a0e2f39282a52b179c2b7817d0eba161c921d26b0f193026600924317fe2a746048bfb0bbe))) (q (ReplayFast.packedGroup 6 0x1f52343cb270d0e4c9e11f8b9b03fa4c8e0d093018f9a3234795c7710e271e5c977468798b62c9c645824d0c724c8c64480dd1396273c34381c5034a319c63a83d1040a106498090528d0f03740398b2726463224645930f116e22ec90a91f90c5609342f3829f03a205d40bd8177264a320c03b868702921c4c790cc670e2f4a3463a471381a64c3c45d88b11172221445b862b0bce1dd488d87910916121445185f51e42137c3d88c8509ea3caa343c88d139a27240af80fb022a321c23385110e261c5c28684b30bea12d425d88a3190a1f8c3b7862509f613fc41488ab087a1bec132875b0d8e1a1a992c8b9110a22dc44685eb0db64c0c92e84af0956321c6428465087a12d428684df254f03ec953532382fa49d43ae9147238622e40d0930f173608fc645522b8ace1554641922b190d4c863ae911aa63f2c9c98dc5e7242a4c6a98ec5ad091d4c6e45d863ea633048c45b863ea62f12d428553158d820ba2982c34b076d4bf664692f18806491293ec04b08bd491e25f8524a46b0e4442e522d84ea09cc8dd522b88ce042c47a521988da129a907d2170d8947d61e292fca327189427e890d23f5458e3ab87b2a2af02c48a2c03d0082165289fc1bf226701942e84bfb8eae05d42cc490d8eae241637d87b291ff06e401148fd878a2fea47ac62d260923362f688cc91e706f491548ed837a48b2475c62b243123a631c915691cf15bc8a248e58c5644fa471c5f325e1236e3bb927c91af153490748cf8c6a48d2134c68504d1232e3159246919318e48fa465184be1942281c25f0a05213e155916284b3096442748c584be464a460c5ed226508663188218868f09641a3434984b20d221a2c25906890bb612b82ec888b10d42224447886a111a221c435088516262b7858884cf094c133426b84a609aa286c62d0a19161e2b785868b0715bc2c146438c56190a3dcc62f0f710876318821c842b18c410a421b8c62086a3ddc62f0f751ede31787b68f7f18bc3df45138c5a144a288c62d0a21142e316850a8a1f18b4287426584a6099243ac8c110e91fee46087fa8fbb23b43ee47ed91da1fb2435c8ff10d5208e47f8822916b23fc46d488991ca22223fcc8e50ff120de47288368e8f23d43a3488191ea220241ac8f5106922c647a88f2915f241445748a7920a229a442c905110922a648688b090cb2434454483d921a20f23f2c8650fc922ce43288d690e3219443844bd916a12f23f7c8b50fdd21864718860915b23f4456446b91fa11aa1c8c8fd07211d1e47587469163239c3a348af91d21d1a343c8cf0d0d19564648654915b231432a48ab91961952300c8b30c0122a64578600914f22c430045b3915216ca452c8ad0b65220645385b290eb22ac2d94873914a16ca25ec881097911ae439846a8fcb21d423540058fca00123eec7dd00094c4e353828d84aa0a32988c1ab042f18c410b530f8bc218fe315863ea40317ac3129200a61b06c411747bd8c5e1ef288dc775223548863199220a5af17cc96b4f7f8c723dfa3e3c25d0f8d468e12f91a2a36b09748da47db84be1f6a8b7c25f22dd45f6130917ca3330db48cc515384ba454a8afc25f22bd44e631a9138a24f097c893428584b60a12141c25b0505116e21b845a88c310dc23047558af21d520b9c57b02e50a0612d828084fb096c13e429b84ba0a6a14ec25d05390bde12f82f68c9f18cc327429984ba0a6214bc25d052d0a5612e82948b3715d42cd45958aea16522ccc5750b31132e21d84ca88bb10dc22e445f886e117a292c6350a4911e621c847885fb097c17e42f984be0be217dc25f05f5149e31a85268a4718d429145298c6a14a2295c6350a551f2e31b87ca9ee7078c7b94f9d88c63e721b0c26106c10d8e130836286bf09841af511384c2444a119c639046508b631c822ca23b18e488e422f8c7208ba118c639046121f62f7887ca51b1064946520b8ef2482a88fc639223d4c2e0d781f0a613102c64642358c7208d2926c63724994c1e23785d0a60b08542fe850ca60711b42a784aea5fb0694062c5e10c56075490b80c4a5eb12fc27f48099012230a979c8bf00454b8e931878ca5a300ec05552bb8a5a15642a692f5190947962ad84a8a3a706941cd51c9851242f22c9c6cb0b25462635786dca2ef18d423685d0a09b101c9224f53917e2e6a741c797191923360f981f7030a49a245fc63923c9227e20c81bd077522662c08efe90fb18cc31185570c9d21b631583c522ed20368c4886c900f07f49094803913e24222cbc467227612448e4888481bb26a43208b2701ba165c64485e90bd6322c64187ab8c56474c45f88bb118223d447c88031029165e93a8899120a22e42cb8c830bde322c362c62b23a5165e1e580830d96165a2c9c5750106179c1e592f30b6216b40ea8805100e2394460887d11f2124c3c9843d0eae164a06ed2e301b9165e2f3817d24ea082c44c85b1120a20040e9420b8bce1d7493a926b0f1d03763208c8b25a209441268c7513521904593862b23a622fc46088f9117623d440188151906159c45c8905113249d46448575110a22dc48688af0bce0f2c40686371392272c4e689cf2576107410286c50d924bf43c687570eb2316c98085970b32181c21e917b240e321c7a9862b096a14c426f84dd01ba1eac37e8655119a2194415826b1d06) (q (ReplayFast.packedGroup 6 0x2fc07b48ff837e23fa9a6d12300f614b459393231f16488464485d30f9a32343ae92750ee21e5c44b914711364774478890726971edc3c487b30e221b049a0c6fb0e7d4ce648a9333903a086a991d123047e2e6c89181fd26462c9a8a1c17d228649d2891c07b0a5a03746459123190a14ec2988c83190e029c36d9303095617ac999816502c6011c08991bb0cae1a6c17282e9053a0f4462d533380f6322c8918c850a76320c29680dd014e1b6c2558531190e09349038115098e057c02380f6a247322c03d852d164e4ccc6418535190e4ce49a0807322454a4620592b2a24712fc2f089cb139e448c930817502fa22dc6448c5b02464d2429285270b7211cc38e929124094d2607d811517364d1e0d081fd04294d062f0816301f604545cd81a1263d4ce603d8c8b2666320c29a8c87097e2c9c2f0852d049a045429285270b9a1c443918c8d0ee2498445b91dd0f7a100c11a820518e94cce06e8c8b00f614b459380a70db612ac21e84491912178488c88b9228e4cae0be8584a64f1d7488c9149a292160a98fd26103fa4c2645b81230429448e2f0930901f604545cd81a103fa073c89182149f773eec10a53098a4e1c443918c8d0f2e498445b88bb23ba48543db85b1039d499e8a388b924c148ae5fe850aa3ff222444e46878a222ff43dd41558b0a451c45c863e80f701ec2b48687164e055483fc1a5034241ee6339347173511a623487ca82ab05545938c8b261e1a1c0e2505da3fe08520e2cb270bc222ec90a81d118b60f2463383c301ba4cdc6448c7523aa2e6c99593092565055603d868701ba2c9c4e589cf038a01cc0468099014e053c0aa905d1916178498788bb10ce320c90a88b70c5607542aa8c8708ce12543c288a3041e36da0e2c68701ba2c9c62d907b038e07140d293391ec141ee5938c5b02ee05ec343922b20fe2e6c83d8f61079231d48ea8c66a0f72c9c03d817b02ee316c915856120f548ae6458b2700f64c3c45d9215116222e444288b70bc218ac06e83c307a207549998c66a45306dc011507f964e322c03d930f116e2234091922aa0f701ec34380dd164e072c2b3873d190641fc174848b231e41ea846c77120d31e5c3dc505d833a06845cd88bf245208b2824c2330ed708b4102842288d31c44288407b8d0e11a47c58c89263e1dac1e1812701ba2c9c82483c918ce01ec7b28099014e064c64181b902de41741de85bb2442499a82ec29f05ae0b3c839908d20ba1b1c41c826680f7037434384691f16322498f904900e601ec3118c850eba424413f908b087e4c9a03dcb270d0e11a48b38c8300f6037434384691f16322498f904918b60a7c3ae909106ee41741328823108641a2234c469164e322c2f0876b0d0e0f24633930f116e22ec0919215268e2e6c0d0934100e6073a9a3d1d518e911a65938c8b0bc218ac3b5868701ba072c0e38f65014e320c1e4930f02f622dc234884520d3049c14f834120e511a6734829f104a20c4132905d05ba0b3c84690690f0a4c4c23488a2a68b0d340b953438d2e117a9a0c1fd11ca085406980fb02b94c6e9358582a0fb12fc291476ba6821a1c98d8f8b20fa4124644875d21220dd43b3c76b0cb61d9a933cc8508ba48ba8e1c5db0eba161c8e191470b62499a9a0c68726363e2c644931f82fa2c9a98dcc8b26824c7c593931b03994d0698f868701ba049c14f907d1eca0b7c16c80a7211a41748398c830d8e00d499fd111107320e41a05325896a143298fc68719164c9498f8b9b00e62c9c2f0930f116e22ec446921503a205940b185af01a603ec08a88e5190e4cee2fe850ca63f2c9c2f081a1263e0742992d33b191201cc5938c8b0bc21a1c06e8175038a41f499f8b9b1cd2322c315863f116e2234992907302c6320c07d8115190e119c45185110eea0c8c18f8c67210a0e8c834533f8d0e2c9c0e2807319164c3c0fe88b70246058c99ec0fb04294cee6458687164e05f459385e101ba41f431f88bb242a07440d28c5b26730f4463353378eba18fc8a48586a66b06dc0b949c9a396124238bc6b905391a1e343864d164e1c5c99a868702ae05640a881270ad2037414f8b27139a2724645930f018a22ec0d2819f0346485463381cd02f6316c1e88f8f1e8e3d4405c87e3108e0d0299ac6870c9a2c9c99a87178792319c34381510e2e093299ac6870c9a2c9c126868702a24cd40d28f20a66b2c9c645930f1176485445888b9110a22dc315824d0d0e05442f381d102f605dc7909333911a179c4e689c90eea446c3c8875b0eb2159c6418077090a122c36188a30aaa15842fa8c87190a137c26e850b01ae1b7c998c7e311554cbe1a68022a6531214451532799061b6c2554687964e4c9c34351b38bce05f493a8fa1a366073a343cb271f420f2463383c30d0e03744e589cf049a06f43ea841f0efe467c1dd84632603053404c88e89f431a1c59385e71f4208fc5cd81fd034207543ff8123042e1f349844fa18d0e2c9c06e89cb139e322c12680c5033a06946338c5b07a23e840a6808d01321f5420f88e88d0f2c9c34381c9265208fc5cd81fd2601467e147919ea65b030c07b531da63a1e22995c77f03fa272c4e788b70246085c2018c7506961e8c1db83f707f61f2c148828f04121bcc9495329964e1a1c62d83c918ce0f0c12681bd18ea10641a583bb0efe) (ReplayFast.packedGroup 6 0x37443f8c891f1617a4310852d0ac615742a88c83190a03d4643873d00fe179406d85971e8610f48a28c5b23f61654056837506ee3f8e03182e290ff2c9c03d8ab9038e21fc641807f20fe46ca43fc1c50ac61f3443f8c8c838b2c9c64585e100f62ae483d930f117648540e28c8300fe4d3c63388b7024631d4593807b1572071c8ea9394838b322c593807b1572178483d930f11861ff445c88852722071c06e829f08f61b6c0e28c85253a03d406d854d25763f8c64386790e6a3f9435086cd11a621ac223810300f204fa6d0c0db1b4107165938c8b261e22ec45893911912071c2f592010eae49740ba8c75038a446c0d0938718cd4e565cd81a126df07f49b74fbd834a0f247de5393883e08ba9c8cb2702fa322c2f0907b266d4e3e2249218a71b490c2c3538b808e117a401c8030f65493631781a50eee21d448a87b6a0f714b40e3807b1572150429f853919063214643924d08da12fc64685230f2e1c4493088b723ba1edc3dd8777081641ea9c4c50b17fa1eda9c3d1d517354e162d880c4a70715349aa4fa19f42161a9aec8670921484607f813e9b9706941e48775269e372c90844978bca1d5c2cd843d092e4d74248537f808202b29bec77f083e1f2a9afc0730959211e3f18846838f071c326935ea6df03fc10a536d912e22848ee88130f6e17fc108534b80be02b29a0c0ad265f004c0c840b580ce02d294fc79723ad464e3ab929e9fa31e5c3db4f4b8b621e32790c041007613f26ebc4f9008e11826d0d169110a08442fe84de980f1b648dd490b898219c244dc88d23ba226a483c77b069e1d5244dc50b10f317ec3db48018142114425445b3824647746039116838f4d7c324935f00f6092443c8c8501ea1f3464687971572036c59381c7190601fc29e93831e9632243259145015a017c79085e726de4b6c99c41c7990a1f3464687710c5e01ec55c863301ba272c4e785ef0db621fc64485751002319c0de81c70a66321c2369177094e1dec3c0844f0a13222c33841c7990a01ec55c80db0c5e2c9c2f3877101ba1b6c62d880118ce0f442d981bd0f2e3d2c6eb90091ffe1e1c80587610ebe14240e38fd104fe0dbc253934b251514262ba80dd0db618bc03d8ab9164e14242ca84a702ea119490881ce8a13272c4e7843d093217443c086710a12321c445c4c50e3a148a284c62f2276220c44591dd11461ff43db8509027d16ce03d8ab9164e01cc25785b308da072464385331ffd200659385e700f62ae406d81a50b6601cc99c934f0eae200490191fb22d222140ba843d121516ce25784ab08ca11b421e8c870a66375c89d88890b6521fe06e86db164e1dc43cb875d24ea225c44d91dd120e1edc3d98711268121e6311863300f62ae4593937d190601fc3e68c8d270632242f48b2718b6320c03d8ab900fe4e0c64487710f2e037443c8537190e12fc43f8c6707a236848c98457031e16528c9c4bf0f2e272c4e79193121e473c3d98c750df64a3427f811701dd464e3db87b90e22100c291852700d64a2c08b932e9b43316c3b887970bce1d5c90191fb02ea10f48c981cf039a16bc3c384931b4221da8c9c7970ffe36868ee87b70f721c442018c750a460d2c945487f8ee2179c9b6934e90f32c9c62d8c8300f62ae403f93831912179c06e89cb139e21fc6d09339033a16bc6338879092210f42ca91fb23264d2e20c8c74a3270f441b783bb076e1e04147937e90f31dc43cb887710f245ac8ee91cf11ee4d2a6d0cb270bce01ec55c8c8300fe4e0c644887f2672319c3b8879718b636842ca91fb02ea063c1b781cf0ffe20048ee91cf0f72464c2018c7501de030c1fb4da1837a15d43cb862f164e01ec55c8c8300fe272c4e7843d08aa115c9c281cf02ea480c3af8da108ca119c2e88c870f0212fc291871d0ce13686593807b1572320c03f849110ee228c6d080ad18ea017c946487f8ee21e5c593807b157201fc2f38757240647ec0ba843d270a4d3c0e681cf18ce1e1c2d7849510ee21fc8ee87fd0f6e1ee463a928d01f60c8c0a153858ffe20148ee916b0f6e1244388846508ce41f464353838ee21e5c0be927526de225c62d8c6723ba1ee42018c75270308141a5928d07f60fdc3d391a2a6fb2c9c31184cd01ba0a7c4e589cf08f617bc36d87cd191a4df4644925d24021124253847108de316c9bfc7610ebe4a3c33884c30e0213e29bec7710f2e179c3ae9275112e451c44d91dd11e2241c3db937b8f121ecc45ac6a10dbe19d436686ff116a234a9bcc6c10e7d4dde3cb87710f6d4dd623e878890e715bc25784ab08ca10f443991470b051f5e9a787d7258d4dce1028234a6e300f4056536f8bca06943bb81cf26db1ffc8ee936b880e1ee29b4c01903214d9e01d84faa6cb198c3b151cba396160a9a2c1b926894d8e0649174a6c3206444888f4a6734d3c3eb911aa3af102499c91d6a6bf01ec128535d8b5e1e1c0ea535b8b5e12429acc7710f714d5e38c87bca5b71d5c96d451fa29e147c26552c787924b1a9aac46d0a494d4e21f9326a6a3130c27d534f834a0f240ea534d8ee249129a4c4670a194c8e0f182e8a247010422e4f538982187a03dd34d190a01ec06e852d26462c9c8918f8b19124d3c641852f190e49d444b81232692058c0b08073013246cc07b819d03423d4a9a7c0a70db605940b184ab008e)))) (q (q (ReplayFast.packedGroup 6 0x46ac03a8004a703104c9c053f3a70e3282958c34b0f46321c3bf83f725621f2a9f8c17d27da31c49f7c3c923854fb636288b927d7451c93a53e9881632829f3c40b23cd4f9638885510a454f8e40c9215039d4a961e592a4a7c31d5c458911aa7bf16cc45b53dd90aa1ffa9edc5470a4d4f6602091baa7af10ec30f53d58d321d8a9e9c10b04294f4623e878ea79f44b488c53cd881249129e5c7230a454f262dc8522a78f47ac88c53bd87f21ef29ddc75d26714ed607f8142a70f1ddc826521f8f2e487a8fac6ad0d1619c28f9c40523e5476e37b80cf05f5445e2de85bb081a476a36cc7710f191b4e36986d90ce13a0e3488c8d8dce19c2644cc5b1351321e1a58c858f460fea0e2c101038a143a641c5fd09c1319e080821498b722ec90a88b710aa06940e881d502ea01cc1be82e7180f0d0c14383989737001c14d4ab995722cac2f08c9e9573176c2ea8b2c939701f48fa472790e220aa392c7270e4a19c2320c69308bd03f61018117045903760fe911680f701ec06e93bd01f90e260fe821681fb316c63380dd0712188403d85f10b2a480c34b80fd0c820f7c0f791450152117a2cbc4790ba103766338c8501fa01ec6038b9b0362323462d80dd00f606c464483890be20f7c4e581f7117e080c03980a9157208b464180db0a7a045c2eb843f0b2e321a646c0dd00f60e242f8938703e5301e62d8c8918ce4ed406e8175071201ec0c483df2776321c6038c830bae321421f8585112e477403d83df03fa0e2474185fb0f9a32343b8840b0f71301e2f8854b015211b42548c07095d4eee0fe8c85096a1764741c6310ade0e249dd8c83087e161444b88650f9a3a0a9ddc0fd00f60e242f880a92296173463a53b5a76a316a8ffd13b23fe160a9dacc6701fa4ed29dcc58324d749ac3c453b5990a322403d80dd07be07bc05180a9013a2ae407a8c8308ba036c7a1c43f1fbd319e07e807b071217c44e7c6230aba193a4e6c8b110ce22043c88495033a0f0c9da49cb80f60e242f889cb139e060c0c4802301ba0244480c3df03ed218e7a18214897b03fc10c40fd80f60e2411d8b9b03fa17c448086210f9a1904646921318ce06d41ec93b92776165490181f50d2e451422f84cd00f60e24320823b173607f43e68c8d2426319c1ec85f1036a4eec0fa80731202188490187570b2a10f49dc8c830bc61e5c14f87710c62091455c81c3139a102c89087b90b5216bc4878911122a473c45388b110ce20743d986e10f1a124410c83cd0a6e03f425e8862a77724049de807aa77301ec05493b89917198c3b24c758db6158c25749018712192403d8389191208ec5cd81fd0bb21d7432687cd191a1dc4480487f880644721c4cc7500f60e242f68c8b01ba4f1c64185dd2776498445b812310fe4ef40f9513da27a49829e3c0dd18ea01ec1c480a927764ef40f753c591f24f0e8fc9260a7831d2c3b253bf8d1a0ba295dc0bf01dd31d61c48c8b00f64aec64185dd24c222dc091887f18ea4ef60c68c5a90ff21fc03d53978f461f2a63ac0dd2576320c64585dd24c222ec9dd88c30ffa219c45b91dd00f60e242f681f500e6028c04e80911572093c2a0863918ea08149cb80fb027e036c6428625277a11542ca53979396273c9cb53bd9916177403d83890bda15d44e589cf0c4a165421e849108ca119c2e88c870a8e12fc291861f0d6a45629ddd38700f54aee06e807b07121b6c05492bb2773230462d53b78b9612ba9dac07303ed4ece2368522a76302440d981f0a75f17ec270531d9162219c98e53ad896a21929d5c04708b94ea62e781f2a74f186c27f53a58d2e11829d0c467262d05562ea853b087e0552991c1130045499e9338586a5fb118434984fe87130e246458c89223222e48a38c8902ea175493b529d80d20a72601c6cb25910e2694e8c83191632241c4854126462ae21c4c389253a320c6458c890baa01ec31f88bb11621d749d281ef27422ae49d38b9b0362316c63a911d24e2300c97e53a780f6175431f88bb11621d749d281ef00e622e48a3858711861ff41079210a7434e8403d53a382061432895c54722550e26645929d19064e8c55c85411912446446187fd1176219c45888b723ba175403d89cb139e1d7499b923313520e2403981d9012202749d38c75041e04fc07d9397a72e23a21c4cc8b1912175494e8c83223222ec45893a3157215043ae93a5264e22dc2b7862b00f64e9c0d881f50b76316c63a8c030f121e3423e848b11461f5403d91292412319c39a83891f394e9e645929d2746093a919c0810d9648ca9d2c07b07861e4c3c686cb0eea26a41ec8c66a7473224641932381ba01ec0519119117622c42ea8c5b07be1d749a99327190a31d42b08c030f12121c9914c0380f61dc43ba8c0319194c8e360848b26454e8605180dca73f028c0f7539d814607da9cdc3590ea94e662dc85cd03e94e5e201928d083a319c64693958eee41a29c8c19d04294e1e1ef8c5aa53b0374645929d19114c3e36d856709560ba402592fb8d3646ea95dc5f30b9a06c42578567049d4a7636d807b015217cc2ea875d264e446421e88b9095a451c2e6858702ea316c1ef914ca0ff0de48b88380a0f7224c45e4fe5836207da7a1c5af0a192c9e298931690ff06d40d892fb18cd071e3608788838b17f410a407b838a2c9c03d8ab9038e) (q (ReplayFast.packedGroup 6 0x120e1ea83db196227fc4fd8891085a120c2028bb7047a22aa241c42d090622441ed83e1167e0f5465881a50eea179c4fe89ff13f60f0c14f8741115641c47318e65176e23441cd906710b20b3416a82d3103a21d482c90871ec6086c02d802b0cf64444352848502161f9441548d1863e0c7484490130436146440d8ce311264bfc25a88d08e8306941e1823d02ae05445db81fd23ee4c44774881924360e6c18e904c890710b4218889107aa0f6c65889ff13f622ac5db84051cb20f6c1f08b3f07aa32c40d287750bce0f0c24181d10ffe048c42a821b063a0e6a241c3c307b60f8459f83d51962179c3ba8e59086205fc7328e63210a049c0d289ff13f60a7c0fe817702f64c4440c9215243622040ea839b072e119402b848300e60c7c1898cd5010e422483685eb095e1fac37986d310921d041a44ee78bd612ba72cc3db07c22cfc2f383d519620f0c7738e59047a2edc20281fd23ee10ac774c20f1fe939660b28e5920e53b9e44883d507b632c44ff89fb1dce100c2028bb7197e08f4a1f922724ca21aa773c3db07c22cfc1ea8cb10eea179c1e1829f085a3b9a72cce551cb206943ba85e700e60b7c053934f20ea33543ff848111453b9e09381a513fa27e477390e520e23ba411e815302922edc7c8902b03fa041c08291f7262205ec0bb8819072222043f58483010d41361078fc8912310c404c83db07c22cfc1ea8cb102fe41344484c05863a41aa448c009000e056c0b288910aaa0492448c15b01f605940d287750bce0f0c08a8ce325fe12d44688891116248540e8817522aa17ac2288c050b314bfe2b08cdca2ab33540d287750bce14b42aa8ce30c5a119c25a904d02b603ec2868891110217dc8aa922b8f9e33aa8aac40711a541360738c6098bf010c023859491a71c6423384b524561efa468c52d0a1a119c2b38cd49157511497f886ba88a08cc11881bb22a91e6604c808d00450a16022828482ff1f4c1ed817f0786517467383d519621dce3ae92bc8dfb02fc08f417f87b605fca2e83d5195e13763ba85e109b915ce3d884e089bb1f3c8268ce880ef14ec2f0862b018a0744014848500ee122c45185f50ae6137c26e86fd18be22aa0bfd45d0bc20f6c1ea83c3053e446445c88bb228e473c458875d26421e342c185870f2627644ee85b10ede1dcc0bf8799090e122c06247998cf21b3446888d3115a21ac3cc84450dfa1ecaa31c0a702c55186888945f8d9a22cc415545d87b61f4c1f083d507862cfc59e8b310f1e1dd43ae93cf0f19516e30c84f8a8b3103c10283faa8af0814118545582464be2a29c5bd0b9a12b2a28c55b09554f1e9e39310a25b446c89686c4a89f0684590544d88ea512e0898524a8932ec42988bb2a833029ca0c54478eee4912a22c201036e08ba393c7270889510e2b38164a66b080499a5441881e08c2a1fc1b7244d4fe606c93f891ab1b3404387ef11a950f6100861ea87706944755439818650de01d80f0a86b14c4a19c4b50a1d50c63ab928298eb17bc63a542f8ea60d7a914c1bb24512dae2ec85e316d550b61e181d0a85717bc2b284aea4b318b492c52438eba490a105c775041550a62b280a70bde12ba95ec1a52579509e0fe92dca84b179c03f934ea8471dc494a5243a486160aa10c81d10b147de0d591f72621507e3ba921ca83b1e843e5541b860e45bc18854198db6159c25554178eba339a812c32106460c6c812541582d60702a08c8fb27a3102c5dd48fb880a101c5eb478f8bbe504223fc56f08fe225c450914711461fa447881d3090a1e3a2cec1a123ee4b722c4c04b237511fe2b7859d0b1211fc0e987ff0fd2228c47d93d088ff11fc24588a311de1e3aa09d1df0c7d50462ec85e716f5503e35886af0ba1503644284e0a8174b4c31f42858d2a0c1414254098ee21dd456f5407887e1612971c79725c61ee2a02c78d225a18faa01c7710eea2d3aa00c7710eea34829fec5e7116248543c885b103a1457e1fd915f07ed4fa600482faa3ff10fc8ff5191860646429ecc2f10ce1216e42d8916a43b17643ae938c993f06949414c898eee48744884c5f81ae1f8a595c46d0a9a12ba55cc5df11c90e3e03d838f0fa62ae255fd3d9094d2ae65958ab9193e4fa45d1823d157e10c43e7926119421dc462f8c8918de4e0463e4c899176485445881a507924b1c88d92a50d821d5c64453e99656327c3e793e925654bde20692f6a7e31c8c83e53eb835647ca1c7c07b0fa60e3a969d2d3116d066e1e5807d039906560cd800b03292ca629f80db11c92c8e1e48b96964305f447549538eba1e32454c6b305390e3e03d8ab90ade0e3c454862f12a62cb488c8797116e22e445d91dd228e473c4588b210ee24c9c3ae87b70f661e242c38711164a1bec10686c127021cfc432824b0ac213445944953915225444a993eb117244649fe4953a7da2e924a8c1a103fa3caa454d3ff0f9e4fb4651438f957215bc03d93f112a2254c5968b230c5644643e788b7117222ec59791dd239e22c43b893270eba1e5c3dc87b70f121e3448187b3071e0e1435086790dbe220445488ad08fa234436653ff8f9e2cba8ecc00901593e860d081fd0bb605f47d08587112e2284091881323b208529fecc6127f74e0463f53f981b60354222887190e200129fbc04501dd4fd606480228ca3032432851ab83aa) (ReplayFast.packedGroup 6 0x44d402b8b311606177c3ba8431085a51143e78b410f2e1a8c29680790eae21bc3c6807511e21c448e787b316661bec10283fb0e7e1b5c9e046a380ae0f841ed87cf16821e5c3e9800507aa2cc43ba85df080e502a03cc95d12b214b403c8b3924022cdc2a0853514fa2cec45581150132058a03cc52d12ba2564298853b0a7e2cec59b8a7d08da17ac40088aa80ef1b6c59540578fa6001403b83db07aa01e4562829f0d8a22ec90a85e1269e0f0c0d288eb00ae12de3e78ad2833f046408b802280f31f4c00285e107861b1445d921500f206940ea807f11d605d4218913502fe0f6c89687570d4612dc2cc85bd033d1a8e89685e10d8a22ec90a81a503aa01fc4758175117222145d785eb193e2ec429f9264896f1f4c002807907860694475820f0fa6001403c912d0eae05fc1e181a511d605d425b85bd2406182c90281b703760f6c21885e10d8a22ec90a81d500fe10dc45892c70d8201cc45c888500ee10b41188e630c7a3f747ec813b0dc2114435180228dc31d5c9029265199d1a8e06483151fad18f602381a2896f0f0c1ed817f0fa6001421880790bc21b1445d9215034a075403f912d0eae23ac0ba819f2406182c216822e834702fc078419fa44e17ac65b40798fa6001436288bb242a22c445c88850862178489a817f0afa0f6c1ea83c313b227745d4876f034632ac06d807902ee05ec0cf843d0c7a139437084b70f621a8a0cfc57d0d8a22e445d89d913ba068c655807902ea230c3fe88b1033e182c4388ca900fe413406280fb033a08b2438c6c51176485445885e10bd616643ab87930f1a1b042d88ca503aa489c039945280f3036c8b480791b41068e36288bb242a219c45885e103451dbe296853f0a8214e46558ca9210632b20d1c6250346067c0ba8e65039a16c403f878d195207fe3ab92008347178421e8449195201fc9ad80c4833f17842ca859b0bd61d5c654878d00fe4e1203cd2151cca08449fe81cd033e068c0ff867900f201fc43846a38f261e3433a85b10d461dbc8d552cf818603c2932c0db0eae166492fc43d24bd39c62f0854100fe18fc90b934e90e321c42234e6384ba096c1724e4f8eea2ea24efc049009a16523f5d2cf0c7d01de3e7807681af0a743be86b90f9501de3e980050bc244d40bf83db07aa0f0c06b89d913ba277c4ed8ba9196608f43628771116e22e445d91dd110a22c490a878d0f221d5c33b87eb0b7a06744758175240a16646558797248a1d643db84030d4222ac03b845119511fae11e922719491a9604c82e5008a059206bc7d3000a17841e1829f01ae50ec352920f269d1a96093805780521dd40d285e10c560f0c89686c5116e22ec8ee88b10f2219dc3f588810d4a015c24288d49b6f22cc36647eb8bee4daa06bc775034a1f4c00285e1226a18ac0bf83db07860a7c5dc8a07140608f489688eb0d8a05dc3ab817502f622e445d8885116248543c881d501ae220472a842d1cc622ac1078315064636dc7278e7101ce1f6a06bc0730d822804502812708ca015c2428cd7010e17ac64f93030fd616642578cdf19ca0e4421e852d01ae44ea931c449283149762ef922ba7be4982671c8b1242a338a64fc5eb240249743ab8175193d47dea0688b8a26b1f4c00285df02fe0f841ed83d5226a1f3c65987710816491289ac5df0eea44d43e793cd168144d621883c30f9e06ac3ba85df24c222dc45c88bb0246477444288b1242a48c488d92c703aa2814500875b0eb21b0403981fd042a03ec89a8ad302c615842b38cdf19ae47ce3618076a26b01cc03f810119ae3394844c5eb1655420e36d85eb271d416640d8893103218c4080846711023d8e2fa850c9ccb179c0e84ce38bce446c96d81d099ab47743db47e58bd218843a0874d22261f9264fc775193d27f6348876493f317a43108483a3f6120c9014875840a092a3f2c7650d2e16523a0d20323f605bc241c04b03211206304860b07f911ae20493bd01b9110e2b3913480eb1e5c02ec78d24c61eda002c42d07b6120c56883e1167e0f5465881a50eea179c3a084311cc639940028cd500fe4d3c7b187ff05a60b7c451907120ce421c233831f063a1204671908920261464842400588621d041ed848315a20f8459f83d519621dd42f389ff13f605fc1e1800500ba21ac80980a11ec604bc838405d88620f0c1ed817f07c22cfc1ea8cb10bce1dd42418741000a51144ff89fb00ba3d8c16980a1012a41c4833802306260324836405d88f61d042188e651cc60f6c2418ad107c22cfc1ea8cb1034a1dd42f383c3053e01e402e839b20ce216416682d510ea416484386a50cf6518202ec3db07c22cfc2418ad100ea01e421883c302fe0f5465885e70eea1d0400294450bd611ec7328e63034a27f42be828b00ba133492e844902ea064484181d1000e002422187ff023e21a4451850508d50176143807315a2337406d8fdd017e03c4838804502760c7c17290850e664222002c5eb08f639947318ad1034a27f44fc8bb701fe47cc80988190242485490d88810a0a07440ea839b072e01740ba816900f20a2c92e87e5000a02dc06a811b1fba455600380f0a0d71f6414e504d81b614f409f502ba23e3ba411a88e90c3611d42924ee98b9a06ec2928e59898e008a468c5290a4e173430d8234912317ac92e474187b60f5465884072455))) (q (ReplayFast.packedGroup 6 0x18d42e286370c6618e42db8b8f18aa31345c88c2d05e21c640858de71b621ca409086ad029a05446ef8d7d095e376c2468c40971f00a4a4d82ff060252641368b8f0c1e184462283fb1aee10346dac6370c661f526bbc6370c7210bc2134c459bc60db43d88dea971f31145c78d7d0c6a30a431c8b871aee05440858db09aef18e431a8aa3025e04846d84b8f8c6a18e40ac8aa3171e36c406494a4988b18d4614860d0c06376c27f8d768c5307f41084029805218a46e294990c6618e4622824b029a372418b8db0988b09b4a4c80290c5236d41218c451bb61cec1864c458c6a0c346e8870b1c2a14e429f8c449c2b18d43198c4d0a6631226e8c70b294536d631a86330c72093412780a502b2376c61c8c350a6a30c2314c029293209b431b86330c5210c43ea46299afa184430785c70c6e172431c85b71b6a07d41b5818d07fe18a4611842f170e30bc61583bb23c230526dacdd10c22183c2e386370b9218e46da836b07fe18a45c38c2f162a308c2f0842f24560eec60a4db58c22183c31986391b6a09340e5842f07fa2c52423c1cb162918a6308860f0c663852014c26d0c22183c3198305005218a44238e1587fe30b2314c305005252641368629108e18d4308860f07fe2e3c6148aa302ae03ac7798d778a62309a423cefb06da1ec478046298052526431a86391c06133e0a481208053526413686351d9600a42678629108e35dc551815701d605246138e150a6230a26bbc6110c1e521a5c5c1211c2918a6314925d171518a631a8637189e2ac40ab80eb029218a46254b8b8c6a18e45c68a8b02ae03ac0a486291715211e31a8aa11836055c0758149183218a62988e14899f00a47658305293209b431486370c6618e462a8b91155e055c07581491892386c6bb8e15099e07f44238c1f08124c4440b8797114d211e31986110c1e521c61640299d9600a476788469da7175431f4ecf84da18d4308860f0c6e18cc30185b71d9e31546278c2f0a720ffc1fe834b06d60db42018c21240606ac7698c529d9f09b4308860f0c663b3c61683ff0696307c0d5929e9d9f09b418a86350c22183c76785b10eee086c09188b725a630a460d948786960ffa969c5a10a7218fa767c6351d9e30a429c879725a6190a767c6110c1e180c2db83ff06960dac1b692031d9d3b4e2ea863f23d6086a767c797248a168c2ea91d71839211e13686110c1e18dc31986390c0616dc5c98b91170e0ffc1fe834b06d60db42018b852406211a765c31700512e3e31a8639170e04046144847971e1ddc2ea924482131ae43944029860a526413686350c6618e4a4e80290212211c127815701d63b2c61c8c350a6230ca423ced30b9216dc1ee949f03e90426014826d04ee18d431c815303ce077c08480e5108e52946ff4847908e02bc0318921863a3a3a423c6350c72211c545810b1555211e09985591d9504260a980f128f6004405b8dff015e04247658133294504263198639049e38b430185b7290e128c76385951d9e10d401b94a102062a2c4908341155a042442354a19d7e18d42e386370c66172431c8c4f171a31343c3925d1db6306c217836d0775211e0bc8846805352840148e2c90671b344598832a94b017c08e54a38c6a18cc5578aab0a622aa2014c6330c72092c093815302ae03ac0a48d8f1d9637fc0298029068221143f6808708f612248c78ec6a9430c14769949f86ee1ec476d549d9d72526e17f8dc8a93309b46dd82ff1ca6396c18c8e731cb60c5c1898df51c9a525e35c91b4a92b00c413254938c6a18e487c51098c6a18e418a83211dae387c87cc0c921d301a409250d9a1b23c3477282b91cfd436686c8ef5057a39f286cc2b505863a22869ceeb1d720cb477e50a5a14a43a4869832d21f1435e2058b98a14b4294884831921ad429618a832321b10e5616182bd21490e4e1ca85b10725524615c82bf1f1d523e1bd859106f1523603780690a49522634a870f86021c3a8bcc67f291245e437f548b8d4219eca2f948980624442a43c49f231d48862f8824524415216080853926320862a41c7190f75520623385350a1951fe2f8824703e551f63a6835ea8f700ec0a381a2a8f31c842398522a8ef189425f85470e0e115427c547589421a340208460a283161c8a09288a8e7177429a863e818f05b40638022a8e30c9419a90b6a8df177431f546d8aaa1cfa44dc5dd08ce14d438c863f113622daa35cb5f24022d82a34c06901ad519e0de8413047a08caa32c913122a224c8fc850b0b3e18faa30c5ed012e062c0f842f985f20bf40618310a8bb010434684a108bd3dd617f804501ed3db61448407217501763b8805c9ed73dac854909b055e3dd27b5cf6b05460aec7c04f6b9f460a9485f4ca999520ae415682c51ed532a665482bf054e3de2654cca91ed946768ce80f0a87f002c07853fd807a02c29efc38102de0d8a9e6c0070026064a504ca09141646929dec61f271f087c063811aa70b2adc06d8c78a6d7077c055535b802a005c8d253218d2a0a0297fc7fd11854b6e11c822ea4cb036c0a251ab82fe0f9a89ac00507cd420e98c82149fbb1bcc17c4fd7813a3686048802299530acc84a48718512419a400c28920c91dbe00c81988dc3030462f80ee8d47010c0cc43d58d724a7203cc6af0f0500160bf83e107b60f541e187d3000a) (q (ReplayFast.packedGroup 6 0x39346edc297052a1acc0318da69b83018c14a4dab86ee4d12555c06304ff1acc14c416784fe0c246228dc502cd09fe31a86370e5645b40b3c16704fe39dc15c8ea884ff0ab41508e8882cf39f477a82a71d2500060008db502ce09fc6e08aab1b56376c21780d30e6a05826edcdb502ce36ac6ed8dfb1ce60c9472d4dfb9b6a10bc0b34dab8002034c0b38db5085e09fc6e08aab0c6a18e472d8dfb024a36ac03481651c9a1cd418f8e729bf7396c064830d1ca61cb418c8e72955718d431c812115162aac0858dda9b8318d431c81271bf604846ed4c3d9cee0c7c745427f82ce36d400080d304da0c441ed83071b8230f413f8ddb885e37d213fc4cf064a09fa61ed493019236ac17041679b6a0004069816704da0c441ed8307086637046c588258192376a0b3c60f0c22059c1fd834b187a00041078e3906d60ff4069882506221cb478e4de780a6021261ec639187a18dc31c8de69bff30f46f3cb93080a308261ec40b080e2e125c6c3f90f7d059e0b38dff0c6a18dc31c8e1b1c1a379c5c68b930e323c747758dc51879379e0858de69c37032489388251e3937fe31b8dff1c0b102c6174dff8c722e1a6fdc6350c72040c07f8b8c82cf0004069830d1bf637fc0b38ec29bff18d431b831506360c8c747916d1dad37ee31a86371dd63ae419390d322da3a4a6fbc6030b6e0dac1b692029bcf18d46144ddb8c6a18e4a4982e1029a52926e4c6330c72049c1254d8b904a362a6e0c72b1b8a0b8a412c8250646376a412c8251dd5362e70f8f1d06423bf261ec31d1d392fc60908df497170a6400b867092431e5c8f34825864a0c7c70694931d39208635c829882cf0c6431a86371e3a0c4c8b68e9c8003059c41280010c6a18e44108127025e2e2c09087351c3d20860b38001187a00ac3f3c83904c900a63b8889a800320940b380290c6a18e40008309060e1f9c05f838d024a363c03483131b151f9e31a86370fce45b44108dff062637ea410c31712411f9e76b83171c3d0e3631a863907190006412816700020c0c6f38d7d0c6a18dc31c916d1b820c746d880c91aed00064128167187a00a418880c30fbe20844158823235e21243f388b3108600046d68dab1c3e0c8478e86350c720d0407f810317ba09fe2178e728003030c31a86391b8a00046c5831d1afe04840a48d848003449c37986350c6e1ca434f8dc5188a36ac0008dfb1d5a3aa4190867f0d9a3a742f183ed1d2e2fc412c83471c52194c3a186ff1d6a133413f8ea10e6a13547524bf1864218d431b86330c721dd41a080ff020604cc3d78bf128162fca000c31d0636386c7068e170cfe0fb43668e0508f6372414680010689372631b863907060e1c2138e0907b60f741a08127016536ae31a86391aef017c092482582ce30f46d588251b920c0c6fb8e2c8fbf094c134826504ce1f7c01a867b0cfe35da716c0c3063e0c947168d7f1c3600ec33f86df0682099c093882b0fce46dc37f4e2d8c6a18e40909493028e362a6fbc303104a18d431c83251bee048470ac127068137de015826510561f9c31a86331c3619fc36f83410dfe049c5c584cd0ad611ec39e8de31c2d2e2e31a8639024e04ec5c54dc982ce37246d54de38cf61a84a2f82669bbf1a843664dc98c6a18e418c831f064a3a3c6ff80691b7b02fc092482584a62114412826904ca099c01580350ce619ec341867f1aee0c0c18c8ec71c5a3b6c27a85910b1135de6bb8f329b57059c0148307063e0c946e094931b61059e61e80290c6a18e46e4816706123ae46d5882b116636f477e832f1c0602fc092806906563a4a6dec6350c6e18e439586e722da1ca477a872f1d261a7c33d86cd1de60ca42468e031b260e360a3812082cf0e346e48c3d00520c0c77d867f04ce20844248eeb1b7a133c31b863917962e244cb8167084d36f677d867f04ce20844248eeb0c6e18cc31c8ddf1b7a396c2178427187229440b34dbd8c6e18e46de4ddf9df63bac31b863903fa1ebc72d91e7085e30ec696842714aa059e1c181669b7b1094267c42f1cb5059e1e880c304be171c2e483ed1dbe0ef41bc8345051e010c0b38022871b00a4308860f080636f41fe83fb0696372431b8639099e101c2028b9317c60f6c772838d1d26524c6e28e03066e3bf2267c6350c6e18e42678b8517862f2438c8efd177a31146e283db05c5133e31a86370c72102c68d810b1c06133c72d4dbd9b7a372406191271dfa376e1998e9329260cdc7014dbd80520c2475c832d0e5a3bf26d5c2530b8a171c2e485b704d209943ef8eef006a3c0427a827f1c6135de6d58e431e7a3c9c2c89474987b00a46bb8c3d1cf639f43988dbc9ba30f4c0fb4dbd86323a2a61ec0291aee39ec6de86350c7230f46ef8dd10242376a6e8c3dd0b9216dc12181f71cfa051c6e84ddf9cf618cc31c8e49049e05246edce7d1ba30c5c6fb4c3d8c6618e461e8dd0987f18dc31c9410987b39243198639187a092c1ed815305d11c163828670987b3a2431a85c50c6618e42db8e49049603ac0ab81531d0a12bc6c3848d188230fc2988c3c9ba309347244d77805236f473e8d77292637dc6e283251d15371631a8637021135de31a86391aee37dc09081491c9135de73b831d1cf904263798108988b18d431b86f30d5a1ca25c7c3cf077d05460649126805300a417f949904da) (ReplayFast.packedGroup 6 0x15c546838d1b6a090c1c78df70c72183c30883fb1731015e00086390c6a2e843198ba50a72049c6da883904962c042198057079e26a44e58b969073000431c883910be2e5c7168b9890bf00044d48db507ba18e41c686110c1e17242db8b9907f60db41b581f5007e0a0434a83c71c5120e66da83dd000218e431a8ba10c662e9431b8ba7071a184430785c90b6e20945cb877717320fec1b581f50152226c5ce48259b6a0f741c685c70b9216dc1dd8b8f06d60b3c0fa438d987e36d45f8843310be000431c8abb107218d45d0838d187a26a4308860f17320ff441281031c0636c409a820f1afe077c6f74abb97e220e4093838d000207f46cf8abb191e190c45b81231d1e3bac6e9812b0431323e5f88839024e000431a86330c72323c64d4d9f987e36d45f88001187a26a4219885f01521b6c1744c8f9d1e04840808e0c97e320e41c68db5085e049c31a86391b76396c0958bf090bf372441cc38d187a217c7478eeb1d0220e46e9485f90be0e3461e8dbb1c92396c41cc83929292aee31a86331576323c64d85371921323e29c8541191d2aee31a863315822af429a8aba924307f44904d8b8c8647ac10c4c45903e245c9ab47df8bfe488a1c6c001187a26a461f86350c721f7c1c680bf21d20b823efc7df000231143ed8e5b1bea0c947394c459ca61f7e3ef885f885e36d23efcc3d187e36d421987df0086311474780010c6618e47758d9f1d0200ac132882910461fbc4218e152576092c70681c3025e379a3efcea9187e36d42198001187a26a4307860d0c0616dc1bc838104c21d343ef81530486052417482e1071e1a2c3598595086e1cc43388d8b0df11f7e61f838106f21d347548db50866000461e86110c1e18cc2e486390b6e092c0e181f500e600ec077801901860ff41b183831d1e3c1c74083cd10be1f7a758c40918c93aa661f8db50866000461e89a91d52311439b82e8988b077c6224ea9987e30f430185b707021a44754859518be13d439b872d08be11ec7478e811e3a378c78d4ea9987e3a961c086911b0b0de43a68762987f000461e8db507b626a261ecc3f1b6a30f42188e491b0a396a61fcdb51c360f3c2188c3e9d3b38e421548e1808e1a4c4704e9b8cd20bea74bc75d186d3a3e00086370c723a5c5d38e8f1c5a435a74bc0010c6e102c2028c811c5a31ca749c36b07f53a3e31b8639174e101c5cb4e8984c2097c1ff4e858186464273fc6f90ce1394e72d8df5062e394a6c3c0630155361615b8d84987f30fc72d442b9b0e10aa73ec045264139be17089a89c9b0e8c2134e398d660a5a718c7430691385e21383fa9c13004417d4ddb8d161b726e2c68f05ba36b601f828082cf0b5c0b34da78e620b8a6cdc34b084d364e41487ef0109363e39e81629b0f361c6d382b71d11361e15c8e30988b18cc31c8153049530fe14f8e4905420ae472681671cdd30f661e8c3f1cfa0aec6c94c3f85820ad46c34c3d9dca39fc15b8d9a885739f46c982bf1de90cbe5ef843f17b1059e359806305350006000829f0c6e18e41978c3d0856059c14b82951b5a1acc0318d8f1d2d059e0b3842b06ca30f419780010c6e18e46c786110c1e0fec61f8e9d055a0c7c1898f1b1e3a31147614c3f8c6e18e447d8c3f19f110ae61e832f00020a7c2158e3906460c6c18a8dad1d363ac474782c3188a3aa26d6c323099e4422215c001065e30f431b8639084e10ac61e86390c6e109c0008ea5065d363e2168426987b0cbc0008db5079e30f4215ce09053e0c9418b842b1b8a1ae475f82990582018c6c7442b853e3c5421582c11b5930f6000832f1b6a0f3c7528b8e88573cd41618f1482cf000470d8167079e36d20b3c001065e376c0b386370c7230f41508eb10856109c70b442b865e00046ed8c3d0542059c758842b1c2f0c8c74e4c3d80020cbc6ed8167187910ae2158e1a9bb70a7c70b8297052a1acc0318ddb1d1238c61628d869bb70a7c15c82b71bb5385e70d829f079e0e8c7168e851d020ae415b8f1b1556367a197c32f1b69133e35c8296865f0cbc2188e5a865f385c000829f0b8e17247498e031c363b9475a8efd099e3bd41638d9300c60cbc14a44cf9d6a3bf40008e1b1c2e380c749829f0b8e17243598297065f0cbca4e820f1c620dac26783ba9d6b3b947498001053e1ae414c80631b260b1c3988ef49d5b060c9a24dad955636b2749ce170002380c7728e9305623bd419a83291dfa311475c4e17800218d431c80fb02423b947048e93055e385a752c42f1c9a0aa47304ea186ca0fea5c7c5c70b922e3a745c0690529382614f86350c723824701812100d246d414a86b3079e3bd477282c71c2f364c0a68e5a9c130a7c7458ea11c2e1acc14b8299079e018c70482c11afd3a8614f82c3058a38246bf83cf1b813a2e14f86350c72048403491b5052a1acc1e78e43029a39bc1618e609c873a2c7218da69d2f367c1628f1a9d170b141608f0c9d0b18dc31c8e7b9796102c6964e778dbe1bfa721c2c3058a366a71cc29f1dd63c1c15482c10586376c74e4e2d8c22183c8f74e299e321ec47884e1f8d662e2a70dd0d91c52387c77282a30576386a714d0d9053e39f473f82a9058239dc5558d869c3f0a7c15082b5056e3a6c5558d9a9c370a7c86c8e931556364a6fdc063053110ae2158e5b1c920a7c15082b9056e))))) (q (q (q (ReplayFast.packedGroup 6 0xb9aa6fc26d07014f7e9ef837aa9bb02fc08d54db8cb2196c3d454d99fc6025417454d78cae1e0aa6ac7510f05534e14a829700da1f62a68c5e9244a4d0c2e354cf853201b41dd54cd893e451422f54cb819e0bf2a64c4710c8d531e046828f05c1531612d825f060d530e13083570525530647f83baa97f16ec2de83bca97b0fb418454bb84da0c42a5cc16f07f552de2ec9276a96b1a5414154b380721a1422384f71052094aa58c5bb0b7a0eea9c2c5bd0b760ef479e9384a95f11c404a84aca95b19643338764a957017c05554a58f2e5292a54c6590cce1d8a9b5c79726d5517ea2f8b3ea6130b8c98482e8a94f068463354a59b764232a51c74d2641358e2ec85e31ac55286a429230a93f12d4298871928ca1ef2a4ec471095d526e298863ea933451c93b530f814e4c3aa49c11302c503ce06180f2920b1e544825323821e4c8a3efc77108161f7aa48c2ef07f9522608d805f1655521e34c8282a90b4c6c487547f8e760582a31c40b1a85517e1e58c10a823155429346ab8d221d8a32ac39707360d243558654a7a30f243ba88b12436446c1cb875727530d0c1be53938c6a11b43235385851e008a7f1cfe305d14dae98d890f21194d5613b8310a6a721b41368fe39fc602b29a7c2c3058e050a99cc26d05c54cde1ed8432a55b14ec956532788da209298dd1cf228e17643ae858326363c7a8a4c53b087e452431f53218d321d9298dc4d10f654c2e0d08ecea613018c14e52e9a7821d941ac83faa5b714eca0552d384b60de2963c5e703aa1e4403986c105cd4ab624584e48fbf1f7c3dc52a5a41e4ab294fc0070012046a94cc5ef0a964742916d22d20dd3b5e13681a50eea22c490d8ed722360e5c0ba875706860dfa937c78108e64592916c64d21b9486609191dd043217fc9ac51f78f120ee61dc87b2a3df1b4436b920ca3c31dd43b88d04a3af1d7466451cb887215dc2e851b781c2039c01151af8bda06149855191a45a0ba278ac5d91e2945b61a89108a22f196433086dca21306bc0b950e98b6a170c0f950d98b764ea2869c1b300e13dd639b828505d13cf6130825d07793cd62dc92989b9311c40384c65814a37246324f27895e12a434691ba9e3f15bc4534f1da396123a3f0c18d131519563f086549ba306d46e8478b8f1616843c94f1b8f7a3c665fe94329e2b4c6c3c94f11836a028c1ec81f6991f1764647498b87be4e7a4c3c9871316008a786c1b3012607c2783c54f26a93c063bf877906bd3bf62f7854b0c9d3bee21f92429deb16e43274ef3a11a2b7a777c56728c517de31791dd114617dc9ac4edf8aa6193c2dc85bd0a4a3b6e30d822c9daf06943ba85e71162485490d8e8f03a60e6c3608073050e0b94173826d07c92e2e12e8b8a9c3f097470f4de38572378a504c77f141101d63b880749d9f179c9524ecb8bce4ce2763c5dd26a51f5e2f387d68a3f181c28f4ec38356475a436c3db10d93afe01e936a9d730af4a484eb58dda5222758d3d10f6a23ea754c5d5264d321e20d8c869d1f179c96347478bce4d3a2b8c5710e8d22be2b888ae8b231a5c2c84e8183624b6a739c0c31ee92dae2f38b6a9cb3032417b4e53879e445a46bc1bd272509a631b88d684a7094c1344e0d836238322e3c5e90b8d39261a9920a9c530f5c0da947e9c2b14a429384751cb1217e1a5827504e6217a706c239244d191e2ba86468a1714d4233850a9c07187c28fc0cb0a3d37de3bf926e9bdf17342de86db0e6a12ba6f5c1b50152230224cc065093211e26c2cd850701379e102822c9ba712d4a404cd599aa22da4fbc75d13ed3726332865d157a1b726e2c3dd086536ee48791cf0f6536c621b843b25d1367e20184329aff17a431091fa973b156c5ce4ca9886e19ac32e85ed0b2a47ec0c68764993b1ea430f4c8f8eba184263ec0fb00e6056a55ec5671739213e6548abd109e426c15b8f8098cb10dc21c85f3095930fe2d88216987b0fcc30f42f985f20c2255dc77f1575297e52f85310a76296252fca5f0a6a295a5f8c531096a47dc7694b9d886e10e405285f309512e3e2aa8ac3887610e49e54abd99523e5c85182a521712aee0da85d0951b06f41df486d84da0ba242fc3b7051e0a448cd915907f520e6136837a904b043c26385248c23200c2c346038a9a48622e3c6210b2916462c884608b6f042c07f8abc871b177c99b4057871a36d400085c50b8e17242db8603086620e4121885f00ae38b41dd8b8f104a0db41b5917b03ea00fc6e28063015e129c2ac80f5270a37ac3ae8c7c80af217c6da8603086620e41218057071a000431a86110c1e18dc31985c90b6e21b41fd836d06d607d46e28abb03562a346518c9d19422b0c88c81fd02024c2255dc8390c06000402b8db50866217c12186350c6631c46368c6f156a17540fe8e8f29092a362048f071e3e1e1c78d486d8c6e18cc6408c7f18fa4784632485f8c06015c1c680010c22183c2e386370b9237dc1fd83bb03fa32049098c64907336d4301843300ae0e3400086110c1e171c31b86330b920e3c6fb83fb077632045928c7f1d624aca301c057071a36d400086110c1e18dc30185b7079e0f741b2837106e60fec901838f1cce3ac46404057871a36d400086330c72180c2db8ba500ae10cc1ed83cf07ba0dc41b989a9172e2c04901886d02fa2e8a02bc0010c72) (q (ReplayFast.packedGroup 6 0x4acc20188b922d222ec90a8a4725520f2c05391e318194cf663e80c503fa177c93088b70246068410a92b3267a330c29d9547289f0c84839533d83fa177c93088b70246085407d8403117245a48f152ad881635328f1c34b076e1f54aa387a30efe37dc3e581bf0e3e05840b1829901a60b3c8f1821098fb349463e81fd0bbe498445b81230342085407d88bb242a291c95483cb014e308a63ec1fd0bbe498445b8123034208549598d230a76042c1908d270aaa41ca525c567095d03160628c7d14962d842ef9261116e048c0fe87d523e60fa45a280a703564cf495451f38bbe498445b91dd111a47cc3bf93970e221c8c5b190578a62042ca194c7d96a2292e1e180c50bbe498445d9215116e048c523c1fd0342085407d81d500e64aa23acc77f083656d2062c3c30bbe03143ac9261116e22e445d88851162485463e905703421eac5908c371aa2291c52583d11a021dd4ad0912ca0af2d847638b6498fb2d7ca278d488eb30f0c2ef80c50eb205d49528b6116be07f429d88e501a6177c93088bb242a219c45888b7024614ec1e18c7d07a256c2062c3c3166a33141f28cc303fa0684362853b116e03140918073042a03ec65a954702c51d661e185df0eb2415cad983e903fa498445b88bb024622c4ad892ad0f1a3d2c3b6877523c2085c10a8403272e042c3918cfeab63498445d9215116e048c0fe83c32b62512e9288b44a55b1d5c2ef9261117622c445c8885116e048c0fe87b100f609b41bf826106a24ab49288cfca55b034c29d84e509c210f425984b50b3216e4956896316c646dc2aa944aa55b14ec27084b50342031410a8073255a03ec74781630aaa33faad9c3c30bbe0f441a595b30a7618fc45b88bb024647744588867242a47cc63e8a230eae1d843af878b0f1a0fdc365876d0ee2097c4db8c3b2b6b47b49cb4c7d83fa56c458b86cb0f2216c42d6821518fa1252ad8c1fd0342075463e8214a3e7100c20d92b3211a2da282bc3c30bbe2d7c0fe81a125661b1420188b71176048c4589215042a075407d807302b6415c9288cfaa0af0f0c1e8834b1862288c3ab83730f160b14513c2bf20ad288e1bf83f705fe01ea3acc7591a4656c41e88b51225a33b23acc3c31a4656c41e8875b0eb2289c5118d2516a233b40d086c50eea22dc45c88bb110a22c490a91f31d1d56ce5b087ab186556c661187ab16a156be48888b10f1156b629d8d48ab5742348e294b6ab531c449bb51258342449410a55a78ab6112427d5191814e1b6c8c89418a35301ac8d455a58ebe241aad1c5311a4d568674787590eb647caacfc05f0045254e2ec8952ab3b178c77d559b8ace12a2601c5e3180556662b08164ab2f1764acac75d1205239e06d843f11cd564e0fe88e6a2db081c8b652fda5fa13eaac8c0a303ee0ba417081b31151563e04e818903dd563627793aa9daf3b5c96e455f8abe3e2aac5c0a302c53e367c68218ab131ed43ea5587811646dc0b05585a2521f52ac1c541028956063af8754aaff15840b0450b8966142a78ac43d1e29461e1e99186aafb0bbc1ff557b87a237daabcc3c107a246d2abbc069023555d61e88298aae7317c078557188a2451462f89df009d4e8629793a0aadf0d2c64383f704be466aab6c175296d514622480a528a155ae22485eb1b46023c2544d778ac2189438580eb09fe05840b284c3097e35daab4c357236d559e07581649deb188c2a28ef520f955962b28f8aaac717c4327556188aa35fa9aed35d1175557e05f8164a80b1d9c30c860927821154a02555d8c32182490084492782501634884f89f7f177ca024f4b8b463d2a6dec5951f7e480a05ac6370f8a4aaca2180b51b79556e3988526a1030f9484050938c76551c84953258a624c92849c63b0eba3aa484884d50faa424c3bf841b0e5a4e5aaacc7232a89555e43284b51a8d555621f9550aaa733ec1e38c30aa4b12d4a9254df87be537aaa8c5d90b053c267848ee30266381aaa7c0a900ed55363c0930681e70bfc079554b81fe102c90c5549a28a07d2aa3c7d50e6a55163bf841b272d550e349845aaa8306d41ec81f4aa7f124c03981eeaa7b11b42a78f26aa7706d405483d9229954e61ec939eaa6f1b2c9dcc5d9277154d636087570f114b1618483070df64b12a8fd18f2a3e117aa99c6f7099554c6299913aaa5f456430f552d8d82180aa95c34b107154a62d488a6891f10f424755278eba5292a92c5330a1948962f49224aa4716b498b454b8bde11b42a584a8aa4309b41f44da38872368aa8fc693061154761e48ca6aa3717a462f94d0957f152c23685ef157e4a62a8cc6930d12129aa8bc7110a453e367c68140aa2b03ec0a055138aa65132a88c6db0e7d543e2a98f8aaa1b0f4413694c6aa1712d478f4ed79dae20626cdc3ff1b360ff2a84c40b2119541e40e9426aa0b153c8975503814e12baa08c723282154063368764a2fb004c14781bf22fa0f02645c657191553fe39d8164a9fb19743358764a9f71ae417354f98cca19ac3c191ca993b19ac334843b193953de17087c705d153d63328298a9e70f1c658538d8bb24e32a78c52b0e6a1492a77c0bf29d553b62028d20a9d7017c08d54e9877e0edc3bd8360a8870294a2154e7878e30b297dc04d25f54efe22e845b231e01049df460191021802a72c37129c7012414154e1814e) (ReplayFast.packedGroup 6 0x47dc93b843f113a45ac8fe91f322e6124c36589b71366008a249c5e3277216b424951fd88ce14bc24851f39ab647cc61a51f78bc629345248d5f186e008c3b886cb22e61e246ab88f70a5e45ac95c51f38d96478e3b893b89cd318c41098d49147e28f46a681fd0ade176493b80230f2e225c8b9955690ef031424785f11e2206d42b4864f0c0e1f34242863104261d748eb8a4d1492357c61b8dd1230e0f4c0fe879700e6025c04580a50306352401185e30d9645cc6ab84b50a5e4ae443b8e6910c945ce41294790b960a641de83bf06961092247c0c5090a08245b2820903fa123c5a28e750f9a2da273ac6310f2e5282247c5690bb21d7410481fd0c62123caa88b35087a10fc5af85ef0f9a2da43cb877126362d44478890f06961e243c6908d0d820f0c201928b094d123e44b91dd0f9a54245b44485a482031624780c51aba17643ae856f1aa608245b386311cea340c0d58775090a159c05285f310e61b043c49093a77223bc7dbc43d1146119425444858eea35742ec875d0ade354c6a5843f1df6160c9dc83c3078e225c3608ccb1872228c4c580a3090a0ba49df83771f6d39d61048b671cea352c05285f31ba2332a73ac5d90eba08245b3843f0b06225c8ee8d2b199644a4a848d60818b177c2478631018a39d48498cfd1aa206ac3ba856f0eba3aa493088b71176436445188b126ea3512849c5df24c2436482e90930eba452466150d99172451c45b812303fa177c05285f3255247dc07d8175042a49dc0d58d00a127177c93088bb116222e48a3905d0eba452493b8cfb02ea240c4c58c30a0bb177c93088b7024607f49288d009ceb03142ef848f036a39d46a881fd0eba498466288b7117222ec69283d30246451c458834b24da49dc8b98d4502ea1e249cf86cb186539d60da85df21b21d9c8eb92611cea22e43ea91470efe41742b380a50be642440f891770a6205d493b8d56a0bb4174aa390932b5a424286cc1b507a649b4ac2905d9a523b1c69140c58bbe123c1048b61018a2d943ae8ec722322d7c59a88bb16a2464445887d5162e47cc4818b449ddf46bc0114c098356101460448e398064b246a586c111c53b5e349869123f5215e0fe82090bbe498445b88b91176048c8b488b1166a3b5c2f680a3273e07dc0ba819d20ba18a2247c48f10ae332c2ef9261116e048c0fe9251194d3b5e0fe83e31dae029493691e325513b5e6618c0d1806329a42bc48f1996123c42b80b58faa17b40da8575042618dc3bf85d1196a551c20d93970e461c7c05a91a708f244fc0b1485784122d8476b91f30fa9123e104848f10ae3cac77787d49e572d9c68187e1078e30e2777c209091e215c1e181fd0bbe498445b8123111a3bbc79585ed0fc206340f990d923ee0674aa9821708064e5c388872324a233f49d08cfe9e57082442b85df24c222dc09181fd28953bbe1048b510fc233b41e38c2290af4b7c5a88f2b0fa9123e3ea8eef03fa0824795848f16ce340c3f0877518721e4e0d5840510ae4942247c2091dde3cac0fe85df24c222dc09192510bbe498445d8867116208245a28cfd0bda1f840c68c1723ee33ec29d86cb0f261e443ab85ad091e16628fbc8b7024607f405292a903e2478e07d93909e574b7c5b091f316cd3bbe76b92df1a5607f42ef9261116e048c9288cec9daf08245a84e5d8086064a6f7c41b2add1e163cb877123ed1a960858d568413068410481fd0d4a15846f786a50ac207f410487850bce068468183c924a2206490a8a471dde0752352c1fd0412068435285691bdf3e2c3e691fd1abe484c68046a583fa08243c281a10386340c1e4877519961a942b38d4b25d630e403d84051dad1a963c282091a0606841e492491aba07f49098d610bce332c3ba8def1872101492888191162485490d879103aa0e6c3608073050e05940b182e50d4a02fc07bc26d01ed37de2e585bb0db6540a6f7c5750c6e1e146818775079206840e1829f25d60fa46a585eb053e340c511d4d3100108260d081fd1bde15847958def03fa1e140d0924714460f0c1e58ccb187239740fe81a1042618dc3d1877f083637dc3e5919f0b861c8c6ac810b042a205c8b4914723c649d40928d5d09860824ad0c6250c3d4cf644883752401491e3c28d2a9bdf07f40d08def0ad23cae7c587cd1e56357c8fed1432366034c777c07302c937be0fe87850342354c6958a2307860f2c6658c391cba1e8c3bf841b1bee1f2c38887231ab2042c10a881b11264e846a580a71bdd288e3c28d2b03fa179c0d09249199635745118e5d9e56358272ac77125dd288e1a58a4f14a207f40d087a32a8e1dfc20d87cb2b021c8c3ac8d590ec2042c892821500e620640b2921523fa288a63ec549248d1e163c281fd0d8a291c0d088b70246085407d957e948f03ac03d478583fa068436288b70246085407d88bb242a22c431d85e7038618c40628785148e33f41e487751d1e1d1c72e88a3090a01cc9548d44948f18ec0e18785198a31f406281fd03421b1445b8123042a03ec45c91692566100c31d91e28f0b031452381fd0bbe498445b81230342085407d92b30c624cf41e583c9182e1e147778cfa8f0b177c93088b70a760c8472a90730aaa1cf467f907508ce1e14451533d83fa068410a832120dd291e63e80c5267a07f42ef9261116e048c0d0821501f6))) (q (ReplayFast.packedGroup 6 0x178c98e55e7aa9622daabbc0c92aed071608085392676190c20188b70f96048c4468711038957960ba9266abc705d48e3546f8a8251ba99dc5390c864cec45b55e18e7a577e39b84fcabbb1c2c2ac84fe9d8703fc76155db824647743dd87bd0bfe30faaecc8b70c85485e90b81ceabaf10ec21b8500a9870d64a6154839f9604d481653c388161e5ca4195d5122a168c9e155d5a90624540859332878b0f1446d55d180fa5742ae9c5e1254957461e281d4ab9f1a5c27c55cd881632caae5c017003a10e408d8524a67722340918101043608642d7933aaa4714c4a9154538152514aa8ed51d1669555e1ef9556ab931ad43c155c787be02a436d9452ab8b4c543c453278a9e4c9aaddc6d52b75570e259944c81e7011407954538be6514c0fa55c18b7a0f02adfc26d06f156f61e882e8ab771b3c33855b98e1613fc26094cb06194f5e2bb93d6ab6f1c8c9ed55b58e1613faad9c1df05cd4f569ea8378ab632bb4ad6c5391a8d563e2a0853515e1562e04895408ed315e43b4558586ae4422ab7c8af26614b4e13092d2aacf024c8a645498a9212fc293555da2362cd2aabc0a9229954fe2ac873eaa5f151c9ae843920f9540e36d84a6a7b712fc9ed535d8aea18d425f854728f24d72943c635250d218e44681230bfe17ec431550188ae1652a50d3eb19f1526631a84bf0a8e51e489587070e0248e2a25c891240250ae0ba9430a79733bc92e8d32838b4f2c29c81c4a7e304040e293cb8b5e14429e2c6c118b54efe13c83108a8712fc2a193b2a72301fc0a153758c6a51e491c535da8ee54ba96ac547097e51e431a846d111648e4383844b225548e6338915924714ae625a92778202218a935c4bf0a8e4f2a923c4bf04d148de2a3907ca43b15549e5520b88e6233a60cc3cb079230628fbc35702e5432629a935d28e53ee67dc90af054a432289ed13d0c5147ce1ef958ea3db170c0d99236a2e711cc2e8516d8c7e45aea2a88b6a1b3482c8f650938eea0f1c6045085835e060c0f84f1f82fa161a272c20f09c905560be815489a7134c78f4fb7814e03122cdd2030b3617ac8c74f2b88ae166a78ac69323753c1e59a83cb18193bee1e48c169ceb01240cc4dd18132466a2c8c04b0b212e762ca93432405291e3b893c50f21238e3b892d490ef060c8b646a587be1a92439c15b02ca153c09248578be6062cab847e184c209741e0478b8eae4892392c8b7119515960fe821889271f24842448f8e4a1f2a07bc26104be0fda062c55b2acd03063ba848f180502d606280f7244202d42ec856f0ac21e2c2b280c10fc2340c3ba849311de225c60192771872332c0ba898a892706ac31891dd114648c42328467092635823f0c0c5016a030407b92211996031405a80c101ee4884ac28d2a81831584060478b818a158407b9221016a17643ae8631014a17cc3c587e11a0606ac3ba88730d821e2443b88f102ea52623f0c57d21b244623c5c0f70be602940628b9d0ac2488405a85d90eba15f40da8dd124da07c43b383c302ea487493b8771228e23c445c878b0d8212ac225844d0332007c0b791191ac234ac90587588acb031407b92211cea330cac28d22841301a401140f7816a031410486310ac207f407b86230f9a2da43cb8565121e54222b2c5d90eba15bc8a388a70b0612cc21e8a4709f503de2b08b6701833aa421e8a4701ed02d60628565244202d40fe8d5d0bbe498452388bb116222dc0918561288635240608d010356300c10a8c3701f6028c0ae40c18aca02d46648565016a031491095851a5102d60629221018202d46654493a7e2356205ac0c1018a02d42b0885707c6028c52381648183031491080b50ac2030473a85e30c4a17b410487e1031a480c2ca843d1df630e46818f2b11c61dd42494efb8eae178c0fe9261116e22ec0918efb0d96494460b4efb90ce22c42f1878b0f120f0c2d6953e9ceb07f467d92551a95123e47783c7091d0306448818b031a030205ac0c524424b7c05a4d778e160c42060d20128a203043459500818317b4312857511221124052955d030a12a42e28da30182130cad3456584122d9406282131aee01ea242c40b043103de27e870b00f5031610480c5090a03dc5b08d510aca35142f887cd1aaa1dc40fe8cc51cea484c67e4e758bb21d747889187186605d43658e69a4d649da2b2c75d0be202942b28cfd1ba2331243bcf3503de12a41e18f148acb02942b285d90ade17c431881ab0eea21cc78386c121251a961369590892723bc247c855181103de062848f0be212142b487cd0c9e181c24991e10d4a1d742ec8e6910ee10fc77d93b907861b0436581fd1cea028c173816302ca0ba405f83d501ee3dd439f40f7ab1e03da73acc3b1cea305a734c5d90eba47842f88631014a07f478388f1228e4c6c93b879702ea39a44c58ccc9e0f02943c6878907861b0493685cd285539a62ec875d0ade47843188c3b1a0a240c1e381ab11de3edc92148779a9a33ec0fe8e748d4b357c68081fd246210240d58911122a22c440e821d01f61a946a48c032b1630da352c0fb1e0e1a92249c0c5091e17c42b4864f0c0e1f3424281b51e2221dc2498e691986332421f8ccd0ee24ee43658c0c9cd3029493681f1078605d4664921d0ee23332249cf11036a084c6e8918707a601cc04b808b014a05d40c18e690bc6) (q (ReplayFast.packedGroup 6 0x4912542c3c70f25217e579963b15e62b9c5428e0d152e217c92b8ada950b2bccb1d8a8510be2b6c36288b723ba2bcc3e79633080e2bea42fc85f159d251e177802290bf217c5798ae7081a0f3c2198ae722522bec5798e0d152e091c57c894588164d3242fcae715e610341a583cf128e2a144a2837d06f605d442f8aad254a2a5c94681bd21a54a961e585e715e64a94b1d4945928a4d9632b9364928b2a14b1f877f0ef62b9c579840d079e4c1497b8947128a1d8c34586910d2e590454b928d040a4e048da8069297621b437e949928f5590657d8af32a122454b1c963aac7f2bcc3e98ae706962bcc1e7889f081a58f61258432ac771f4c57c5639a3f21b12b1bc19903e958d636585350fd558ce57987cf211a2bea9a6c5df269958be40b881b114e224c2d285129ea73d4c33855f1847617c4b1795f0ac03112c8ac557baaf65802b18c06f053158be063822e83a306941e481d08e0f1c1c33850c98bba119c864562da28a2e72b14c621228a5342b0ec0e501da008ab00c8790efe525c1e055eb8d6646d273fc5770af2184c30a8e7eab371a342305565836a17ccaa6553d8dc60bb283bc70b09f9410e258829b00da1742602c1fd0f251dae3b58426866b0cd483b8c0520390cd68218325066a418a821d011063e40327eccd4b0a6e35627eac011001202ba7e9cfd3208e410c15090449fa73f541078fd29fab083c7ec82a11fa953360968fd8a927004400480aa894b1d243a8837e83db07b425280b2a2230a8c88854498c7a51ec2545443837a21e430e8234a6a3042c10dc1ab04354a6e121801f25354cce2f98da30046024c25452b9822a1554b0e52ab80be1bf28d7c2010459434e1e7834b260a0eec35d91b49dbf223409181fd2571154e2a98ede93c706cc11b81110459215e05285f30c4a1124448855b10ae12a40c28da301c64d42439c1ef299a3e2a408c69727151a961b791128c531a2c3b2454f8026006408f40c591de2154849401f8a9e090c05285f3003e05fcaf5914b03de06bcb1480e70d4a066200fc243003e319406281b3035e46dca2140c5848602942f981f1018a039c0248311014a17cc12181f1018a001c02480e700120c1c3768243014a21cc70682fc818b090c93683dd014a03142f981f10a9e066400c80132a7a4aac21694450249007e2a78243014a03142f9865f001a007c8dd881107ba18a40cc81f08c5302942f98628902302942f9914b0c531734acd454f848602942a794432556034c07d8811229607bcb00819d02ea0634314897e902302942a7881107860f741eb89e312fe276c4d58fbb83fa1dd43c949e39c1a0f744f1481184b609741f082e08a9f2af412180a52c52034c8d791b71e1a05d486980e701c2368c7dd962b04863c340c69565014a031466e81fd014a090c2a781b324da0f5c786817501a65594108880b1022048c4449251014a17cc68c913b087a566a3f5c5df0fd53eee86980a5048646bcb1491b71e1a06340d9926d07c20f5c0ba80d32aca14b40b180fb2666177c89e462983fa3eec3145333982232c40d5840521264ccc42c50d3814a090c8d79629236e153c2f98f0d031a039c0708da3036649b41f083d72aca15d406290d3292651245db5493814a06cc93683c30be6159c25786c1176e177c31f88bb1162393c3c8454f8a9e524ab15c62922d222e432150d38c720444a6990d29d3b3a74a6956298486510a841c1fd0bbe420ab13c5df263d362e0fe8d8aa49f090c052924ea85b08f4207922708660674a165167847e459ab12d5ff02834bfc0a040c783ee07cc02f803d018d588e01f96218d1e0a0ab0fccb3078e304ab0ec1b1117e08b40b1820124d1538e1bb94e2ac37032417e5619a51e4892b0bc05f015a5856004811eac270c6c19190cc892b168c2d78494a8d3020429e81e281af035ca3481bb046907262f285af03921252588c5ed162155c62f59570ac231034736834b07ee0edc1bc837b05220a3c94787610ebe0bd43384e6d881a217a735ce6b1cda187a287c88d23ba143a3c5c1750f15583e9b186f30d7245d439484c729e10cee144833aaa47477444687192a461edab06c5230a4e11d408d560ba2ea004414c5609a6ca376ab03c373290d581603182cf0161418684e90a9055a425a82dd0612086160482d45978fb2165ab01c777073558060d88239229557fe29f8642a75b18b49d655fd82da06423b4c5750ed157ee11d81b10ed657c29c8c541272144d689a83e48a0f169428388a690f31dfc3e5450f8a22143c2d6887887430d5c1d0802304de0b9276fc1151dbe08fc303860b0a4a57e62e6822cabef0f5c93655f58f7a2ff428955f3843608642d785b10bfa17fc2898bfd0f7d57c60d8823b046557be005800706be198c14d55ed89161112af5c2431e2147ae8f588caa7ab4f541be48ed847206d41eb914b013e23b2a67c3b70cc61deca6753f1911a048c9f855e990364c64449859f0a2146ae8d583e49dbf08fc76f451f8c36147aac2c2072b09532e2ea85829bef159c6fb539b8ef64e6a6b1c5df1ac5501e2eb94069e1b17cc78648418dee532a417c3ad07da20bc42082fc939b178c4e64ce38792338a23fc5e508fd372e2f38dca90bf096c42f46e18aea1b82919c5e32465327e1e48c9ea0b314dc82c48d38a5e234a774c1b71dd14eee2ec93baa63b) (ReplayFast.packedGroup 6 0x28543ba83c703561e2445189bb0d8211f4a298a5894d727d462d8a2f1cca25a41e48a6b1ca62852732ca2f2d9e22dc0918e0d1952267497b81fd24a22852535cc5b1cca1d5c51796cf11764854458824714d2177c21b8669003a0f241e58a151376103497b834b0b2a0fdc17d8175285a073c039886d0d8229ac3c4542d945e316c1e48a15081a091c53496cf117648542ef801d002e06740d0899d26e650b408f4e65945e10dcb5b89690792285497b8e5323f5316eb6788bb242a22c41238a690bbe28bc21b943114ce5b243ab89f52d6e25a473285eb1ca6296450a88150eea3a3c4dd86c1000a316a732c4372d6e25a4517859923f605d497b8e65034a2852b67c247119629a2b64c24714d2177c3c68a6b8ee21f3c5355431848e29a42ef8a2f0cd615f4b4a943102fa27d44b483dd27aa498445d88b10696254c3ba8a14ad2b091c53496638bbe05d4b315431848e29a4714c5df2cc5091e1238969145e38a450a96950fa226744a88a6a9c53091c4b496c9086e1dd41e481a51c5250c46bf4e29848e25a40d283c92492299a123ca2f1c1a26740fe96cd048e28543e8921314d5091e123800f004238a44e48198ad9b188465456b78bda5adab11c2dd2c454f9e0fe93e6ad9718e40de91caad9310dc0ba817d0b8e299a307c6150c1e1742b63c0e92c73026c0b252ffa5fe4e42b0ac7090b15535e3488670a7ff0894a7552e382720d0285dc2d92c0d0c9e85d8327062a42ca961c18d1121455605f91550df949fe3a494d70ec547f60cc80072c2943f6233843f096a47f4961850c9113222426f50d587924b8a860c1a5079223aa4ebc18d24fd271e8ef88ca90e3100c9a648598bc2511a1e2c6cb11c50bde4e389a9047a0e0c14483c510d6419c3e7840705ee06944d483c5138e08f41e3828913ae320445582050012457c1a187d30eea328c1cc963910b10bde17b8871080e4ffa438c9c7078a08f44d4838310d621c21e2c9a905ee100c20b840f078942c601f80b0878b2c9464081a5078a486c4889394938f42c420789c6a16303dc4e342f785ee383462c50378f9e320217bc1b11c1a08f445f82f713520e0c1ee926d05120f1c81b86cb18ed40de85890d521be40dc18c90fca16338e485890b30e620c6486047eb878e1faa454c2e111520ba2b62c87700455b0e3bb949f880e527a226c4af095611346d156c18546437ab5fc61b09f15af61f59497077d4ca60d287751d1e4ca43a356bba5f60b92b5cc46d15755ade0c68598ad6b17c411d89cead67177caf3d5e724c15ac62ef96ad83565ab2958c41125615abe2f381a12d5b03fc98f56ab864a576ab54c88309c15a9e3ab8b10a87b06c4211822ea3731ddc3de50a78fa601ea82cc005135139560fe81a11ca927261e796408bcb17944e4932a91031ddc20388d28bf3416444085f918cd40de86a90df06260c5c85f83d5206d2c8e5918b008b2f46e42cb4f1d8bae10fc29784671e3942862bd943c83f307e420046a58e9a1a9284cd09921ba42f415090a6a1335a9c85082a921315a9e15182b5216d5a960d283c4a0cb3d846e09064ad47198c3c0836107754d0601e9340abdb02fc887402d805a57b29cec24327395a86051824ea177436c18990baad3f01fc23381030a6e050c95b8510a6a342fc15c90b28b4710149a84215842a22dc2d1863ead3b0e8c267569b80961172ae8c5e128430694ae8535d8c4a4d72604cc0928424faa94dc567253521ae14b8e8b052a1994003886aa76715349d956098d165822b4cc6630db95a5e29f89caad2b09048ea48bd8bc201f419f85390206050c3fc88bd0c7d16760fe859cad27583409056918a4a1ca2b47c68d27155a362f691fa909700dc42541dd80c20774055568b815a00440774e3182d238c2b44c0410c815a1e0698310ad0b091405a51c382fa470ab41d17b0b315a0611f91d4acff06349124ce3834a338ab3ec069023d235e46b861d26f959ee128824f03624dcab3cc07f0a6e04fab3bd2290ba159d61eb877f077d59ce051815aace3119c29b85108d0f1c64343566fa8a62b2ab36c5d925c71d743b892e2acd73b8c76e83871d2159a677c96678f623bfab32c24d0169598e3ae9266acc308f42195571831e55c2b2fc03b015a597600880f0acb705f410847bf8a6e4d2224bc7190f7d073606d95308393125c0ba81cd039e1e1c0e456598f2e548ab2bc205036208dc1175655836208dc6f3565188f610fc29e8fe12756422a8ffc5e30eba47faad3c09d03e9560e07f848482830504321556b80fe560a0b6d6510c36182c2ad88912b4e215c0b695fd01c655ac94756538b9612a2b28c61b0c16156c22680e909f538167028b86ac9f1a641fb836d232d57c60d895f0a9c71a64a71564d84c209741db55ed8cf257b2b25c2050f4610741fe5649ac9242641598fb8ac93098c15f8fb8ac8f00b47f456458c4a112427c4c8381b6320c472514b87be02a48a5433b867e0ceab21ce6d254159062068432ac7f04a40e7563b84c2097c2005633a53a0b92065c0cb023d123e906848ea8831d745da4abb8c6e2aea98bc1b3226547b63ae885e835f06bc8f652a5822a519a57dc00b06c52be6049809f15e7008c8cd949095cf1c749d941eb846e49c20edc1eb03b6174256dc24128812b3e0d8823b1bcd2ab644691dd262e16b43db4a978bc2)))) (q (q (ReplayFast.packedGroup 6 0x5ca2b811f081e475447c850f235610ca287c573002e003c20793370162197433286dd28ae03ec47c91d5053a489c0ce84370f9e10cc1e1850f20ee0a0442789bd1642253a287c5df0c76091c52f8a650c7e22dc38c850e91f3489c2de91d5081e10dc0108a9d133915ce1238961081e25543ab8573047a489c2de88f914ae246247cc40f047a515c91385bd12861b042ef84370872159c2548433028e0f0c3e795e114ea1dc43c888f923f2526c3ae8a62928710dc21c84a7029e12b22b9c9550ae627dc48cc5eb133915ce48c89550eae25842ef8247086e5b444af85eb240216640ba89430c7e22e445d8885116248544b389b9142612d406d857292cf177c0e88930928714e4298894292bf2554123895f0a7247b24afc9612da224644aa86c5117648544af885f1f7a24c24afc6c51176485445896d10eba285c4e58e8f0e8e26f4360807310da274248cc9550bbe091c48c91490a721d5c9008967096a526c06d88b90f6250324aac9610bbe091c4cd85eb133a284452d89192da214e44af863f0eea22ec7df88b107860f1c3c4894f0d82199400b829d2672255252dc5eb133a103c11e933723aa295c4a7895f14b60f1c3ba88911f7e14c44b34a118bd6103c21b80211422475454eca5714b6165493c886f0865296e1ba843294af10dc2cc91fb24f20d9c2194a118bd6103c10285df0c72091c21b800f003a08f4b688a11145e22442ca80f124f249841b688b911762214458911b1262284c29c84b501b613844e286fb062128be0ba836f06ea0ddc1fd87a329f206742ef86c5225a23ac45d8a21079622c490a8771135a073c3c48073262928462f5857d08f6177c21b800f003a48042cc91fb01e2182493c8e9324c20d9c45c88bb110a22c488d89311426073406d90031fd60f2ca59499d886e003c010819129fa16624cdc9611336267411e89a32da228224cec5df23aa2674504d12d142d266e4b0840f086e10e45048a0b244e515c2de899b1232156c25484a7028e577a4cdc5df048e14e431f88bb12ba22c44cd4a0b8cba25b400780210326177c123823d2232246445d895d0a7222c4b68895f0eea240c7df894f07863614136838e941325b42ef8247001e007400b8967293622ec458895d133608f4078891901b62fc437d96cf12ba177c4af8903129e52ec1c7499b881e177c8ea895f12064cdc4a749618bbe091c4b0899b141226745194a098cd219742f586c5225a22dc50591dd2d962824aec8a3a9347177c4cec17d24cd266e123899b0eae25842ef84370bd648048fd8a2d0c161b1425a8531117222ec44288b1242a26e450591e9047a24dc9d08572929b247c4a68a2893371d74519494d929a4b824c3d67b28ad25363d189690bbe498445b888d0c7618e44c381bd251a4df43bf899b01f61c448e586270bd625324c3c987133a177c93088bb242a22c445b888d086e29344d18a0f1373446c5fd81d093471e8c4b48625083a08142dd85bd0bd6482411a871101f625324cec5df24c222e48a39275130d266e21b866f003a005c9468a9d20ee047a4c3c41d040a007400b898712c5266620e8205003a005c4c3c1b103d628ba4bdca5b14223ef44b2494d848e297ca19851108ce295a48fd6d70042003c00b801d12f6261c3ba894d1372268c2ef82470f2e101ca05899d0a722af448f497b932e264c3e789a71372268c4a683d712f6177c4cc899b285a26843ae8983069657941be49998f2e26e44d182470b4314c42d0497b8cd619743b1876519524bdc4cb494d9372268c2ef8993048e003c010801d002e25349ce863f116e47744bd8999130e57644d387cf2a8d576638c93769333177c9ce863f117622c488d8757034a0f244758175133125ee4dc89a3048e25342ef939d0c7e22e48a3897b133622dcaec9659134d26662ef939d0c7e22e48a39275134210dc2cc85eb133200a4b6bc9a72bb31f3c4cb546586960f3c9ea497b886e10ec93a89a10c4a13e4385897aa73b10dc29c8531123e266c83b897a971b0f849ce49b98fa6265a491c9b9124503762048777171a03729d0c0db14592ab628795d893eb17749d0888d13e9168638c84b528ca2ab43db88b70b4218fab6ac8c30ffa04fab69d659116d57a69c3895ea7e3042c2424859880e21629e9c1a103fa4f4a10ac1fd0a720404af493f104295b4600e80172d9f047c94656c987ae5a562098432a86350c420b8e80a86347a4a1851498eba25b253ac75d14e929965108a7712e2299453a8775079214c43ae8fbe98cb17cc7888c64948b10dc0078439002e17bc52285632291540e13682e4a88708dc0d8926ca86306c4a7c494b8202252a077c437001e10ec00e80ee937326e44a750778ac203ac83b542d8c4a32a29d1c52f096a119c9d153198aee10e42f68abaa29302ac2544e658ab21c2cb224c5b847e15a47c59295149929ae2b4823f1f15234e3b888d294d31f3452a4a678c76093252cc41f288503be311855d09f203bc27d4a45886e10e42f785632a0503be38580ee937301fc03e89b8945f047c11a4a158baa45224a0c535128127d645b949a93774c641c4499d933214d4a054247848e29124b4c639040a4f5a123ca2f086e19ac32e824714d218ac2ef96cf116e22e445d91471162316c1e18a6b14ce1d8c2b7875d2d2a49d4a6589f512d20df4706834b133a) (q (ReplayFast.packedGroup 6 0x15d40238e7d1d9a51d4acd8d8d08f600ac02a80890e4e070c6548e2a9cfb15d402386a70d9a11ec734c787274a3b62012c025054615d4342867f1d8a3b4447094951b8500968888025005600d46c68e2b1ba7364c7284db19d820c6c75b4da5807615dc2bd80bf2b3d364e2ba857b03be064a6bbc3c30b82170c130825d25a63cf475d8e8d070e276a654c5750af6397264ece2f03963642152c2a50056072c6c99110990b189427f4c65a31e538c8fd4c5b89b63c8a61ec4d91e49302e00b801d02352ff6487820d26352fee31a85bf0a3a187a5f8c0c902352e3e458921510292ca67ff900109aa3ff2590c0130032046a573c3f518792b6e09b808695871dec6d24ab982de064a54ec205190929d62ef941326ed29a68ef93768b571d74aaa4519817e052c28c967c8a0f16ac2834a478bbe291a129c03904a507462f381d094cf03249ff455b8ab65b1a532c1b52ce9297e121967294bb176c9954a5b8bd258a252bc0732c8d29160a394ee945f176c78f4a17898a2b9a0f6c2df03d9212e340884a942700fcb0246298e9218a24aac43b12a9147e309851e942300fc85d4a0b860a39f2504c0cf2a6527de561802093a32e3c01049cb9b6200824ded1b50cc2468a32ac5af0ca9266e0d293d08527593414949999e2256424bdc43527f125a6312952e92cf17647344965800e53622fbc7710bed258e2ec924292c315dc64e495f81d635da4aad5cb0041110e0538442929f1884a8d494d8f6e2ff4b38494b85c6079c17249498a7e58924a1c1b128c222aa48fc17d168123e63d2939a8e4f072c04442538d0a1c9c129427d80920dc413e487b8c4a5402334c66910f6302c16182c11f0121ee3348f7b21660b1485f46698cd221ec15582ad1f4521ee3348f8f0566437a334c2a905620abc7cb42bd857a19a483082a90562428a15ec87b26a20ad415e90b890f7425c84a82c3213519a615082a72d8111fe84784db21150cd619a831f063a3f3219acff1064a3f0a123c1bd29d109063ae8bde83a748fc2e792088303103c08a9456823b03ac385856120ee1cfca3a815e820303640c0821081df09b41ef82e08043008419a811d0356283c123802103fa0cd407788cb116e048c08081d308fe4f0c52a411d848e008412080ee8203084c53380b512c6529c49f40ef866a03bc5288963048e008419a93d3103e245ca848a6881df0cd4528824700420cd4109866b003a197400b96cd0ec65a1408e8a4d127e1d74080901f0c9a410429980ef14810cd619a87cf0fa6008447c8246866b1f3c3e9802103fa091c4a181ab066a247c92e894b2c4d0cd60e9887b12821f3c01082130cd20074332801704860494394829d0669250e0e9887b12821f4c50d87cf144200849e1824692830f74334866b003a199432e840d260a4bdc1a58ca907ee1d8c5c582fb869620e417d487b848e00843e987cf10f5247e9098a7690f721ec4b793c312e123e64ff93c3140d21ee0d0836714ee1e5c20595d48fd306ac120463f84da41fa287c76306f511fe89489ec86cf0684120c10b2c4d074e12380211452074c51d87d3278628da0e9c7cf145100861b382410042143c4b7891f048e18b431f8a6f24ea22843f48a5103a608f47de96d11435074e0be875d24ea22843f48a510bce10dc21c91d5244e286c2de819d0eea0f24105847f03a61b049af8a5c8c7f09040108a510c7e143c47c891e8c7f00841208a5108620084120891f0a1e18fc50d8a51047a2524207896f0792091c00e8665002e0a7408f8103204640cc18d90288c7f0904010891f23aa18fc11e8a508c7f5b4448f4241923e007400b824123aa21ec94640758eba01d2120c91f0a1e09043e687d312c6283c8f083c918b5090648f850f040a18fc2de8241139e007400b8a451282047c56d4941801e005c056801d01e2258c520893f239a28fa491c5c706ea35fa120c19d048210dc4b18a0f0eea0f249248a4d0b8e50ac6bf463f923e007400b863f083a48fc9b9887b847e047a31fc91f0a1e18e4a7c85d30bde17a431f9227223a258c5078a4d14aa100c86a463f847e090449f8963141e293451f807f2775143e48f863903620d9c287863f0be24b9ca7c463f8042247c1b38e0d14a1143e48f899906cf008451b87d31451008648f8639048e10dc21d866b0cca177c4a680211c1a06c411c83670a1e28ac2f991cb2862182c0fd87cf0f060f5c63281f3126e05d429c8b29157228b4069855909f515ce1e1887a86cf38341b3450f8042091c2878535047206c470685df0cd6197431f889b116e28ec44684171d0208cc30580fb1952374c5198763145a1d742b090908a1f008470682390362091c00e8017023e08cc20b889b14750086010850f06cf1dc41b3450f8042091c2b98a2b11360d9e3e78a3a80531dd40d288a2804315cc2ef8247003a005c287823d0042248c31f88bb242a047c946836712f600a43e78a74924714e44a043678042143c50589a314110086287823d003a005cb67850f047a103c10285730c72091c21b801d002e047c9b985bd133a250c010896923f616543d18757145e2594a01889b12e100860078017015a18ec21b80210c4a49e452f856b06863e74491886f06ce1662491c0170cca0a7400780ad213222a449149439232182493c8e9306da166248cd1fb06ee1652287c40f003a) (ReplayFast.packedGroup 6 0x99a16fceb7004a39e44d482c505560b047668e8d1d7a1a3c35983cf17360a020cbc035004a39e40cb827700f5065e2ba857b032e064c0a542d785520e1c60b427d829a52aa0cbcdc3032e39f2133c6b30b15065e22e80251cf200d475b83711d7a01ec13686150c2e0dac1ff8d8d00730b046114035804a39e42ba857b1cea15ec2bc86150c2e00d41ff835f07fa0e7c20683ad1d1a052c75b80251cf2096c01c8da5063a37f201cc0251cf2011475e85750af6363401c81971c56072c59a40398aea15ec2e185b52c6d00d62bc857b0b82170c1b08ebb006a3b0401c827d04ce3af41dd83851949099e6c680251cf2011475b857509da3b3415382c505ae30940bf8d22829739f46e140358af215ec1b08035029600e601c8dc28297009473c85c10b86011413e8d8d05be3af41de814b05a258820a5c0251cf20114133814a85bf009473c82851da201141c18eb709da0e8c7668e8d058a19d416b80550d4e20cc98940358af215ec1b08ebb0072370c13e8d8d004a39e40228eb705be3af42768ecd058a099c01a44ed85b6588216fc27d1b1a009473c80451d6e0b0416f962100690b7e13e80251cf2099c1688e8d070e329c2178e5084cf36340128e79050a3b4476682d7054e3174138876904cd0a9e2ba85bf0b6a12b425784ef25f509f675b80251cf20a14022825b2c4636946fe827d1d7a052c167831d1d19052e0128e79290e052a13eced1004a39e450882678f623b6201cc0251cf239f42ba857b1ce900d67668073004a39e42df85b5235a3b14256848b181d00ae0128e7900923b6413e82811d7a1a3c0444025804a0b7c71540259ca2009475e802b03ce00d46fe803904c63adc183803b02a60c7474682d31b0d00d601a82671d9a00ac01c80251d7a098c2768e5103ce3adc15c8265105622cc183803b1b4a4d2c12e847b054e3a32276c147060d0ad60208f14854f19ec15382b484cf0b7c1338e2a85bf00ac01e8dd284cf13dc01580251d7a0b7c2768ec90946099c05944ed89ee13b4015857528ea3b1401c82630af23adc18385191bfa04cc42f85810ec63b6228cc02b007613dc0128ebd05be099ca5544f789ee098c183803889ef3c7c01544ed8d121a2c16aced900a71ec4768402b9d6e36340298ec9027600ac15b87e680a7363402984ed1d9a1ccc6c6805309da3b3416a8ed480a7363415b803904c6014c185856b0e723b32029cd8d056e00ac13288290fde014c6fe85191d9a1ccc76680251d7a3b5418f84f68a330adc015826510521fbc0298dfd105622cc33d8ddf1daa146415a8e8c8ad700e41318dc306161cbca458ed489db00e413182d709da0c2a16ac0251d7a0c7c74682d50d660c948da8dfc810f021c74644f79d1a0b54af544ed8aea11ec2458ec509da550a279c6ad09e50b5e2ba8682856b1a9c366426783ce394201cceb700723b3415c8575004a3af44d4817f00f500e601c8e8d0e62021e18f8ed48073009475e86170c2a0b544d482b71b1a059c1d183fd00f60f3c62c402584c60094746825d1d6e0ad404386b30072209c43082671bfa0c941908ed51d8213cc18482d71ca113ce2bc85770d12323216bc42f00f5099e35985750f8e46d41c182d7079a36340e181cb1c5639446548e6e80733adc15a826504ce00e433f8ed0810f3adc15a80251d1a09741e182630aea3b3433d82671046210c043830900f626a41a082e9024e13cc6fe8da51b864b8c7288ec9071e10bc11c8ec124e60c8c76a44f3864239442178ec0810f00e40438e50807315d401c80311d8a23846e14087804a3a340438d8d00c63adc15a8ecd0cf6099c41487f104ba15dc2ba857b09e601042b5849f1e2a23840118ec9099a370c05b813901bd13ce0438d8d1d9a098c2ba8ec509e6370c183838f03be39f2279c0251d1a09746d2803b02a6364c71584f708f6121c76484f3054913de75b82b50cf6099c41484f7004a3a3412e85790aee378c4258ed51db21ae474140879d9a3adc15a83c304c615d403982e91352021c183848b11c23b12341c47b09161234762958d1d91021e01582b504ca20a43f780251d1a378c0298ed5292e37f2029c053025e021a2b5c0410aea39a2152c6130b7e1934a78856a82973b64044c7871d9900961518575004a20a43f780890d0a19fc341867b1d8a3b4476c8ecd11c251d46e18d8d006201543938087010a11ec0e585911c550226151802510521fbc0448ec500720a946e18d77070e3aec1308e931b4a363402a814b017e36c414383c304c63adc1708aa713523944184822509e6467278fc1531ca12a9e6c68ec50b7e16d476484a9091204ec553414b824e052c04384891d9135de1528dc3004a209c43082a3079a070c6548e2b1aee072c6c68da51d2737f418e8eb69cdf0c1c1c742a59cde0a9273ec20f1c5539be2ba857b041e38ac01e8adb832611760ef8e50854b0a8c14383c301a6098c1838e6e811320a43f780891b862b6c2ba845d054a3634a3a849f1cd23b32152c031054615d42bd80550e4e0a940428e2b0386064a56dc041009636347158055054a1c9e09a8eb688bb02246e1803105463b2422e8041009636347158055026e0a9222ecec91b8620ac45988290fde184c2ba86050e4e3b3435386cd08f64bf422e47278aea51d4acd8d8d08f6015456d4089905622cc41487ef0546))) (q (q (ReplayFast.packedGroup 6 0x9c0428087004a097c2bc85770b7e170401786ed0062056c0cb882f01761afca6b8380832f15e42ba86ab06fd056e33d80850646083c72240df82724cfa05dc5790af60fb41cf8362806b15e42ba876280631cdc017c0bb004e00d404280d3062226a401786a901be056c36b803082b7136426d82a081bf26a42ba868d0062133436d845a806315e42ba91790dbe1d8c0cb402f8d5202ec01380d3062226a4302802f006a09944118843010a021c012825f0c2615dc2ba857b0b8619fc06f807b25c64cfc0bf812700620de41c082e900c620bc219838f013a555c01193a5019214041528e1281bf083c1928e448173079c05940358d12009e05c80bb010e00944d483010d52009c1b9828c804f02ec05c89a904f2009c2bc85750ec6083c01a40b982b60f4406f8275004e15e42ba876301720a363d8820f1c8d056e06f826d04e6009c0428087004a097c2bb857b02b60324328802300be0b9c1b981970d521ec418f8eb2832f3ce43d88f3e82b702140ad8197059a0a34757831d1c390a3618f83251bf1056e06f826d04e609d40698605004e0214043802504be184c2bc85770aea15ec2df85c10b8616d41e1815b03ea02440519557059e008c8c686bf0a32140433892a305ea0e1c1b18255863e3c120adc5bf0c260214295826d0c2e034c2ba85c3071e08b4591815b059e13da0adc15b0b6e37ca0cbcf13064a381a06fc26d04ea009c0428087004a15e42ba85bf0b82170c2da828d0d7e0b3c16681f50ec6021c012857506fa20bc03d838f086502e67988f3b0f0e3c3a01ace3f1c8e1e1c71a4027804e034c0cb849d006a083c22e403585ba00fc0698605032e184c24e8501017602141078e451c8238ec711867d0ad600cc46e88df22fe1fc4222847b006a2aa406f814d017237b2013c027041e3602013c0d3032e1274013836104aa0a8639e8f2284ab034c24e836109b61a7a013c0d3032e1274042820f1c8a39040138e3b0cfa15aa013c027026a237c3f8831f01be389c05c82d10d6646d46f641978176021c012828d06021b444d440bb810a021c01285bf0b8202ec12a868304aa162c39b819684ab162c15086890b160aa40428255063e3c4a12ac58b055a02141b2837304aa083c71f425581a6127412a86a9841e390234fc73d1e59095612a820f1c8a38ec7198e470d521b7c21a867d0ad61d0c8de4683851a1cdc35f458b817614622b5c6df09b61bfa281c7b11e6d127630985750c0a4bec8c6849d09fd0a3612f85790aee1bb434a86708177083c0428087004a097c2bb857b1c8a02ec28186b31c7e0b146c0803f00c6008c064828c8a07021c01280bb010a391414f82d51b020b1471f95eb051b0c946f640bb853e097c2bc85770aea00bc71282b9056e38fc6c095eb0d6651d46f68e3b017204ac342826b10521fc406f845d0dda4aba042c087004a02ec10780851c6a140c6f6825f01a615e42bb831d1c4e1ae414696150621065e15081968a0702ec043802526c6034c1a0c72d06210a3635c91750a060044aba40bb81760dcc0438025051a083c723868326c60c043d88e40851b02ec1468519059a5a72146c0bb06ca021c01286170c2a0fec0a8828d0b161462146c6f304be15e42bb86b90ce209e47ee40bb810a083c71a408581760f0c04380250de6097c2bc8577010a1ae4338827504f21a64267923b1fb9021605d8087004a1bcc12f85790aee0214338827504f21a3c16f89a8810b14642b586ad0d3e02ec0438025010a4d8c366408585be021c012825f0aee15ec13b82ef00460144366805f041e360409a80270682211441887ed051a0f24042456b810e15ac01246cd841e1a0e18e8dec8b170c6c18e8e0a85bf0aa41618ea681770f0c043802504be034c05d838106220b7c35c858b07860de4043802507da1a0a344c20f1c491a0e28c831b0cf7083c71b458b8786021c012825f070202ec069831105be1ae42b5c15109ef13dc18e8519841e389a27bc20f1bd9117672084db1c7502ee1e18087004a1bcc12f837907023f741a58503006215e42bb91f4810f021c39a80ba80630b8c15e89a8805f00c40178e248177021c107872d1c7a02ec72086e309b21cc471f86750dfe23648c2953c86c3135c61e4087841e021a195c225029a092216fc5790aee3a0a16ac2cf1bf5065e1568e8682970c5c6f640899e260cac74c408786323912029c3191e2500d6093812b015e017c6f6402b8ab212ba012c0251cf200d40a5819706ee3b64015830500a500ae0128e79006a065c1b88ebd06ee3b6404480251cf20b540158eb704b60b44279808685ab009473c8035032e0ddc16a402b804a39e401a819706ee00aa0cbc197006a009473c82df04da01ea16fc197004a39e40a580350af215d45058ed10f6201ec76c82790ec5099e39886b31cfd065e0128e79006a099c1b68ed9032e3af43d88ed10f0e1cdc7664267832e00d42bc857527a9065e0a58035004a39e42ba837302fe3b6450580528297009473c8197007e15d42bd8adb0295065e0cb8eb71b8600d40128e790c2e18542e185b51b1a04d4133826d04e6052c1b583ff05be2e3455b42df8aea15ec0c942679b1a065c01a80251cf20b7c18683611d7a052c1bb8ed90112009473c82791d6e009473c825b0e56099c04343619b86009473c803506e239f2133c5790aee) (ReplayFast.packedGroup 6 0x574414482c51929336e3e78c52992b217c11e886b20c5311e53088590d8a22dc09192f917d71f3c5fb4a6194c22d925b7c23d266d298e11e818094c318ec523c78f16964e1c4fdc7cf16f9137659e8caf09ba33224e1d12d07923a3c3ab93c48fbf4a445e2476b9a6a35444e18d6b0bbe1f7c42f926111764854458876b13f62fac70691d5244e2dbc688819d1d9e3a3c3a38c470d8201cc66d886d192927ee4e18d6b13f6177c3ef885f24c222dcaa58d6c8fbf27ec6b68771138635ac2ef876b1aa2498445b91dd0fbe2fac8ea81811a2235a420393568fbf35444fd8d6d138635ac92e8d110fbe20cc5b747df938635ac4fd87df1ad91dae6a8876b148e0f3c66d4a4799b6291c4fd8d6d0f2e1dac4e18d6b14c629841a593e717d6227c3bd946518cb4e0420691f105de443c54bc40d069631647168e53260a08140de928d07f61f648da91592c861a44a5d4a47938635ac4fd8d6d047a090c5f5929116dd1dae4fd8d6d138635ac6888777080e35443b58beb040a103c7408a9716dd1dae4e18d6b0ed627ee3e78d508beb17d4afa49c38fa63542421c0a510851dae92e8d6c8e571c644a6415d89060572343ca0915cd120e8c78918848f475412342858816042c343415d93be3194a43859a82ab17c411d81b103e1032e03585bf0c3e2fec06540158aaa04546e1815509060a1400a823d02ba154c39583c31b4e27ec4e181531cc61b043b58a471405270e12f83071385369e2aa81151b86055424182850e56057400a823d07ca120c08a85551b861e640aa82850e56369c1d1872d11a1369e39b82e4850b096c142879902bd1cae2418155022a370c6d381bd1b7a0b8c170872b0f32233c2e58f3c9b7b045424181551b86155412e87991eea057a6d3c483022a26ac0aa815d1b86369c12e879905d21cac46784750539369e17182e10d8201cc3cc89db0fae25624d5c7212415120e0ae801502aa08f408a87370e5a233c23a8473053230341f58231857a19a401f94b483cb333459a8ccb10b2329a0aac01502ba0794118823d022a15542a9873127b6149c60088cf0c0e16e42398ddb090605522c5c0452c4108c60f28015022a370c2c596230461162e2c5825b04be0c244e1476b822a1c8c4678a5908ea38aa2c5c1e5022a370c2aa815f002a08f403d80e70e623852118c1530f320c444e141e5802a155439f8723047a38ca0aacb35198a332c66181551991005608a85551c76389c391815d022a370c2aa85531c4a00542e681bd1aee181c30d823108060644336858b13f6276ca238a02802b155408a8dc31c4a389c391815d0aa608b430d8191240e35dc2dc822d0c1608cc336825b04ba00540f2876b1b7a05fc6d341e5a8ce1f5200ac0150162058a0aec1151b8615542a982370362389c11682330c3635dc2dc815d1c4a38f412e825b171a058c71f81e50e620af44d54e3f836210b40f94e3d8e461f520aec09728c205743518f349c77058c01d81609c6f370c3cc81629c6b133c25888ce9c67154c3ea44d989b22ca2715c3e51151389e08a85550a4e233c30d95f89c4b04540118ee91db6513270ec0210c6a4f5a705c60b07fd0e4e144839291ab1d243c146a78cb65a621f0c24307c24e7a02ac0550d4e2352703c5b90b761afa6e1c43b1b8537f621c843b0a4600826fcc35323550e961a883a49bdb10e421d80210aaa377a6f1c6f30e51377e291936323b614926ebd3e90501374e36886709b8710e46bb80209b632ed49488b3c9b27102c5bf4d8d881635d26c0c62d2a1526ee29d89ba86b719b43bd802306b61d526bbc5550a493296009800703313236a318bd4990b101c6524c5da81e1b7262dc7d9281e0af23b7c0090edd31662e185c1077530fe00282e8987b04ec097948294cb1054532433981f60bac19c445388a612aa60ac8d7292e08ca607c18d03dd080e02f8121023e080c740949297371f646fd4b238f8e244256dc019287d2aa608b9138954f0fdca1783fc953b196c1414247a88a06f411982472d4646d2508c5eb2a99282e60a8407185d266e1ee80050165237e121809703dd22ce0d99566857722cc15d82c1214522ce86f82b721512186203934c90972e1c60a9257185921168a38a2e908717cc9814833881a20c61eb882f848610ca415c70b20ee03ac2b0895f061a46344208c84904f153c8fe4823800e001413988a88fe30f847eb81ee8fdf22ec45888b9228e1774a65848b0f111fb6b6a8ed28fcf07d40f781b1049d1f1e90a899b02ea07423c3c19515720dea3b4cced080a2f2a397c3df2b4d11a63b685ad08d11c9e94788908dff35fc93e92248dc7107454e46cd8192047a34fc69f026604ec7a6469f9ebe04c4808468da0e63d9409a8fe08d133bec58b435586aa1d52341c625250d19fe31292f48cf7466c47f91f688ff11fc7f046518c3218249e4864e8b6f1d84901458b8ba636f43c7457786320c94836961b202515ae003932e8a331c2c07584fe8a030a441df44f780124da224ec9e325e511763ec83c088b71e8c3e78cb4818b031496443618d1a1a2c8fd42f5a5fe51ba166c00b015d0a9612181b52bed0a8693481f0851b1adc23c42758bd236f2132c5ed1b79065e034906a82b709c418383090e1a03c205dc545097e375c97a4087987e41a2042c36118b63cb2018d0d7190100be1e981f4804f)) (q (ReplayFast.packedGroup 6 0x1c1e3e7870711e6339c6748859195d1c1e4798707148e05fc3b587070d8a22ec90a88b723ba178447987df13f61f3c4e1885f01b62fbc53a96970d8a22ec90a88b10bc23a3c3a386c100e64e1c4368c5294eb14fc68f934d14ea2cf419b894897df4fcc63749c3881e03dc102823d16de0604a2b9445045e10cc010810d0222067491483c303aa01cc4e191b704ee059439d831093870bdc637470791e634745bd87cf1aea101c3cb93591222486c3e396a50e0d23ce0bf89fb0fbe23cc4e191d5047a217c94680fb0ed6036caff88b723ba25243e78ce9167b4d341919376938705fc4fd87df19ce23ce8ea823d037a4a34207938106960f3c86980f7113e20e4136877b0ec60de432e8c648fbf1f7c4e188f28fbf2cf43e788f30d8a22dc0918beb10b21f7a5f5cbf725f2347a59ec7cf11e62cf447986c513f610343e788b723ba0d2c1e7928b16b22fac5fb95d926ee2fbc21987110a4615541254beb93f610341a58b59079e4a2c47986c50f9e22dc09185e103424c7c07d94f125224f4c6b84b598c32186c1fd4b3d9b6233a254bd42127ba5a92539c23d11d927ee65e8d3f0f1e1f3c6a089fb270e33d24fdc17f0ed634fc5ac86c50f9e35049a68403116e47749bb83cf086627ec11e885f01b60cdc191894893f727ec5ac4a6f8e46389a536cd65100e34220bfc7d3099a03a469f817f0dfb339c5368e0d17ea1f3c37e8a6e94db38345fa824310be29b4538c1fd14bd29be68e88071ae929b63e78d7494bf560c519c3f92a1125b607d8a5e8dfb0f74b20417f899a03a469f8b7b0dfa23cc3e78d750f2e475468e8777081e101c3dc891124365a94628817f08651bf626680e916f629bc5368d3f12da08f43e784311aea339c37e8d1d1463101c591908c8dfb103c10281bd251a0d2c97b9381152e4c141dd90d300d220e43bd86fd0ec61a5ca4c496d899a03a4479cb7b17ea07f40d087cf1aea1dc43cb8d8d224123b6209927a8fe31b041e587908e0f05fc62846a384da5a1a26ec13520dd09ae11b91d481d309ac26e876b1a521c1c5e98239036228cc518896d07ae104c47691e9288a3dfc1198d2f018e16ec1df806911e61a8c08f926901d25662351c2390362104c11983d723d2031c2dd83bf00d223cc30d8f7f288a4a942a3947910be46d42a0809d23e61fc4351868c92db33d44308c1c8e0f34a42a4c945183909ae26e876b04d615244b647018e021c1a530c0ed26a925b64b68bdf0832177c93088b723ba332489483d30696357c670928b26ee12fc2a3951692db33246808bdf040a177c9c38d5f0f4649c40f5841d10be035c46588bb1162177c03d870b12da30dc6018289120635243d892470ab2355c29c90ca92db0f7c13680ef1296077c31f454984d613743b5905d0a9244a46644549919622dc09181fd1abe102caa595db24324fc442f871101f615246ab48518de620be35b87289053251468f47e3a0ee46b44af46738a560082135c76b09ba2fac1eb840d1c1a09ac339912906962fdc94587710f2e2cf466a88ca8ce738345da426b97d60f5c206964d036a0e0c41791290696394c43b930518b20fdc1dd84331c5a1f643bd824310be51944a08175031225b45398a710bbe03fc89e962701b203540d381a919421f8c17782f1105221440118671068a01a4339827904d640824b6d6b310bd20be5f58a6107ae1034465882f12d92fae7068c7d17d6495c6234d398f621e22688c0ff2c4d31f6706894510c22f124b5c5592a211a468c6895e89bb1a44694869112d6137431d8c7d037a4a3420c8cc919a61f52670cd572bb2357a669c34b0f4655ea63ec63b161709342f08bdf03424c7c05a80ff10bd1a464b584dd0ed61a445858c1d0d8a22dc8ee9377269a1c441918719066e34e4952854310be0bd46974b0b8d2225ac3b58bd313f6350436288b7024606842f0931f01f64f4cadb8d388d2325ac26e876b081a2c2c0de91d5251a08f463e834b25ee0f3c9c0889f07ee0edc17890d30ef6032403482fb023e1d8c34b8691225531f653091d5047a4a3442f86c5116e477407d934d26ee1c44191871905ea33842a18cd2961713744b5876b0d8a22dc0918b0b1a222fac9a383cf081a0d2c94580fb0f9e4f4c07f8d7118fa217a688c3cf081a0d2c94586c5116e47749489377167b1c4438c923717dd2c2e6d88a618f9e33a24fdd29117a525ae4b58b6492db22dcaa5885e92d71dac26e8b59081a25b44b589c3040a06f48ea928d047a2cf41a592f7079e4e04869889f076e20e454b828f0ef61d8c07686fd0dae4b549a949c3961625144fd44dd8ed6137453089c31a5234446804d1781c64afa688cd110bc24e1c68b82051abe1e8c69ac0d70f461b1445d92151162081474787470d8201cc69a8d5185ce3a841724d358d8a22ec90a874700e622c474786c1225a3a5c1f486689a2f10746af4d118d8a22dc09192f917bd270e53089c319ea178466dd387183b1f3c6a049c394c2270c60e8c478f9e347a60ec5e124c222dc8ee879727ce2f142078c1d16de217c9bb934d0e220c8c38c83371a2e0bd42a18d08983b178493088bb242a22c445b91dd183a4ddc40a87110e3234242a18d16938729846238859138532560d2877507924b1a4e1c6c5117622c42f08c9502fe1dd44e14c95881e03dc36288bb242a22c4747874719b6) (ReplayFast.packedGroup 6 0x17240d74ec1881a434a014c5e70051082e1e4820a90d709744354ebd80e6592275dc52f23fd3ade31085e906220c24757c0c32ae53a9e3c085089d43368c2574e938e9a099222ec2050c4217a43198575069606f420c80f708ba38fe3d295a48a13172c3bd850888bb38fc3c0845c9d1b0d5c0c8402f836a00ba743c761089e35fa741c7612ac13a061a893349cfb0914920487b831e21ea73cd2b72cf139d60c295849cdf0d2c44f49878e32261a734c5b70ce139462ac8e412c89392e2b09182854308dc0d888bf119a17b40c68b1105420da499a41818e3a0bc40c04e458c6a1e048b94aad8a721c645564e41898622442248559030a4cca715c4b51c55374e2ee9260854306c411b88bf0541354620e87a3040a58ec4e8964b0dc60bbc178835106a61e64b1d8d510dae374a339c439087619ca22cc76108b25ada71fd15903f219c271dc2452a1d38cea7b815e9c6300842aa8dfc8a33158428c4e2b8a5e4d22713c18b10f53896658880719d536f62a7911e9b6f10f4a98433b8e320cea6d8d1591ea5369e385896a9adb14c46b694349b1b11442cc482588a212aa00ac825002935c621e84e29adb41ec3214d6b9a260a246244d698a4a00826b2c44f0b311d0e3a1864e9a83175c29790fc8d2341dc43e86908cab188c32a42fb87a20bea69fc3df01463f9269ac3d12a55238e051844328321b6c4714d2f896613e268fd1af002934760ab873e98cb31941bd4b8b869647c41db94b118b20bc43ec8b8a9a1317ccaa74cf5ad425502674c2f10611339e0c4827706f1338662883be99b734841448c5499ab0454b2a4cd3851232f677194d3216532be0d3933088d71ddc23541f798a20ef2045c1b3011607da650c17d14f931f60e781372cb51c16382890b89fa13fc225890a8177188c05d45458a8a12fca46829908e61ae483e4c6f84da20e4632d19306f1314e2a2907c9517201c5454c518ba21f64b184c47837e23fc8cd957c982b0a441714829836a0f4c3bf8f3d083e2a3411b8233182a0454010882893331c8c600470d8be2091438648e78bae239a386c3df13311c163868704983b195c36b930897ef3fd47fd83331fd91cbe0c4872e97d7107c5f54bf58c462fbe2a292f497d706f4669928c951b1dfc20f8a8c880310741028400978b06ec6e448f38a6623ca5dad06320ea0acc7af4b0b80763f54078433b82060cea278ce4b1cae0c746f944e789ce13c430f4a498612162c18648e3a2a65aea413c82702a9234603988a890a7185c11647438c1608b2380c6c128d919562ae95b48bef1c8c2aa811511a10a2e0bf8b65051617dc3e68b0b1ab917de0bf8b6517be25446af428b851605fc2fb8d5d1a5210743d1820516ca33246438d351a0117de3e6828a8beb18b42f394250a6e119c3ff888d1ec600a2145c17f16ca0a2c6ae86c5116e34a48ee85f482ef1b1445d9215116222dc8ee88550ee2179c20381a5079244b474781d126b20e5c2fb87430cee05dc3ce86548beb05fc6ae8d5f16ca179c67093871a024754946811504a10a2e0bf8b65174608140bf8d5f0c7229345248cc90bea217c1458d01037a1064946834b01f61c046a485ef0ac6214c3b5875b1aae11b450b944900f649e45ac937504f2546418848538ac617bc6af8cc9051634041a58a4d1492188c03d870b07f62d6430a84f92a9a5802380cd5f0bea217c1458d01251a03ec664834b083206f403f870119c24ddc2a8871110a61dac82687f71162485440a8c3716b20f44945852290a715441a584bf20fa51e42e5957925151d6e38c853313f51c0648987f912224854458928d01f60d2c20c8a4d149201fc82688150ed630dc311855d07a2227c3bd87810e0201ec41c8b592b9e1d8a145c7970ee2179c20381a507924e5454b88e3122222c490a921b0f1a50940e89603072e1d6c718828b1b6e214a2facd5f19921e5c10287710bce08fc2a996811aae338468087191222101c0d283c92436236c4719603186e1b0414385f50ed622046a490a7014e540a2fac87d139e35242de8467045a493407d85f4974705fc6944a758e161cfa326c64d0e7d27ee78c9376930f040cb384829846e3c442dc953907b2028c0da88bf23e6060c455938500460eb4038c11100e11bf6a9a82e88a9310744c34181898a1be20bfc8290302152470686fd0bbe05fc5e287cf270e2fda4d0c73710d9267e16292c882ff06042a48e0d105226844cf817f07ae06d42068833176a38b472991f1260a0d2c5f78ba305e231641dd818905de1f643bd80f10ce258549df482982fe1dac0c085490dfa20a442f80db17ea07f470695ff116e048c8ee87cf17d6484c53a48298a9206040bf876b0dfa2fd4706929b0f9e27ec2ee853b22da20a25fac3d7036a20cc42f80db0a7e58ac0ba8bef0f9e25146744bef881a0d2ca328be58ef60eea37ec7d303021bf42a44bd3815222a25bec26d29762dee967830896eb557c0b145498fa634fc2ef854919b633d246fc18911bd15260c08549169708e4b64454997a615243e98d3e933309b44cc41818fa60602536c5332071291e538885e93f729b45f249c388de1ca24a4c0072cb923ce06d84b51dbe5aa23efd28b16b2148a383c0db129106060bf876b13f61f7c479870716f62d2c3e78b7d0302217caff88b710b3477490f41818eee08f40c0949f16e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b142f08775225a1d5c815c8bb11620f249e28e8e992717b46494bef8c462fba159c43b056535a66b4902aa2470f248e9415d8c42057285dc067224506063d38180949717cc5254f758fa65a12720c17f17bd361e1678d868d27051c85d44f589ea1a4a485d5d71215238e7ba88e2942f02349804577864615da159ca171c810156159805483f31e9c0fc4ec9846e4ae2348c4cd1d910cee203833a8abf157c348475b82061d6a1adc66b06b5032e2e280ca84630a7c11842758c4209d21c9c3c7072525ee4bd813ca61f06f4760928c8377103c13688a929ee06ea981ce8b052a06ee0dd9372a5ff1c64b4f51bd8e1603ac2b091bca5e72f545388ae8818f06c4063930ca5c7201c67b52cf928a2c1a963c86116854afe0699678a55f039c957430b84ee039c18548238132208a5f9c5391a9d1fae5f48bc917e61dd436587ea97e72fa429a8bf2a56f526ca398b730ab62db2957c5672c714ab65e3942716994aae1f08c2ea54b05fc951c1b113ad1006130825f08022892734c25f27ea23a241bc5eb1cd10b2e1e38c030d96020447b8837059539a605384430db6454ca814b818efe06c431b85f32a7622cc62882990c2a1ae49be45178522107c5c0834f0efe06c431b85750bda39a455d85970e5e4df48d385172055072603f81c8839b06342f696b7240a10f40e68d24a537150429f8d449dcf159c7735281a48e348a78ec6cb1e3949f610996649e331d5c3ae8f1902fd36362f58d8ca4f752c48fd4d658bd6359293bccc515922cd492d8cc2913b042c2fc4889913a17f4444527382fa2cd2649c1df2c5917e623385e30c6206ac3ba85f926c131a6649880718d11796233807f0a6e1792933d37f26cd39be1e88e6ea49b01948b04c53a48602b23ddc7970f752fbe5f7872d18a5490e030806522c9476e16791daa483102ca5248738be218840c685b710e541d668b84fc9f13070c7c44fdb816a2e227b0c1fd1795289e7af8a2720e913767b084dd1fb53f369938fcca3a71dd48e9523b889e1422261c4c301ca195291bc1391f1d272e2ae89cb0e5a37f2917cc4516c53f1629e922e9ed3424483c813b1ed13d0609981391e8104de09b8fc4a433164c576520b9f121a227eecfdd2bb1481e2f4862119c547fe29485270b72181c3274ed597ba1c645f14c439daa310a1d5c1a10bc24c7a1d4c3a90755375e37683010d2a375a8fec5330a7e35628fcc147255547de5b383c91a0546be0db91ae9ad310e421d8d68a3b300448ec51f58b8607d28edd1db1bf547a63a49320a3bf1ae4b054e098cae19647048298a3b700fc0318d872aca02ba8e6c0c305fe4fda4ddc5dd1375472e058913380c244ca8e0c60b2d7d46fe30491bea37b182c9d351b1a2da46c28d1c4bf2919464e2dd965282bb17a40ae5183a9524d9439451798e9e1e0a0f4c1e903b217428bac011001202c233fd18f0cfe46328b9c62506c145b631c9676a29348a411a51378d6a1ca2891c0c904560492888c6570e5143f6356868f0db9437e0a886f310825a4286bc2e30d724c22836d06d05d1361e01f8d86a1ab23fc1de4253890e094a3edc2ff0fb5434e03486cc87570eac2e8425389aa094a349c6932715432e9568bd8a17f340c1448c38a17700eca5550b98dea586a854ca8316be020458b50a3a14603fc0858af0a1472a540818bdc81f31bb442080f905f9426e25a908e9fbf21048e04fcf9f9e3f7c2c08fe6a1331bd43d4432f865e2f6a84bc75d16c942563ae8d28a11f18c44538817111e49da439c5c70bd21884439508b952a036c5ed507d832257f4a5c507b80765a2a836c03b1fc5418620996609c37386c6284e51847a4752622c40b188a4fc2119ca171ca1031e0638232a0bb101407f8adea0671dc4890496d81a625b2749c5ed1d2540868cd802322b25242749ce932405407e075957ea00314243bd95bb2001400e0f38b2aa003113c3014ffd9ff62a940418aec9ff701fc03e8c309feb10c48ea4edfa2b23b7a7f8c413047a091a7f6c40f08653fae2079660913f1dec1ac889e9fcb1e5c20393591fbb338c48845098a9a14249c94f1b8e3214cc0818f1a84cb17b40da826524061dec3a683ba9faf036c61945018f0214027e6c8ff27253e761388c1c9f034d345c94f7f869631ba674cce90ce133d6138831087b30f642f68cf5250138d67458e349ef73484a0087929eeb0f64987953a949702945254f6384ee013a7a9c28705c53cfe3658d309e7b008408a8dc29e731c2ca9f4eefa8c23bba370c0f50c4a1b8279ad2d7030a368a795c64106213c069b293089b7b1b8c6de8f009e4b09b44a541e183c256ca734c7a10c124c642f6818d1cd13c8e902918e9e3f03acacc4f19831e18947954f15829a53da789c549247e074c0dd87230d993c46054913688a7026c2294f05a2465a6c0aa4efbab0e058a774d61504da0bbc1844edfa7b20ff276dc34316b13b669a08a5a9dab01fc0408b1e962b01fc0408b14928708dc4a14e6d87a239b270acdfd1c29392e0718e4a9a7f08dc69f4ed38cea39da200c7a30801237e1ee88de806b1a2c01a4e2786da528a533c14d14cd285e2f68e268c1b153450b451f8c1a147a768c71f0e361c8c01086708743398c1d04ecd8bce4ca20e4c5e3039126e62f389b895f303dc57c4ec98afa5942762c3d12c2117261ed9352835f) (q (ReplayFast.packedGroup 6 0x8433ac40f01ee0814385935d2976039407691f922910e763cb8141005a05141c7840f07b61b1445c91cf228e22dc8ee8b6f0bc203dc1028e6f23e234d49469305106a3dfc3b6875721a6003c0bf87b70f661c4437d896916f90e3e20783db0d8a22e48a388b723ba2dbc3e780f7040a4e0493a91d302fe31cc9a69377138a2ad459e95d9066e31b4383935d18d505160a0840f261e4c0c01685e1119622e445d88c3110a451c45892150ffa49d40bf838f073a05143e785a11d1e1d1c0ff86c100e62ac46218c9f0bd6312c4dc8b2b0a7e036c21e913b189d168690a8c21171e2b7c686833f033601f40ba8ae3112234521cec8bb242a22c4207930f26061f3c63989a903ff1d1c0398e8f0d8207fc334843117690e3e0168141261e178420780f7071e05149c388cb116e47749bb934d1172451c93a817f081e4c0c1028b3d2bb20ccc19b9063086242cc1e58aa1135a306c383935d18310e3e0168141081e4c3c98188cb116e47749bb934d167a0ccc831843113520f2c85941458bc2483c20780f7047a3cf4b3088ab244e0f0c0738277033a0754188807329fd00b63e78141081e00b41ed8b6f0866232c45b88c310aa1ff42d08971151220d4a018b4f071e19d45b9853f01b62cbc0dd8073027e051407d8103063a0c849b98b79033a1734a788edb073919d62078b6f151225c41ed80f7040a4d745bc853902062cbc0dd870b00e64a14a5d45a18282103c01683db0866232c45b91dd16de177c07b82050ee249149bb87110b4220d433a838f851638a40ba838f10d709b460e8d848b430504207802d16de177c007802110d637f42a393810e762df2016c5df0282103c9879303280621ac0168b4f163e0a241e385a115120cfc8318431216516861e382890bbe103c07b8205047a298c455922716f2002495b819d116e22ec42a88b10732300c1a18b6d255e457a016c5df02824c3c4359403081e4c0c07b82050f2e232c92288b723ba1edc2d0802d02fe19d69c3867491b7036c29f85df0e0e267c09f4675919622dc8ee8a7f2bb22cf419b8b490e0e4d745a3402d919622ec45888b9239e177c3158ea90eba38a43c487b3006e08341648675263623748bf8445005a11ec05991148b43050498794030bbe21ac46588bb11621e5c207823d2cc216841e189530515168691385bd081e10cca2b930f260603dc1028a631156043443d818f0b42236c505837306d23f4c073915e941736342cc918f008e3f4a46dcb192d862c6a2d0cb490b422d1a435d5e912e120d61ed8141081e03dc9c08d351d8a227c3ab828b2bc65192351c19d11b50c9613983808593232c45d88b11172473c2ef862b0eba38a43d98789041a4c6c76941fb84ee063c1bf41418f9e05041e7800503f6178436288bb242a22c445b8855059230bc67c8c2705123a3c3a381ff15d6448c3608073047a100c4358bb485931b1445d88b723ba21549a6937714161c445c796a50646576419b8cef19e631e4600811515a907fe4cf874683f705041e792c682831f3c0a081ff0d8a22dc45d91dd03f60b2455191d319f22b549bb8b3d0d461c4419b870705ea33c46d38cee85932dbc2018aa283f707fc0a086c511861ff445c914722d218e420981bd2c9a140483082c9106a09b493a817f145628ec0fd875f2c2a52ec18480d30186449c49b83251a6528ae36288bb116222e48e79169116e47742f0829f0f2e4ddc59e934d0ee21c4419b870705ea28ac0fd875726f528ae0108a2b0a8628b2192d06d0a8201fcab5873d027e0c841929104926f09b418494bb018625ac36d943710d907ee136838106f605d40b7834f2c2a52ec18480d30186397465480432132210410880f103f6568241ac2c902823204351c6c5116e47749bb95d9167a4d3438883370e0e0bd463b42c983fe104c83081bd0a0259340a086c5117622c445c9147116e47742f08aeb126e4ddcaec877124ea1c44572817f156e09b416487570ec21d7c3c485092c2a1b0483694ba859309b48308413037a1404b26838106f6061c0c7834f2c2a2df418493db023239a20a0c141258d098e331866726121cdc17c414183fe41845408b5d11964d3445b91dd26ee576459e8711066e0cb45ab870716aa150c2a393db16a61504868814122de1a8c72c41ff8f9e07fc58a85e10d8a22dc45d91dd116220d490a8c25184e2a8c505877126ee0f2c0cd807d0f1a05d43ab8381167a0ccc13182c8984f30bcae88cf8984b2c5436288bb03fe2a8c2019661126a24cc575817715a92a8e9a687c719f107fe58a81bd08265934b308aa30d8a22e445d88c3228e22c490a87fd184a30bc1e5833f00fa3b3c5c7927515c63d2c699817f03fe34da612cb15037a104cb26966115461b1445b91dd0f2e4ddc9ac8b3d2bb21c4419b870705ea31e46148c250a86309a63cc8c30ffa22ec90a807d25b2066a63bcc7b18f2150c63b4ae38a7e4992551c5e10d8a22dc45c88bb23ba451c458893715462bac3d592750ee20f2caec8ae302fe1e4457285eb0aea1b043018e4524752c5658a92c7a58e2d7258ac4132cc22a0446588b723ba2c945ae934d167a4ddcaec871106660cdc5ab870716aa1c2c9ed85470a86046439f80b316a609fc58a8f7891cb177c136813f11ca01cc0ba886d2a6a0e0295cd0b906191b9e338920d10f21bcc3738308a3a7) (ReplayFast.packedGroup 6 0x1dc01680150c7609448ea8cb480ef1f3c03b42f5808a03c20f2cc95050e448a0e4c2710ce101de17a850b092e079436288bb242a22c445c9147110a00b493a817f0392337c06d8c63068232cc73895d10e8e335c60980730bd601dc4dc8db719c90d0629f80db1406281c20782050d8a230c3fe81bd251a03ec383813f067e01cc03f8c1319ae001436d8501187e227c1a041c983ca1b1445c9147005a0bd424b850b24ea05fc5018a07081e081445d801526ba339429c8c6303920e4c8968cb2872722ec5038a03040a4d74672853903921c2c08188c30ffa4a341c994ad19164ba4394868b0d323ce418892bf19ad0e4e672810311861ff445b888d2402335cb0b807f272259c41918fb08393189490a88670eae48040e48cd685eb125c285820503ca1b1445c9147116e47742f0802d270e0bd49bb89db269a2cf493a8711066e0e4c383817f12d232aa17ac20503ca1b1445b91dd002a00b431c81bd251a03ec55693ed02fe15d49bb8711167a1c1c17a854713e627c466c8ccf0bd64e4c306954d2001151e2a389690a8627ba2a3ccd1112215ac27b811e8a1700540168ad3092e103c10281e50d8a22ec45888b9228e22dc8ee85e1002a00b431c892b124e4e1c56281bd23aa4a349a68b3d24ea4ddcaec817f06662b349ae81171566151c36c83c3113e142a2a3c9272bb22b34495935d269a4ddc1998b3d0bc24e1c562875711f210c4285c9271256142c2808edf2c2a09c436b8311286e30fa285c575153e0f2c3d590b3159628448da449783ca00540168ac719821b1446187fd116e4774aec934d167a4ddc65d8711066e1c1c9c88cb90a8632da1c2c5750d0507963e781e4868309c476f41e5805a2d049a681e5080e2cc2185c8cb117622c445c91cf0bbe3aa43ae89530f121ecc16483850d4219e436f88dd0ae2231a0f2c02d002a29f41858205251a03ec5a088cb116e47749bb871112ba2564aec8b3d16761c1c59c935d0a8e150c0bf8767166e1d742a090f4802b00b40f28b35002a1b1445d88b1242a0d0424b8ca70e8e3a3c03986c107ca1074102845b01ae19a41738c0c892f00541a0841d040a07940168b350d8a22e48a388b7111a116c31c81bd0efe4df4946871101f60454b5e8cc71ada331493a8cc90aea1894931861f0a16330a1a0c02d03ca32d20acc159094d07963e7801483ab05dc6534015805a00540ea863b03c9075600a802d03aa0d049468115199a331c36288b7073b4774aec4341802a00b465a41d5802a00b459a4015805a07541a0823d002a0e74207913508650e7666086c5116e47742f08c850f760e4e38c938719590d0611e8e51002a330436288b723ba576465d40158aaa0d042e681b700290d0608a88bf1a3d075601689591682257411e81d516621ddc185840f14c622ac59d96c311362ce42ad8b36861700b459941d59ca22cca0bdc5bf250d01563bb8407092d00b6185802d0c760e74b25805504a23c4a02ac39d005a0c2c41a964b05e20bbc371835306861e8c5f58205083a035c20083930d8a22ec90a88b1116e21542f0862b024e35444e883e906821f040d281d50d123a3c0e887470f8e1dd4896867702f60e6402a831b1dc23b320eac1a51f12075403986690d824b223e0cc170f5633ecadd82bd0cd209dc0a69148872700b431d839304a20c2c3e088d79e26592a3e0d1d5168a177c46b4393805a177c1858205106a0e7420e8beb0f461b8c06b8b450686232c45b88bb10aa22344588d5107d22c5c1e38c0312060e4c14490b30eae425c191832128d61f048114341883a22ac0e9827701ce0d0246bd38716d10c2e41a802d06162d4467685e10d8a06943ba83c9225a22dc45d943b0eae2154458921502ea3a3c3a386c100e622f41a1839911fa0a1ca818c22917b0dfca90837c8fc34f3445447c181f60454a1a8b628617271436288b9228e00b493a828b144a28a48e788350c760e74185825115c2235c38d87230e5a349c17c88bd04da308a185c30b0f82073c3ab875f1da24df44828a2c8f830c2c3bf81bd083e1f840e78a0b145a1f044838ed0945b4df452c81492571282e515830b0efe06f420f87e10e5a2964086811102924a3c5054a2ba0ee11244154a0b8e061cb49be8a590c12586c2cd830686171dfc0de841f0fc2235c396830a938b00b45a8430b883e06f445f88d71156449c1854931a31e3caa41ac02d00f50e7601692e0871f0d3c5f241cf8cb209e40a2c70905f105061e38f6c805b050420780f7040a00b40a283db0f9e2dbc36288b91186451c3fe838f24ea474c0bf81cf073a06ec5108adf00e619d468a853f01b604fc07d810326e6346c2de85cd29e2181c263914522910e760168141081e05141ed86c51172451c93a817f071e09b445d88b116de178473791f11a6a394c9469305069620d43b6875721a6523c00787890d82180c7f141cf805a0504207814507b61b1445c914724ea05fc2ba91d3071e09b446187fd117648548e788b723ba10cc2f086390f2e4d349bb839d0e2206ec60e89ad167a576419b81cf27221c1c6838d0f0db617ac60082e32612088c3ec41cf80e6103c1ed8b6f01ee081431c893115b2073c3ab875f0f663b7c37d847329762aa4a1b41cf84da03dc41c838106a605d40c78edf039e1b44239819d05c63f8c35d8646935b103c07b820512d2))) (q (ReplayFast.packedGroup 6 0x8140c68d8d1aca008ca64877d1dbe01ea1a0c8cb11861ff445d88b10bbe33ec48188db0eae48142a341c7805a06c402881d30f76100403888770c7607ac2a4964b019200840e681c7186907362f688c10e5e36820e3c051005a1eec038912903a633fc46588c30ffa22ec45881ad0c7607ac2a480fb080218e460188db1a8e0acc6a741ad83a6014401687bb0c7601c40f5854901f606c4b2587a322520814200818d0c722b5c57885df119622dc45d888d1162249c576955705662a9457789030a6250cc3ab807b0e22359436682f126b64822038c1d300a200b43dd8401031a17b42ba81b10c72177c46588bb116201c469381ad19da1dd40e68c2307be23044eb809120d601eca6f8757038e3c920e6ca291806240c691875708da191c3068d65234906b62f685752d72145a038c1d300a200b43dd8071119622ec45888b9110a22dc44685df031a17b40d881cd0eae06b4676890318462304aab80731a46432421e85950c4a4e8c69241ad8802063428b83d30d0501c651484010bda06c40388ae11a46145c11b88bf14de233469f8ced1a4e0f0c1a08c2280a300b40e986390c76107c10287bb083a07ac2a487a301f606b402891d70ece110439195592412035c2e085cb24d6189c662861f0a7e1c1c28a9613220d110620f802d0f76074c02891d7035a18ec0f5854901f61e8c20e8cc91196230c3fe88bb116222e48a388b7111a177c3dd81d3005a471ca658cc702ea10f429c846912a61e241e186c1269e3034a298835198501460d681d3083e18ec01687bb03d6152407d81b10f46100410288772252014439192090b76172c93586271c3a067c39788cb1176230c45887fd088203a468088db186d1106220841f005a06c43dd81d30c7607ac2a480fb035a014439192090b9649ac2dd840110ee1e8c10286271c3a067c39788cb117622c445c91470bbe1db489484b91d2e30cc75489530f1216ac21e952d2aa512e646588c30ffa22ec45885df0eba254c36f80db2581110620f802d03621eec0e9863b03d615240d680510e4648242e5926b0b76100443b87a3040a189c70e819f0e5e232c45d88b10eda44a429f8541253603a404f857080a3107c01687bb1196230c3fe88bb116207acb2581d30c7615248699129035a03ec366805f00a203a4680807b11b603bc61b405183a6107c31d802d0f7607ac2a4964b0d9a017c869805101de01ea028c1d3083e18ec01687bb03d6152402f8051097606c446588bb116222dc44688b90bbe1b8c1a19129035a03ec3d1841d0a1611a43368e97136a26c47548e290ae21e2401b844102f21b0c25c466d919622ec43388b103a600b40d8923d0ae338a44a9817507864534aa9450b99fe565461a44bb883e00b43dd88cb117622c42ef9129035a07ac0e9853f0a7215c40748cff0eba3aa47148903087a05d4ae38c34835b074c20f863b005a1eec0f5854901f618ac49c893d10be22d42ef88cb0ade44a43ae8ea91c5222dc45c88bb0dc62b5c21e803702ea05e444688b106861dd44818789154a19e4ae38aed0cda11f436188a3035a12e4578872324d6172c90444b9a90217ec25c84bb2add107e46381d3005a34b469485df0a162b844658e29117632d40ba88b110ce20a44ac807b212a250c5148a2503620f4c546841f170224aa4acc53f0a824a04692482983a6349c0e9850b15c2232c45d8867116234a47148175196a177c84a88c71a5a00b403d8829128733b43ba89030f1a308c1e1826d039e361241ac7bf2ce217ec41a492b9a4648cc6114829945228940d883d3151a107c5c08c23247a348a285c1d3212a34a44638d2d005a08dc5378d27196a08dc5148a250a1620a46918ced0a6a1dd47df838d07860f1c0ba939f18450da61b783691165249e2ba94811c5612ccad08aee864b06241924905870a11d49654071944a01c457048dd867e334a463c7b50f7522d60e98ac8893b06c411b849c90a70f4c1a5838f27a920d693088c30ffa22ec45888b9239e18ac714875d12a6083c10687b30f121fb4960931b0fde22d23e0c7c115ed0ace96182b28f8308140d88237117e09aca3088cd13c63bbc01180a310ee0f8a3ddc1d325c11b9e0818aac8dc30cec5ff8054856717cc2ac86250892480415984fb280a399437046df99fa240c619468397022a3233bc2710dae252a28bc5ed0aea06c431c83d30efe4c64546851718a119b6576885f1d8e2bba20fc41f071e09b428081cf0dcd15c6ac795b080e34b5c0c280a528862af40d8823728c217b445f80708ab72af4285454799fa30cc1e38d4519fa30cc6a783418eea58d2038c9431e6a01c422183a30681142e052944325ae17cc0d88237117e452c0c4818307a60d04038449796f60c42038c0231b4601c2131c2372879074e3e78263005a383466081d3005a383424b4263805a074c11c81b107ba275c0bf9119117622c4706850b19f21dd44a98e29078e05d46178c81039e09b4131876329bd142e016823907ba142a287c33f078e41ba285cd9f2699125e642934c8727098c3b193de868318e4745885329a50756130865f04b619b428741d3969600b203bc23911d900b603b802d166a0054564863b04a21b1445d88b1242a07541a08ca72ba230341c981d30a920f541f28c94872700b403b8cb483ab01dc0168b3513ce27ac66681d50683) (q (ReplayFast.packedGroup 6 0x1e2470284b9867e1b2436582c712f511f62ea95e688b3498445b81232a96528220fc381121a0c221c2c08707ba05fc2ea9261117622c40168e290eba05d45cc838517761dd44818789170e1b04a6f826d1e010e160bf802d1c5226344c885d524c222ec45888b9116e0e0c3e78385041a085a1c2c02d17ad07260be8817103245a490a8c7c810f11f404381fd00e205fc2ea9119116e07240918459070a05fc2ea8071010e44640e4847d08b222dc45c88bb116207f41c1841f0f9e2d0222cc17f0baa01c431d802d024e092c0fe9119116e07244e4812308b21f3c234447d810e05fc2ea80712232072422d87cf16b9116e01692ce839322ec90a88b922d222dc09181fd02fa06849a3963f2cb5021e043802d02fe07245819441134507263e7845a810f05fc2ea92611172451ca5b802d02fa2c1a038c17f010e01c48f68767039212e42ea856f0c563aa44658e29087a22dc45d8175116212ec56281ab0eea240c45187890f1a2a7c360847d078659ba25dc17f010e01c40e488cb117622c445c88b7124a24a40fe8383042e12da25cc02d0c7606541258ca1209507260168a8e80e305fc0e49119116e048c0fe808700e2110492887cf1965110688c88bb116222e445b81fd0baa48ac4ec89dd042d01c60bf81c9010e01c41c187cf081a20c4220891f1c51110688c88bb116222e48a388b703fa49d420fc95b12ae085a1c6c7b524561dc4ae69068870b4944598430b81ce038433d91b68393021c038817f005a510401681c917520c2c192c7cf17710c2e016897d13020c2a0e4c9a3005a20cc58140878f9e05fc038808703920c940fe9119116e048c10482c9223222ec45888b9116e07f42ea922b125a24bc10b432582fe01c404381c9005a2a6c1048a91005a247448d830a84130f742ea840d036a0e3c93088b9228e55b4a3241c9864a107c0fe9119039222e48a384050881021e03887cf02fe082488c88bb116222dc09181fd0baa0e341ee824310660e14219840326220e240ce85b124da021c6108d0d0eba1b2c3c4408782464774043438d841205fc88c88b9228e22dc09181fd071a116493a8469a4a22d3a22cd119116e4774a84438d881a1162104c7cf04110c2e9a687970ee21754930830b14d108260bf802d08b60f7446f824310ee20cc0ea843308064d344d38bc90eba1dd423480a307c205d41c689670a5a1b045ba816304120b9a234c02d17921d742ea8b93279e240a22dc17f005a116c201875d13464d34587445b82fe175401684590eba268c152445982fe17541a58e53079e4c147168c5924c222e48a3840118ca533ca3293cd00920a640c981b90fb1110693a8a7e864b18ec016824b139109ce139809d0dfa0c9220fc02d0c76092c53c817d0d8a22ec4e4921503a22a421c2c24303fa0e12200c3cf0696319420691f11efe39b400e8e9a870b0f8499b8175080644f44b68218868300fc01e83808593494456f42a5961e4e1c58240718f9e05fc0388341223222ec45888b9116e07f42ea89e113ca3304915821680e305fc1a081fd223222dc45c88bb116201c457589351266497410bc77123ba17542b7862b0eba38a49bb8ea90f2e1e240bc86a10cf2219416486e511b221244568345115d01c688c88bb116222dc8ee812303fa175403883dd048610cc20193c7042e021c67c85b1054a1d747148d330f1205d436592aa80e3446445c914700e21e5c93a8b5c80e3446445c914703fa18ac754931b24ea10f45aa907700e10da620192b3128a2d721a0c02d15260d043e78bd6868300b42ea8bab0eba1dc44d18b0707ba090c978843283934acc9e38a7e838f4d9414c41ad805a2eaa0a1d25115a901c693a8b2480a358540c081c8805b1eec0a181ad0e4648243bc877d083a00b4038845b040a556406b81d30c7633542a480fb00a20e140d8923f0802071c662870713da01ec19f8edf0cee30320e3ccd5159106b601681b100a215d431c85ed035a071c29c8643116e22340e981430c76049c3dd854901f60d0428684650ba201c420e8dbc8683071c0a180510f7601c422d82050aea074c31c84b3096a187c3128cc4838f074c0388cc6835b00840a18071005a014446381d3035a07ac56441ad94a61f020a1c07103a632d2038c02d00a217b40e9863b031a1eec2008071040a10740f585490f461b8cb258353019206b4391838524121df40e3814300f60d0400789f7136e03c439d94ba868321dc102819f08b23b7a0e3c54d0c1a09a44fb91a50c0e16da0a1c051005a1eec03888cb11861ff40e382050f4606b41c281d30c7607ac2a480fb25360cfc0a18707010235120e3c05100e200b43dd87a3035a074c31d81eb0a92592c06481b1083a44a443b84010bda24fc56b85df1196073445d8aa51162300c964807b15da1b0457c8b2a835b074c028802d0f7618ec03881eb0a92592c06480fb03621b8c3d1912910ee08142008639004206b446588b7111a07340e383410882107c1b486cc888315d461887bf1c5612ccad085468683014401687bb03a618ec03881eb0a9203ec0d888cb116e22343d1841d035a071c29c8469080221dcb2580c90042073446187fd1176219c45885df225206342f6923d0682107c3ab8789269e3efa20fc639005a01443dd807103d6074c200863b0a9206c420e88772c96032401086e306a6) (ReplayFast.packedGroup 6 0x1c412189d71b8a06742018369a3d60e22166c903135109ce1c082cd06f9023607f82c88107020c13987cf03fa0e42041c08d04e60f6c1e181fd005a488c3628441116e048c04187cf08d237fa041c3db0f9e0f0c2208073075603ec0fe9223005a37fc041843102c6159c4a284051a190236139808d03fa488c3e78331928a1014639408d83fa00b431d808d049611f4219408d84e607f401892231b3e00b43e781fd24460eac20180fb01ee370c198807302a611041b483cb02ea37fc411826d2b7e02341838351128d0cc61d580fb1b8607f4911840301ee1f3c24884952ba605d424786c5116e048c1d581fd244625149e9840506620c8468d8e35216507fe0ff85eb29a512562f0802d0796072c6ff913d10da034c39b94ba8923100c07b802d0f9e11041b48175079637fc247c26d10da56fc60e87370da20d4c674447d8806488a234c07d08b72514164445981ee2bca220c5e1034220243624415a4460e464a291eb08d10e160d5962686d317840d092170d890d9e1b58f230b310c963af8e48859b0dacb41428198d6201c64c4273806200b431d840d079e58f401887cf00e20f3c206834b076e47c407b8433042e37b476288c51c120a041bc81751352251459783cb2ba5085e20683cf01ee005c7628dc31c62052439694ba802f0d2c1db8217002e53d210bd1f105e20bbc1a58e3f035a0de41bd818f030e1d8414941ada3e20bbc71680f704ee09e447f8b8a82f30f3c206834b16b247c407b92f70ac214646f681431d8a45eca47414389f23a1427d40878d961252018c031035a00b401885df042e2f3c038863b119622e445d88b11732021c5dd877502862c1c2f6818d07ba05e454982090df61ec44818b8704e62df2104c0db0a7e22141668c8282f32eec92783e1179a300c42541439776232c45d92151162177c31d81a51d1e1d1c360807310da212c3d58ecf03fe2f3454984b11dcd021e018802d042e2f3c46588c30ffa22dc8ee8071079e1f3c5eb934d080610cc04385ed031a090c0178a9300e62cf45714087879e00b44658b990f9e2f5c9a68403086622dc8ee93771326263c038863b160e092c0e78b3d2bb20cdc1968bd10aaa3a9c0438bcd0a761eac868902d170e05248b794ba810f4e4c9938fcd037e4a3c04d845101ce3d8a018c0310f9e0822018c7cf010e00c40fe82170bbe232c0bc88b702460c9422c8142864b0f74038818d0486493c4eb84332796067422042cda39e22149d79163070905e667892131a6d021e0388031010e06342f6802f00e64b7c121821702f2232c46187fd128a2bac29f80db242105e6038845b010f06342f6802f036a0f742ba863726321dfc20a8a65227e0e3c3ec829905aa37ac1c08761072100c63e7802d00620b349598eb1010d00c646588b723ba048c016863b079e0da4b26847d02f24acc9a38367006203ec3398433039e092c2aa88cf1356149c2e684c506490d9e1b389451a7911f61e7964d0e224ddc5ae8a3b19024f4c69e872d039e1c74390867105f20d3c13694ce88b7251469b4441880626ea1c2c88502ea166421e84e4864b0e3c33842178f9e0c9410b8208864b06b410bc441042e116c1c28217088201c446588bb10ce116c2ef85ed0c4a06342ca843d005e01cc1928541092216bc6884325888201c40c682170f9e116c448832488b701c40c686250bda165421e889116221d5c0168bcd1196150445d931d0d821b2c5c38b9904da1c2c188830901ca13bc893873e8883085c220845b070b1f3c1c2445b8c7600b4093824b079e1f3c1b48432888318ec0168217024e092c0388b0708822f34448920106ee2e643858e6509820be2220c6c511764854016942517760f3c3e7843310e22f5a1c8c63707ba4b4c20a877f15762994017913f0d7a123c23c43858bbe1162166cb5d100e2d0a10bc2cd119622dc8ee83850f9e085a1c2c0710f9e25145158c80864b251469942cd805a2a4c038802d14562e6210bd50915d508264a28cc082f3116c5ae410187ba09b44598bd281ab004c166408791f633e2038c7cf02fe17540389261042e22dc0918209010e035422093eb196503562ea9261117245a40fe810111861ff445d88b103860e0c23e8a01140a03fc714875d1d524c7c0ba81791e9616c40d487890972304c1e6953b10ba335c1c885410fde03543f64217841200b41928209005a25f44c0817f0baa498445d88b1117222dc9c3821684131f3c104807102fe175493088b702464fac0bf807104121754930838511861ff445d88b1116e021c1ee840101fe552c98f8a1d0b6206a40d38e290eba3aa43c4895302ea12e44358c208803552c639438582fe175403892611172451c04383dd070a0d2c2068e531c5a06d420083b718b20fdca678c651d821f64a3282d51bae05d48e3913d0f6203fc7aa8135205d082604383dd070a05fc2ea802d24c222ec4588209097a4e1c714875d120605d45c9886b174d12f62ea9261117622c445c88b7005a26244c28bc9042f085c1068e2889774e1c5d3438589760e140bf85d500e2498445b954b0f9e330225dc1ad070b05fc03883850baa12ec3e78458897700b4038808702fe175493088b702460f741c281fd11861ff445d88b1036a11f481b81cf0f9e12f451c84031c521d7475480ff071e05d40bc931f0ec616c40d48f4b29be)))) (q (q (ReplayFast.packedGroup 6 0x10c4166838d088201c400287e317720f9c3cb857511964d3445b8b03176247743d58b3d2a464ddc5d78e5b17660ccc2f5846d0752418a220c05703fa1104392812308161214b55907088830f0c5a083ab08821eac07d80732552335a20ad6a5080e486c488908c87af542442d9092871b1f3c00283dd071a30441eb83dd086210b403885ed1bfe01c42ba90711cce534c20a9066871b0f5c1ee83e107ae0f741e1848f071912f64308bb8891f25147dd8cb2859b1f3c00282cd091e315425ccb9114e22aba247c2cd000a1f3c2ef83b7079e02dc5c9938717090ede5c1894518250b3600287cf076e0f0c16683cf091e12462488bf9161a2f1c54c84b18bce2a5a248d401092212560fe880714be2b72248cc051a41123e3e78005076e0b3403883cf000a177c05b82a5091e1dc446588b723ba3f449a68407167a0cdc63c8a90891f232c46187fd117648542ef85a128422a6a166c2cd08d32b445db81fd14be33aa166c2cd119622dc8ee8bb90ee24d347e88b03151e0c8c19b8c78859b251446588bb242a0b349858ad2876f10c421683c307ba0f5c1db85750bda0f346ff90711cce534c833841508b731545c88807183d105646588b702460c742b28b828803370474e43cd879a0f867128bb6879b0cc41c6c5df17724e1c5d44331919622dc8ee8123071a16c4b13833107110e362ef838d15a6302465943b782fe1764038941728021e344778ceb176e16cc658439586e20dcc1b29279240509ce00e839483d317b413981e8872b0044004801908b10e4614483988573289c15c82b71ecd0da60418b4c8663102c82e43218e3227ea164d04b041e3f9a139d1ad29c6521c2ca800b28fa49e20f4c5ed235a5a342cc927903162a748894101836a18dc3bf8c5114c9012e01887cf03d21f3c02b81010c7600b40188433049603dc02587cf00ae01c416482730616531c190831101ce054c8cd82e90dae4ba2190c30b298e03dc384873725d23744174430b81ee09c41378e2723d24f0462383ba84e703dc47c827305260c440a982e90dae055a149c737182a5852139c8f901ee09c4137827309ee57f447f85011dbd09ce13888f9052609cc04642c99b8603ec4a283ab12e109ce385830104e50a4e07582ff04e712042cd415781ee1cf439887370da237f43388edf22b20bc4976404b80621f3c0f487cf00ae012c080c1a9080a5732025c63b005a00c4219824b00ae04042b5804b29c6069c139829313fa0b22025c56b02ea18ec0168433049603dc3e7807111f2055c13982931c620b2439d961500964ff416685e107564a9c89e404b8f0213dc2f5846f094e163c025874129810b2668e8310852715ac396882106220edc0738e8c84e703dc39e87310e6e09fc6fe83112ad20eda0abd1ad0092064483e83570c1249ea080c63b005a00c4219824b0f9e015c03882730202069c4fe876506221a5c345815702a612ac166894519ae1eac60941a786b2533a080c63b005a092c07b88f906620b3436283ab116e03ec0918dc302020b244d5961528d904061d580fb1b861b1445b88f901ee1cd439683110612039c070830b05e2004c14986570e52570c0fe862b24460eac1908945034e0404609433191f218ec016824b0fc61cf439887371bfa292418882f101ce052418595bb00265a3c70a85990ba6498445b8123059109ce018805704e64c8471394ce84e746b431d802d0866092c3f187cf00e2166447c859b0b7616f42e9860709020efc93082f11d6a22dc0918273050251b4164c2c9059b25145a042c9928a4f4c67242818e6a0424a46882084e71a3c70f41e9880610340d4c1fd0829069e3d687b11dee2192080d0e3072a43da046c0f7061a0c4417782f104de19c447f850080af07f401880710106063405b80d900ae0f843e788cb116e048c04683312621023646588b7024607f422d88cb080222da02bc7cf00e2020c1ee80b7006203641c881fd011a015a06cc3dd031a4b4c2f6834b25ee250401783790b6e3b146d64057831a4b4c2f682730eae177c46588bb11620b3463988cb11861ff445d88b10bbe1dc436c878900ae26a455a82c3058e1b2c5718c6905660a0205bc08307ba01c40c692d3006221dc2f6857500021f3c1c8846903d2537c13695bf0ebe02dc20183ed060e0c243858949115250dc00e8ee90da20b8c835819d06d102de038818d29be1d5c136839100020f742f685750866177c46588bb116202dc3ba87890d823c94436930903b21f6205bc8cb11861ff445d88b1116e048c038818d29be1d5c080829f07ba4b4c0e181fd128a34341648a1d143e28842a080ff2c4e06742d881a9034e3d2c0e688e5079a02dc06c923483d301c40188083031a0f7423487cf072207f40f4808d8806232c9a688b70246023410c41e980e200c4041818d07ba11a42ba85ed0f9e0e44219847d0ebe1d8446588b702464be400094d3119622ec45888b702461d5c24781d929f212444a28c2118b60af43c18ddb093607a2248c0731196230c3fe800125a621dc13b964f05de0bc418080230ce24c5ca0786b50e7e14b44a28adf18420cfc9da448f8bbe07f4016939903ea0674b13838901f637fc33486c10e7a1cc43c485290ee250246338d1a88fb21dc0c685ed16225adc1c0837d0c1210dc13b836711661162234c40d069656fc00b439187ba) (q (ReplayFast.packedGroup 6 0x5fc15781e9067e0a8a157c40f2606074c11c81dd2166336c151807d1f1e02cca4982af1cca480444886a516b10abe6b5943725690a8e20a8adc82832d340a08b7e8203074c11c8b5a810f021c08082ca83d30cfc57e410183d2021c3e7840d03ba040400b8468820307740f4840d00ee092c04387cf034e06d40bf85d908d200041a5930523e22504a3283951716339c1dd8b59035a05d445091470e121db4140849706f60c4440988f10eae1a2c06987891e72084436581fd17cd021e0f48077049600c420681dd00e2005c0d381012c9a17b40da808704672ee40fdc57507724d3454789830e320cdc1918bb30e0e39145d8961528ee0604338408780e204044a288cb1176219c018840d03ba01c400b8087067e2b4a043c5df006210340ee8071002e59345698a0701fe4c7c3838cdf0e1608cc66b80810a82021a080c5ed0aea04020f4c7cf00ee07a401881dd03f507a63e7807703ba07a40fdd40107ae12441e38c0515320cfc21790da83d301dc3e7800d049610bc03881dd1196177c45b88bb23ba22c40f482a3067e07ea151c5ed0aea4b2420886c11b82390ca6941e99196230c3fe88b723ba10bc03885ed0aea0cc41e381fb058e3baca6990b505460ac4157909f21ce3e4457181e904f21cf439b81d9016e255462e823317810b1e46588b723ba0cc41e381fb11861ff445d88b10bbe01c42f6857503ba19e45e48ba90ee20ee4000847d031a0cdc19994d30eae413c3c4820f058e04f233cc0b72b990cc646588bb1162177c03885ed0aea077486d8ee5197a534c208833117920ccc1dc4331816e0cc2208d2c912061b043ab8411057913960ba8d84872b077420681a7002e0d2c0d68c6502fd0e46aa29497251901de0ee839100ee59043e984e480ef1f4c1c881dd2d2a0e4403b81dd2c8200c45748b5b072a2f5233bca8b1561143e8a294aa87cf0f2c1f343918fa60e443e7850f185a0774219840f08b5143e3e7839100ee00b46ff850f0bc24acc5c9866da88e2e12287c02d03ba012c57f4491880e105ea768bf8872301dc1c887cf006215c21c8c1dd1fda1f3c0ee80770866100c1c881a907af348424a8bc6835306a433643918eea0f1c248906f0bbe232c45d88b10f22267c1569064848f1dd41e38390818f00c420b40778fa6031c0ee83d7082601dc1234417a5e6350a1ebc3d7079b00c4165cae917aa07f43e78a5f1a85031e3e983d709ca0f5c0188cf7078e0f5c1e681dd018e100c0188bd5082e350c65f966d2549031e0188ae9146e28d45ea80c7067e0a242f982cb1a610f361eb81dd04260f34287884a879b1f4c1e6450f88661f4421443cd84260f5c3e784291b8a0f3401894f287af0774b208e0d03ba1f3c3e984330806143c1eb8b93269a2e421ebc1dd1c1a1f3c3e9850f0866100c1eb8bc70cdb4d345e443d783ba0f5c2f68575078e3984511450f83ba10cc201850f08b602dc9a68c128a1f077421984030a1e19b49a684948cdb348405b8cb28a1f07f4323441188fa07a21ebc1dd2c820f5c0bf8e0d03ba10cc20184110fa6163c287966d078e01c45e343d79c1a07743e987cf07ae143e038845a87af01c41eb84950a1e34821ebcafd07ae2b72323c7751509189e41694368b671dc43cb91208b431dc43ae95af2119166e25f94f08b1f01c45fc4547a97a0dea0a2c65904e205121eec33f059507760ee83dd07b61f4c28543dd8fa607740188c2d0f9e0774018854707ba0f3c2b8cd4316b6105467b454783ba142a28bc91100a914565ea92e31a85142e0188cbe89cb00c4616401b867e3e5a006c01b001a096c12f94c501e21c2c184448f867e2ba215cca2705723d74162905e8883364c586443198222c4c5c19291182501d62ec8074872b01f41ca4409881659b21f3c5e722490e5619f80ff1ebe0e5480842aba08e3d5c1559044833705f40cd41dd8fa607721cad49329d507fe03e813e83f72b7c779840b152107760ff8ff5000a07fc2048441091e103c9818e0d07ce03dc1e181fb183e286c3b8929502fe139460f8add067e01f4218840f1c1a489ca2b8f5f0b7a0774349803d072a3f4a0fdc00503fe1024220848f1c1a0f9c20780f7078606943bb850b13824a54203817f211a2444458921b22360e5c3ab834324f21454557823d03f622aa28ad215284a338c2f58c408a1707fc2208409000a105424744e5847a22ac13b80e7031e3f4a247ce0d07862d3458e8407211a2444218921b0d46489a220c40903fe1f3c67583cf1c1a2dfc207800507ce336ca0093031a4206947068b7f000a315453b840f01ee0f0c220823d115609dc07392951fa6063c6ba444196fe31541e18afd067e01f49248f791aea266ca49933d1ade50dc94b4409805a07fa1c6c7710f2e0e321dcca6911950e363ae83b912a50da60d58409191248c20ffc7cf000a0e340ff836908b60f3c608436987860b341e7836917f22c345e39401080e5a9442d906886d30edc1b4842d834207f43cb940125dd0da61eb8368876f07f47bd42cd99d62edc4a88b3e83ff0e343e7800503fe0b345c98aff12e625d45c18177079e2e12166c057076d07fe3e78071071a0b34218842d000a11042478001079e07fc46588b723ba4ddc9a68407167a576419990631c6a2f0a0ffc575161e2f242ef88cb0f5622ec5f488b1242a07fa247c7cf085a) (ReplayFast.packedGroup 6 0x22cb2087d310661f3c038804b005a232c5dc88bb269a0ee4458921508622c0c1998323066e1c6440a83cb216640a45d98baf029a57ac844408b811605060ee804b0f9e00b42ef82331771022e03b81dd048601c42f6808b052a1f3c0ab8403003e00b41e2961f128a05045c143c58bbe00b41e689450f2e2ebc1e28b82879b32cc4008c128727155477d439180ee07747f5438fa28e45a4b2d84d314b908ce9c3823286f72c345a6880716fd0cc66ff866c864f4c8c77d42f38af606e41a681f685972f1c20a8b90858f423448a950717a90a8e5fc91d317910a4e3cf95a484cb101415192508497200caaa423383ba012c5d4420983ba012c581420384e209bca6141fb8bda46b44ef94872d19079689186c11ea5073e2038f1a83771394a5b41a983ba49840ab88bb08061f1a0abc1dd086505061e38ba8818f3f7c17e40a1a31a13e418292fc811b0254a4e4083a2b2466c01183fb06ba3b7a03bc7d300ee02340418031014205043e781dd0826073cb2688ed047206f4280838f04da00045748a371a862d6c06382930ce21dc42f394bb06121bd417988410de624dc698906d0d821cf40ab908d0b422444489817f1162224c3c489870eae34ec1c0888b08ea4a3a0abc0d304722d6c2f38771146e2ba4209964d02ae1e243ab875d070205fc8878ca9251e18948cf828f0c3e3a9c10f8d3b204a4bfa0abc8ef11ee47743fc820326ed05063e7808300620234050807703ba33dc6a181e905962d6a063c07300fe21b436d8d3081430f34041c08d00ee07740418e0d081e02849828e5323e2227c946828f05de047c063865d001e10dc0fd40c7881e47c417781dd260a0a3c946811f05220d2cadf889f1a6a4bdc07b820504da0a4c0a094bb0d2e526488740a1811a01dc04187cf03ba06ec7ce840f01ee383410281d304da500406381a90142055c0c7823303ca25bc543867502822df45b886d10e5a1d6c171896516ee1af41044157a11a243c8e7879703ba06ec7ce840f04da0de41c0841f06a61d5c1778157294a435c37d89ad286e52ea050c1d3035202842038233831e07740dd8f9d081e03dc706820504da286c56e867502822df468986d10e5a1d6c17189650b9234648a9820995524a3a0d4d40103ba06ec0398f9d1c1a08141368d2114ee2dfc0d48141034a0f243a387570da21ffc41c82e310aa301a050c1dd037601cc7ce840f01ee38340e9826d06f20e041a983510eae055c86b930905c625944d686650d7a06a43cb840715ba344c06d875b1a322aa4a1b80232976028437d873b1a161ecc294853d121203ec3fd813e835334847658b7e818f05fc6c2875d02ea00f44b387870d823c02041c08d00ee0774041840d2c820d2c982964d23e2092c673828f05de0cc4b6240838f9e023403b81dd0412092c219840301060f5c063849503ca2c32063cbf916fe0a8c97c40838106177c46581a9018e0a92104c077011a1f3c1198209080609b40ee800d1f3a09940c694df06f21d5c3af83ed06120c1c37d870b294a252457e8a77058e22a4a6e96150e4250dc23991388413100c136800103ba01c402b85750bda06341bc83ed07de0fc418483070df613ac10442c797f235bc4798d7284cb36140ba817f07ae56aca5b858f28aa225a104c5df11964d3445c8a9b04122fb2119c08d00ee37141328077011a01c40bf826d03ba3e746c2817503be21b4360823284cb371400081dd0aea17b423e87610ebe055c4368f250122076483542338eba52dc4b388970b621dd40918bc726de2b72046c50b058e01dc0ee840d2c9a08cc0e982051c1a06f444f928d0a0227fc76f96150dae09c4046896505d241b4a3d91f925aa58741ab9278846701dc0ee82c72c821f3c125846903ba10340388e75066209940c582330f4a1dec8cf84588467177c2f681b52c9a0c9c1194331887210ec0108c0b29e10c9e0da85012c9a58541328175227a034c046ccf5011909962f68e752a820994ac5809d0c121162163c50b0f9e01dc0ee82c719d60f846588e0d167e0b2e20381e5a72a2444458921524360792163c7cf005a0b1c659894517510b1e01682c7005a5ac425e42c795a6201c54742b1a69a2ee2101c323066e04f20a2c26d03ba371496f840302fe051427295aa83f7055c30185c883d309b40ee8239254605141c9416f870205bc1bd40c78eea22ec9f0902a810f03dc138826f204101de3e981e9010e01dc0e98c11261e30b203bc7cf018e021c0f487cf00ee092c00682030972077420681a7036a01c400b85ed128a07ea101cc55172602dc60941e98fa6021c3e781e9183e30840168b851bfe24820f4c077010e1f3c0ee820303d2074c62a8a3118210abe2038b2326b1080e04387cf08b6080c6ff96b11f010a8e3e38818840719dc55041e98472074c58e41c783fa0f9a0d6c1ad279a071c1bd40878fa6021a0a0c40f01ee456476f835328b104061c88a8c810f1f3c04381d300ee07740068141082606f40f48cbf039e0e3c24781bd0826074c11c863915d2040403e83cb23863e3c86d8ee302fe02cc2f58a371736553419390b30ce2433c19986f321c107a620981d3047221d4987928d19d6517c5688771167e4a5403e89ff02fe0cfc7c7869304063fcc9ae80db19b905063e7808703a601dc11c857103a601dc11c81dd081e4c0c0a083cb2386))) (q (q (ReplayFast.packedGroup 6 0x177c02b84ba82f3429c0bc807b00e231fa0bcc07b079e01c4206938123e24ac41a5930505d62d6494582872c1e429c5d28ca30ee2102c0bc8c9b02161c6419e8bff0f7905e62958ddf0aaa55da07ac3f92be5013e11b849d045222aa002c02d18c200b403d93fb000a00b403d8239165a2b046388029993e03d401487cf194500a60168c7100f600a463f86090c0e31c464f8c970eea274c4ea840f24f20e9402781cf1936067c9c1404f831e11446c6875723323b2c039804e8053327c64b80db07921dd40d285eb19c6203c443802902ea480c2ca8757087a3b2ca98807300fa326c84486db135100a694182110eae17f43d88d7123f500160168c9100f608e45968179000a41ec01493fb18e100a603d8ac100fe05fc2f381a50eea50941e48ecb0ffe36646ca8f1924b200a495d8c9b08ca166a0bfc3cf07b631c44d486cb0fad00160bc802d192205fc63f802d00f608e459685e71582274c4ea938110ea31c40d28775284a0f2497587ff13524d740028c9b24b217d40958ee082ff05e4016807b04722cb45608c9100fe274c4ea8c7f270221d463881a50eea0f2497589a926ba001464d8dcf08ce372a0bcc02d192e03d463f802d1582036c03d8239165a324403f89d313aa4e04207887518e206943ba942507923b2c97588050eae26a43fc8005209a3d1c07d91d9068245220acc17f00f5055e184807a828b00b4527414180de0ea206cc25f27b10306060812b02663ffa060d03502723f1a05bcebd1f72462c7b9408b8cc23914265401f8bda007a038c0710002022c05b8031081a47c407b80c11bda3b12060c001011602dc1e790610f9e103498291f1069605e48ef89bd2516233c000805711962e9c5cf96d3174102de0e9808b0c7600c41e78001081a0364b1e408b8f9e074c0008b95128a318a043c4490ab212a203bc1590959012e1b68366803f062caa4400180ee1f4c043800100961f3c0458a73191a007c5ad82c70281007e02587cf00ee021c53987d30002022c6468243003e4b7c0bf8d43016e051461640b79ac63cfc2d0408b80ee021c0258a730f9e00043e981dd081a20ccb20834b25ee593498291f1042e2d64177828b0f1e1464045817d016e1e5c060950d1a6a0a443ab86110df652ec0738153029221b46e186d701050306043840d06962d6403b81dd2c82085c8f8930510661f3c0d3828128ca38c40d640b7810e1f4c5fc81fd0342470c8a191b30796034c0398c55134252ea045cb0d16fe2dc4220863103fa4daa025c07703ba021c060966108061f3c3e980b70386022c00081570f2e4d6467b8571122230b4458921b0095055e00087cf02831f4c6a140c1811600043e987cf0a2902de04580010fa602dc5ad807703ba021cb3084030f9e1f4c11e8f3d01160004a2181e9254605040bf81d51d920304b3694e719ed03066b38c551ade35cc3ae8f1c816f022c00087d300ee07743e784290866090c1bd408b8002021c3e981dd0f9e0e4404580c1016e12442168bc681832fe469084170356509c3ba83c90bce20642ce83b7243605d462a8397068656fa05bc79703864d6448889151162486c40e92ad284e012c165408b87221f3c00087d301160dec3cb8391010e077403b87d30486237c00f8877016e055c201814103524d6448889151162486c40e80c118822e444e089bf1892086c46980fb072631320d4ca1b1432342c68988d31a32155419340c19806424c5f3408b8722021c0ee80770f9e1f4c5fc8d2116fe090c00f80b71ace030462a404b84da0794747400183a600c404387d300ee07743e7800110665904206834b042e4c148f88b5902fe1e3c88c88b9228e31bc1408e310729000604381dd00ee1f3c04581a90466012c2ef934d0ee20ee400082a504da08248e9895f17822efc29d889b066e0c8c5e185551e2a40b2000c1dd009601c404380010bbe4d341dc82a506621eac1e58861177e17ac19983231979091e2b08a748467021c3e981dd00962f2458788cb0546069489683c9116e2e4c475875710aa05d49d482468353022c3e7815708064d340d4420984da257c41b91908353021c0ee804b17922c3c2ef81a88117021c0ee80770f9e090c43b8dc5080602dc9a6808a828303ac4af856120ee1c2c80f867f231a0c3485d89d6816f09b405182e929ee363a045c077010e090c00f81dd00e202dc6078b93134e269493483c50fd5021e04387d301160e4465f408b8fa6021c65f808b0f9e021c03b88330599022e3e78233010f0a54045807703ba00c4038802d00961f3c1048bb9130625fc2f086c5116e22ec8ee88b1028259042068087175e0ac43b883b92bb22cf41998337176615541e68bb10a7642dc8168291029a0f5c3ab830b2b890f5e47c90f50f62585487843cda37a4d720a0c2950281021e0ee840d2c9a01dca0c8df70db6029ca708437233e0ba413782710522020c00c8086852b00c403b87cf0116090c0518157080638344198f1f003e01c42f68b8d033a0f345dc8e4f17622ebc2ef8294879b251466b89bb19bd0a563cb92da81170a543e7808b00ee07741e68ff1059b1f4c16643cd8f9e022c3e9807703ba0f8411e8433081e32fa14ac1dd011601dc12184330fa60a542068cbe878b00642aa810f1df50a5604587d3052a383465f429581161f3c119c7d307c1022e03b81dd0062) (ReplayFast.packedGroup 6 0x1274075842d047e057c08a80e305ba0f3412387c90fa9045600a856101d6057c24e8237047e10b425d800104b604548ba83cd0faa10742204115883e03ac0ac8015093a08fc000811505de04760168d2a822b00542b084370892047424e823f085a12ec12d83cd0f920e42071c56104b6004400c80e31c9607940af8625022910b6022803f02bd0e56347873e822b029c8c64015883e04543128623021a044412d8001086e03ac026869b231a008c00a826d12d610b411b8195266a1f5412d8ed10e360d74b0d8158802b0434088825b086e013401181150c4a463407586230c1246b42ad815907220054b0d841d074900560758159072200042b086f30e7e4df4360828b002a2d9c1058d02872300043ea4115822a0e4420f800109ca10dc0758619098246b40ac961b074a10741ca439184b604440868023009a10da08ac10d0222158412d841f022a008c02681e4822b096c20f8561022a1cfc368868f05ba0434088800b01d61244112858e822b09b408a43278da253ea08ac561021a044412d800104de03ac19b8023022a1b4435c871f0d6a1654a228391046e0b9c1f283c1064e10ba2cac001072b089422e87d4822b09c4137825b0ac20e5408a8729021a044407587c90b1f020c2174395821a044437886ef072915c60c1898a872b18e4850825b00460e5402684fa8abf0dc41b293348a8f10741f3452b8f024592207c8590ffd001620780048407080c00240d981b200121fcc3f90009091e12380048a33151c0024515abba0012041c0830009142e7ce800481430284002400d801a0012284d41b00090146028800487df0fbc00244eb94c20012272c5190009125e24b800484e709cc00243e787ce001200bc0170009134e45e8004899724c400244c3a55e001225ed4bb000912ee8de80048973130c00241818302001224ed01f00091256a81800489233c7c002448f9e720012243ceb7000911f66a8800488d334d40024397872e001222ec55f0009116e32a800488b31c340024441905600120adc15b000910ee31f800481df03bc002411d823a00121b7c36f000910e6732800485f30be40024437a0ee0012219d2c500090cc61988004864f0c9c002443192be0012217d5b9000910b67db80048857547c00242b185620012182c305000909be137800484ef09dc00242ff85fe0012076c0ed00090c06180800485e30bc400240e581ca0012136c26d000910a63818004883f1c2c002431186220012138c2710009105e384800484f709ec002427984f20012183c30700090386070800481cf039c00242ef85de0012209cc6f000903ae0758004882316e42e685cb03ed103e13683d106f110363988c00809f1bcc0f4400f801e013a101c00f0405036600780d887f3003c3824083801e020a028c00f00a10fc6007890487df003cb0e419f801e067a0e6c00f03990f9e007845887c3003c91d43db801e46c21ebc00f21a90f3e007916c879b003c8a443c5801e14221dcc00f1b610ede0078ea68743003c22e42a1801e0a821cbc00f188d0e560078d168727003c86c4391801e285a1c2c00f0e4d0dee0078ac286df003cb0a4367801e1e621a0c00f26450cf600795f082db003c0b64337801e48a2198c00f15f106be00781ae864f003c1d0430f801e5862186c00f2b750c2e00792d48613003c91c4303801e4dd217bc00f26b90b360078dee8597003c3ac42c7801e47ba158c00f236d0a9600788fe8547003c8cd4295801e22aa148c00f0da5099600792688487003c947423d801e4a4a11cc00f234908ce007920c8437003c8ac4217801e4572108c00f11d10826007915a83d3003c3384023801e008a0f2c00f20e90776215904283ab17342de91e483a73bb444c8e2e839f00044f441ada98a00120d3c3090009062e3bb81ce82ff1824a2d4021801e097c9fa401d81e20562007c00f000228a2007c001001e2944010866b0cde197400e8ed12ab219cc07d817f132e0e14507417f8002003c0168a50803b00043ea800f834e062c000817f004218d421b800f087610e400e85e90b8e35fc31096cd0f9a15447c5899d06de0ddca788dfd0492087c112872d12c2125c8af41a79b8603ec71887110872008421d921d1e7a000452a899726ee102c48a881d0ac9062e4e581a682ff05fc0c589cb02fe1f4c520418b82fe00843e685511bfa1c440c587d3149a295451f81a9a6ee47142d5418b804205fc2a88dfd099a19743988abe82ff008421d80010316069c5268a410eba285451f826902fd069e010843924d6062c000817e83172944000c001000905fe52a802d128a265a0bcc38f102d05de2438faa82b30c34002407b86064cb2038cd291a4610fc6924057861e0012018c4c10dd613e2014c3e505cd00160028029214e3182014c005005a2e5403d8071000a495c62b4005a14e05e402b8c7100622cb41e48775252a05640bb8005034a01ec0bf89a905ee4bac5608029192105fe03d83db02fd001603d823d000905fe03d8fed18fd05de0bc90a700ae31c40188b2d00f62e940fe83c90eea09943c9905880af01ec016805702ee1f3c5d3417782fe00b40188057160225dc4bc817682ff00b40bc8b9700af015c03d4031a14e05e403d803118e200b402b8b968063429c0bf807b006231fa0bfc07b214e38343e7817f174a201c651417f80f6)) (q (ReplayFast.packedGroup 6 0x4400b8eaf0aa23e2c11d87d304be17342e5847508da11cc00c86190dee1474263884126e64a341f68067048656042db81e880cf3b64a8e83e524ed006623984750b9a17a431080110aa23e2c2ba863304be0064033820515ce187c11a821b0a423b5c1b0864c80cf0bf489386f5277a149a00cc46d0022005c2a88f8b047618842f4825f001200640648b9d1c2a13dc3968483092d005e2a88f8b0c42097c25f814328ee51e422b801707e21bd410d84b905f9005e2a884bf28f2097c8b0888b01920464b0d8225010500462a88633002e12fca3c87d300ce15d42f48f8b28ee09241ca809f002212ec23a91a32c1a449c5f785d101b21cc48e6874905ca213cb3f8c0c813f154425f83950c46050c22b947728f2097c5f885270de61cb40f48bf50186008c8938185040e19da033c551002e188c25f8143087a1f340338be3048239042ec8583112e47749bb871127b612e4b494067802e154431184bf028610f412f81fd097e1f340338af71abe03fc3ae85d91f4233342c18b69112e048c97c82191a0a34b4201845b07a621dc98283ef051e1512033c1fd2a12297c487885f228e1d74aa840178f9a1f4c164801717be291c6af401fa4de18842f8818d0b6e0f4c1e2801e802f154431087cd0fa6103407985f100ce005c5f18a9521162eb40c6967f0b6e171c3af843d17960bbc26580d9121e11cca3c8721110a12cc29484df29d64a641b4401783fa1f4c31085750f9a03cc319825f013e2bdc20588070cde2b5c5708ac9096606d41e98e7505de07345738016813f1f4c07985f10c423abc3e6809f081a019c2a880db01fe138c33c83691f964a7c5ce818d199919e63e6855100ce1f4c079809f0cf215d42f8863304be4a646848603089e45dca1c8093173630ec1db8bf11f860a2468244e381b607f43b8954b2b06102c4058883103e4a2448b817526b21ef42e385fb0e2210f427186fb0c9910365ed8d5514e22bba164c5d90afa027c07985f10fa6019c2a887cd0eba10345f18d5515ee03fc0fe8ccd228205d469686790592225c09192f904323414201885285931d742ec85830b5610f430182c88cf32f8c57b80ff1aaa06d40ec81b3084e341494c8bf1080a0da481c440d881229c45ed8bad17961034265890f228e167610694b689971dc490f906926ee2ef4201871107a612761a587de881b2eb43cb87710c5e4c6c177890f243e41a49bb8bbd08061c441a58b592c1910263cb862f15de2a54a8481fd2909027e07985f10fa615443e68f8b0c9e181c1ca809f15ee2a5442f840b0ae50e562e681b317e2149204fc5511f161f4c3e6809f072a2f7a04fc7d30f9a027c5ed8a711aa9027e2a880f30be2193c30387d300ce1f34204908b0d222eb45ec8bcb10ee4a6404f938300be0082204c75d0bb207f406d91410d2205d41648f0d17e24e0a079c7d3049215447c5828b00ce1f34079840d081209247c5828b01e60324abb919d29d64a643ae868d1ed2194c3b3884f06e619a2206c409019255dca7584950ece475c7b44409825e50e4095c12b08123f0409c9010881304cca66412f8d3e41cc80b812f1ec903ce57b8a951506102c0be95aa80cf1f4c03380f3253e1cdc24b40f38aa203cc398852881e71cc4239846d0b7e172c2e685b900ce1cdc24b8009062250dc0238043090e15443e6863304be149c8ff86190dee09240fa83c301e61b5c6288409081a2bdc24e885f0ee2258a204cbdb1aaa10243b5440d86d20aac19782c9087e0e565388d5e86d314f416dcbd9059329c46a642aba1d6442c18f90c481e707d41e181e90dba1cbcaa087670eaa0d0c6668bad06d2329a033c0f30192046c03382aa81e703cc2a8825f05920b6c01f873101ab44bc06a8e1485b703cc2a887cd057e2bbc57b8a950c5e1e5c0fe8ac92a12243c98d885f0c4217a4206848285930b741368ac9057f04a40f1859d057d0aae07985510f9a097c064811b29d601ac445961b055631d436882db04da01441648579023601ac94f94eb0d1e18cc1ed91e906f61d4437f8427194a49e40fa82490c9d0b262f485f10ece32948eb824905910aae2a880c9023601ac445961b2aee4a7c59094eb0d1e03cc319825f2c420e54265815d0d4e013c06c96930d5e4d9430983db0be2192c14581931f9e0b2410782ab1d2d0e562f7830d1e4e0e547c5467786ba05ca2a1c7310a8519d643b83ee857f0afc7a7401f831a007ca68467384de0c422b9d66d0ae656aa338c30f0ec20e82337c7710f2e18c484691212a52243a336cf5102663e3a09bc131025e48b2094c129026d19ae1f5834b07d1194e618853d18650e5612483478ebe59fa1a2d10521860c7c87242ed8d2a0e52001d18510920d141a380030ca60bb2332c0bf00d2008a32ec2a307fd16762ce8c3d03c519566bd8d7d0c3d18fe7998f310c3d18962dd95c08b9316d48fa459d987a3d02027c6ad009d166e0168d028b2b00b457a458f8976499c05644bb80be493224ec85f15da10fc5774401857a10040de8e1a858b101c696406f80de41aa15fc133025a3d12094c131025104dea41813b026d0aee15d82c5057e4272074c0e91ab90b1616282ba825741cc7f0812b202d1246316962e848f071466341e582e6008a094cc3d290604a47fc411581d612f2071ce81268a108a00ac25b0ac20054000841f0976) (ReplayFast.packedGroup 6 0x32e3fa9147051649d458b4087867e0c8c6188c3b162e4ddc3cb8771121e308c4a69147186a49d417b828a80fb03b42bd8d911b3a199418d8d88806b192c09380c5001a15743e996b5083e09f40258067044a087c3118633050a01f406584a9010e12bc274861f006a0f1484a8efe80fb049c062821f044a1f343e996b500ce157420f827d001a0a14325804b01da12e430a861929b65914185866507de113485c88c90e621d3c3b18f77214a3a5c03e8b50878b0cfc611430b824e0c2c306854e86d3308c1e58b508617107c2ae8127018a087c11287cd2d6a019c13e800d050a185432582230f521d3c8bb854e850b12e4311830b06d21e943d3854f05090da625c83fd07f60e9417883da84fb3c8413e404b88b613042ae841f237e0314b5a8067097208941b4825b00960f145ac83a507b70d4c14243c5883e116c26084b905fa05621cac1e3246e3d1a025c0c52d6a019c112836904f2116c309841f0aba13f41118633231a17a40258c5d16b205640a8864c86d3107c18842858aba17bc186844c840f097c33086670dda242a0fdc127040d07861a8835707c90616a0289f8818b1f4c0628369097e049c311855d050a17c44e78011083e12e422d80ed001a44ac0d382db2c1a46340fd873103c2458423a83ef030a489474994050cba32d20f0c5750be218cc2908b2107b619948f481e124490b6e1b4855d097e51e4311841f097244ac0d3960d0d36463438e834703d10a162ae86230fa60a1416d92f4850b1f4c14291610b7209244e74285817e1f4c2ae8369097e188cb49929f0e5a00441248285034d0da62ae85ef226211b42a184af148a2fba16dc72d04923bd2142cf8b014107b625f86230b1d06be2ae828b0fa609247c540c5824e1f4c85181ed02420a1406282da81eb1dc43dc871901e903162f887d3024e1f34311855d0c6629c452982b31abe1d74666841f097234b443b8369089a1b5436784eb0436368c63a86c11abe17645298c3b067e03147a790311c021d8c682812922e21d240d783d303ed0da60498f2100450b6e3e6855d0c662f8c5d68bdd1daa26543cb95d90566243c7208241228e473c2ec8075296e160c3d983c302ea10f45e586fb116619d427e42858fa61f3416d87cd0fa6049c851839503da17c409086230aba18cc29b8e131c22107c81e87b10f5e41041428be314a634b466681fd0bf221dc8478d05096606d422d84f907de164434b958b18ba30ec365903a850b1f343e9812721460e5429b855d0242107c81e87af08ce1dc41428368872b356c5388bdc83db049c3e987cd0aba09247c589cf10fa07b4124887d04a702cc09090a3040e3d320f6c41f024e0924090829f025604bc07680ad279a018c1ca82d903da069c39f86f30e52195c9b284610516428c82d90192036405c1299014872b0e54136843b05c50e561458ccd23ae00621b4c12721463b544a68bdc86c32da45b18b5f0f2e1dc439542c9a4ea349c6918897020614dc2f28467111a10f4697850c831f10dc8c68430802b0054218406786c2107c1888001031e0b242248767032a0a2c8eb806685930d8421880b3031e157400083eb1e0e081c16485e91f1611541248c0d1b2e18cc07684b9039e0cdc62e81919f463ae47b7418f831e03b40c887cd083e157431184f9098244ac1b084310e7e0da40ca8d7f19161ca20c8c41f0aba188c27c861306c210c43198369032206540b585e922e631721b4c00107d6171c164418f883e157431184f90982184c00083610862073c31985ef10fa063c124830d196a00041f5889f07d63c1c3198ac9181a237465343618c4615748d6841f09fa13e489580450b16130439f82830f9a4442164cf070ece02cc8eb82071f490a3e2a78664840f3ff4854418f8956129c96885cb226504e675587b11d6503f630a86130a0618fa079c76b0a7a352204fc0170ece00442a887d323ae027c2dc85bd0be2192c44580fd05fa4754079409f8f9a1f4c00b91d70022154409c823b051633340c782070ee2027a103c7cd0fa6333414583110df649cc3cb8c8e831f005c3e991d70f9a04e4008823b199a0a2c2a88e8500331dc400c406787d63c1c03341398fa62b2400b91d70ece15444e7812d018650dc7b4412d9fce424409c907881e75474840409f86020062033d27320a9006659a927312ce49d4360889723ba56a439f401780221544319825f0aea18842f480170032019c04f81bd0ba20edc76b848723d21a6c6bf409f8f9a00443e985510c42019c5648019111617a400b8eaf1f1608ec2ba86332a3a0f943f280c102324e3cb0d8223044a01e42e883fb0e4245e203cc5230a5208945ac40678aa2006444585e90c42004400b8eaf1f1608ec3e985750f9a18cc12f8067013e032408c938f2c36088c1128243061e0c0c33885d116b23a042e3875f20d60db4437819f00f21144020849501e604b47b586cb16be35342588cfa825b30c46198b170d12496a04fc5510f9a14a439090df251a027a033c5510bd2188412f85b70ec2061c0c78d7f033e1a6c0338528813f005c2a88f8b047618843e985750f9a18cc12f809f21be019c102826d04f20fa410d8e0301e6482c06040f395ee2b5c5528415150503060608ff3205204b486e409f9f1617a42ba86330a522aa411185d111aa046418740678e5a0c4200cc5e90c42))))) (q (q (q (ReplayFast.packedGroup 6 0xe745b48d4d1a5a17d49468d04826f1fcc09f81370a6e2d7a09bc7ff0fe659e46918747251a33ea050c55d024e021c3e680c50fa65ad40f68073006a0284946810319fe356c5b18131881e1d1a050c0c50fa65ad404381270aba07b403ec1031a4d019e06296b5010e049c05982710141012e20f81a7024e031425c80cb010e00d43e996b50aba012c0ad826d00fa019c05081e3023e4a341f2951d026e40d2050c26d0c96049c062800d019612e419b841f010e1f34b5a855d015a0b7403293410c9a04f462991e9244901f609380c5001a107c0658087006a1f4c2ae8d690176088417b8cb480cf107c0d3804b04da00d406287d32d6a019c1f2928d1969019e20f81a70aba03143e996b5006a021c06584b9024e0034025815b00ce09b419b807d223e08449b989f923d245f4921951d040501f620f81a7018a1f4c06584b9024e0034025815b00ce15d413686230c66088403e86610cce0ee465a407d8aba1f3406287d32d6a107c0ac81a7009609b411080ed0aea032c25c812702b6021c006864b066e18cc03e80a10e7e503c0f4847922ca0ebc3bd874f0cba108a076c5750c4618cc009856b030a3d6c2e340a1864e1ca203ec2dd18a644dc326406784da192c09380c5001a032c25c8337083e021c01a87cd0fa65ad4311855d0142184c30d84c1079a019c03e80ad05ba019409e864c80fb32d4946951d0cda04ec09840678f9a1f4cb5a83e509da0e9c326882f079d012e2ae80c50fa65ad401a8087083e049c0d38067016607ec13c81e301da4a341b4866d06e20dcc91280bb009601f2076c3e9241619b2065c0c52d6a107c27580ed00cd02ae68294231689021e06287d32d6a021c03384b9083e17bc01a81270c461574319800d09d6032c24786c10d9e1b540a08221040e4a341f4920b033603041dc835304120bfc28c83790ebe4f34055813105160cfc60b820b162d04c68148f8f02624372103c6330aba188c06287cd0fa65ad401a85ef083e12e40438067024e003427580cb091e1b3c0a086d5066e108c1038439070a5324260837a840f18cc31196b50bde13ac0a084230442085c1d3839f04ea0bf437a86f72952081c30f82ff19520dfa13ac1a71cfe157c4648022842f18cc31196b50bde13ac0a08423066e09d413e85c10eda0dec10b803084fb0cdc17983bd0046064c1a788c91b0a0fe417f8e7e84eb0a641da83ad08e24f342e8857927a9050619b83cd223e084430b861b119213e4b2284a103262f1414b814107621dec9ea40cb824e031400684b90f9a1f4cb5a808700ce107c2758337006a17bc311855d0e62032c9b983cd0422185c30d88c909f259143b68217887a0da44b1828a81970cdc89885ef2d6a049c31186330442032c0118da3089a018c13a87290de6453c012819b251a085a13ac6330d6a17440cd928d224e009410bc3c51c020ca4748419b87d2482c78440cb802615ec055914f138612ba043c4b9083e00d489885ef018a1f3409386230aba18cc36d808d001a03b44b58023066e15ec100914f0e5244dc9834035818a1f3409386230aba088c10f841f097200d400680ed010e17bc36d808d12d6008c2bd854f0e4244ac8bb928708960edc8bc4087883e00d407680c5044a087c11196b5024e4d2c065819b07a2192c043873107aa12520cdc0c50446087c11280352d6a049c20f80ed2696003425c82170622069c04f828f05ca1b4436b864b0335085e06287d30f9a5ad4111821f044a00d406583e5083e03b42ae827109da193432591a7027a14ac10b413d8c4618cc05d80a10c26130489b85d0819704f413680ca827b0314b5a8127083e03b49a584b906220b8409e906c819703143e996b5024e107c076934b001a188c2ae8271019610bc101951d0a02085c05d854f051e53a210bc7cd018a5ad4093841f01da4d2c00686230aba18cc2ba85e9010e453c8d38729076e4592101c11f042d032e138841f01da12e406296b5024e157410180cb05fe153c22d84fd16b2118471389f88407188c1fe83f70c321e943d38203222609d40504217872a3e7c7c782ff062a3e1a0bfd0531eb204ec82840ed81da19ca08fcb5100fe348a043c55d083e1cfc36b86d1024e003425c87cd018a1f4cb5a86230c6604f40cd8159034e39fc076826d09da021c08f801300d60f3c31489f92b3605fc01883fd06f6085a08fc127023e020c25f85230b960efc10bd51d042e0b146764217868a04ec86d4087883e049c043419b818a049c311855d0c66032c08f800700d6066c27c84610aea459410b861f0dea0dea0cdc613098221041e781e90ea22d6209ec6d705a201a40d380cb023d021e7c2808721a6032e00b80ba810f021c88a8f9b06363e0a043cf911f5e0c7c7be407d8fa601f429b8c3080fb1f4c61a404b818a1f4cb5a804b0a6e01f4145404b818a1f4cb5a828b00962d7a03ecb6300970f2c8e14035818a1f4cb5a803503f6049c006855d083e09f402580ed044a087c311807d1f5a3ea47c8833f1862308c29b87b1186a3ec489582f7274901f62ae8623018a1f4c112841f0f9a5ad413e804b024e003401a81fb00fa192c07680d300ce12e410f822301f618cc0438f99027a032c7418c5d0c9a453c8d39497079e3ddc00b913681971fdc90a88b1018a1f343e996b501960a2c5b5819b16d22d7c3b886cb1a71) (q (ReplayFast.packedGroup 6 0x158c0fd80631042361c0318615000215e42bd85c10faa1f2c101837d21d20eb4127854706c5080e30b86150aea0d941ff8d2883f716fc2e087350d7e39fa0f6c6150c2615e42df85b5094e0c3439886f883a7023c15841cf8b7e16d40d7c4ad030212a20c7c0570b7e16d40c784ad0952073c0e98739035d074e01381d2839f37a40138efe835f1ec46f0418f80ae073c00086170c2a15d40c781af04da0c0461b8d2907fe0d941a581670335074e1078e2e82cf009c6e682c3055237740b38dbe835f074c01381ae839f063c3d886a91bc106de0db84db0f623ca20dbc7b11bd106be6d985811ba9053e30b86130af6023c0a780d10045066e7178195841e371a0c7ce47041e37a20c0c7330d9e39fa0bfc3171c4105ee2ac817a80733be478780391b5105ee309860509f20c1427d416f82de015a0abc37f00ad045e1c080578002015a03fc7390621015e0bd8ccb02ae015c6638015198a1d6c3e68ccc80af05ec6658157024e045c03f8057037a06dc113822b013e2a9c65a411780fe05ec66587cd199a154465a928d022e329a02bc17b19961f34666855102ae049c0e7807f013e32d408b8ca700ae10643bd8781076e0fdc1b78357033e09ec0d34117a43e244445881170bd218847c5823b19c62cd208bccc923ae00d4aae405780fe015c20c8cb480ff2eb40bd8ccb0f9a3334538815680af05ec66587cd199a055c02b8a711759015e0bd8ccb02ae049c04f80570a4232d410291d507fa192c307405782f6332c0ab8127013e045c2a88015198a073c65a820525ce12041fb83fd166a0d641ab86190f4e067c9d994790606330c29e807f08c60dbc13d943700ad05ee0bd8ca702fe00b45d6417f82ae05fcb598ccc82ff055c3bf8cb50f465564123417b8bbe055c01696ad175903b60fe88f30f5e03b20abc00102fe33343e6800102f62eb40bf8ccd02b6055c6658181119622dc091888d25f2329caac9545198e1c4439a87310216415cb138cc50b5e144429a8cc328a2029466484ab030b10f47544181800205ec5d6927d02ad05ee000817f199a00b40bd417f82b600040ab817f199606045d68a6b0aa65a046648cc70e3200d4a8e8074830300043cb817f1996102c0fe8181166a068481941819eea055a0bcc1fd02f2509a0bfc001005a25145d6417b8f9a332a0adc0011969055e56487d302ae2a3c0168ad082af055c56887d31591055e5648945096d050e30685750bd64e4c722877b07c20c3430141418b8a1042045c613011504f60008262826f14dc44e4131829257b2027c25f009d047e2148180822b09843a681e881eb188472040ed8a66426a065c5f311c50316aa192fb27560c4205dc41923e1028608580f4810f06341a386210be2120c64994d106f200bc57d407d843613240f4404b8c12382a01ac5f1047606c47ca84030ae500c62b98403261900662f48621002a15a439d85630906121a00ac07d0f2e00c400a81c3006a188c2ae80870032217c0d787d315923a0c02584bf15e22b842f483a115ae338c28b404b806a00c42ae8623002a01f4043801910be1f4c5648e830bd221ec49d8575038606bc21c8aed0b262a941368ae1083e069c25c8337002a070c311855d0c6608141788ae706120f3436887d900960b9200cc7970bce070c2be875d284605f430883c307960f24ad586fb0002100c00c8aa515ae2b8454a834b23e211a444f8b592342050a043c08700f900c603e8031010f254400a403180fa1dc431187d3002a070c2ae863301420a2c2ba85e914d626545d68e83010e2e241e5859317b2512c64f8449240205b40ce8bbd00621d7caa681e8810f1f4c5358087175902862be86230fa601f400a80a122ce063a050cbad28460f2c5c48087883e045203ec015038600d43e6862300022bdc22e8437086208fc5f181a1199a09b461d83cb24920a2c2f484490b26353200ac7d3006a1f3400a807d24422a5457b8ac9127607f43b88c4515e2004416d407d802a107c01a87cd0c4615745848a8316d203ac3b892f503fa48ba00ac0352d6a005454140358f9a157406287d32d6a00d47c589cf10fa16f403e8b6916ca107c5a88de7223a106407d840306c259b405d83c30a16482a03ec035139e16e42da887d0aba3e2c06287d30c4618cc20f807d097e45845f7888b225602ec08c918d0cbe0fbc0ab82f915ce511203ec55d006a3e2c3e680c50fa65ad44e785bd051621f403e807f0c464eec0438d0523aa34b2043c28b02fa107cad58403223a0b2203ecf8b1a9a35240be8d2310fe56aa033cd4d2b563522025c1ed2c2d00d60438035018a1f343e996b5024e188c2ae80cb083e12e400683370096019c03e820526e60fd407680a102f64582076c2bf06210286025855d0c461f3406287d32d6a00d4043841f0972019c325807d05e24a34093800d01960cdc17f80a10c9a042489b872905ca1adc0cd83ce81430bfc9b9840305e24a3410296b50c4618cc050861309d2503c076811f02620f0c14580ab283e05f4b368b688263146483f87e12c11047e1f2951d032a05fc939828a81db45cc6bf81e90e921d7c8b280ed08f1028627c8ae70aea566a03ed12710824f6c27f80d3023e01f409840678142107c033831101a6157409380870f9a03143e996b503da01cc01a8131826e349c6ad8b63251a04c467f4137826e) (ReplayFast.packedGroup 6 0x3e4188402b95ae03ac54a916b0179007e015885f003e2bd457b80eb049e2a5407e925d15ae4b7c564402b9592007c57a85d515ee00ac56b922b026500ae07e8ae1003e2bd488c88b9228e17541e9834b18ca36d457b8939005600b41278a95027205d489e91c70b0a00cc34081fd223222dc091840b090a479caed8389020e04143ce879b0e2a32ba09cc34b07a6461c87481ef23b652fa099c0eb1529007e00f80fc8143102c05040fd826603ae570813915ee03f442f8595159200d401c817d24ea03aca1195ab112e2b5c1e1840323ba4a341a591f1260a4a2c9bb8b5927ca434a07ec0fd02722bda07ec59501fa2b8456492e70072106494682050bd218842ba863923e20d2c1d080c903f21d8417d8d7f154a113c90c40fd81fa2b5a09cc7cd0b2903f6564859501fa08ec01c85e90c423f92075c3c92845007e00f8ac915ee2b8400a813915ae03ac07e885e81d700d4075413995c22b2457b92df25ce102442f401f95922bdc3cb893b04762a544038ad7036a0054204840b0142217c00f8af082672a5401c81fd15ee1dc40d0871281fb00647c540eb900e2a5205ec8cb15e9024e2f8802e81230de402b40899a8a14cc6a34085a3fa354a031cd5b15ee14cc6aa405b809e165202cc6531549014e0168c38809f3f642a095ac8093224c2894039950600e43e98a86807300e45448797005a4f9c53c40398f9e2a0a015c0011279009e0488022804b02146ea8de109aa3762001c025004e0dcc1b28003000215d497d825b0c2e18543098605083e156428a84e52cd20bfc1ff802b0f623cbc570813b0266013c6d28e2080573cb4570813b026636a46d28e18804f000c02680250aea4bec3098605235a13b416c8052804b000c2ba92fb083e00ac0018001009a15d497d86170c2a184c2bd8605004e13bc075804928ea016c012819304a239ac7118d831cae397c09d81cb058229ea012c0030aea0124a3a802b004e0bfc012825b235a000434d86170c2a1724a71836b07fe00e4b33826700b1016e0018575002a4bea02cc3130271012600180270aea4bec12d857b07de03ac00082a71b4a018c049804909e1009e01380028057016401580030aea4bec12d805b0db60b9a02dc6130af6181424f809507de13fa02cc0030aea4bec309860511c21452015c57500064bec2df85b505a20b3c01540278aea009a029c2a70a29012600a8250806f0924a14824c804f4bec30986050a29000e02b802706ee000cb338057004e0dc41bb8003006e1bec30b860500920b0c16082a901fa04e435982d5009f1ec46d740498006015c1368001004e0dac1bb817b0c2e185461981b705fe0ffc61140378f623c5a001c05704da0004013836b06ee0dc42ba85c10b8600dc1de8003004a0c0479d8ef91e1e3a5c16182c11e622aac6d440038b82170c02b802706e20dac01b83bd070609b41bb804908f6096c175800300b23c3c182804f09e6014a001ceff1dda3b7477c8681060a000c6e388690066111426b873b1de1016630a861700ae009c1b582eb07fe09b41bb80010aea059c694875d1e6e1cdc79d403780ae0004013836b06ee185c30a857500b200941ff8037060a425479d405980ae09b4000802706d60dc41808ef91e1e3c0c02c82d71d5501662df85b51c723704256404f8b7e16d425684a7029e018c75f8e5e806f096c0bd8057004e0dc41bb836b04da00dc17581590b7e16d471c873b094d00de30a861705d60ffc0008037009e016416f8c22809f185430b82eb07fe15d47718f171e163a64156875d185500de1758159000213cc01b84a300b20c4c0278dbe80b3185430b82eb07fe59ac676404f8c2a185c17583ff06263a7c75184d71a4900de0448001006e185430b82eb07fe308c676966b070e0b046c440379dba095474a402780ae00040a583730b8600dc8a6802706da185c30a804f03f60ffc7718c9d16a1013e013819a806f009c01b8e2f060a065201bc027006e00940fd819a806f11ec02b814b004e0dcc1b6825b0ada095c0278da51dc638bc6bc8eed1dba3be47008169006e10d433e80bd2a7a20ec426917f0fba09641a48447088a016c02c838b0e8a15fc268820d0c01013e1758158804f052c12d857b02fe013c01381d300ae09b400086150c2e0db41ff8c23067e2b820b3c2c31845009e30a861700ae052c1b6804f07fe05fc01383730aea17042e18dcd1b6600041368d29184605f40b382c316a20ef46ee809304fd013e0bf8057004e052c1b9869903f637346d9804f06023782027cdd5006e015c23d85790b7e16d433e826d0302129c6ec804f09aa3794222880d1ced060600084a31bba0b0c2b38563187236e4016824e82ff015c013814b06e6185c30a86130b8618148a6817f03f637346d986550582072c000826d162d05fe30a861700ae052c1b683ff06e6170c8a680270c261814136817f1b9a36cc32a82c1108d05fe0a585b50b7e12a4256869904b60c140c0414b831e07ec02b830504f2096c2df85b5035e052c0c781fb004a3bfc12d8da502fd052e0c7814b060a1ec477c414b831e07ec012805704b616fc2da814b060a09e418b8e0f1b4a12a42df85b51b4a0604256414b831e07ec012805704b60c1413c81ed0b02073c6d2814a83f705ec73941ed831e011402b825b0af60c1417f826d04f2073c0e981ed0946))) (q (ReplayFast.packedGroup 6 0x9b401880cf1f1605740a68c00819f000455f8e41065e0904a9b80668133000439685530df61f342a88015060e1bb420b8099029a3e2c05a82b5157e2f8c720832f04820a9ca93879700ce175c1918611041e3fda04cc307035a154c03987cd0aa205a44d585270c96091432481e9019e21041568099228a00c46fd828b057a0a641e1838c855b1544293861b0c3214a423a85cb0b9a01cc3e68e1501060d74201817302ea015cac0828b2b560a66000829917c50aa600a870e854f1dc43ae82a18f2e36ec7e8429980022da4147c1a12365007e000801e839b06cc0e6428584ba534c1528c5084fb08cc1c840038aea000c8c6414580020512068c02305460ac417780d084eb00040168d6084cb000482442558956019a128c0011a4d089e1528426814309b40184049814217fc024421790ae0aca024c10b01424fc462285fb103616b402441fb82be43e418341eba28e36043d68a2e83af000405280a71b8200c490583e9239107160818e79274505fe10281d682f3000405a4169a8fe0c420a5c0010295053e88b86a70d661a3c0f4414b8b360f240bd41338002235a07bc001044d016e0008133029600b43e68001083a03dcb25863700ce152407582f100b616ec2e785c10efe08e40cb911d1a0609443e28169029e09c44a54169800200c40b483dc80b7000490480eb00ce1524371964b11ae38f439a872d04a2434c02d81fb199603bc23180810061052e016814b0f9a019c00081eb02f6107410287a319962fac2cd80d70eea0694975847d1871052e0008133805a05fa080c357029604441f340b38002152419c964a80cf00040998d4d038a05e40598b5f0362019c5768101048a17c451e85731986352431082a0838b00045ec806715da04040598f7516bd02ce000806715da04040598bd9038a29ac6a441c5800205f4080806715da02cc5ec8d232d024fbc67d41798002019c5768101080e348cb408cfa81670684000810103fa084c3e68d4d219616ca044c631284e05e440b87ad1089019e0008cc30202005400081331a9a019c05987190206351404489fa8177224c48995d880cf000405d8d490266353431781c517b2040410b80151a8a1e5c3b8806719f608a4478890f12a61ee43db83c31a46100c38891d506964a2c03c4229a28e167498d4067800202ec6a481331a9a1e5c3178407243e2ff403342178aa2040205dc0010202330c00c81011f16000410b81010266330c6a68797038a2f6409380170ee202ec90f87b919f6348c20191f081770004080823b16be17a4310891119c633ec05d8d22842f000408081331a9a02cc00a875b1a890716000810114e21f346a641338f9a0406000810104522f64099925719f504ce0008d23000204041148bd9026625146a64133800208a45ec813324fa44a4661413380022bb41148bd902021e8c46588b702464be467d95590efe071405941018002352a059c0011a8d0166000825080a70004ac4403580020402018c0011846000401a8b170062095402c9129181900c6000803100a62e240fe925518710166000803100a62e2461c8945187500d6000803100a62e2461c81c324fa0eac07f8aa4806300040188059186e05f413e8c350aa209d43da8c0d006a005409981c31d2e1dc4a1195ab042e308c1e1920b08061c4424e4059800209f461a855104ea30343cb80350062070c4d98f8b04920a3c02c8001006a00c40e189b304ea2a943cb8c0d04fa30d42a88f8b04920a3c0598ffb002e118c13283f708320a12147c285037a050a142c0010386305c1f482ae84fb000400a8c33006a2a943ad8274820b05f408240598002005402c4031800200c413e8b888063000458b823b006230c400a8c3304ea26cc6068267186e09ee0d8823b0be21dc42b9959d08060f0c19e403180022c5c2f882750ac609ecab18f8b0c1630dc13e8b89036200c213ec00104ea00d45388aa484f7000413a8035162e2a9411d8a71171100d613a827d04f6000461b8fdb184600d4b408b172416508a13ec5691f1609ee00082750f2e08fc1228b891caa2c5a13ac0010f9a30ea080c6e30cd60402133c6210032558a132c0011845098e01d803f062108a6000822884c31d4c3a5815684b3045410440858002021429f8bf283bb15e433181dd109d095e0008d0284ab000460b4247800200b46a940f380021d74079422b850e1252114c02d1a95089e0168d5884434af4676421798760a2c58b8a2f02fa4db2106c3a3075a0242105c4770ba201b435f420790ee0992101c7d30f9a007a0fdc05f23f21b340ac41f98c324df20a7c6d7058e053a013c877004d031e064822915ce031a0f7cd2b2b4634920f0c1e102dd07b60d9913303e9078e1ac8df883230aec0c841d3866e379a0e7c6b529a9072e2dd93b6836f23e40f4404d8ace12a40af804d0041066e1b1835f05de09dc011417782ee066c7d441af82ee078c0cdd0ff0916440a0bbc1771f4e12348804177891205da0cac2fd224e50720c9cb2909ae136487d418fa17a40d418e90dc830311d4151417f8f9a34aa0bdc02d16cd05a601690be82cf0adc99f414f84721f2a037c06f0ba1052e0738672827709045ed8bd917be28545f0413982a20f548ea957682673f5c5524107854a0f02082c0db11ce501c21f888881fb1ba43d440bd880621e43b44033860e) (q (ReplayFast.packedGroup 6 0xfa41b2815507fe02da025c001002e00542a8800d2532001421486950602010c263861b0c32184c0d6872d0c660dbc02580cf04da09bc1738cb50412096447c875106ba1bfc8d58199004617c49d8847503b5033e2a8929900ce00548c787cd006219a404580cf04ee015a067c0010506581c70a819f120e366c05bc4211cf606ba045c00129ca002c141960706ca4d1488484d28097012c1368277007a004c14d8dab120d012e0008cb504120d641ae803d04de57ba01ec02300d2385200bc057001a024c02186070c66184c00283070c3203e400a855125321cb403386fb0f9a005c23985290d7602dc74582e907860f7c02585e92a860a2c01e843f041d012e2a884730a521f34327804b074a022a05bc55108e614a430c86130f9a05fc1a5801116b20594325804a8127213c17280308117154423985290c661afc2e8820b29a6088c0e084590021012e0008473044a109c3c08e4507661afa00bc0430c0e18cc3098005060e186407c80150aa2003494c81ad0e5a1f341b7835316b2024c327804b02be080c00b81292a86022c01e404b8002012a049c5510b72192c294811705ca56f494e408b8002181c3e685510c66193c045804b844a012c3bd842681170004183929900ce154400a815f0a52080c008847504764a3414580f3053a10fc05b82e51865012e00086130a3a022c11285d10062109c1d982e48087000400281ad0e5a003494c80670f9a154400a863328f2148c29385b90b9a172c2df841706de010c30e874b0ea6086c37f9543196a1424000826d04ee00c4049837102e6067c73d8425035d010e2a89479000a06b4396852706de148c23a85bf0b9617342dc800d0f9a18cc0218301009600c402b809306ca0dcc3aa409398a219a2025c00104da09bc65a804b05460d641ae83fd033e109a048c3530cb9012e3aa865d0096277c3b340438e5a154429385230b7e17342dc9479001a18cc045803105ca0ba40cb83d100ad00f694c80670aa200f4021408b853e46d442740439fd23ed47a48f931f663dc436586c701bd00f694c80670aa2295c01e80430d961b1c24690eb200a42ac09a933e808700042a8929900ce295c01e87cd200e42b4876910d026a0adc18f82030062431c2a982e91c9a0c8c0bb403d8912122c8779009215e04d43428166800b1cb42a880930a46181c0068305007a001405f8e85002a02441b780430c9e05240988adb2ae6252435581570236186c30c8223044a022c1fe8362808700043e6800d060a00f4048836f0e5a154404985230c32001405f8e85253213d406980670df600542f485f11c0e1aac03480cf0086443c55c87870aa6197472680d59cf605da067c0010bd2381c02b864b25321f341c083c3019e080c2a980b51c9a090485240cf8c9617c42f480670f9a154400a80d481231cb42a880930a46186c3098607001a0c1401e80051d0a105c04885f10c96045c02b82e90cc60f440674117857200c2067c0012c660fa2048c001017e0054319864f029204c456d9573019e1744111824903b606d40488ea528fa045a067c0010cc612943a882091969024e0068305007a001420b8429253213d439686fb0aa216e423a847306de024c305864f02924e3a049c47308ea16fc2e585cd0b7200f405f92990aa2033c17282e907860644073834102920a747c5865101260d6a0c8c5cd0b7202fc06980670f9a154400a8203221e171c1308bfb0c9207c406ac28b0d22083a067c63300623144427403d84ba398c0674005860a154400692990e5a14a429391ff08ea11cc30386190c36131c002825d1d12398c42789ae800b00041b785cb0b9a0c147428417085213d400a800501ce0ac4122803d01721bfc4918259196902e6049835506b646aa049c76706ea04540b9403d80020ba40b7803104b20da40c8400580020dbc2e685b9060a3a1420b80152ae6443c01e8249046a00140488ea5232e045a002c001078602e41048cb50126001410680cf909e00c205cc3c303c60e7c049c00105162d4484a8220807b015c2dc85cd03ea172c04983df03ba00c2006c551002a00f401d872d013251ec56d800d1c2902660a3815323fd00f601e8301007e1cb420b80990aa2005405c80cf157e02b49a584750a51033e00a86210bd2033c2418ed8819f00042a88f8b049217a43108c012766143c195821f0c3209b41fe8cb4817300f401f81ad0e5a154400a80b91f1618840f381d903be324c91288b32766389c30d84c703c902e601e872d082e026400a8abf0aa206b401f815d015e017c06a4041800200fc8ff805f015e09b48eb8767025900f60d6872d082e026410187cd0aa20054319830700823e2c8ff8abf00be45bc5f891d5013e02e42f881b12ac621dc302819f032e00f404e8fd3006102e603382b50df64dc41458ea507863f141074041860e06b439684170852026410180730df61f342a880150c961924067803d00824514301809f0022019c752823b078602e416983d1051603cc107843f0555083e000838d1aa903ce00080670a7a03cc5b08ecb19f9033e2a880cf00be299c9c7916f00420c0c30c83a5013d033e2a88c010a52149c23a8841015a2b3c008409981321a543968001007e154431980cf1eea02d40a6864b2a0a14a42e585bf239605761368056819f00042a987cd0aa200545f18771175a) (ReplayFast.packedGroup 6 0x3dd42a98227046a0a6c8f180f4807b0054004862125f6181c2a8846d0bde4ecc39884a680170054004862125f6181c005938328f6152a005c0150aa2002430387cd00ce002ca3d85270e2200f42a9815302f20ab414d81a901e900f62a880090c0e0054022800b28f6149423a85cd0b7218840788b0b015a09b416c876f0c9207ca005c067001200543e6800b0aa600f40a48179055a0a6c07a843f0ee21d749dc82b30d96028201ec00b0aa2002432481628017005402280f1017e154400482030c9204ba004c01500120304021800b000a154401e873e808308ecab1403d81820024002803d0232056400a80090a3e1c8438e80c10c660544020809e807b001401e40c18012002c2a880050f9a0054319811328da1c4438e87210a3e00740a4815902a2015c020c25b04f209dc1518308803b154c7c58efd001b05e403382ad053606a47204009801600142a8873f001200540068553159e4a34101801d0062014415c84cf018219a40208b0a803b002400682050aa6002c00285510e7e1c8438e825b002a18cc138826d04de0c2404f84c700390006000811c83df00040f742c5800239ea0f0c00103c10b0e00087e68277000409d42c180023d82074c00101d105ee000817a817b000405e40638002018a01bc001006d013e000804e81d7000407542bf80022b82015c00100550aee000859a8157000405542538002094a15cc00124150ade0008360856700045d642af80023332071c00101c50ab60008bda855700046954071800201c2153c0011c790a7e00084d2853700045f14283800249f2130c0012a3909660008ed4849f000454a424d800247da124c0012115090600090a2847b000485f423580020cba113c0010481089600083d8844700042a44221800257ea106c0012a8d082e00091e0841300041f141f58002093a0f8c0011485079e000899483cb000452741df800209320eec0010491076e0008d0483b3000450641c1800235520d7c0011a9d068e0008cc4833f000467e41998002354a0c8c00115e906060008d5682cf0004663415f8002356a0aec00116c5055e0008bdc829f000467f413580023562096c0011abd04a60008d00823700046ae411780022d8208ac00116cd04160008b4481f300045b440f3800233b206fc0011a4903560008b50819f00041f540b78002332a05ac00114a502460008424811700045f0408180022ef2034c001179501860008b0880a300041f4404d8002109a025c0011ac100a60008d2c801b002c00285510e7e1c74004825b009609c4137800d0a4a0604181400d80020134004800b000a154439f872104b6012c028857904e2086c137826d0e3a1f3400a86330c36131c28d800d0fb601a43b391d711f2109c1fd808306ba1d4401485d10c9638dc096820280530004030806d036600a2034c00104b61bfc8f4811522ca089c5ac404d8002012c0059299014e3bf478882488097000400580050aa21cfc390871d0012096c3e68015009611b42f79383094e4bec34d91ad03d238fc1a9842716b1012e00580050aa21cfc004804b009a0914ab1404d80021f3402687210e3a096c2a8863300ae42c413c9513043607a4309861b06a600345ac87db084e05841db864b226501360008551085a1c8438e825b0f9a057c3ed805704f2086c0f48d9b0122186ca89404b80ce002c025804d0d9600c2026c20300ce006c018404b800a005401f8fd501e200f600881588037020400d40098016154400287cd0e7e1c74390803d02b2437c17e85b908ea11b4004864f009615442a9823b040602b415f404b800a05642a8801102be09140ae80b0807b000400587cd002a00f40208067231e00c4365804b1616154c0a984251cf6421a025c0010aa21f340258553084a0352025c0010062005410194691a49010602292991dfa20b40a980f0807b00041368cb48017154400a800b007a0104263804b0406013416e82f5057d013634786dd21fa1ac4294404b800200f402084c50c36186400a800b0d1e154412d87cd0aa626ac36e82dd02be39cc0f4826d001a32d2020c5512ab500f639880010016154401e8203009601340348f8b0c9e558c2dc888b2c36004404f91d504da010490583e909b901a6026803d00161544008809f023208940348619108209dc1d283e680d31a3ca3c826d0db90136025800502b1012e01e8015008701140d1403d8002002c36085510f9a00542a9803d02923e2c05a8be30482390419791e2807b00142a8855300161f340ac80570002043c089825b007a1a3c25e91890dba445ca3c961b04ee186430d802101160d441eb8e1680171a3c2a8825b000a005430686cf061a1b6c23685ef1dfa1cc429185290c36131c02181591082012c0a68113009a152c005808b06ba46ec11e91ac80971cc42a8846d0a46001400a860d04b60c3477e8529098e010c0ac88410022027c1a98078808701140a480f0807b0b440a740058e6e001200bc53d0209003600083ff07fa0d642134005801a001439680430c26186430d84c7002e1a54180804b016e057400086bb0aa211cc2948e8b007a32d41ff83ad07f900f600085510f9a14a47458069035a18cc13b803d011606e4756834d0776174432e84250c96154c101836909b902de00084730aa24a640338015231e1f3435f878102ba00c433494e507c6)))) (q (q (ReplayFast.packedGroup 6 0xc04782b1235e00ca001c569003a054c0018e850e7e1f340a3803b0186097c01981d3235e0bf41b39116806705e40028024803b15a4039825f000a005400e8f8b00661bec39b82b502c203ec02f80c922de0494b40803f00ce0104051820700623a2c104823080830a2c3e68005002a01043b880431a82045c0cf83c9041d010e0d7815d029e0f24ace4041838235040af403f8bde129a019c003003a1f342b48f8b000a0054504825f0c66058418882630e7e017c064962300421b04092857b0402511407180c702ea060c32283cf0eda0a2c3ae8966804b0964005401d80061f343258649003a00360398245047e05342b48005002a0c4439f82dd2c461b04a2e8031123200f4006828b00221dc43ae80432772019c26d84d5011e3fe413f8334803b01cc122823f0f9a192432580050c661bec39b8417003a0094053808f006200f401f8757244a05d4019804100c24ddc1e592cd1221010612f9377122a015c40e824305de035416282c125b900ce3b885750602097c12c879700ae090c17782c500660b0489080fd0e9e0674307403f807e490412c403d8536057c07c810b038d00963e6823f029a000c2b48005002a019c52d86ff02ea1d5c0128017007a00fe3b882a0807b0a6c0af810b0a5e40fa012c5e3047e0914039800504b249040af80f927a606849f1401d8df601cc122823f002a003414582b5053201dc3cb80670eba092a008c28b0eba0a2c2ec87850531000e3e68002801b1dac156828f022d000e008823f001a1bcc3888569000a005450486330e52198c00e82fd019a1cb4324801706224264001861e803b0bbc31980110c9215a4006872d06221c4411f80170006001400a8a0904be098c37991370c9644cc151861f0f2a174439486ad021209140a68073054a50540688171003a4bec8c79225014e1d5c15c820b004a03e476581da804b01743db85e7122a05740308105103a168a00ec263062209140a685c700ee460c058829f05b209840c9818e8007000c0124017800a00540d781c100920ab2008c00d0de61c442b4825f000a0054319872d0f9a002c131913702c204440108295019205442bd86870c8a0f3a006c71104be030c01d814702a6449c0e9800b8ad23e2c00a87cd02f20ab414d8e410c5e1e5c9bb80098452243a002c0150aa21f340028009001600441018311028e02640a98711001a1494303801c801b3e2c2a9846d001900460088067024e002c00480050aa2005418885ef08da5124313401188f6049c0058009000a0054008801716160c4200bc09d092d004623d81272cbe0c42005c04100ce00f400480050f9a005402285d30be20a2c18880d300161b0400882030aa6011c03640118516011c00b400b807e154400580450b721f3439090df0b7a1c44004801501261914325801d002204e46f3406d81f2070414d817d087e564a023c75d0ee2010a022c03f008a11d42df85cb0b9a00243198731012641ac62895bd00ad01160028009062200fc2a8800b008e039c2a980450f9a1c8486f82ef0e3a00f412f86330e62024c03680790ece1a740db40798e6256f41a582810c262d641da828480db01341ea829d0a4a01b43098b59039e1742023c00500120c4401f87210016005404f89490e62024c14e95bd10410116020803d002a0312020c03d001200142a8801508da17bc2a58f27008e0c4201fc03d0016097c0048551002a00fc04f8011008a010404480670c1a11b42f7854b23a2300477e86d5061a586c2c48d8503c601e2044c00b008a00f42a8803f002201041458203000a1f3400a80170ee21d749bc8042808b002c01f8011013e080c01e825f000a1f342a880150c0e182c2918527276616e42e684750192019c324822f08060114041c155210a062401140458bc60a2c00b93790b41005e07c80170381010e9dc8967087e05f408b403f807e192401f86072766154c01e80050f9a00540bc829b01ea08d411387710e024ee201fc009000a154401f8619000a1544a3686c10aa600f43e6801500863bf4ab1817905160a6c11a822723c5010e00285510016002401f831101ce51b4420861b0aa600f412f87cd002a09140a4828b0a5238542e680450ece45c41d28173080605d4ad58042808b07840b78b590786100cb36804381f20704044829a807f148c29385b90c9e0524188403d801200142a880151f1617a401e854b23a21cc46008311029218f201ec009000a0c442a886210bd23e2c005825f002a317c4a78131007a1cc470a818700ad00f62a880150016030c4a7910f04be0024002873f012600f4a26824300ad00f60619127002a15447c5894f221e38ec2a9813113561f3430c851b007a35fc01f875f0ec2036201fc5e90c42317c8a8907d02d601341da9164807b146c0619127002a17a43108c5f04be00243e6845f2686196c02b801b8bd215d4319830f00da4594ae483a92541002e0048005034d002601f800b001215443248165001200fc01e8067001615443039479000a080c0ac809f04da09e401886dd0d96006a01fc00b0012182c30380050aa200fc29285cd0c9208b40ac8161002100fe01f800b0aa2002430394790c42096c00287cd00be010c16e873f02b21c74138826d019205440f4809f0ece020c2a988f90099010e004803f007a019c31087cd002a00c405880af0d96) (q (ReplayFast.packedGroup 6 0x9040ab804d03fa4be40d580dd1f923e3440c881b063e0c644a4833f24361fe41cd9027006204fc1e182ff11a1002606d81c4800700dc3e68037000a00540018009001a00740ed80f90382018c0af80db020612d401c803100360aba01cc1ff0fe61fdc44692150a1a167ca10401b802a0704002815f096a007406d806300721bec270801b110d00e61368015090e492c096400d8022076c00680f8806f00240018275002200b402c8133055500260298009000a053c203815d272a244400dc8b1242a01bc88d878b03a10036535924b0515002631780030e320024082817b0eee101c00a87bd022e243c0c5801d14d60a2c3cb8228801318bc001802d001a095c00a819f0f2e1d6c00e8a6b05160024aec400d880e1c643bb87bd122200349038052801b1c6414583c900e9000e00181dd003a003400a8005024209046f887cd009a404c03b8081033e03b40a7400d8006007400680ff003604141d582568037000c00e800d01fe07f43ba81ab080a4be43239627103200c408a824d1162486c2f391251d1e0e6c02b807304da1b041438092801b0074040808b00c21b1489690c11ce222e43ab822702ea019c44292010bd6092415685990a7e497a001c0030506007c040808b0bc2069486083c900ae1dd4362912d02ea22dc45d875710aa22c490a8e8f0e8e1b04039829f068623f41cc822b0061000e0028003010201840ab924b01ea39042f487cd1fba0a6a001c00503fa000c0188647020a053c9e9881f122e1f3400d400382f2005400680670f9a178c105805700061b0436b803711de1e243ab875d0dfe0a2a01bc12323ba4be400dd50903b5000e00687cd009a00142b48037000609b4174803903f60054062825d000a15a407384f527162044070842b007a1cfc32d8851003500e61e1892300720a2c20280aa8007284c001403784da1254001c15300060c1a006c6db014e00dc8a98495001901de2038405053501be0e18fbd051501b63ab875d2402046a02ec01d2a2a088a028c4cd015217cc02880e90bb202dc1ef875d0b0e160c0ba843d229a075416140519122063405b404980920132023c9450426019c6e988b702462234023805102be042c29a84671c5614442b281c106460cb41998561205a434487c90b680a30144036853500b901b697c814f00cb015c894825080bb18dc08584671c5614442d188f50a1a1c440ce85fd0432100c1918333004603cc0cf93970ac216ec2e0902d032e42da028c63b0505011e31d8047072101162df85cb0b7206d41e9804502823384024c34b0121011e31d81790aaa019c6e988b702461c8c023941128f2487407d810f0292172c2b281ad08064e5c3e5819504fa0bb418340478e4605e42aa80671ba622dc09182130c32131402380fb029215940d68403017a4e5c3bc877d04720dbc1768310808f12fc30c86130e46019c6e988b702464be42aa86351172233c2dc85cd0b961f2c2018565008e5514037819f0a7651c4879831d2199011e2598607110a019c06f88410a763b1c2198ba30906056a022c18d0449010e02d872303f209a201ed18f08be190401e4041817a0b1201fd271000100ee893803b0e2d00f632c82f880770b341c8403982ee0952013c09d004d00ae2df8579052212ba00fc17b00c10076101801f057e03ac1278191003a00e4015954507560a9c120401d8056007415f403588361e8c0de93732cae1b8c08080348067551438887310f9a08342ef949b0a6227d46b688b700ce03ec446928d164e119452581df289e124a011c2130c760a0c00e80230882037a011c02301bd00be44685310216415c99288630a0d008e01184cd0c760a0c2f980a500ae18ec0178175031a38a4074402383ce232c45c91470042018493a80571c8205b46438068804301a400ed12900ad004602d87cd005a004420e82aa802300b43e681e50022130c14a4011805a1f340f2801d04ae08dc08a805700421b6c36782970f9a079400882aa804308dc3e6877502964a5414585670042026c4124021846e1f343ba814b252a0a2c64f85f70ace00840538dc103ae00440f740218bd615d431b8567039612ac25791951192173411982110f96043410f8e031da2008c2c68354803b00b43e681e504ae159c36a801d08a6046c14a8237022a052c3b9401d8bd6113c25584a7011e026c2e68295029a0842008c7a3074a1b8c1a9964b05e211f4186803100a219a415e808f0335003689a82e68007000c03285b900e6001400a87cd003a054c122823f0c92214400686fb0dda1cdc010865708de1af4154968900220b8c1e180331246322c6bf403385160e3414c401180ce01cc01891570d960042010c01d0c92054c3e680030b720014428800d0e6e1bec0398245047e01942df85cb0b9a18cc24c8479014e00c46288dd7007a0af41e180cf12460e34145401d800601942b48005003a029423c828d0d621cfc0018065000a007405284790d62028c01885cd0c6616e42df85cb0b2e025c12f801500f6375c0b48509057a03240929681040e082200ec569000616e4327860b0c123e2c3e680650b9a01cc0028033117e1d0c07d801d00ce11e414686610d621cfc17e86fb2d02010200ec0650b7e172c2e685b904be126c053809b08de00c40108de30e7e1bb46eb836f082e02e4200400384be00740a381530f9a) (ReplayFast.packedGroup 6 0x347088029251a03b414d400d816a0004090854f22aa06f46ec954d005210640bf91f104361b3417786d5000e017c7504003802a000c00e87cd03821c64aec890f228e00343b58a6b002d003600a87cd000249d408b801704d6037a001c0150f9a070400180670176261a001c003002a000400691d501bd003600180150f9a0704000823b022e57640d1890f228e49d41458e870742037a001c0150f9a070438c8016800300043e68003001a1414000800f003a0054008819f0eb6076a008c00300020044110823b03620034282800f003a005400981c10f2e015437089130062224c4c380670ac602a48a58f8b104d004e0008015000617c4008823b001a1414007822122aa06c400e80db0316004c09680250036223a012c533020618cc9d1952500ce11942b18dd90ba21d7493f900a803714cc06d84b5110a54c4270843d0df610fc033856308fd004e13382ae8023000c00685050002003c00e80150242004c040829b055a00443cb85631102019a009c003001a1414000800f0242013400e8015002610149f5881b1126006c0e0871908d5006e0818533274640e42b180668027000c00685050002003c00e81fd020600540cf81db096a1c643cb849109090046026810301020ab403b8a6c801f17c42b482450f9a193c7ba86090c16015c01282450be206c44f1813d117e3a2410380828003009c000802d0036000c00780310022028c0f3805707be09b42858e33115200f40708012804f0004016801b0006003c01880110146079c006852d0ace158432182ad117212d4442805707be09b41748433115204ec03f80c30027004c0e64011801e00c400d8001005a00342828003003a09040fa81210a721b9c6fa8df3202e0a6c39d87352022407402b8323063247cc13680692026403c24b83110f460fcc273400f800200b40068505001e007412081f502420cfc808400f803600e4000802d03ce000c2ef800f24c2015c45d88b11806240c96480670eae1b042f980a50ace292c0e5919522a6213c334822704f20d94119958107260dbc39f400f803600e4000802d001a01dc14d89c7006d000600d8039001a000c0f2808b0002012c20380371222244c458883f001e00c419d801d1806019c2ad82092885003e00080030036022c0d881e50022007411b826500ae15c48f9800e8023003400d80390002012c20380371226224c04580030316261c12380670ab202a436d918122a6125402b40018006006c04581b10c72079401c805b0be600042ac80270e36015c00880a90db600ac046906b01dd004600181e50036022c02d86390002085c08d85d900da00bc01c8011003a00c411e833f120623bc155883d01650006017800d0036022c008801d020614140018247010a036ca19888f112a22143fe9531087a00fc018833f00ba000201fc05b0be61b6ca5782ab04461b34b25402f8036022c15582050f46107406b80030036022c02d8711005e02a40778056805f006c0458011003a00c419f80030072009c12380db001a1414042805b0be618e4017811b0aea534c1558223083a45545fb402fab2e23dc15587f900b9009e0f2877500b618e410b855900da046c02b802700620f1c4b1938d087a05d41558e810f46107490483312325009e36d848e80370034316800303fa042c00d801d004e06ac202821d102e207c8a3802f0eea191c01880a3007e019c23385e3114a15bc02b811b11820f7c0d9826d115100fe01880a30be6014422180cb0b9a230405b40378e3246e2017c7e90019009e00d801d03fa003400181d904ae232c45b88b9005e067c02388570252061421b401b801a042c1098505024e07d4090801b04ae085499d83232021006e006810b0426049c0fa8505024237c40fe8003080a4fac99d8817228e191c09b80ed0062019c0288198801b006c1c8801b0006003403385f30c6e009c306854d08da491c4cc82691a12181c309803129a600dc01c8289078e014c00881b1028a091c00e944922ee036c7f78779061a400c01f40538072022c2ef88cb1176015c458959712065a9c72040398576020201bc0031a1200c413484c70c26266407d860d0be6084c0fe864703b2095cb13819d22ee1de418688432911009e00d813501ee053c92b815680371f340068067000a053c2b180030be6057c203801b02ae06c411d8f8b0ae6060200dc79700063b0c7ba801c801b003400d8027000a057a013c7cd0037178c006803908f600dc00180270116095c09a81fd0c8e4be40188817228e015c15581e507be006c136850b0376046a013c00d007211ec01b80030c56498402988bb03b2053c0408723008e00740fa854101fe420c6c580f3033a16a42d785b108061e8c9cb827300ae16ec4e686cb0062009c4804053801a00e423d80370006498445b88bb024622c497c8157180600c402b83df03ce09b4285803d00d2006e0c685ed0aea0f7c285826d0e4618dc08f8239064a07b40f488a908e6028c013801b29ba44e201ece412cc6361201cc47b006e012c0ed829b0bba494a01bc05b04e900360068052803709b401382ef060d00360018015000a06bc0f8800d003a39f40c08f7504f6055a006c7b5002a00140d7853d01b6049c001847b001a08ec110915500ae099c0c08f051e8500363da8015000a06bc06d8127029e101c3bb87970242))) (q (q (ReplayFast.packedGroup 5 0x48841e98245225221cc0af81810816004a005c00300161f340af400b800e000c4a881568013001400e8007000600040ab82510482048431881fd001206040b3800b02ba07749a381a11f42176c40b87570f5a07241c78469202e06bc2ab82528017001c001815703fa002c0004009803a001c001815703fa0004004815d02ce002e8948a5f02bd00260038003038607747c5801902cd001e00180010012004400581f104a25a0494692e708320d2c8f8817f0f4a057493c86cd0192434c1788007260a041c31283c307a21e048e1803103d206042c98e8700cd004e2f8857280230024007c0050006059a005c0050013000c01681350002010c1c8400380060e44004801d0206000c2828001001607d409080112a8a407400787c30f4215dc80840118006002400581f5003a040c282812100ae1f2439a872d202204bc80990170256098c19f83150636013c04280e50062403c80680950075003e001800900160074000954500820aac99d80688017015c0008003005a2fac15540098006002415580030012002c007808b00020a0c89480b6801f000415595450e5a00d2004c0010006002c016800f00d200b4008801f00ae232c45c914724ea390414981e72a8a00cc1068c8705961cb40048455238100460168020801f042c0fe800b0002008cb1388cb0a6216a445b88632759003608d812d005a2514720400b80060e42004c2470559000e00187cd099a141400080570016019c006801d0206036c004875b1d760adc09685f125be0f4c0c6862109064b94043400d8006002c033852f08ce1f3425a80010ad2003407d810b001e08fc535801502c217c40698ebb0515003e282829b04b21e5c3b89388801b000c29787cd1c560c844478895228e207c2d5812d14d639f414d934701f1002e00187cd00ae12d4319862d0a0a00042f78563001a002c05a800f053607f47ba817901f219249e98817103207ac458812d0aea55c47438029069638fc00880130eda169c8d488a7024a1e54177865c80270534009806b08de0494151807c8027179c22184af0fe200c2005c00300ae00342b185ef096a18b400087190f2e1dc4aec890f1222244c11488b11126005c28984650b3e169422188a7006207f400d800b002609140a680610fe212ba00dd68114d62e8a00bc0030f2e5764487862d0452015c00685630bde000407d810b002600560de823f0e85004e2f7863301ea39040f395711d0e01a4008c34b002206fc0dc83970c320342008ce3f069615d4aa6821b01b219748f8808f29920ed46e4400f80025a04014400d80061f342b185ef099a18cc2828001003a040c06d85330eb6) (ReplayFast.packedGroup 3 0x5c00981751c522e8a009c0170022003c0008019225206d400a801300120014003804703ea07cc5d185b91d5249ac03840178032005400280130002003c0da8007002e275a00cc01100120004aac815a802f011c0fa4015801e00041e98056802700440048001001e06d42f9877f22ee184c1344011800a0e42007c009000a0004141801d001e5abcb5980f92ab20352007c00500120004007804b2ab20aaa007c005022a0a0c00e80ff14664d1a004c0090006001409a815d05065abc00e40098002000c0028135128a01940af4005800a0022005cce1009207da004c00f0012001c001800102ae0944005815d036a)) (q (ReplayFast.packedGroup 2 0x2e00380690013001400880b7000a0044004804b001e000489482aa8013001420587b50022000400781b5001218d40fe80070026423452f866f016e243c48a801d09660f4c8a3881d055612141a580fb1aee16e42e585bf008a002c209800c802707942f185d900ce050c08d40118002003c00880192252) (ReplayFast.packedGroup 0 0xa001c004800302ae000400595590721)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44017 : (runProg 6 (evenMask 217) (s44017,get4 s44017 0) p44017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 15] [40] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h62 h64 h78 h87 h88 h120 h124 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u29 := (R u62 (R u30 (R u14 Z1529 14) 30) 62)
  have u32 := (R u62 (R u30 (R u14 Z1535 14) 30) 62)
  have u26 := (R u62 (R u30 (R u14 Z1538 14) 30) 62)
  have u22 := (R u62 (R u30 (R u14 Z1539 14) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u14 Z2339 14) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s44017 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3433,Z6997,(R u1 Z9 1)⟩,⟨(R u109 Z657 109),(R Z4465 u26 26),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,(R (R Z5317 u22 22) u32 32),Z1518,Z1518⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6122 u88 88),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨Z160,Z3668,(R Z7360 u16 16),Z160⟩,⟨Z932,(R Z4740 u29 29),Z932,Z932⟩,⟨Z1843,(R (R Z5463 u22 22) u29 29),Z1843,Z1843⟩,⟨(R u49 Z2530 49),Z6320,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3873,Z7798,Z309⟩,⟨Z1128,(R Z4922 u22 22),Z1128,Z1128⟩,⟨Z1994,(R Z5666 u32 32),Z1994,Z1994⟩,⟨(R u120 Z2763 120),(R Z6488 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4203 u26 26),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1359 u94 94),(R Z5193 u22 22),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R u107 Z3045 107),Z6801,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7071,(R u65 Z32 65)⟩,⟨Z753,Z4512,Z753,Z753⟩,⟨(R Z1619 u87 87),Z5362,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2356 109),Z6162,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z183,Z3715,(R Z7428 u88 88),Z183⟩,⟨Z990,Z4787,Z990,Z990⟩,⟨Z1879,(R Z5498 u22 22),Z1879,Z1879⟩,⟨(R u49 Z2576 49),Z6376,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3985,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1156 23),(R (R Z4953 u22 22) u26 26),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2041,Z5701,Z2041,Z2041⟩,⟨(R u120 Z2819 120),Z6629,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u43 Z519 43),Z4232,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1388,(R Z5215 u22 22),Z1388,Z1388⟩,⟨(R u43 Z2213 43),Z6005,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3145 109),Z6842,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,Z7161,(R u65 Z65 65)⟩,⟨Z813,(R Z4560 u32 32),Z813,Z813⟩,⟨Z1745,Z5385,Z1745,Z1745⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6218,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,Z7528,(R u65 Z225 65)⟩,⟨Z1006,(R Z4808 u22 22),Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R (R Z5607 u26 26) u29 29),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2628,Z6418,Z2628,Z2628⟩⟩,⟨⟨(R Z377 u16 16),Z4016,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1227 u22 22) u32 32) u56 56),(R Z4990 u26 26),(R (R (R Z1227 u22 22) u32 32) u56 56),(R (R (R Z1227 u22 22) u32 32) u56 56)⟩,⟨Z2067,(R Z5742 u29 29),Z2067,Z2067⟩,⟨Z2893,Z6713,Z2893,Z2893⟩⟩,⟨⟨Z559,Z4296,Z559,Z559⟩,⟨Z1412,Z5250,Z1412,Z1412⟩,⟨(R u107 Z2233 107),Z6048,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3239 128),(R Z6885 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R Z7305 u16 16),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4626,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R (R Z5438 u22 22) u26 26),Z1781,Z1781⟩,⟨(R u113 Z2511 113),(R Z6256 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3817,(R Z7649 u88 88),Z276⟩,⟨(R Z1036 u88 88),(R (R Z4849 u29 29) u32 32),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1967 u46 46),(R Z5632 u26 26),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨(R u49 Z2687 49),(R Z6453 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4080 u29 29),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1305,(R Z5013 u32 32),Z1305,Z1305⟩,⟨(R u120 Z2091 120),(R Z5782 u32 32),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2992,(R Z6769 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z603,(R (R Z4425 u26 26) u29 29),Z603,Z603⟩,⟨Z1456,(R Z5272 u32 32),Z1456,Z1456⟩,⟨(R u43 Z2249 43),Z6086,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3324,(R Z6926 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7022,(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R Z4470 u29 29),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,(R Z5322 u22 22),Z1591,Z1591⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z165,Z3675,(R Z7374 u16 16),Z165⟩,⟨(R u23 Z941 23),Z4750,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1850,(R (R Z5467 u22 22) u32 32),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6332,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z318,Z3878,Z7815,Z318⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4927 u32 32),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2015,Z5674,Z2015,Z2015⟩,⟨(R u120 Z2773 120),Z6546,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z499,Z4207,Z499,Z499⟩,⟨Z1363,(R Z5198 u32 32),Z1363,Z1363⟩,⟨Z2179,Z5974,Z2179,Z2179⟩,⟨(R (R u60 Z3073 60) u64 64),Z6810,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,(R Z7108 u88 88),(R u1 Z37 1)⟩,⟨Z764,(R (R Z4516 u29 29) u32 32),Z764,Z764⟩,⟨(R Z1624 u87 87),(R Z5366 u29 29),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2382,Z6180,Z2382,Z2382⟩⟩,⟨⟨Z187,Z3721,Z7448,Z187⟩,⟨Z994,Z4791,Z994,Z994⟩,⟨Z1885,(R Z5589 u26 26),Z1885,Z1885⟩,⟨(R u49 Z2588 49),Z6384,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z354,(R Z3999 u26 26),Z354,Z354⟩,⟨(R u23 Z1160 23),(R Z4958 u22 22),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2047,(R (R Z5711 u29 29) u32 32),Z2047,Z2047⟩,⟨(R Z2839 u87 87),Z6646,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4254 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1394,(R Z5235 u26 26),Z1394,Z1394⟩,⟨(R u43 Z2218 43),Z6014,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3153 u126 126),Z6857,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3553,(R Z7182 u16 16),(R u65 Z69 65)⟩,⟨(R Z824 u78 78),(R Z4566 u32 32),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1768,Z5392,Z1768,Z1768⟩,⟨(R u128 Z2477 128),(R Z6236 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R u65 Z232 65),Z3771,Z7552,(R u65 Z232 65)⟩,⟨Z1010,(R (R Z4828 u26 26) u32 32),Z1010,Z1010⟩,⟨(R u109 Z1936 109),(R (R Z5611 u26 26) u32 32),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2643 60),Z6426,(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z381,Z4032,Z381,Z381⟩,⟨(R (R Z1279 u26 26) u29 29),Z4995,(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨Z2079,(R Z5755 u32 32),Z2079,Z2079⟩,⟨(R u113 Z2921 113),Z6724,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z573,(R (R Z4329 u22 22) u32 32),Z573,Z573⟩,⟨(R u60 Z1423 60),Z5257,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2237 107),(R Z6056 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 Z3246 128),Z6893,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7314 u16 16),(R u65 Z126 65)⟩,⟨(R Z906 u22 22),Z4656,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1793 43),(R Z5445 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),(R Z6269 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3835,(R Z7665 u88 88),Z286⟩,⟨(R Z1041 u88 88),(R Z4854 u29 29),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1976,(R Z5642 u26 26),Z1976,Z1976⟩,⟨(R u113 Z2712 113),(R Z6463 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1337,(R Z5020 u32 32),Z1337,Z1337⟩,⟨(R u120 Z2095 120),Z5817,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z2996 u124 124),(R Z6777 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z609,(R (R Z4430 u26 26) u32 32),Z609,Z609⟩,⟨(R Z1464 u124 124),Z5284,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2269 107),Z6094,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z6939,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R (R Z7056 u16 16) u88 88),(R u65 Z24 65)⟩,⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z4480,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,⟨Z1602,(R Z5347 u26 26),Z1602,Z1602⟩,⟨(R u109 Z2321 109),Z6145,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z175,Z3683,(R Z7386 u16 16),Z175⟩,⟨Z971,Z4772,Z971,Z971⟩,⟨Z1859,(R Z5476 u22 22),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6354 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z331,Z3883,Z331,Z331⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z4937 u22 22),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2021,Z5681,Z2021,Z2021⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),(R Z4211 u29 29),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,Z5203,Z1371,Z1371⟩,⟨Z2201,(R Z5982 u88 88),Z2201,Z2201⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z6821 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3501,(R Z7116 u88 88),(R u1 Z41 1)⟩,⟨Z774,(R Z4530 u29 29),Z774,Z774⟩,⟨(R u128 Z1670 128),(R Z5373 u32 32),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6188 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z191,Z3735,Z7491,Z191⟩,⟨Z998,Z4798,Z998,Z998⟩,⟨Z1889,(R Z5593 u26 26),Z1889,Z1889⟩,⟨(R u113 Z2604 113),Z6392,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z360,Z4004,Z360,Z360⟩,⟨(R u23 Z1165 23),(R Z4979 u26 26),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2051,(R Z5720 u29 29),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6674,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4273 u32 32),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1401,(R Z5239 u26 26),Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z6032,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 (R u30 Z3176 30) 62),Z6861,(R u62 (R u30 Z3176 30) 62),(R u62 (R u30 Z3176 30) 62)⟩⟩⟩,⟨⟨⟨Z88,Z3560,(R Z7228 u88 88),Z88⟩,⟨(R Z829 u78 78),(R Z4572 u32 32),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1772,Z5403,Z1772,Z1772⟩,⟨(R u49 Z2492 49),(R Z6242 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z244,Z3793,(R Z7572 u88 88),Z244⟩,⟨Z1019,(R Z4833 u26 26),Z1019,Z1019⟩,⟨Z1949,(R Z5618 u26 26),Z1949,Z1949⟩,⟨(R u120 Z2661 120),Z6434,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z388,(R Z4061 u22 22),Z388,Z388⟩,⟨Z1286,(R (R Z5002 u29 29) u32 32),Z1286,Z1286⟩,⟨(R u120 Z2083 120),(R Z5762 u32 32),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2934 113),Z6738,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4348 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1441,(R Z5261 u29 29),Z1441,Z1441⟩,⟨(R u107 Z2241 107),Z6064,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 Z3300 128),Z6911,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z139,Z3641,(R (R Z7335 u16 16) u88 88),Z139⟩,⟨Z922,Z4689,Z922,Z922⟩,⟨(R u107 Z1819 107),(R Z5449 u22 22),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R Z6281 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3859,(R Z7674 u88 88),(R Z295 u78 78)⟩,⟨Z1077,(R Z4861 u32 32),Z1077,Z1077⟩,⟨Z1984,(R Z5655 u29 29),Z1984,Z1984⟩,⟨(R u113 Z2719 113),(R Z6470 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,Z5031,Z1347,Z1347⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5842,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6786,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z613,(R Z4438 u26 26),Z613,Z613⟩,⟨Z1505,Z5293,Z1505,Z1505⟩,⟨(R u107 Z2275 107),(R Z6105 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3378,Z6956,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3463,(R Z7063 u16 16),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),Z4494,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,Z5355,Z1610,Z1610⟩,⟨(R u109 Z2325 109),Z6154,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z179,Z3708,Z7405,Z179⟩,⟨(R Z985 u87 87),Z4779,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R Z5487 u22 22),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z6362,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,⟨(R u23 Z1152 23),Z4944,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2032,Z5688,Z2032,Z2032⟩,⟨(R u23 Z2807 23),Z6564,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z510 u78 78),Z4220,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1384,(R (R Z5211 u22 22) u29 29),Z1384,Z1384⟩,⟨Z2205,Z5991,Z2205,Z2205⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z6825 u88 88),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,Z7146,(R u1 Z45 1)⟩,⟨Z809,(R Z4549 u29 29),Z809,Z809⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5377 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6204,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R Z7507 u88 88),(R u1 Z195 1)⟩,⟨Z1002,(R (R Z4803 u22 22) u32 32),Z1002,Z1002⟩,⟨(R u45 Z1904 45),(R (R Z5600 u26 26) u29 29),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2614 113),(R Z6404 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,(R Z4009 u32 32),Z369,Z369⟩,⟨(R u23 Z1171 23),(R Z4983 u26 26),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2058,(R Z5732 u29 29),Z2058,Z2058⟩,⟨(R u120 Z2878 120),Z6690,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u107 Z554 107),Z4280,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1408,(R Z5246 u26 26),Z1408,Z1408⟩,⟨(R u107 Z2228 107),(R Z6038 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3234 u64 64),Z6869,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3578,(R Z7299 u16 16),(R u1 Z99 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4596,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,(R (R (R Z5432 u22 22) u26 26) u29 29),Z1777,Z1777⟩,⟨(R u113 Z2507 113),(R (R Z6247 u16 16) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3810,Z7630,(R u14 Z258 14)⟩,⟨Z1029,Z4842,Z1029,Z1029⟩,⟨Z1959,(R Z5625 u26 26),Z1959,Z1959⟩,⟨Z2670,Z6442,Z2670,Z2670⟩⟩,⟨⟨Z397,(R Z4070 u26 26),Z397,Z397⟩,⟨Z1293,(R Z5006 u29 29),Z1293,Z1293⟩,⟨(R u120 Z2087 120),(R Z5769 u32 32),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z6754,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z596,(R Z4421 u26 26),Z596,Z596⟩,⟨Z1447,(R Z5268 u32 32),Z1447,Z1447⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6078,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3318,(R (R Z6920 u16 16) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z152,Z3653,(R (R Z7341 u16 16) u88 88),Z152⟩,⟨Z927,Z4734,Z927,Z927⟩,⟨Z1833,(R (R Z5456 u22 22) u29 29),Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6298,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3863,(R Z7685 u88 88),(R Z299 u78 78)⟩,⟨(R Z1090 u87 87),Z4889,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1990,(R Z5662 u29 29),Z1990,Z1990⟩,⟨Z2731,(R Z6478 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u14 Z466 14),(R Z4195 u22 22),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1354 u94 94),Z5041,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5907 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3037 107),(R Z6794 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z617,(R Z4449 u26 26),Z617,Z617⟩,⟨(R Z1514 u94 94),Z5306,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2308 45),Z6114,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3395,(R Z6976 u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3434,Z6999,(R u1 Z12 1)⟩,⟨(R u109 Z659 109),(R Z4466 u26 26),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1572,(R Z5318 u22 22),Z1572,Z1572⟩,⟨(R u109 Z2313 109),(R Z6124 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z161,Z3671,(R Z7370 u16 16),Z161⟩,⟨Z933,(R Z4741 u32 32),Z933,Z933⟩,⟨Z1844,(R (R Z5464 u22 22) u32 32),Z1844,Z1844⟩,⟨(R u49 Z2531 49),Z6325,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3874,Z7803,(R u23 Z310 23)⟩,⟨Z1131,(R Z4924 u26 26),Z1131,Z1131⟩,⟨Z1995,(R Z5667 u32 32),Z1995,Z1995⟩,⟨(R u120 Z2764 120),Z6518,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z488,(R Z4204 u26 26),Z488,Z488⟩,⟨Z1360,(R Z5195 u26 26),Z1360,Z1360⟩,⟨(R Z2176 u46 46),(R Z5966 u16 16),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R Z3047 u124 124),Z6803,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,Z7085,(R u65 Z34 65)⟩,⟨Z755,(R (R Z4513 u29 29) u32 32),Z755,Z755⟩,⟨(R Z1620 u87 87),(R (R Z5363 u29 29) u32 32),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2357 109),(R Z6170 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z184,Z3716,(R Z7429 u88 88),Z184⟩,⟨Z991,(R Z4788 u29 29),Z991,Z991⟩,⟨Z1882,(R Z5502 u22 22),Z1882,Z1882⟩,⟨(R u49 Z2577 49),Z6378,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3988,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1157 23),(R Z4954 u22 22),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2043,(R (R Z5708 u29 29) u32 32),Z2043,Z2043⟩,⟨(R u120 Z2821 120),Z6630,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u43 Z521 43),Z4236,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1391,(R Z5216 u22 22),Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z6006,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u109 Z3147 109),Z6843,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R Z7173 u16 16),(R u65 Z66 65)⟩,⟨Z820,(R Z4562 u32 32),Z820,Z820⟩,⟨Z1753,Z5389,Z1753,Z1753⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6220,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,Z7540,(R u65 Z226 65)⟩,⟨Z1007,(R Z4812 u22 22),Z1007,Z1007⟩,⟨(R u109 Z1925 109),(R (R Z5608 u26 26) u32 32),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u60 Z2636 60),Z6420,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z378 u16 16),Z4020,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R Z4991 u29 29),Z1254,Z1254⟩,⟨Z2076,(R Z5746 u29 29),Z2076,Z2076⟩,⟨(R u49 Z2902 49),(R Z6715 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z565,(R (R Z4318 u22 22) u26 26),Z565,Z565⟩,⟨Z1413,Z5251,Z1413,Z1413⟩,⟨(R u107 Z2234 107),Z6050,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 Z3241 128),Z6887,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3586,(R (R Z7308 u16 16) u88 88),(R u65 Z117 65)⟩,⟨Z883,Z4628,Z883,Z883⟩,⟨Z1782,(R (R Z5442 u22 22) u26 26),Z1782,Z1782⟩,⟨(R u113 Z2512 113),(R Z6261 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3823,(R Z7650 u88 88),Z277⟩,⟨(R Z1037 u88 88),(R Z4850 u29 29),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1968 u46 46),(R Z5633 u26 26),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u49 Z2688 49),(R Z6454 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4084 u32 32),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1306,(R Z5014 u32 32),Z1306,Z1306⟩,⟨(R u120 Z2092 120),Z5802,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6771 u16 16),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z604,(R (R Z4426 u26 26) u29 29),Z604,Z604⟩,⟨(R Z1461 u124 124),(R Z5276 u32 32),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6088,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3325,(R Z6927 u16 16),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7025,(R u65 Z21 65)⟩,⟨(R u14 Z676 14),(R Z4472 u29 29),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u23 Z1592 23),(R Z5326 u22 22),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2317 109),Z6138,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z172,Z3679,(R Z7377 u16 16),Z172⟩,⟨(R u23 Z954 23),Z4768,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1853,(R (R Z5468 u22 22) u32 32),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6340,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3880,Z7820,(R u23 Z320 23)⟩,⟨(R Z1144 u88 88),Z4931,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2017,Z5675,Z2017,Z2017⟩,⟨(R u120 Z2776 120),Z6550,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z500,Z4208,Z500,Z500⟩,⟨Z1364,Z5200,Z1364,Z1364⟩,⟨Z2197,Z5976,Z2197,Z2197⟩,⟨(R (R u60 Z3074 60) u64 64),Z6812,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,(R Z7110 u88 88),(R u1 Z38 1)⟩,⟨Z767,(R Z4520 u29 29),Z767,Z767⟩,⟨Z1657,(R Z5367 u29 29),Z1657,Z1657⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6182,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z188,Z3722,Z7468,Z188⟩,⟨Z995,Z4792,Z995,Z995⟩,⟨Z1886,(R Z5590 u26 26),Z1886,Z1886⟩,⟨(R u49 Z2591 49),Z6386,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z356,(R Z4000 u26 26),Z356,Z356⟩,⟨(R u23 Z1161 23),(R Z4960 u22 22),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2048,(R (R Z5712 u29 29) u32 32),Z2048,Z2048⟩,⟨(R u120 Z2867 120),Z6657,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4262 u26 26),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1395,(R (R Z5236 u26 26) u29 29),Z1395,Z1395⟩,⟨(R u43 Z2219 43),Z6016,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u62 Z3163 62),Z6858,(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3555,(R Z7186 u16 16),(R u65 Z70 65)⟩,⟨(R Z825 u78 78),(R Z4567 u32 32),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1769,Z5396,Z1769,Z1769⟩,⟨(R u128 Z2480 128),(R Z6238 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,Z7553,(R u65 Z233 65)⟩,⟨Z1014,(R Z4829 u26 26),Z1014,Z1014⟩,⟨Z1939,(R (R Z5612 u26 26) u32 32),Z1939,Z1939⟩,⟨(R u60 Z2648 60),Z6428,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z383,Z4048,Z383,Z383⟩,⟨Z1281,Z4996,Z1281,Z1281⟩,⟨Z2080,(R Z5756 u32 32),Z2080,Z2080⟩,⟨(R u113 Z2924 113),Z6725,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z579,(R (R Z4330 u22 22) u32 32),Z579,Z579⟩,⟨(R u60 Z1433 60),(R (R Z5258 u29 29) u32 32),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2238 107),Z6061,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3263,Z6895,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7317 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z908 u22 22) u26 26),Z4672,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1807,(R Z5446 u22 22),Z1807,Z1807⟩,⟨(R u113 Z2518 113),(R Z6270 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z289,Z3837,(R Z7667 u88 88),Z289⟩,⟨Z1042,(R Z4858 u29 29),Z1042,Z1042⟩,⟨Z1979,(R Z5646 u26 26),Z1979,Z1979⟩,⟨(R u113 Z2713 113),(R Z6464 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4098,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5023,Z1341,Z1341⟩,⟨Z2097,Z5823,Z2097,Z2097⟩,⟨(R (R Z2998 u124 124) u126 126),Z6779,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z610,(R (R Z4431 u26 26) u32 32),Z610,Z610⟩,⟨(R Z1465 u124 124),Z5286,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u107 Z2270 107),Z6096,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,Z6944,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,(R Z7060 u16 16),(R u65 Z25 65)⟩,⟨Z724,Z4484,Z724,Z724⟩,⟨Z1604,(R Z5351 u26 26),Z1604,Z1604⟩,⟨(R u109 Z2322 109),Z6146,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z176,Z3684,(R Z7393 u16 16),Z176⟩,⟨Z982,(R Z4773 u29 29),Z982,Z982⟩,⟨Z1861,(R Z5480 u22 22),Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R Z6356 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨(R u23 Z1149 23),(R Z4939 u26 26),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2022,Z5682,Z2022,Z2022⟩,⟨(R u23 Z2803 23),Z6558,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4212 u29 29),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1381,Z5207,Z1381,Z1381⟩,⟨Z2202,(R Z5984 u88 88),Z2202,Z2202⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z6822 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3506,Z7129,(R u1 Z42 1)⟩,⟨Z775,(R Z4532 u29 29),Z775,Z775⟩,⟨(R (R Z1672 u88 88) u94 94),(R Z5374 u32 32),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6190,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z192,Z3737,(R Z7502 u88 88),Z192⟩,⟨Z999,(R (R Z4800 u22 22) u26 26),Z999,Z999⟩,⟨Z1890,(R Z5597 u26 26),Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z6394,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z363,(R Z4005 u29 29),Z363,Z363⟩,⟨(R u23 Z1166 23),(R (R Z4980 u26 26) u29 29),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2053,(R Z5724 u29 29),Z2053,Z2053⟩,⟨(R u120 Z2872 120),Z6676,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4274 u32 32),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1403,(R Z5240 u26 26),Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z6034,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),Z6863,(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3561,Z7251,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4586 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1773,Z5407,Z1773,Z1773⟩,⟨(R u49 Z2499 49),(R Z6244 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z247,Z3794,(R Z7576 u88 88),Z247⟩,⟨Z1023,(R Z4837 u26 26),Z1023,Z1023⟩,⟨Z1950,(R Z5619 u26 26),Z1950,Z1950⟩,⟨Z2664,Z6436,Z2664,Z2664⟩⟩,⟨⟨Z390,(R Z4063 u22 22),Z390,Z390⟩,⟨Z1287,(R Z5003 u29 29),Z1287,Z1287⟩,⟨Z2084,(R Z5763 u32 32),Z2084,Z2084⟩,⟨(R u113 Z2937 113),Z6742,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z589,(R Z4350 u22 22),Z589,Z589⟩,⟨Z1442,(R Z5262 u29 29),Z1442,Z1442⟩,⟨Z2242,Z6072,Z2242,Z2242⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z6917 u16 16),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨Z141,Z3642,(R (R Z7337 u16 16) u88 88),Z141⟩,⟨Z923,Z4691,Z923,Z923⟩,⟨(R u107 Z1827 107),(R Z5453 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R Z6284 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z296,Z3860,(R Z7675 u88 88),Z296⟩,⟨Z1078,(R Z4862 u32 32),Z1078,Z1078⟩,⟨Z1985,(R Z5656 u29 29),Z1985,Z1985⟩,⟨(R u113 Z2720 113),(R Z6472 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z4189,Z455,Z455⟩,⟨Z1348,Z5035,Z1348,Z1348⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5846,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6787,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z614,(R Z4440 u26 26),Z614,Z614⟩,⟨Z1506,Z5297,Z1506,Z1506⟩,⟨(R u107 Z2277 107),(R Z6106 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3392,(R Z6972 u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3464,(R Z7064 u16 16),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),Z4496,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,Z5356,Z1611,Z1611⟩,⟨(R u109 Z2326 109),Z6156,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z180,Z3710,Z7406,Z180⟩,⟨Z986,Z4783,Z986,Z986⟩,⟨Z1873,(R Z5489 u22 22),Z1873,Z1873⟩,⟨(R u113 Z2558 113),Z6364,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3981,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1153 23),Z4945,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2034,Z5692,Z2034,Z2034⟩,⟨(R u120 Z2815 120),Z6612,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z511 u78 78),Z4224,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1385,(R (R Z5212 u22 22) u32 32),Z1385,Z1385⟩,⟨Z2206,Z5992,Z2206,Z2206⟩,⟨(R u45 Z3117 45),(R Z6826 u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3521,Z7158,(R u65 Z62 65)⟩,⟨Z810,(R Z4552 u29 29),Z810,Z810⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5381 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,Z6206,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z200 1),Z3760,Z7523,(R u1 Z200 1)⟩,⟨Z1003,(R Z4804 u22 22),Z1003,Z1003⟩,⟨(R u45 Z1905 45),(R (R Z5601 u26 26) u29 29),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2616 113),Z6406,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,(R Z4010 u32 32),Z372,Z372⟩,⟨(R u23 Z1173 23),(R Z4984 u26 26),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2060,(R Z5733 u29 29),Z2060,Z2060⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6694,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4288,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1409,(R Z5247 u29 29),Z1409,Z1409⟩,⟨(R u107 Z2229 107),(R Z6040 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3235 u64 64),Z6870,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3579,(R Z7300 u16 16),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4600,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1778,Z1778⟩,⟨(R u113 Z2508 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3811,(R Z7644 u88 88),(R u14 Z262 14)⟩,⟨Z1030,Z4843,Z1030,Z1030⟩,⟨Z1962,(R Z5626 u26 26),Z1962,Z1962⟩,⟨(R u120 Z2673 120),Z6444,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4071 u26 26),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1296,(R Z5007 u29 29),Z1296,Z1296⟩,⟨Z2088,(R Z5773 u32 32),Z2088,Z2088⟩,⟨(R u62 (R u60 Z2957 60) 62),Z6758,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z597,(R Z4422 u26 26),Z597,Z597⟩,⟨Z1450,(R Z5269 u32 32),Z1450,Z1450⟩,⟨(R u43 Z2246 43),Z6080,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3320,(R Z6922 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z156,Z3654,(R Z7355 u16 16),Z156⟩,⟨Z928,Z4735,Z928,Z928⟩,⟨Z1837,(R (R Z5457 u22 22) u29 29),Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z6300,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3864,Z7750,Z300⟩,⟨(R Z1091 u87 87),Z4893,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1991,(R Z5663 u32 32),Z1991,Z1991⟩,⟨Z2734,(R Z6480 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u14 Z470 14),(R Z4196 u22 22),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R Z1355 u94 94),Z5042,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5954,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3041 107),Z6796,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z618,(R Z4450 u26 26),Z618,Z618⟩,⟨(R Z1515 u94 94),(R (R Z5314 u22 22) u26 26),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2309 45),Z6116,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3397,(R Z6979 u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3436,Z7016,(R u1 Z18 1)⟩,⟨(R u109 Z660 109),(R Z4467 u26 26),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u23 Z1589 23),(R Z5319 u22 22),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2314 109),Z6128,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z162,Z3672,(R Z7371 u16 16),Z162⟩,⟨Z934,Z4745,Z934,Z934⟩,⟨Z1847,(R (R Z5465 u22 22) u32 32),Z1847,Z1847⟩,⟨(R u49 Z2532 49),Z6328,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u23 Z314 23),Z3875,Z7805,(R u23 Z314 23)⟩,⟨Z1140,Z4925,Z1140,Z1140⟩,⟨Z1996,(R Z5671 u32 32),Z1996,Z1996⟩,⟨Z2770,Z6522,Z2770,Z2770⟩⟩,⟨⟨Z489,Z4205,Z489,Z489⟩,⟨Z1361,Z5196,Z1361,Z1361⟩,⟨(R Z2177 u46 46),(R Z5968 u16 16),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u60 Z3061 60),(R Z6806 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨Z35,Z3491,Z7092,Z35⟩,⟨Z758,(R (R Z4514 u29 29) u32 32),Z758,Z758⟩,⟨(R Z1622 u87 87),(R Z5364 u29 29),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2360 109),Z6174,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z185,Z3718,(R Z7432 u88 88),Z185⟩,⟨Z992,(R Z4789 u32 32),Z992,Z992⟩,⟨Z1883,(R (R Z5587 u26 26) u29 29),Z1883,Z1883⟩,⟨(R u49 Z2578 49),Z6380,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z352 u87 87),(R Z3997 u26 26),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1158 23),(R (R Z4955 u22 22) u29 29),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2044,(R (R Z5709 u29 29) u32 32),Z2044,Z2044⟩,⟨Z2827,Z6638,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z522 43),Z4250,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1392,(R Z5217 u22 22),Z1392,Z1392⟩,⟨(R u43 Z2216 43),Z6008,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3150 109),Z6846,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,(R Z7174 u16 16),(R u65 Z67 65)⟩,⟨Z821,(R Z4564 u32 32),Z821,Z821⟩,⟨Z1754,Z5390,Z1754,Z1754⟩,⟨(R u128 Z2473 128),Z6222,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7546,(R u65 Z227 65)⟩,⟨Z1008,(R Z4826 u26 26),Z1008,Z1008⟩,⟨(R u109 Z1930 109),(R (R Z5609 u26 26) u32 32),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2637 60),Z6422,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z379 u16 16),Z4026,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1275 u26 26) u29 29),(R Z4992 u32 32),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2077,(R Z5753 u32 32),Z2077,Z2077⟩,⟨(R u49 Z2911 49),(R Z6719 u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z567,(R Z4324 u22 22),Z567,Z567⟩,⟨Z1421,Z5252,Z1421,Z1421⟩,⟨(R u107 Z2235 107),Z6052,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u128 Z3242 128),(R Z6889 u88 88),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,(R Z7310 u16 16),(R u65 Z118 65)⟩,⟨(R (R Z904 u22 22) u26 26),Z4648,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1784,(R (R Z5443 u22 22) u29 29),Z1784,Z1784⟩,⟨(R u113 Z2513 113),(R Z6263 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z283,Z3830,(R Z7661 u88 88),Z283⟩,⟨(R Z1038 u88 88),(R Z4852 u29 29),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1969 u46 46),(R Z5637 u26 26),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨(R u49 Z2693 49),(R Z6456 u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4088,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1335,(R Z5015 u32 32),Z1335,Z1335⟩,⟨Z2093,Z5806,Z2093,Z2093⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6773 u16 16),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z605,(R (R Z4427 u26 26) u29 29),Z605,Z605⟩,⟨(R Z1462 u124 124),Z5279,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2251 43),Z6090,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,(R Z6929 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7054 u16 16),(R u65 Z22 65)⟩,⟨(R u30 (R u14 Z677 14) 30),(R Z4474 u32 32),(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨Z1599,(R (R Z5342 u26 26) u32 32),Z1599,Z1599⟩,⟨(R u109 Z2319 109),Z6140,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z173,Z3680,(R Z7383 u16 16),Z173⟩,⟨Z960,(R Z4769 u22 22),Z960,Z960⟩,⟨Z1856,(R (R Z5472 u22 22) u32 32),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6350,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z328,Z3881,Z7824,Z328⟩,⟨(R (R Z1145 u88 88) u94 94),Z4932,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2018,Z5679,Z2018,Z2018⟩,⟨Z2779,Z6552,Z2779,Z2779⟩⟩,⟨⟨Z501,(R Z4209 u29 29),Z501,Z501⟩,⟨Z1365,Z5201,Z1365,Z1365⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R (R u60 Z3075 60) u64 64),Z6815,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z7112 u88 88),(R u1 Z39 1)⟩,⟨Z772,(R Z4524 u29 29),Z772,Z772⟩,⟨(R u128 Z1658 128),(R Z5368 u29 29),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6184,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z189,Z3724,Z7469,Z189⟩,⟨Z996,Z4793,Z996,Z996⟩,⟨Z1887,(R Z5591 u26 26),Z1887,Z1887⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z357,Z4001,Z357,Z357⟩,⟨(R u23 Z1163 23),(R Z4961 u22 22),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2049,(R (R Z5716 u29 29) u32 32),Z2049,Z2049⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6658,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u43 Z532 43),Z4268,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1397,(R (R Z5237 u26 26) u32 32),Z1397,Z1397⟩,⟨(R u43 Z2222 43),Z6020,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u62 (R u30 Z3165 30) 62),Z6859,(R u62 (R u30 Z3165 30) 62),(R u62 (R u30 Z3165 30) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,Z7196,(R u65 Z71 65)⟩,⟨(R Z826 u78 78),(R Z4568 u32 32),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1770,Z5398,Z1770,Z1770⟩,⟨(R u128 Z2481 128),(R Z6240 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3774,Z7554,(R u65 Z237 65)⟩,⟨Z1017,(R Z4831 u26 26),Z1017,Z1017⟩,⟨Z1943,(R (R Z5616 u26 26) u32 32),Z1943,Z1943⟩,⟨(R Z2651 u56 56),Z6430,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z384,Z4056,Z384,Z384⟩,⟨Z1283,Z4997,Z1283,Z1283⟩,⟨(R u120 Z2081 120),(R Z5760 u32 32),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2928 113),(R Z6732 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4331 u22 22) u32 32),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1434 u26 26) u32 32),(R Z5259 u29 29),(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u107 Z2239 107),Z6062,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z6898,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z7324 u16 16),(R u65 Z128 65)⟩,⟨Z920,Z4674,Z920,Z920⟩,⟨(R u107 Z1815 107),(R Z5447 u22 22),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),(R Z6272 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z292,Z3854,(R Z7668 u88 88),Z292⟩,⟨(R (R Z1067 u22 22) u29 29),(R Z4859 u32 32),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1981,(R (R Z5653 u29 29) u32 32),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z6466 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,Z5028,Z1342,Z1342⟩,⟨Z2102,Z5827,Z2102,Z2102⟩,⟨Z2999,(R Z6781 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z611,(R (R Z4432 u26 26) u32 32),Z611,Z611⟩,⟨Z1503,Z5291,Z1503,Z1503⟩,⟨(R u107 Z2272 107),Z6102,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3353,(R Z6947 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3460,(R Z7061 u16 16),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),Z4488,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1605,(R Z5352 u29 29),Z1605,Z1605⟩,⟨(R u109 Z2323 109),Z6148,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z177,Z3688,(R Z7399 u88 88),Z177⟩,⟨(R Z983 u87 87),(R Z4774 u32 32),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1862,(R Z5482 u22 22),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z6358,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨(R u23 Z1150 23),(R Z4941 u29 29),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2026,Z5686,Z2026,Z2026⟩,⟨(R u23 Z2805 23),Z6560,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4214 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1382,(R (R Z5209 u22 22) u26 26),Z1382,Z1382⟩,⟨Z2203,Z5989,Z2203,Z2203⟩,⟨Z3105,(R Z6823 u88 88),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,Z7131,(R u1 Z43 1)⟩,⟨Z776,(R Z4534 u29 29),Z776,Z776⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5375 u32 32),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6194,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z193,Z3756,(R Z7504 u88 88),Z193⟩,⟨Z1000,(R Z4801 u22 22),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R (R (R Z5598 u26 26) u29 29) u32 32),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2612 113),Z6396,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z365,(R Z4007 u29 29),Z365,Z365⟩,⟨(R u23 Z1167 23),(R (R Z4981 u26 26) u32 32),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2054,(R Z5726 u29 29),Z2054,Z2054⟩,⟨(R u128 (R u120 Z2874 120) 128),Z6680,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4275 u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1404,(R Z5241 u26 26),Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z6036,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3211,Z6864,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,Z7255,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4588 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5411,Z1774,Z1774⟩,⟨(R u49 Z2505 49),(R (R Z6245 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3799,Z7592,(R u14 Z249 14)⟩,⟨Z1024,(R Z4838 u29 29),Z1024,Z1024⟩,⟨Z1955,(R Z5620 u26 26),Z1955,Z1955⟩,⟨(R u120 Z2666 120),Z6438,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z392,(R Z4064 u22 22),Z392,Z392⟩,⟨Z1290,(R Z5004 u29 29),Z1290,Z1290⟩,⟨(R u120 Z2085 120),(R Z5767 u32 32),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,Z6744,Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),(R Z4352 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1444,(R Z5263 u29 29),Z1444,Z1444⟩,⟨(R u43 Z2243 43),Z6074,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),(R Z6918 u16 16),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨Z146,Z3651,(R (R Z7338 u16 16) u88 88),Z146⟩,⟨Z924,Z4692,Z924,Z924⟩,⟨(R u107 Z1828 107),(R (R (R Z5454 u22 22) u29 29) u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),(R Z6286 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3861,(R Z7676 u88 88),(R Z297 u78 78)⟩,⟨Z1088,(R Z4863 u32 32),Z1088,Z1088⟩,⟨Z1988,(R Z5657 u29 29),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z6476 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z4191,Z459,Z459⟩,⟨Z1349,Z5036,Z1349,Z1349⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5856,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z6788,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z615,(R Z4444 u26 26),Z615,Z615⟩,⟨Z1507,Z5298,Z1507,Z1507⟩,⟨(R u45 Z2306 45),(R Z6108 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3393,(R Z6974 u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,(R Z7065 u16 16),(R u65 Z30 65)⟩,⟨Z750,Z4509,Z750,Z750⟩,⟨Z1614,Z5357,Z1614,Z1614⟩,⟨(R u109 Z2327 109),Z6158,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z181,Z3712,(R Z7424 u88 88),Z181⟩,⟨(R Z988 u87 87),(R Z4784 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,(R Z5493 u22 22),Z1875,Z1875⟩,⟨Z2574,Z6372,Z2574,Z2574⟩⟩,⟨⟨Z348,Z3983,Z348,Z348⟩,⟨(R u23 Z1154 23),Z4947,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2035,Z5693,Z2035,Z2035⟩,⟨(R u120 Z2816 120),Z6620,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z512,Z4228,Z512,Z512⟩,⟨Z1386,(R Z5213 u22 22),Z1386,Z1386⟩,⟨(R u43 Z2211 43),Z5998,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3119 45),Z6833,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7159,(R u65 Z63 65)⟩,⟨Z811,(R Z4554 u32 32),Z811,Z811⟩,⟨Z1731,Z5382,Z1731,Z1731⟩,⟨(R (R Z2456 u46 46) u64 64),Z6210,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,Z7525,(R u1 Z206 1)⟩,⟨Z1004,(R Z4806 u22 22),Z1004,Z1004⟩,⟨Z1913,(R (R Z5602 u26 26) u29 29),Z1913,Z1913⟩,⟨(R u113 Z2617 113),Z6410,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4011 u32 32),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1174 23),(R Z4985 u26 26),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z2062,(R Z5737 u29 29),Z2062,Z2062⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6696,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4292,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1410,(R Z5248 u32 32),Z1410,Z1410⟩,⟨(R u107 Z2230 107),Z6044,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3236 u64 64),Z6871,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3581,(R Z7301 u16 16),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4604,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,(R (R Z5434 u22 22) u26 26),Z1779,Z1779⟩,⟨(R u113 Z2509 113),(R Z6253 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3813,(R Z7646 u88 88),(R u14 Z265 14)⟩,⟨Z1031,Z4844,Z1031,Z1031⟩,⟨(R Z1964 u46 46),(R Z5627 u26 26),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R Z2678 u124 124),(R Z6450 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z401,(R Z4072 u26 26),Z401,Z401⟩,⟨Z1299,(R Z5011 u29 29),Z1299,Z1299⟩,⟨(R u120 Z2089 120),(R Z5774 u32 32),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z6764 u16 16),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z599,(R Z4423 u26 26),Z599,Z599⟩,⟨Z1451,(R Z5270 u32 32),Z1451,Z1451⟩,⟨(R u43 Z2247 43),Z6082,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3321,(R Z6924 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z158,Z3656,(R Z7356 u16 16),Z158⟩,⟨Z930,(R Z4738 u26 26),Z930,Z930⟩,⟨Z1840,(R (R Z5458 u22 22) u29 29),Z1840,Z1840⟩,⟨(R u49 Z2528 49),(R Z6304 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z302,Z3866,Z7760,Z302⟩,⟨(R Z1094 u87 87),Z4897,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1992,(R Z5664 u32 32),Z1992,Z1992⟩,⟨(R u62 Z2742 62),(R Z6484 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u14 Z472 14),(R Z4201 u26 26),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1356 u94 94),Z5046,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2155,Z5956,Z2155,Z2155⟩,⟨(R u107 Z3042 107),Z6798,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4451 u26 26),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R Z1516 u94 94),(R Z5315 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),Z6118,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3399,Z6994,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7017,(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R Z4468 u26 26),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u23 Z1590 23),(R Z5321 u22 22),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z164,Z3674,(R Z7372 u16 16),Z164⟩,⟨Z936,Z4746,Z936,Z936⟩,⟨Z1849,(R (R Z5466 u22 22) u32 32),Z1849,Z1849⟩,⟨Z2548,Z6330,Z2548,Z2548⟩⟩,⟨⟨(R u23 Z317 23),Z3876,Z7806,(R u23 Z317 23)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z4926 u29 29),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2008,Z5672,Z2008,Z2008⟩,⟨(R u120 Z2772 120),Z6540,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z495,Z4206,Z495,Z495⟩,⟨Z1362,(R Z5197 u29 29),Z1362,Z1362⟩,⟨(R Z2178 u46 46),Z5972,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u60 Z3067 60),Z6808,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3493,Z7099,(R u1 Z36 1)⟩,⟨Z761,(R (R Z4515 u29 29) u32 32),Z761,Z761⟩,⟨(R Z1623 u87 87),(R Z5365 u29 29),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6178,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z186,Z3719,Z7447,Z186⟩,⟨Z993,Z4790,Z993,Z993⟩,⟨Z1884,(R (R Z5588 u26 26) u32 32),Z1884,Z1884⟩,⟨(R u49 Z2579 49),Z6382,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z353,(R Z3998 u26 26),Z353,Z353⟩,⟨(R u23 Z1159 23),(R (R Z4956 u22 22) u32 32),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2046,(R (R Z5710 u29 29) u32 32),Z2046,Z2046⟩,⟨Z2830,Z6640,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z525 43),Z4252,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1393,(R Z5221 u22 22),Z1393,Z1393⟩,⟨(R u43 Z2217 43),Z6012,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u109 Z3151 109),Z6856,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,(R (R Z7176 u16 16) u88 88),(R u65 Z68 65)⟩,⟨Z822,(R Z4565 u32 32),Z822,Z822⟩,⟨Z1755,Z5391,Z1755,Z1755⟩,⟨Z2474,Z6226,Z2474,Z2474⟩⟩,⟨⟨(R u65 Z231 65),Z3769,Z7547,(R u65 Z231 65)⟩,⟨Z1009,(R (R Z4827 u26 26) u29 29),Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R (R Z5610 u26 26) u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2642 60),Z6424,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z380,Z4028,Z380,Z380⟩,⟨(R (R Z1276 u26 26) u29 29),Z4994,(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R u120 Z2078 120),(R Z5754 u32 32),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2916,Z6721,Z2916,Z2916⟩⟩,⟨⟨Z568,(R (R Z4326 u22 22) u29 29),Z568,Z568⟩,⟨(R u60 Z1422 60),Z5253,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2236 107),(R Z6054 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3244 128),Z6891,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z7312 u16 16),(R u65 Z125 65)⟩,⟨(R (R Z905 u22 22) u26 26),Z4652,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u43 Z1789 43),(R (R Z5444 u22 22) u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R Z6264 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3833,(R Z7662 u88 88),Z285⟩,⟨(R Z1040 u88 88),(R Z4853 u29 29),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1973,(R Z5638 u26 26),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z6461 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z406,Z4092,Z406,Z406⟩,⟨Z1336,(R Z5016 u32 32),Z1336,Z1336⟩,⟨(R u120 Z2094 120),Z5810,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6774 u16 16),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z608,(R (R Z4429 u26 26) u32 32),Z608,Z608⟩,⟨(R Z1463 u124 124),Z5280,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6092,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3328,(R Z6930 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7055 u16 16),(R u65 Z23 65)⟩,⟨(R u30 (R u14 Z688 14) 30),(R Z4476 u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1601,(R Z5343 u26 26),Z1601,Z1601⟩,⟨(R u109 Z2320 109),Z6142,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z174,Z3682,(R Z7384 u16 16),Z174⟩,⟨Z970,(R Z4771 u26 26),Z970,Z970⟩,⟨Z1858,(R Z5474 u22 22),Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6352,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z330,Z3882,Z330,Z330⟩,⟨(R Z1146 u94 94),Z4936,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2020,Z5680,Z2020,Z2020⟩,⟨(R Z2785 u126 126),Z6554,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z505,(R Z4210 u29 29),Z505,Z505⟩,⟨Z1366,Z5202,Z1366,Z1366⟩,⟨Z2199,Z5980,Z2199,Z2199⟩,⟨(R u60 Z3076 60),(R Z6819 u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3500,(R Z7114 u88 88),(R u1 Z40 1)⟩,⟨Z773,(R Z4528 u29 29),Z773,Z773⟩,⟨(R u128 Z1661 128),(R Z5372 u29 29),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6186 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z190,Z3733,Z7474,Z190⟩,⟨Z997,Z4794,Z997,Z997⟩,⟨Z1888,(R Z5592 u26 26),Z1888,Z1888⟩,⟨(R u113 Z2603 113),Z6390,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z359,Z4003,Z359,Z359⟩,⟨(R u23 Z1164 23),(R Z4965 u22 22),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2050,(R Z5719 u29 29),Z2050,Z2050⟩,⟨(R u120 Z2869 120),Z6666,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4270 u29 29),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1399,(R Z5238 u26 26),Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z6022,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 (R u30 Z3167 30) 62),Z6860,(R u62 (R u30 Z3167 30) 62),(R u62 (R u30 Z3167 30) 62)⟩⟩⟩,⟨⟨⟨Z87,Z3559,(R Z7203 u88 88),Z87⟩,⟨(R Z827 u78 78),(R Z4570 u32 32),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1771,Z5402,Z1771,Z1771⟩,⟨Z2483,(R Z6241 u16 16),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z239 65),Z3782,(R Z7568 u88 88),(R u65 Z239 65)⟩,⟨Z1018,(R Z4832 u26 26),Z1018,Z1018⟩,⟨Z1946,(R Z5617 u26 26),Z1946,Z1946⟩,⟨(R u120 Z2660 120),Z6432,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z386,Z4060,Z386,Z386⟩,⟨Z1284,Z5001,Z1284,Z1284⟩,⟨Z2082,(R Z5761 u32 32),Z2082,Z2082⟩,⟨(R u113 Z2930 113),(R Z6736 u88 88),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4332 u22 22) u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1440,(R Z5260 u29 29),Z1440,Z1440⟩,⟨(R u107 Z2240 107),Z6063,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z6901 u16 16),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R (R Z7333 u16 16) u88 88),(R u65 Z130 65)⟩,⟨Z921,Z4676,Z921,Z921⟩,⟨(R u107 Z1818 107),(R Z5448 u22 22),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2520 113),(R Z6276 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3858,(R Z7673 u88 88),(R Z294 u78 78)⟩,⟨Z1076,(R Z4860 u32 32),Z1076,Z1076⟩,⟨Z1982,(R Z5654 u29 29),Z1982,Z1982⟩,⟨(R u113 Z2718 113),(R Z6468 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5030,Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5831,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z6783,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z612,(R Z4434 u26 26),Z612,Z612⟩,⟨Z1504,Z5292,Z1504,Z1504⟩,⟨(R u107 Z2273 107),Z6104,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,Z6949,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3462,(R Z7062 u16 16),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4492,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R Z5353 u32 32),Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z6152,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z178,Z3707,Z7401,Z178⟩,⟨(R Z984 u87 87),Z4778,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1863,(R Z5483 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z6360,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z341,Z3886,Z341,Z341⟩,⟨(R u23 Z1151 23),(R Z4942 u32 32),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2028,Z5687,Z2028,Z2028⟩,⟨(R u23 Z2806 23),Z6562,(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨Z509,(R Z4216 u32 32),Z509,Z509⟩,⟨Z1383,(R Z5210 u22 22),Z1383,Z1383⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6824 u88 88),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,Z7132,(R u1 Z44 1)⟩,⟨Z808,(R Z4536 u29 29),Z808,Z808⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5376 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6202,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z194,Z3758,(R Z7506 u88 88),Z194⟩,⟨Z1001,(R (R Z4802 u22 22) u29 29),Z1001,Z1001⟩,⟨(R u45 Z1899 45),(R (R Z5599 u26 26) u29 29),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2613 113),(R Z6402 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,(R Z4008 u29 29),Z366,Z366⟩,⟨(R u23 Z1168 23),(R Z4982 u26 26),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2056,(R Z5731 u29 29),Z2056,Z2056⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6682,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4276 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1407,(R Z5242 u26 26),Z1407,Z1407⟩,⟨(R u107 Z2227 107),(R Z6037 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3232 u64 64),Z6867,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,(R (R Z7295 u16 16) u88 88),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4592,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,(R (R Z5431 u22 22) u26 26),Z1775,Z1775⟩,⟨(R u113 Z2506 113),(R (R Z6246 u16 16) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3800,Z7610,(R u14 Z256 14)⟩,⟨Z1025,(R Z4839 u32 32),Z1025,Z1025⟩,⟨Z1956,(R Z5624 u26 26),Z1956,Z1956⟩,⟨(R u120 Z2667 120),Z6440,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z394,(R Z4069 u26 26),Z394,Z394⟩,⟨Z1292,(R Z5005 u29 29),Z1292,Z1292⟩,⟨Z2086,(R Z5768 u32 32),Z2086,Z2086⟩,⟨Z2946,(R Z6748 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),(R Z4368 u22 22),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,(R Z5267 u29 29),Z1445,Z1445⟩,⟨(R u43 Z2244 43),Z6077,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3317,(R Z6919 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z150,Z3652,(R (R Z7340 u16 16) u88 88),Z150⟩,⟨Z926,Z4708,Z926,Z926⟩,⟨(R u107 Z1830 107),(R (R Z5455 u22 22) u29 29),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6296,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3862,(R Z7680 u88 88),(R Z298 u78 78)⟩,⟨(R Z1089 u87 87),(R Z4867 u32 32),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1989,(R Z5658 u29 29),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z6477 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z460 14),(R Z4193 u22 22),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1353,Z5037,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5882,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3018 43),Z6793,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z616,(R Z4448 u26 26),Z616,Z616⟩,⟨(R Z1513 u94 94),Z5302,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2307 45),Z6112,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3394,(R Z6975 u88 88),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3467,(R Z7066 u16 16),(R u65 Z31 65)⟩,⟨Z752,Z4511,Z752,Z752⟩,⟨Z1617,Z5358,Z1617,Z1617⟩,⟨(R u109 Z2328 109),Z6160,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z182,Z3713,(R Z7426 u88 88),Z182⟩,⟨Z989,(R Z4786 u26 26),Z989,Z989⟩,⟨Z1876,(R Z5494 u22 22),Z1876,Z1876⟩,⟨Z2575,Z6374,Z2575,Z2575⟩⟩,⟨⟨(R Z349 u87 87),Z3984,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1155 23),Z4951,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2038,Z5697,Z2038,Z2038⟩,⟨(R u120 Z2818 120),Z6624,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u43 Z516 43),Z4230,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1387,(R Z5214 u22 22),Z1387,Z1387⟩,⟨(R u43 Z2212 43),Z6000,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u109 Z3143 109),Z6840,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3540,Z7160,(R u65 Z64 65)⟩,⟨Z812,(R Z4556 u32 32),Z812,Z812⟩,⟨Z1742,Z5383,Z1742,Z1742⟩,⟨(R (R Z2457 u16 16) u46 46),Z6214,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,Z7526,(R u65 Z221 65)⟩,⟨Z1005,(R Z4807 u22 22),Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R (R Z5603 u26 26) u29 29),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2626,Z6412,Z2626,Z2626⟩⟩,⟨⟨(R Z375 u16 16),(R Z4012 u32 32),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1207 23),(R Z4986 u26 26),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2064,(R Z5738 u29 29),Z2064,Z2064⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6702,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u107 Z558 107),Z4294,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1411,Z5249,Z1411,Z1411⟩,⟨(R u107 Z2232 107),Z6046,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3237,Z6872,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,(R Z7302 u16 16),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4624,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,(R (R Z5437 u22 22) u26 26),Z1780,Z1780⟩,⟨(R u113 Z2510 113),(R Z6254 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3816,(R Z7647 u88 88),(R Z270 u22 22)⟩,⟨Z1035,Z4848,Z1035,Z1035⟩,⟨(R Z1965 u46 46),(R Z5631 u26 26),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R u49 Z2682 49),(R Z6452 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z402 u88 88),Z4076,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1304,(R Z5012 u32 32),Z1304,Z1304⟩,⟨Z2090,(R Z5778 u32 32),Z2090,Z2090⟩,⟨Z2982,(R (R Z6767 u16 16) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z602,(R Z4424 u26 26),Z602,Z602⟩,⟨Z1453,(R Z5271 u32 32),Z1453,Z1453⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6084,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3322,(R Z6925 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3660,(R Z7357 u16 16),Z159⟩,⟨Z931,Z4739,Z931,Z931⟩,⟨Z1841,(R (R Z5459 u22 22) u29 29),Z1841,Z1841⟩,⟨(R u49 Z2529 49),Z6312,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3868,Z7797,(R u23 Z308 23)⟩,⟨Z1127,Z4921,Z1127,Z1127⟩,⟨Z1993,(R Z5665 u32 32),Z1993,Z1993⟩,⟨(R (R Z2757 u22 22) u56 56),(R Z6486 u88 88),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z474,(R Z4202 u26 26),Z474,Z474⟩,⟨(R Z1358 u94 94),Z5050,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2170,Z5960,Z2170,Z2170⟩,⟨(R u107 Z3044 107),Z6800,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z4452 u26 26),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1517 u94 94),(R (R Z5316 u22 22) u29 29),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2311 45),Z6120,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3432,Z6995,Z3432,Z3432⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44017 ok44017)
