import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s26121 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999919636250640) (lf 57349) (lf 57349)) (node (lf 303139) (lf 1080976068271767596) (lf 303139) (lf 303139)) (node (lf 59928820162573) (lf 8781280757807751200776) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 140748495519780) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454791) (lf 918844288233209928) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 8855446073854818779212) (lf 1400875) (lf 1400875)) (node (lf 123709085573321) (lf 6124958620587021942796) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 828755800930730020) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361898509) (lf 954842291477413904) (lf 44531361898509) (lf 44531361898509)) (node (lf 3422855189) (lf 1062965520469164052) (lf 3422855189) (lf 3422855189)) (node (lf 16711885001) (lf 1153014972490792972) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 1153051258119880742) (lf 3162371) (lf 3162371))) (node (node (lf 10671546503) (lf 1116979577059901470) (lf 10671546503) (lf 10671546503)) (node (lf 125908377247941) (lf 1098994318964588586) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 738678309751390228) (lf 7852597349) (lf 7852597349)) (node (lf 3457357) (lf 1153025970157371442) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 918841536971112478) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8855392018564662329398) (lf 1368103) (lf 1368103)) (node (lf 936861435992506508) (lf 765699906710355976) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906726093) (lf 801737501433020464) (lf 15906726093) (lf 15906726093))) (node (node (lf 7379454317793297612932) (lf 13826023502) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879669927) (lf 122606285029384) (lf 11879669927) (lf 11879669927)) (node (lf 8855446076609906966728) (lf 8707529812508821061644) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121147447) (lf 1153018272636338212) (lf 8121147447) (lf 8121147447))) (node (node (lf 114910844559503) (lf 8855446040869469945872) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841239) (lf 122608298491966) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728715) (lf 936849886958714892) (lf 1728715) (lf 1728715)) (node (lf 3326223) (lf 1062950678538584106) (lf 3326223) (lf 3326223))) (node (node (lf 119309428007049) (lf 113260301500446) (lf 119309428007049) (lf 119309428007049)) (node (lf 15503777927) (lf 122607895986226) (lf 15503777927) (lf 15503777927)) (node (lf 16443547845) (lf 828752501322055700) (lf 16443547845) (lf 16443547845)) (node (lf 3359067) (lf 1099005864776204392) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 100066497314860) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 1117004865827602496) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297862) (lf 6494019600652427411464) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 104465953980478) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1155085) (lf 684626311150501904) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 122606285062156) (lf 12819161231) (lf 12819161231)) (node (lf 12544308434414017740820) (lf 6125057699778824273932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303956283625) (lf 8707718976887310499876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 1116976278525018136) (lf 1204243) (lf 1204243)) (node (lf 136351858360472) (lf 1004399484933111844) (lf 136351858360472) (lf 136351858360472)) (node (lf 1843297) (lf 9003056020057410568204) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 8560090987698906873904) (lf 3178789) (lf 3178789))) (node (node (lf 10805797005) (lf 7822320299542938452008) (lf 10805797005) (lf 10805797005)) (node (lf 128106595147973) (lf 140752455188542) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 828760197903564820) (lf 1908841) (lf 1908841)) (node (lf 3342697) (lf 1153049061915164752) (lf 3342697) (lf 3342697)))) (node (node (node (lf 10134610055) (lf 109964249595968) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 7822338331533634011208) (lf 101716705222821) (lf 101716705222821)) (node (lf 53331750395977) (lf 1153025967338799112) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507191877809) (lf 140750643003460) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9731956875) (lf 7822176171160722800656) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446953) (lf 1098994316951322636) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023635) (lf 828753600296828940) (lf 2023635) (lf 2023635)) (node (lf 2056427) (lf 1153052357497307172) (lf 2056427) (lf 2056427))) (node (node (lf 14295441557) (lf 8265096191712208519192) (lf 14295441557) (lf 14295441557)) (node (lf 175926223028272) (lf 140752454975524) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 828752500919402510) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1153029268558086192) (lf 3350935) (lf 3350935))) (node (node (lf 8191075032088930599054) (lf 136350717116456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262138234951729288) (lf 140753462091886) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388457) (lf 1153049057888632852) (lf 132506789388457) (lf 132506789388457)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 819744752580083736) (lf 1138821) (lf 1138821)) (node (lf 1351843) (lf 14227767340) (lf 1351843) (lf 1351843)) (node (lf 100344827885064449117683724) (lf 6493893499862860808200) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846282987) (lf 101166211137574) (lf 16846282987) (lf 16846282987))) (node (node (lf 110512261111943) (lf 13423108168) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941055131685) (lf 116562057658446) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573265) (lf 8781289767206029213708) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 8707628904894762926116) (lf 2007157) (lf 2007157))) (node (node (lf 26939175837705) (lf 7527172381168909221904) (lf 26939175837705) (lf 26939175837705)) (node (lf 169328146415636) (lf 122606553661476) (lf 169328146415636) (lf 169328146415636)) (node (lf 761931) (lf 7674638245168773726220) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 7010555475006696325162) (lf 3326211) (lf 3326211))) (node (node (lf 153933305790484) (lf 918821190502973470) (lf 153933305790484) (lf 153933305790484)) (node (lf 7822338331541218279556) (lf 116010826203184) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 801728704534691860) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 1153051258925187122) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409359877) (lf 1116999920575774750) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 136351656640566) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 61028331806735) (lf 936836692550746120) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676941) (lf 936845490254381104) (lf 15906676941) (lf 15906676941))) (node (node (lf 1006739467) (lf 14228414548) (lf 1006739467) (lf 1006739467)) (node (lf 12819243175) (lf 950352988990685192) (lf 12819243175) (lf 12819243175)) (node (lf 8855446076609906933904) (lf 765699906978791436) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577880247) (lf 8560090981101837107236) (lf 16577880247) (lf 16577880247))) (node (node (lf 97317584773261) (lf 6198817661073102192664) (lf 97317584773261) (lf 97317584773261)) (node (lf 9076653869361651925142) (lf 129756533358700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1098979473544347660) (lf 1663131) (lf 1663131)) (node (lf 3522833) (lf 8707746001783609655338) (lf 3522833) (lf 3522833))) (node (node (lf 7969822186296669536392) (lf 131951999451166) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 40136939708425) (lf 1062972119552196658) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 8707601874500905631764) (lf 7449944167) (lf 7449944167)) (node (lf 3408225) (lf 140753461772398) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 123156241842220) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 1080977167783411776) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092016033906830) (lf 1153014972222357512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946225) (lf 129754721419372) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 81000834017446539126980612) (lf 9150269686876188377104) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731369638) (lf 1004396184787566604) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1098995421161226388) (lf 828752500785184780) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185305) (lf 1153029267752779812) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12013723795) (lf 918817891968090136) (lf 12013723795) (lf 12013723795)) (node (lf 1414197357364789274) (lf 122607895871524) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 193520556818512) (lf 1153051256375050252) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 855785096081817648) (lf 3309863) (lf 3309863))) (node (node (lf 1269901) (lf 7600977385056530694184) (lf 1269901) (lf 1269901)) (node (lf 128106595147913) (lf 140751649931332) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 855785094202769428) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162479) (lf 1153051262549065832) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122313) (lf 113262784528448) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 8265069196502723313736) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750395921) (lf 8560226073697495678984) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347121) (lf 140753058922600) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671497359) (lf 819734300642869264) (lf 10671497359) (lf 10671497359)) (node (lf 16174686377) (lf 950349690858405902) (lf 16174686377) (lf 16174686377)) (node (lf 1826967) (lf 9002758782482003574796) (lf 1826967) (lf 1826967)) (node (lf 2056437) (lf 8707628905994274553894) (lf 2056437) (lf 2056437))) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1062972118746890278) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 6494019603950962294798) (lf 1990887) (lf 1990887)) (node (lf 3473729) (lf 9003056039848619868208) (lf 3473729) (lf 3473729))) (node (node (lf 8191210140077751713934) (lf 1008906378532012076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302231115) (lf 5460866824533992112136) (lf 5302231115) (lf 5302231115)) (node (lf 132506789159081) (lf 747687708834709540) (lf 132506789159081) (lf 132506789159081)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 1008913529116033048) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 16643981356) (lf 1351717) (lf 1351717)) (node (lf 130306155323595) (lf 6051198663690790535176) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 792727003643379754) (lf 15772246187) (lf 15772246187))) (node (node (lf 110511187370117) (lf 954875284275494988) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964965) (lf 8855446078252865290324) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724066449) (lf 6051198665889813790732) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712114419) (lf 828759099465662500) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389090457605750792) (lf 109960827043856) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015777091763) (lf 122606956314666) (lf 105015777091763) (lf 105015777091763)) (node (lf 1007691) (lf 9002803818478277361676) (lf 1007691) (lf 1007691)) (node (lf 3293449) (lf 8707655929791062081578) (lf 3293449) (lf 3293449))) (node (node (lf 101715631349911) (lf 7600959365160463040542) (lf 101715631349911) (lf 101715631349911)) (node (lf 5302198343) (lf 1044951123838697520) (lf 5302198343) (lf 5302198343)) (node (lf 6778560549) (lf 1044923084413141012) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 140750240546878) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2483134469) (lf 92369916002344) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 1008916274136809536) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929465358) (lf 6272631650169745866760) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995278) (lf 1098975076840013872) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403029131) (lf 1117015865977405536) (lf 10403029131) (lf 10403029131)) (node (lf 16040583345) (lf 950373879711924232) (lf 16040583345) (lf 16040583345)) (node (lf 1728707) (lf 855771899526365196) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583272) (lf 936849888569327652) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 114910844559497) (lf 7822176175558769311768) (lf 114910844559497) (lf 114910844559497)) (node (lf 101717107875993) (lf 17181179987) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 7674728317161321299980) (lf 6510321741) (lf 6510321741)) (node (lf 3473689) (lf 1153049059365027882) (lf 3473689) (lf 3473689))) (node (node (lf 253979) (lf 100066832859176) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 122609506648144) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 8707628896098669903892) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 9002947961154144174142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 107214598045750) (lf 1105927) (lf 1105927)) (node (lf 101716168335525) (lf 1080980466318344256) (lf 101716168335525) (lf 101716168335525)) (node (lf 62127843434573) (lf 8781442887394336833544) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722695729) (lf 936853186835775550) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731940485) (lf 711647910256951312) (lf 9731940485) (lf 9731940485)) (node (lf 1450033) (lf 116010825908236) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 8560027917512914272268) (lf 974871) (lf 974871)) (node (lf 9445854497302812360920) (lf 1153035864822644772) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1677893651) (lf 10201071640) (lf 1677893651) (lf 1677893651)) (node (lf 35738356211743) (lf 1044951123033391140) (lf 35738356211743) (lf 35738356211743)) (node (lf 1013431976446263456) (lf 720657313769357326) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391789) (lf 1071957878195994672) (lf 3391789) (lf 3391789))) (node (node (lf 1220749) (lf 7822347321140702724136) (lf 1220749) (lf 1220749)) (node (lf 128106595131529) (lf 1062977069569114216) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 140749837598740) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457393))) (node (node (node (lf 40134926016521) (lf 123158389325888) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104984289417) (lf 8855446071655795523656) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843385361) (lf 1153035862943596552) (lf 62127843385361) (lf 62127843385361)) (node (lf 132506789224625) (lf 6272640672762163413028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113810124955787) (lf 1008885487811002384) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 1004392886789505044) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 828755799320117260) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2105581) (lf 8707655927592038826022) (lf 2105581) (lf 2105581))) (node (node (lf 3691192343) (lf 7527028273677414498334) (lf 3691192343) (lf 3691192343)) (node (lf 46734412161093) (lf 950357389318963242) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 7231916388498450808846) (lf 1925315) (lf 1925315)) (node (lf 3178821) (lf 1153051258790969392) (lf 3178821) (lf 3178821))) (node (node (lf 88521357598865) (lf 927851479636181036) (lf 88521357598865) (lf 88521357598865)) (node (lf 13758980235) (lf 6272523563778688778248) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 101166076919844) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878288798419763216)))) (node (node (node (node (lf 1204363) (lf 10939990040) (lf 1204363) (lf 1204363)) (node (lf 125355601207458) (lf 1080963973643763766) (lf 125355601207458) (lf 125355601207458)) (node (lf 130305886871693) (lf 9002677715489687502856) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429734148749317144652) (lf 1044928582776586282) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110512261243017) (lf 13691543628) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416781) (lf 131956428636256) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353737) (lf 828743704692031500) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114389) (lf 8560081973902582349860) (lf 16712114389) (lf 16712114389))) (node (node (lf 97316511015049) (lf 112159850332176) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015777091751) (lf 122607493185586) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 8560090967907697573900) (lf 1827027) (lf 1827027)) (node (lf 3244301) (lf 8707664936990316838954) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 8265060166213724373022) (lf 101715094446217) (lf 101715094446217)) (node (lf 15503794375) (lf 1099000916437008432) (lf 15503794375) (lf 15503794375)) (node (lf 15638241445) (lf 140748226986004) (lf 15638241445) (lf 15638241445)) (node (lf 3539285) (lf 1062963873617641552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630814725) (lf 1080956280485314600) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 927853678659469376) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 8707601867903835865096) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 1044932980823097394) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 16040419495) (lf 140752454746120) (lf 16040419495) (lf 16040419495)) (node (lf 64327135043605) (lf 1062937482385784844) (lf 64327135043605) (lf 64327135043605)) (node (lf 206716307144808) (lf 1098979475154960420) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 7674638247921714299016) (lf 900803493190008856) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 101717040758936) (lf 1004393987374891044) (lf 101717040758936) (lf 101717040758936)) (node (lf 778271) (lf 1153029266142167052) (lf 778271) (lf 778271)) (node (lf 3440927) (lf 1153052357899960362) (lf 3440927) (lf 3440927))) (node (node (lf 1269907) (lf 1008898681950699560) (lf 1269907) (lf 1269907)) (node (lf 12101532526851584983048) (lf 134154580066420) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16040911015) (lf 8560081965106489327636) (lf 16040911015) (lf 16040911015)) (node (lf 3309923) (lf 1153035866970128452) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597689991) (lf 1080963977066709046) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 15033172032) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523123217) (lf 9002812823478508863496) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107185) (lf 1098982773421408318) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1171471) (lf 86871082516496) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 950367282910494732) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777863) (lf 1153011673955860492) (lf 1777863) (lf 1777863)) (node (lf 9445854497302006923448) (lf 1153049058962374692) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10268876947) (lf 7822338305145354944536) (lf 10268876947) (lf 10268876947)) (node (lf 175926223028272) (lf 1071972720797663268) (lf 175926223028272) (lf 175926223028272)) (node (lf 876647) (lf 1044923084010487822) (lf 876647) (lf 876647)) (node (lf 3408183) (lf 1153025970023153712) (lf 3408183) (lf 3408183))) (node (node (lf 10551960982613777399830) (lf 116559507521576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906121) (lf 1099008065611399276) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 8707745989688981749780) (lf 136904835915945) (lf 136904835915945)) (lf 3408249))) (node (node (node (lf 79791760605869319544422404) (lf 524323) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 8855365009061525962828) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858317001) (lf 1153055654153191432) (lf 114912858317001) (lf 114912858317001)) (node (lf 8892402629997261095088) (lf 9002758795676143108132) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600770206283894702214) (lf 100065222246416) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 100067571941522) (lf 116010825973780) (lf 100067571941522) (lf 100067571941522)) (node (lf 14564368537) (lf 8560054939110678544396) (lf 14564368537) (lf 14564368537)) (node (lf 17249018081) (lf 140749837746214) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268893319) (lf 819741997224263710) (lf 10268893319) (lf 10268893319)) (node (lf 117111747322053) (lf 1004417077522071594) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 140749837549582) (lf 1597603) (lf 1597603)) (node (lf 3342661) (lf 1062950679075455026) (lf 3342661) (lf 3342661))) (node (node (lf 15100813465) (lf 1117002666804314156) (lf 15100813465) (lf 15100813465)) (node (lf 8634004080183119200394) (lf 7231754255613330292744) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1044925284241702948) (lf 1925227) (lf 1925227)) (lf 107212047908880))))) (node (node (node (node (node (lf 90119) (lf 10939924496) (lf 90119) (lf 90119)) (node (lf 319523) (lf 13690830892) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 9002641686692668473352) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 765703206855852070) (lf 16846266603) (lf 16846266603))) (node (node (lf 110510650499207) (lf 927851487487967304) (lf 110510650499207) (lf 110510650499207)) (node (lf 10994736873683535806474) (lf 123158993305676) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 132505178595529) (lf 6493893502061884063756) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 7010528450110397169700) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 1008885487811166224) (lf 26939175854089) (lf 26939175854089)) (node (lf 7852154917) (lf 140751649538068) (lf 7852154917) (lf 7852154917)) (node (lf 14564270233) (lf 6567833600744187363340) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 1153055656166457382) (lf 3187075) (lf 3187075))) (node (node (lf 12282224791) (lf 10603560990) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289221) (lf 140751649718314) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 747685509006147604) (lf 7047258181) (lf 7047258181)) (node (lf 3539277) (lf 8707746006181656166450) (lf 3539277) (lf 3539277)))) (node (node (node (lf 7158066364012550996100) (lf 954849988058570782) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928731713944436742) (lf 116560447045686) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1062963875027697804) (lf 792721504474628104) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177957) (lf 101166882226224) (lf 16175177957) (lf 16175177957))) (node (node (lf 7379454317793767399558) (lf 1008922877850550356) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12819243179) (lf 950349690455752712) (lf 12819243179) (lf 12819243179)) (node (lf 8265082710607389065360) (lf 1153002877862707212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130803) (lf 828760198977306660) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 123154966773776) (lf 88520417976457) (lf 88520417976457)) (node (lf 135802505322675) (lf 116011631378500) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056403) (lf 1044936278015803404) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 140749837778986) (lf 3375377) (lf 3375377))) (node (node (lf 6789122479188201341064) (lf 116558836432926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8486430125394151096454) (lf 950363986925699122) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547813) (lf 7010501419716539875348) (lf 16443547813) (lf 16443547813)) (node (lf 3391835) (lf 140753059119208) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 107214597963820) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128487) (lf 13690830912) (lf 57727649128487) (lf 57727649128487)) (node (lf 8191291231262545068174) (lf 828755799051681800) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 107764488863812) (lf 1974385) (lf 1974385))) (node (node (lf 42332338626571) (lf 684626312492679184) (lf 42332338626571) (lf 42332338626571)) (node (lf 16040386703) (lf 950349690724188172) (lf 16040386703) (lf 16040386703)) (node (lf 1098997070630109380) (lf 6272631652368769122316) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 141303956283577) (lf 8781505953182282924068) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 10200907800) (lf 3422724115) (lf 3422724115)) (node (lf 4228276267) (lf 950357388916310052) (lf 4228276267) (lf 4228276267)) (node (lf 1585320401457348688) (lf 1153049057351761932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162407) (lf 8707664940288851722288) (lf 3162407) (lf 3162407))) (node (node (lf 1319067) (lf 8265042157312772997160) (lf 1319067) (lf 1319067)) (node (lf 110514274869385) (lf 950373883738456132) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454227529) (lf 7010564470111323176980) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178861) (lf 8781713142954398154832) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208417415) (lf 112161125400640) (lf 11208417415) (lf 11208417415)) (node (lf 97318121808009) (lf 8265060189303468556360) (lf 97318121808009) (lf 97318121808009)) (node (lf 62127843418185) (lf 7674728314962298044424) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 1044949473497514064) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87420906365063) (lf 8855193839290336739344) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695639569) (lf 1099000914021089292) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728663) (lf 8560036924712169029644) (lf 1728663) (lf 1728663)) (node (lf 17249034485) (lf 1153055656032239652) (lf 17249034485) (lf 17249034485))) (node (node (lf 117108257235077) (lf 116558433779736) (lf 117108257235077) (lf 117108257235077)) (node (lf 21475369008) (lf 950352991003951142) (lf 21475369008) (lf 21475369008)) (node (lf 1876163) (lf 7010501416418004992014) (lf 1876163) (lf 1876163)) (node (lf 3375425) (lf 8707800048277673082928) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843104918) (lf 900819985864507436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769480) (lf 140753864646772) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108474212521) (lf 9003074038853966594068) (lf 128108474212521) (lf 128108474212521)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 107212584779800) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 15033172012) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947084) (lf 7674485120582419595272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 1062940782262845478) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432581) (lf 13423370312) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131661) (lf 8855446074954330406990) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595473) (lf 9002650696090946486284) (lf 132505178595473) (lf 132505178595473)) (node (lf 8121131123) (lf 9002776810074652622884) (lf 8121131123) (lf 8121131123))) (node (node (lf 44531361882121) (lf 7822320286348798918672) (lf 44531361882121) (lf 44531361882121)) (node (lf 169332575715348) (lf 116009618112550) (lf 169332575715348) (lf 169332575715348)) (node (lf 1007709) (lf 8560081960708442816524) (lf 1007709) (lf 1007709)) (node (lf 3547567) (lf 7231916403891613597738) (lf 3547567) (lf 3547567))) (node (node (lf 1261021641035644936) (lf 954849988058808350) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 122607895969840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 101165808386068) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 1153055656971763762) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 918844280247222336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 61028197556295) (lf 1044923083607834632) (lf 61028197556295) (lf 61028197556295)) (node (lf 1080994218402152652) (lf 1044931881311469616) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2885787659) (lf 14228676692) (lf 2885787659) (lf 2885787659)) (node (lf 11879637135) (lf 950356287525617672) (lf 11879637135) (lf 11879637135)) (node (lf 8855446076609772716176) (lf 792721504743063564) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577781943) (lf 8707664933691781955620) (lf 16577781943) (lf 16577781943))) (node (node (lf 114910844559501) (lf 711652308303462424) (lf 114910844559501) (lf 114910844559501)) (node (lf 9076626847213796245654) (lf 129757338665068) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056347) (lf 140749837533196) (lf 2056347) (lf 2056347)) (node (lf 3375385) (lf 1153029268155433002) (lf 3375385) (lf 3375385))) (node (node (lf 7969822190145161576584) (lf 136350046027806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729259986953) (lf 140751649783858) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 1153011674492731412) (lf 7047274535) (lf 7047274535)) (node (lf 3440993) (lf 140753864425588) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 1335340) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 1117005965339246656) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 6567833598545164107784) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 130854233047150) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9887797121270128132100) (lf 83572547584016) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1071953479747289230) (lf 950356287794053132) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 680007) (lf 7010501415318493364236) (lf 680007) (lf 680007)) (node (lf 141303956185273) (lf 8560226089090658467876) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 927825091357048856) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 950363985986175012) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 9003083041655174840332) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326247) (lf 936849889374634032) (lf 3326247) (lf 3326247))) (node (node (lf 10805747853) (lf 7822338313941447966760) (lf 10805747853) (lf 10805747853)) (node (lf 128107132035269) (lf 1062965524495695952) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500509225) (lf 936849887495585812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211631) (lf 1153055660595642472) (lf 3211631) (lf 3211631)))) (node (node (node (lf 13745036271623) (lf 116559171977280) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447385737) (lf 8855365006862502707272) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843418129) (lf 8707800026287440527368) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 1099008062188847212) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113810124972175) (lf 900799095143497744) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686353) (lf 116009215361044) (lf 16174686353) (lf 16174686353)) (node (lf 2023623) (lf 1153012773467504652) (lf 2023623) (lf 2023623)) (node (lf 2056429) (lf 1153014974235623462) (lf 2056429) (lf 2056429))) (node (node (lf 1677910035) (lf 136349643374616) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 140751649685542) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 828755799454334990) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 1153049059767681072) (lf 3506497) (lf 3506497))) (node (node (lf 10805829785) (lf 12214255660) (lf 10805829785) (lf 10805829785)) (node (lf 7181295691) (lf 720652915320127496) (lf 7181295691) (lf 7181295691)) (node (lf 136904835670185) (lf 765702107344224292) (lf 136904835670185) (lf 136904835670185)) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1080971123154092056) (lf 1204359) (lf 1204359)) (node (lf 3020234789) (lf 918834384642506806) (lf 3020234789) (lf 3020234789)) (node (lf 114912724082829) (lf 6567707497755597504520) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 801734202898137130) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 92919001391241) (lf 1008918479804039244) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403964941) (lf 123159530176596) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353741) (lf 6124985642184786214924) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905641320661) (lf 7010555471708161441828) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10035389090457605734408) (lf 7600977371862391160848) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 101717107957927) (lf 116010289201200) (lf 101717107957927) (lf 101717107957927)) (node (lf 614427) (lf 1153018271025725452) (lf 614427) (lf 614427)) (node (lf 3326217) (lf 8781442906086034505770) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462601) (lf 8265042151815214858270) (lf 101715094462601) (lf 101715094462601)) (node (lf 6912860231) (lf 1044957720908464176) (lf 6912860231) (lf 6912860231)) (node (lf 15906709733) (lf 1062937482922655764) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 1062957276547874884) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630618117) (lf 107213658521640) (lf 4630618117) (lf 4630618117)) (node (lf 12282290311) (lf 1080973869248479296) (lf 12282290311) (lf 12282290311)) (node (lf 100949364644900102929432590) (lf 6567779555349635563528) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718709326) (lf 140749300826160) (lf 1648379043718709326) (lf 1648379043718709326))) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 1004417075240370184) (lf 16040468623) (lf 16040468623)) (node (lf 1990867) (lf 882793497290637324) (lf 1990867) (lf 1990867)) (node (lf 206716307161204) (lf 1044936279626416164) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 114910844690577) (lf 8264898033328603856920) (lf 114910844690577) (lf 114910844690577)) (node (lf 136901614297257) (lf 17181597856) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 8707745985290935238668) (lf 6241820749) (lf 6241820749)) (node (lf 3490073) (lf 8781713122063677227050) (lf 3490073) (lf 3490073))) (node (node (lf 221203) (lf 900812289283194920) (lf 221203) (lf 221203)) (node (lf 57729796874249) (lf 127557510299752) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1153014973027663892) (lf 15638257863) (lf 15638257863)) (node (lf 3539297) (lf 1153052359242137662) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 900819991971561526) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 14227767360) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523155985) (lf 1153018270757289992) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510795824) (lf 1044939577892864062) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758505101) (lf 7600770206279531741200) (lf 13758505101) (lf 13758505101)) (node (lf 35737416605737) (lf 122607895674892) (lf 35737416605737) (lf 35737416605737)) (node (lf 12618104422855913029654) (lf 8707601870102859120652) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 9445854497302812360888) (lf 8707908128071660404772) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46730922074131) (lf 7527172385566955733016) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228309023) (lf 1044957720103157796) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564909216) (lf 1153002877996924942) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3391797) (lf 1098979475960266800) (lf 3391797) (lf 3391797))) (node (node (lf 87971266199692) (lf 8855364989270316662824) (lf 87971266199692) (lf 87971266199692)) (node (lf 128107668971721) (lf 1062977070374420584) (lf 128107668971721) (lf 128107668971721)) (node (lf 136905372803303) (lf 7674701299961603538964) (lf 136905372803303) (lf 136905372803303)) (lf 3482023))) (node (node (node (lf 40134926082057) (lf 131952334995520) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160329) (lf 131954818023496) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192721) (lf 8781713103371979554824) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419117745) (lf 6567788577942053109796) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671480967) (lf 1080943082922672144) (lf 10671480967) (lf 10671480967)) (node (lf 450611) (lf 950352989795991572) (lf 450611) (lf 450611)) (node (lf 15101272277) (lf 7010528436916257636364) (lf 15101272277) (lf 15101272277)) (node (lf 2007277) (lf 1153018272770555942) (lf 2007277) (lf 2007277))) (node (node (lf 3691241495) (lf 7600815249972386922526) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 116010826154026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 7674638246268285353998) (lf 1925283) (lf 1925283)) (node (lf 3195205) (lf 1153052358302613552) (lf 3195205) (lf 3195205))) (node (node (lf 123705863954585) (lf 954873077803057196) (lf 123705863954585) (lf 123705863954585)) (node (lf 15772278987) (lf 6493884492663606050824) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 855774099891798052) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 878294295977984016)))) (node (node (node (node (lf 1335435) (lf 13087473688) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 12214337590) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724033677) (lf 1153002877594271752) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429734148749317144620) (lf 1062942981286101034) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 6198790635083801870468) (lf 13691805772) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 136354475212896) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085524113) (lf 7010429357724455305228) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443547861) (lf 8707655926492527198244) (lf 16443547861) (lf 16443547861))) (node (node (lf 114908697059465) (lf 8265069165716397735952) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505339063) (lf 14161477792) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 8707664920497642422284) (lf 1827019) (lf 1827019)) (node (lf 3211535) (lf 1153019372550635562) (lf 3211535) (lf 3211535))) (node (node (lf 119309428007061) (lf 112160789856286) (lf 119309428007061) (lf 119309428007061)) (node (lf 13490512007) (lf 140751649767472) (lf 13490512007) (lf 13490512007)) (node (lf 16443613413) (lf 6125057704176870785044) (lf 16443613413) (lf 16443613413)) (node (lf 3359063) (lf 1098992670636671056) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9463472261) (lf 1080971124227833896) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 954875276826345536) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 9002749773083725561864) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194343) (lf 1062947379332612146) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 16644333688) (lf 11476885643) (lf 11476885643)) (node (lf 12819193999) (lf 950340894631034892) (lf 12819193999) (lf 12819193999)) (node (lf 12544308438262509879364) (lf 1071944681640542220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303956300009) (lf 140749837729828) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7674638256168252850316) (lf 918817891967926296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 136351858475176) (lf 950352990869733412) (lf 136351858475176) (lf 136351858475176)) (node (lf 1843423) (lf 8560226075896518934540) (lf 1843423) (lf 1843423)) (node (lf 3473695) (lf 1153055656434892842) (lf 3473695) (lf 3473695))) (node (node (lf 1269899) (lf 1080956277062369320) (lf 1269899) (lf 1269899)) (node (lf 12101532530700077023240) (lf 134155385372788) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781927) (lf 8707655917696434176020) (lf 16577781927) (lf 16577781927)) (node (lf 3178857) (lf 8781713136357328388164) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 16107044928) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192783) (lf 936849886690279432) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363561) (lf 140750240350270) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 43432789811215) (lf 756683906530738192) (lf 43432789811215) (lf 43432789811215)) (node (lf 62126769446957) (lf 950373879980359692) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023641) (lf 6272640659568023879692) (lf 2023641) (lf 2023641)) (node (lf 9445854496202495295672) (lf 8781713118765142343716) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 117108257235091) (lf 8265060162915189489688) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028272) (lf 1098994318561935396) (lf 175926223028272) (lf 175926223028272)) (node (lf 106994141370981130044981282) (lf 1062937482520002574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506487) (lf 7674728336952530599984) (lf 3506487) (lf 3506487))) (node (node (lf 10551960982613777399822) (lf 8855446054063609479208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443769540) (lf 1099008066416705644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 8707800032884510294036) (lf 128108608430249) (lf 128108608430249)) (lf 3424633))) (node (node (node (lf 79791760605869320014209030) (lf 1335360) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118005452542083208) (lf 113263388508236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 123709085573325) (lf 5460875833932270125068) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818464106941382832) (lf 1153012775078117412) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1187857) (lf 900799095143661584) (lf 1187857) (lf 1187857)) (node (lf 133053122240674) (lf 122607895740436) (lf 133053122240674) (lf 133053122240674)) (node (lf 15101272265) (lf 8707628891700623392780) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 8707745999584586399782) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282175639) (lf 900806791724892190) (lf 12282175639) (lf 12282175639)) (node (lf 112713432342661) (lf 1044951123436044330) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 8707745986390446866446) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424585) (lf 1098979476094484530) (lf 3424585) (lf 3424585))) (node (node (lf 15100813457) (lf 13422362668) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 7674476113383164837896) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 1062939682751217700) (lf 7449976939) (lf 7449976939)) (lf 918841536031588368))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 352291) (lf 1008919572671741996) (lf 352291) (lf 352291)) (node (lf 100344827939109294114947140) (lf 1152998479547695112) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 792724804620124198) (lf 15906726091) (lf 15906726091))) (node (node (lf 92919001325703) (lf 1008916280780783688) (lf 92919001325703) (lf 92919001325703)) (node (lf 15771984011) (lf 131955086458956) (lf 15771984011) (lf 15771984011)) (node (lf 114912858284177) (lf 7231763265011608305676) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880243) (lf 7674611236765148987428) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898505) (lf 1080943082922835984) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852154901) (lf 140752454844436) (lf 7852154901) (lf 7852154901)) (node (lf 16711884953) (lf 828759097855049740) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 6567833617236861780010) (lf 3195139) (lf 3195139))) (node (node (lf 12282159239) (lf 100066161770526) (lf 12282159239) (lf 12282159239)) (node (lf 125908377182341) (lf 140752455024682) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 765699907515662356) (lf 7047258149) (lf 7047258149)) (node (lf 3359055) (lf 8707800049377184710706) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 1008913529518686238) (lf 1089541) (lf 1089541)) (node (lf 10847144912192706764834) (lf 123157516910646) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1062962225558880396) (lf 101165808287752) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823949) (lf 855780696961564720) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7379454317793767399556) (lf 1080980471888609364) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879669903) (lf 1004392885984198664) (lf 11879669903) (lf 11879669903)) (node (lf 8855378520966094717072) (lf 738678309214519308) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712130791) (lf 7010564478907416199204) (lf 16712130791) (lf 16712130791))) (node (node (lf 97316510998665) (lf 131951059927056) (lf 97316510998665) (lf 97316510998665)) (node (lf 7010591510958326464662) (lf 116012436684880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1062950676525318156) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 8707718980185845383210) (lf 3457297) (lf 3457297))) (node (node (lf 7969714099905612644488) (lf 123155906297886) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1646665) (lf 950367285460631602) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 7231862348601457147924) (lf 15369543845) (lf 15369543845)) (node (lf 3318163) (lf 1099008063799459948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 112155286667299) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241161) (lf 954876376337989696) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 7674611221371986198536) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856946281) (lf 114361558630480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 7526956208386795044880) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040583311) (lf 1004392886252634124) (lf 16040583311) (lf 16040583311)) (node (lf 972894631594852500) (lf 6493992581253686394892) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 136905641238713) (lf 9002866882067200196644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371210584090) (lf 1004400584444756004) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1585320401457348688) (lf 8781713105571002810380) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 9002812845468741419056) (lf 3211559) (lf 3211559))) (node (node (lf 10403094669) (lf 8855337967672552390696) (lf 10403094669) (lf 10403094669)) (node (lf 128107132035271) (lf 1062965523690389572) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 8707664924895688933396) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195245) (lf 9003074071839315427408) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13356032135) (lf 112163272884288) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 8855355999663247949896) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388905489) (lf 8707745983091911983112) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057856689) (lf 140751448309840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956871) (lf 9150341744470226436112) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446929) (lf 140751649472524) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827015) (lf 8707610877302113878028) (lf 1827015) (lf 1827015)) (node (lf 17249034477) (lf 6494019617145101828134) (lf 17249034477) (lf 17249034477))) (node (node (lf 14295408773) (lf 8855446045267516456984) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 1004399485067329574) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 8707601871202370748430) (lf 1876131) (lf 1876131)) (node (lf 3408193) (lf 1153035865627951152) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140627843104910) (lf 918834384642424876) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443753096) (lf 140753864745076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 1153051256911921172) (lf 136905372803273) (lf 136905372803273)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 918841536568459288) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 1117024657037197356) (lf 1400995) (lf 1400995)) (node (lf 100344827939109294114897932) (lf 8707502788712033533960) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 1098969579281874982) (lf 16040943787) (lf 16040943787))) (node (node (lf 92918464454789) (lf 927853686511222860) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416811) (lf 131955220676686) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556937) (lf 1152999579327774732) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679253) (lf 1153014974101405732) (lf 7852679253) (lf 7852679253))) (node (node (lf 44533509398537) (lf 8265042144118633463824) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 122606687879206) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 8707655913298387664908) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 7674638261661448142890) (lf 3178761) (lf 3178761))) (node (node (lf 153933305790472) (lf 1080950779504230430) (lf 153933305790472) (lf 153933305790472)) (node (lf 8412670170696942895236) (lf 950367285326413872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 855771900063236116) (lf 7852564549) (lf 7852564549)) (node (lf 3244369) (lf 936853188446388286) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 12282306727) (lf 927851479636181056) (lf 12282306727) (lf 12282306727)) (node (lf 100949364644900102929465414) (lf 1062937482117349384) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 1062946279820984368) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 1080987066810892384) (lf 2885804043) (lf 2885804043)) (node (lf 16040468647) (lf 1004399483054063624) (lf 16040468647) (lf 16040468647)) (node (lf 696403) (lf 801728703997820940) (lf 696403) (lf 696403)) (node (lf 1117028513516142774) (lf 1153019372147982372) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 97317584773257) (lf 86871619387416) (lf 97317584773257) (lf 97317584773257)) (node (lf 9076653869361651826838) (lf 130856044986478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021966727823514) (lf 8707718963693170966540) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3408153) (lf 8707800044979138199594) (lf 3408153) (lf 3408153))) (node (node (lf 7969822190145161560200) (lf 1116985074618040360) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729796874309) (lf 140752455090226) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 1153012774004375572) (lf 7449927719) (lf 7449927719)) (node (lf 3473761) (lf 8707800055974254477374) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 1597484) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 13825065024) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523156041) (lf 7674638242969750470664) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913457) (lf 134152767930484) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940491) (lf 6198817656675055681552) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176731336846) (lf 950357387305697292) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974919) (lf 7231862344203410636812) (lf 974919) (lf 974919)) (node (lf 141303956054201) (lf 8707800041680603316260) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7748434236364146507923) (lf 1008889885857677336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592311) (lf 1004407181514620964) (lf 4362592311) (lf 4362592311)) (node (lf 141302345375905) (lf 1153052355886694412) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 1044936280431722544) (lf 3162411) (lf 3162411))) (node (node (lf 1319061) (lf 8855355982071061905448) (lf 1319061) (lf 1319061)) (node (lf 114912455598217) (lf 1062972121565462608) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820872) (lf 1062950677062189076) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3244399) (lf 1153055660864077932) (lf 3244399) (lf 3244399)))) (node (node (node (lf 22541666230281) (lf 116561319460928) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716705222793) (lf 113263120072776) (lf 101716705222793) (lf 101716705222793)) (node (lf 62128917192777) (lf 8781587002582412951560) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314385) (lf 140753327358060) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892722831) (lf 918813493921415184) (lf 13892722831) (lf 13892722831)) (node (lf 132503030800529) (lf 122606285127700) (lf 132503030800529) (lf 132503030800529)) (node (lf 1630359) (lf 6494019602851450667020) (lf 1630359) (lf 1630359)) (node (lf 17248985325) (lf 6567833615037838524454) (lf 17248985325) (lf 17248985325))) (node (node (lf 2080579607) (lf 756691603112132638) (lf 2080579607) (lf 2080579607)) (node (lf 1663171) (lf 140752454991910) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1153014972625010702) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 8781713125362212110384) (lf 3522881) (lf 3522881))) (node (node (lf 10805829777) (lf 524332) (lf 10805829777) (lf 10805829777)) (node (lf 13893214411) (lf 6051162634893771505672) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 792723705108496420) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 1116982327987077144) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 954863182198341686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886871749) (lf 7674512142180183867400) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 101166479573034) (lf 1941613) (lf 1941613))) (node (node (lf 110511187435657) (lf 1080976073842098252) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556881) (lf 6272559594774731063308) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662549) (lf 7231916400593078714404) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724190736521) (lf 8265060158517142978576) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957911) (lf 122607358967856) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007643) (lf 828760197366693900) (lf 1007643) (lf 1007643)) (node (lf 3178765) (lf 9002803834970951778346) (lf 3178765) (lf 3178765))) (node (node (lf 88520954912905) (lf 8855337962174994251806) (lf 88520954912905) (lf 88520954912905)) (node (lf 5302181895) (lf 1062965522348212272) (lf 5302181895) (lf 5302181895)) (node (lf 16443580645) (lf 1071944682177413140) (lf 16443580645) (lf 16443580645)) (node (lf 3473749) (lf 140750643200068) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 918841537642201128) (lf 2483200005) (lf 2483200005)) (node (lf 15503646887) (lf 1117002666804314176) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 7010501413119470108680) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648379043718676558) (lf 101167016443954) (lf 1648379043718676558) (lf 1648379043718676558))) (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (node (lf 12819194023) (lf 1044957718224109576) (lf 12819194023) (lf 12819194023)) (node (lf 1728659) (lf 936836692819181580) (lf 1728659) (lf 1728659)) (node (lf 1693419988264583272) (lf 1062950678135930916) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6493974569610265067656) (lf 92369177608216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 136901614297241) (lf 17181179999) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 8781532961585907662860) (lf 794719) (lf 794719)) (node (lf 3522841) (lf 9003074050948594499626) (lf 3522841) (lf 3522841))) (node (node (lf 221195) (lf 927833887450071080) (lf 221195) (lf 221195)) (node (lf 12101532530700077023300) (lf 129756533555308) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638257831) (lf 6567833605142233874452) (lf 15638257831) (lf 15638257831)) (node (lf 3162467) (lf 1153055657777070142) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 954870335600754742) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 1080987063388209216) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 7674647250169005228040) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 1062953976402378814) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 13758472325) (lf 8264852992934283558928) (lf 13758472325) (lf 13758472325)) (node (lf 26941055115281) (lf 950363984375562252) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777875) (lf 8781388846397831544844) (lf 1777875) (lf 1777875)) (node (lf 9445854497302812229816) (lf 8781695104366632828964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5704425491) (lf 7822320290746845429784) (lf 5704425491) (lf 5704425491)) (node (lf 12819292319) (lf 1062965521542905892) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564843680) (lf 738678309348737038) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3506485) (lf 140749837828144) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 113260972589096) (lf 1302559) (lf 1302559)) (node (lf 119311039013001) (lf 140753059438696) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789404873) (lf 9002866873271107174420) (lf 132506789404873) (lf 132506789404873)) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 131954482479168) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 101553901283135817486237712) (lf 9003074032256896827400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014928) (lf 828753601907441700) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 113810124955783) (lf 1116971880478507024) (lf 113810124955783) (lf 113810124955783)) (node (lf 942131) (lf 950356288330924052) (lf 942131) (lf 942131)) (node (lf 14564368585) (lf 7231889365801174908940) (lf 14564368585) (lf 14564368585)) (node (lf 140754267570412) (lf 1044936279760633894) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10268893331) (lf 7822176178857304195102) (lf 10268893331) (lf 10268893331)) (node (lf 97926681115941660810297348) (lf 950367284923760682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 8707655914397899292686) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1153055656837546032) (lf 3227973) (lf 3227973))) (node (node (lf 123705863954577) (lf 1008916274136809516) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893197963) (lf 6567671468958578475016) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 882795697656070180) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 878301992559493136)))) (node (node (node (node (lf 1597579) (lf 819744752982736926) (lf 1597579) (lf 1597579)) (node (lf 1026913085091496068) (lf 112162400469046) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 130305886822541) (lf 738678308946083848) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749316948012) (lf 1098971778305130538) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7379382255801213173892) (lf 1008919579315667022) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068262641749675245580) (lf 136355548954736) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 132505178546321) (lf 7231790286609372577804) (lf 132505178546321) (lf 132505178546321)) (node (lf 1117027414004498644) (lf 8781442902787499622436) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 97317584773263) (lf 8855364976076177129488) (lf 97317584773263) (lf 97317584773263)) (node (lf 101717107859607) (lf 14966784160) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056415) (lf 1153019370537369612) (lf 2056415) (lf 2056415)) (node (lf 3244303) (lf 882806693443436586) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349897) (lf 8265069173412979130398) (lf 101715631349897) (lf 101715631349897)) (node (lf 15503843527) (lf 140752455073840) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 6272631656766815633428) (lf 15906676933) (lf 15906676933)) (node (lf 3490135) (lf 140751448506448) (lf 3490135) (lf 3490135)))) (node (node (node (lf 10000343173) (lf 1116999921246863400) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 1008918473160097856) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 1153011673687425032) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194319) (lf 1098976176351641650) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 16644595832) (lf 13624500363) (lf 13624500363)) (node (lf 16040583339) (lf 1004384090159480844) (lf 16040583339) (lf 16040583339)) (node (lf 12544200348022960848916) (lf 1098966279404814348) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303956299961) (lf 7674701308757696561188) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 7674638256168252850312) (lf 927825091356885016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 136351858475160) (lf 1004396186398179364) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827023) (lf 8707800028486463782924) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 828760199782613040) (lf 3490079) (lf 3490079))) (node (node (lf 10671579283) (lf 11274813480) (lf 10671579283) (lf 10671579283)) (node (lf 12101532530700077006856) (lf 17181597880) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15503777959) (lf 9002803822876323872788) (lf 15503777959) (lf 15503777959)) (node (lf 3211625) (lf 9003074065242245660740) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 16643981376) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750412305) (lf 1062950676256882696) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192074417) (lf 936856485370658884) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9961593089371192508422) (lf 7527028265980833103888) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 62125695672337) (lf 1062965519932293132) (lf 62125695672337) (lf 62125695672337)) (node (lf 1777815) (lf 6494001588452941152268) (lf 1777815) (lf 1777815)) (node (lf 2056315) (lf 9003074047650059616292) (lf 2056315) (lf 2056315))) (node (node (lf 14295408787) (lf 112160387203096) (lf 14295408787) (lf 14295408787)) (node (lf 21475369022) (lf 1099000915631702052) (lf 21475369022) (lf 21475369022)) (node (lf 1892581) (lf 140748226936846) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 8707746005082144538672) (lf 3359035) (lf 3359035))) (node (node (lf 10551960982613777367054) (lf 123156577386536) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 7969930299079227113608) (lf 140753327775852) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803301) (lf 9002947938064399990804) (lf 136905372803301) (lf 136905372803301)) (lf 3449251))) (node (node (node (lf 79791760605869320014209028) (lf 548928) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034123400) (lf 8855392030659290234956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 132505178595533) (lf 720654015100207116) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818463007429755056) (lf 6494019616045590200356) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 9346855575561) (lf 918813493921579024) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 950363984912433172) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711950553) (lf 8781415867995595816972) (lf 16711950553) (lf 16711950553)) (node (lf 141303956250849) (lf 8707800042780114944038) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 10671546515) (lf 927828389891768350) (lf 10671546515) (lf 10671546515)) (node (lf 125908377215173) (lf 1062965521945559082) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8707800029585975410702) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 140749837844530) (lf 3457353) (lf 3457353))) (node (node (lf 123705863905425) (lf 927853678659469356) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928820162629) (lf 8559919828922833928200) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742763) (lf 1071946882005975076) (lf 7315742763) (lf 7315742763)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 1106053) (lf 878288798956634136) (lf 1106053) (lf 1106053)) (node (lf 417827) (lf 13825065004) (lf 417827) (lf 417827)) (node (lf 100344237589254090412032012) (lf 720654014831771656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 801732003874881574) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370119) (lf 1080973874818842696) (lf 110511187370119) (lf 110511187370119)) (node (lf 128654337392778) (lf 136353133035596) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353743) (lf 8707502790911056789516) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 8560054952304818077732) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398543) (lf 9664200720) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852040213) (lf 116009483894820) (lf 7852040213) (lf 7852040213)) (node (lf 778333) (lf 7231916387398939181068) (lf 778333) (lf 778333)) (node (lf 3252619) (lf 828759099868315690) (lf 3252619) (lf 3252619))) (node (node (lf 1253401) (lf 900806791725056030) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 950357389721616432) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 792721505279934484) (lf 7852630117) (lf 7852630117)) (node (lf 3440975) (lf 9003074055346641010738) (lf 3440975) (lf 3440975)))) (node (node (node (lf 872488965) (lf 1080971123556745246) (lf 872488965) (lf 872488965)) (node (lf 10847144904496058220550) (lf 131953610063926) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1062963875027648652) (lf 855771899257929736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177933) (lf 882802294725836848) (lf 16175177933) (lf 16175177933))) (node (node (lf 1138699) (lf 1117009266760155220) (lf 1138699) (lf 1138699)) (node (lf 16040468651) (lf 1004393985495842824) (lf 16040468651) (lf 16040468651)) (node (lf 8855446076609906966672) (lf 747685508469276684) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130743) (lf 7231925407792333471780) (lf 16712130743) (lf 16712130743))) (node (node (lf 114908697043081) (lf 136349106503696) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 127557510103144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1071957875780075532) (lf 2056395) (lf 2056395)) (node (lf 3490065) (lf 1153025969620500522) (lf 3490065) (lf 3490065))) (node (node (lf 7969822190145161576596) (lf 9150666011339979096094) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729259987013) (lf 1062965522482430002) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8560027921910960783380) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 140753327554668) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 112161125400620) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1008919572671742016) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125265038) (lf 8707628889501600137224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946257) (lf 127555698163816) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9887797105876965343236) (lf 7822104113566684741648) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 855780697633505422) (lf 950352989259120652) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1098997070630109332) (lf 6567779557548658819084) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641107641) (lf 1153025969217847332) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 900803493190172696) (lf 12013707411) (lf 12013707411)) (node (lf 1414197357364789290) (lf 116010826104868) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 193520556818524) (lf 9003074034455920082956) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227943) (lf 1153019372953288752) (lf 3227943) (lf 3227943))) (node (node (lf 1269909) (lf 109962437656616) (lf 1269909) (lf 1269909)) (node (lf 114912455614601) (lf 1098994320709419076) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 1153019371074240532) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244397) (lf 1153055658985029712) (lf 3244397) (lf 3244397)))) (node (node (node (lf 7305658333200028598407) (lf 113260637044800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 112163608428616) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192781) (lf 1153029265873731592) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 1062977066146562152) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879653521) (lf 140752454778892) (lf 11879653521) (lf 11879653521)) (node (lf 2023647) (lf 8781397853597086302220) (lf 2023647) (lf 2023647)) (node (lf 2105595) (lf 828755801064947750) (lf 2105595) (lf 2105595))) (node (node (lf 954846693886673028) (lf 123155503644696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 565315) (lf 1044957720237375526) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1153011674090078222) (lf 1925351) (lf 1925351)) (node (lf 3440961) (lf 8707908134668730171440) (lf 3440961) (lf 3440961))) (node (node (lf 8191210140627843072142) (lf 927841584031383596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663051) (lf 5239505895649074839560) (lf 1663051) (lf 1663051)) (node (lf 136905372803241) (lf 1153055654958497812) (lf 136905372803241) (lf 136905372803241)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 954852741401444376) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 16107044908) (lf 1466531) (lf 1466531)) (node (lf 114912724082885) (lf 720657313366704136) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846250155) (lf 140748629737510) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001325701) (lf 954875282128011340) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741897609229) (lf 136353267253326) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579145) (lf 720657313635139596) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121131093) (lf 6567833613938326896676) (lf 8121131093) (lf 8121131093))) (node (node (lf 10035389090457605750796) (lf 8855337954478412857360) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11437512784544503578646) (lf 116009886548010) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007699) (lf 8781442889593360089100) (lf 1007699) (lf 1007699)) (node (lf 3211529) (lf 8560081977201117233194) (lf 3211529) (lf 3211529))) (node (node (lf 153933305774088) (lf 10603724830) (lf 153933305774088) (lf 153933305774088)) (node (lf 8412670172895966150788) (lf 1004410480854859824) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 936836693356052500) (lf 7852564517) (lf 7852564517)) (node (lf 3342673) (lf 1062953978012991550) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409392645) (lf 878301994170105896) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 954873077803057216) (lf 15503532199) (lf 15503532199)) (node (lf 100948774286038799349235726) (lf 140748226887688) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856897103) (lf 1071953479075741744) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9597722763) (lf 1080987068958376032) (lf 9597722763) (lf 9597722763)) (node (lf 12819243151) (lf 116010825875464) (lf 12819243151) (lf 12819243151)) (node (lf 1745107) (lf 101165808320524) (lf 1745107) (lf 1745107)) (node (lf 2039929) (lf 855785095276511268) (lf 2039929) (lf 2039929))) (node (node (lf 114909770817673) (lf 756688304577249304) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653868811560468630) (lf 134155385176180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1153025967607234572) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 8707908131370195288106) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 11274649640) (lf 1269787) (lf 1269787)) (node (lf 44535120437257) (lf 116011631575108) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040927463) (lf 6494019607249497178132) (lf 16040927463) (lf 16040927463)) (node (lf 3490145) (lf 8781587032269226901566) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7231862348606289805445) (lf 100066497396790) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121824421) (lf 1008922871206674496) (lf 97318121824421) (lf 97318121824421)) (node (lf 53331750412365) (lf 8707655911099364409352) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722695761) (lf 17181376672) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13758472331) (lf 711647908914774032) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176328683662) (lf 1004400582834143244) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 581655) (lf 7674584201973245181964) (lf 581655) (lf 581655)) (node (lf 136904835801273) (lf 8781587017975575740452) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220629) (lf 1116976278525181976) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 950367284521107492) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564909264) (lf 1153055654421626892) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309867) (lf 1062950678941237296) (lf 3309867) (lf 3309867))) (node (node (lf 1319053) (lf 112161460944936) (lf 1319053) (lf 1319053)) (node (lf 128107668906181) (lf 140752455336016) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 1098979474081218580) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 123156241842240) (lf 40133852274697) (lf 40133852274697)) (node (lf 128105521225897) (lf 116561655005256) (lf 128105521225897) (lf 128105521225897)) (node (lf 53331750363153) (lf 9002947931467330224136) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419314353) (lf 140753864228980) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671480971) (lf 927820693310373904) (lf 10671480971) (lf 10671480971)) (node (lf 131953274978448) (lf 950349691261059092) (lf 131953274978448) (lf 131953274978448)) (node (lf 2023575) (lf 6567806579146423091212) (lf 2023575) (lf 2023575)) (node (lf 2105589) (lf 828759099599880230) (lf 2105589) (lf 2105589))) (node (node (lf 1677910023) (lf 7379454321087469649950) (lf 1677910023) (lf 1677910023)) (node (lf 1613893) (lf 950356289807319082) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 828759097989267470) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 9003074054247129382960) (lf 3547567) (lf 3547567))) (node (node (lf 15100813471) (lf 918844280247222316) (lf 15100813471) (lf 15100813471)) (node (lf 15772262603) (lf 6124949611188743929864) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 801730904363253796) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 878285499884830736)))) (node (node (node (node (lf 1597575) (lf 1116999920173121560) (lf 1597575) (lf 1597575)) (node (lf 92370051022980) (lf 1008906378532094006) (lf 92370051022980) (lf 92370051022980)) (node (lf 112713566560397) (lf 8707529810309797806088) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722466349) (lf 882798996190953514) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110512261177481) (lf 1117004870861127756) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416805) (lf 136353669906516) (lf 59926672416805) (lf 59926672416805)) (node (lf 132505178579089) (lf 6493920523659648335884) (lf 132505178579089) (lf 132505178579089)) (node (lf 16712114405) (lf 7674638258362913259556) (lf 16712114405) (lf 16712114405))) (node (node (lf 97316511015053) (lf 8855355968876922372112) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669491) (lf 116010423418930) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608356753915930) (lf 7231925394598193938444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195149) (lf 1153018273038991402) (lf 3195149) (lf 3195149))) (node (node (lf 101715631349909) (lf 109961766567966) (lf 101715631349909) (lf 101715631349909)) (node (lf 13893181639) (lf 1098994319367241776) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 1098966279941685268) (lf 15638241477) (lf 15638241477)) (node (lf 3490133) (lf 1044949475108126800) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 1008913530189774888) (lf 4630683653) (lf 4630683653)) (node (lf 8486322021408760414342) (lf 13422362688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 7674584199774221926408) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 855781796473192498) (lf 16175194347) (lf 16175194347))) (node (node (lf 10403045515) (lf 16107462768) (lf 10403045515) (lf 10403045515)) (node (lf 11476983951) (lf 140751649439752) (lf 11476983951) (lf 11476983951)) (node (lf 1744981) (lf 1044923083876270092) (lf 1744981) (lf 1744981)) (node (lf 206716307161192) (lf 1071957877390688292) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 7674566190327676371080) (lf 819738698689380376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 136901614182553) (lf 17181696160) (lf 136901614182553) (lf 136901614182553)) (node (lf 778319) (lf 9002893890470824935436) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 1153051258388316202) (lf 3359007) (lf 3359007))) (node (node (lf 1302683) (lf 954855485616947240) (lf 1302683) (lf 1302683)) (node (lf 12101424440460528091144) (lf 129757338861676) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040911047) (lf 828759098391920660) (lf 16040911047) (lf 16040911047)) (node (lf 3195235) (lf 8707800059272789360708) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617368583) (lf 1008913531129298998) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222823) (lf 1117015860944044096) (lf 101716705222823) (lf 101716705222823)) (node (lf 62127843434569) (lf 8707664918298619166728) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 1071961175657136190) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 918813498284261508) (lf 8855148803294062952464) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695672361) (lf 1004407179904008204) (lf 62125695672361) (lf 62125695672361)) (node (lf 1827033) (lf 9002749775282748817420) (lf 1827033) (lf 1827033)) (node (lf 9187586568371679461560) (lf 9003056033251550101540) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5704458261) (lf 109961363914776) (lf 5704458261) (lf 5704458261)) (node (lf 12819284126) (lf 1062972118612672548) (lf 12819284126) (lf 12819284126)) (node (lf 843877) (lf 792721504877281294) (lf 843877) (lf 843877)) (node (lf 3359031) (lf 8707718983484380266544) (lf 3359031) (lf 3359031))) (node (node (lf 10551960965571011592206) (lf 8855392010868080934952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107132035209) (lf 1071986467847127148) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789404841) (lf 1153025968144105492) (lf 132506789404841) (lf 132506789404841)) (lf 3375481))) (node (node (node (lf 79791760605864921497911300) (lf 136350381572160) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123428) (lf 8265069198701746569292) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101553901350691461298487312) (lf 1153051256106614792) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9445818464107210014896) (lf 8707610890496253411364) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 13892837519) (lf 9664036880) (lf 13892837519) (lf 13892837519)) (node (lf 133602945163411) (lf 1004399483859370004) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885013) (lf 7674611223571009454092) (lf 16711885013) (lf 16711885013)) (node (lf 17249018097) (lf 1062950678270148646) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671562903) (lf 92369580261406) (lf 10671562903) (lf 10671562903)) (node (lf 97926681115943859833552900) (lf 950373881993625642) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1153018271159943182) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 855785096216035378) (lf 3293509) (lf 3293509))) (node (node (lf 10805780625) (lf 1080973869248479276) (lf 10805780625) (lf 10805780625)) (node (lf 15772246155) (lf 828739306377019400) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052578913616040) (lf 936838893184614436) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 89619861864464)))) (node (node (node (node (lf 1335443) (lf 878301993499017246) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 113261912113206) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697860) (lf 747685508200841224) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177963) (lf 140748898172970) (lf 16175177963) (lf 16175177963))) (node (node (lf 7379454313395251101828) (lf 13825761358) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11068532859376786243596) (lf 116009215262728) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353681) (lf 8559955859918876213260) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 9002803831672416895012) (lf 2023543) (lf 2023543))) (node (node (lf 114909770817679) (lf 116557896908816) (lf 114909770817679) (lf 114909770817679)) (node (lf 135802102669479) (lf 116011228725310) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826971) (lf 882806691430170636) (lf 1826971) (lf 1826971)) (node (lf 3293455) (lf 1044936280029069354) (lf 3293455) (lf 3293455))) (node (node (lf 119309428072601) (lf 8855364983772758523934) (lf 119309428072601) (lf 119309428072601)) (node (lf 13893165191) (lf 116010826219570) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 6493992585651732906004) (lf 15906676901) (lf 15906676901)) (node (lf 3539287) (lf 1062977067757174888) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 1080976068271767616) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717255) (lf 7674593206973476683784) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 140749435043890) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 5829855753602429288464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419471) (lf 116009215295500) (lf 16040419471) (lf 16040419471)) (node (lf 12544308438262509879316) (lf 140748226920460) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775456441) (lf 8560145024297365651492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7674638256168252833928) (lf 1080947480969183256) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1116994424628641944) (lf 950356289404665892) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1826975) (lf 8707908114877520871436) (lf 1826975) (lf 1826975)) (node (lf 3522847) (lf 7231925414389403238448) (lf 3522847) (lf 3522847))) (node (node (lf 10671579275) (lf 7600959370658021179432) (lf 10671579275) (lf 10671579275)) (node (lf 114912455614661) (lf 1062972120357503038) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266164902) (lf 1153018271562596372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309929) (lf 1153051260133146692) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355786375) (lf 109962102112320) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 7600977402648716738632) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434513) (lf 140749837500424) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363505) (lf 1062957274937262148) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 87420906365067) (lf 7600815242275805528080) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416572945) (lf 1062972117002059788) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728711) (lf 6567788564747913576460) (lf 1728711) (lf 1728711)) (node (lf 2056435) (lf 1153051257985663012) (lf 2056435) (lf 2056435))) (node (node (lf 10268876933) (lf 113259898847256) (lf 10268876933) (lf 10268876933)) (node (lf 175926223028272) (lf 140751649669156) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 6493992582353198022670) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 8781532981377116962864) (lf 3391803) (lf 3391803))) (node (node (lf 86441664369572064459407374) (lf 131952670539816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560226109437932765320) (lf 140753327874156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388489) (lf 1153035863748902932) (lf 132506789388489) (lf 132506789388489)) (lf 3473785))) (node (node (node (lf 84122371432583) (lf 1597504) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 116561923440716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912858316945) (lf 6051171644292049518604) (lf 114912858316945) (lf 114912858316945)) (node (lf 1990771) (lf 6567806592340562624548) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 927820693310537744) (lf 26939175854093) (lf 26939175854093)) (node (lf 133052920774802) (lf 950367283447365652) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272217) (lf 9002776796880513089548) (lf 15101272217) (lf 15101272217)) (node (lf 141303889133792) (lf 1153035864956862502) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 12282159251) (lf 1080950779504066590) (lf 12282159251) (lf 12282159251)) (node (lf 117111478853765) (lf 1062972119015325738) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1153051256509267982) (lf 7315726437) (lf 7315726437)) (node (lf 3391821) (lf 9002866889763781591090) (lf 3391821) (lf 3391821))) (node (node (lf 1008894837821472912) (lf 1008918473160097836) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388872717) (lf 8707493781512778776584) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1098968479770247204) (lf 7449960491) (lf 7449960491)) (lf 1080971122617221136))))))
set_option maxRecDepth 524288 in
private def p26121 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96e33285930b6a096c2f74ab1841e40b23bbc5ff0c1f02b414144198f4a1dda1e0d0510e81088e20c852c842b095c11b4201832e0d02001c60f019630dc1008c71061a0c4c61f8223000631a42c285ab047e085481e8740800731c418b83150006083c5588ab304de302c637868320561b142ca81470d3a0d0427c83c10989302e0658c37060e2fee60a81cd1851088e0658223186d1d1e20b852c8c1f032c61b820f0c1e3114147874717f5183e0658c3715622acc817860f17f60a6c63586070dd602ec296460f816607243078286844b0e6c011406586ce12e41ba4003989a032c61b8003047630fc11c8313041e092463485b5046e018c032801315622acc17e85610d0a13c4367833f0a0617ca001c003062631c2001cc4d019630dc10080030fca1d04605822504460852112c0cb186e163c1128c6e9817083c0658c37052a0a2414b8bfb188a31ac3a6c0b3208108960658c370b164132111c035006240dc60a4003987e3134638874d0e86032c61b8201061a089411185590b5a000c02b8c6d18163f8c1418fd29fc7032c61b82891fa70afc6224c71841e0be40658c37028e305410782fb0d060c1c6374225819630dc100830d062630fc11d822487830f0427885b30be5318e27a84f0940316542f846db80ca08da369c6d309b61b6a38bc7e70e2d211e2cc9048908b1fac3eb47018e020012382c7050009183e307852c8fab1f543e347b78dd602c23a3c1cf18510e3e1b4841d071d1cd61b3858d09720dda385c2091fa5105620a852c8e071c2c39a421d8412166410e46818b3e19ee104821c8c0b0da41c742f580ca13c210bc209008a085a10cc2090431032e0658681189a082410c82170b3e01146358a010cf5032e0658c5a843f082481340cb847240843408c4d041209441348c3f18d216ac06585a3043e002c0128045009a2fec63182f5188a0a2c42342f58412168c10f800b205631540248c15008a2fec02680090d023134143860718d60a643a340cb98de0bd40658c5485eb09a4634858104a230fc2d582392042082417a82f3060a3054024821f0b3e16946358c6306ce181462285fd044a156c3a287e70f6d18167ea804904120a1c05986051089032e811904f20420c341348c6918de16041288c3f0b5608e43408c4d0412311411287430e061c543e180cb043e167c635828d0ca23f8a065c681189a0094022804d17f6318c14580ab18e2032a811c209204541463f28742a043081c62a820520a1280614c8bfa8cf731ac3408c4d0412086c10c821718c616640228c6917f6109c32884031402408433d82c30cf1409610485a30431211e812840320991d1e6318bfb18d6109c20188468e0f1c1c3a348458412087c2d28c630b3e31ac3408c4d17f6109c2018845204118163408c4d04120024059821f17f6167c14c8c6a8c07180c302852ca0a33114827c209209e157c2b082ff00320a1a827c209043e002400582ff0ade0a1a638c40318d61bc463846818d02316a826c6f318d5412e2d190478412411a824c209043d411e022821ea08b0da402685a50715410e1b4804d0b4a0e32820c607050d40fe1018224a07b1c0c3a18224a07708242cc8218a0731f943a6503797f6072c614503587e2108a819c4f5098d1c6638c90318faa1dd2340c2610412086c63190310432012460a804517f600940058367041215842be85990b3e168c6348c6b18de100c25c83770ee21dd438187070e861ed438c8681188a02ac14980ca8d030a9c15282a118da302c61f85fb0b52015c101855b04561a0418682fd18a940c613090298412085a10dc209009a169410d4847908e0c0462d8c372052087c10c8c4d04d2094433d8c68a05f184405e8286a05b051c815c68305fd40a662d82610432085c2af8009050d409e2d1868305fe002c10f484585a21704423821f0b3e31ac15f86510cf2280233dcc3f0b820b4412185ab108a211c0058025008a2fec8109025188a0afc636864d140219e4378867aa04b02ac81287030e86089418682f305f23152812c7150195408e17c82fb0016158410f502197f60b44605813901fe23b280fc4f30aa140761028057044d1c8e391901b8fd61cda80cc20f202f06e417f49f980aa16ac11349ad935a17244fc501589ae13540dd80bd0a59404e1b090118fb61f743b3500f8fbe40363e9877c987714ec27d849b0aa117de071900a8beb17dc2ae85f4983314ec25784f309e130466088c19060230ea608c30506063042805c1b703c12b5e29e8ff087830f3c1e084f095ab2b5456b84f087cb06fc01143df87ca13641ef50098412169410f46098c161824296500787e614b43048448a00b140c0d45003837206ec01150018a0606aa7ffc7a91ffb1fa43c94ffb87d2101a7fccdf504c2389a7fbcca504c232aa13dc209041609ea7fac53d072e0fb423c84429fe714ec2408ff1872e111a7f7c3970a7612042214fed8a7612342a74feb87da107a7f4c68705fd3f9e0c687370fd61caa7f2c3350a0a06aa0d6c6ab0af5068e0d684dd034502ee05d82869fc717f430d4fe18b5217fc31846298c4218a42bd4fdf85e60c3a7eec09907c1141e2568507097d3f6e29a852f0a8d3f660db81e29faf14d42398548816b14c429a84690a8502c605880b50a593f562b9855f1fa7012410f4fd1828e0bf27e7c2010429) (q (ReplayFast.packedGroup 6 0x1dde10287768bef14fc2fb500b8a7e402a815c20f20553fa61078fe8870f0da41c3438d86d20e3205dc20d0175053625a814c846f082c11b45558a7615522a8c53b0aa1153e29d854e899312bc26444c5895e13121fcc36d07f10e261b4838887170da41c544438a7a110a1d1c36b07450a1e1068286888b14f422244418a7a1102223c53d088d112629e8448986f032c61b42ff841e0bfa17ec20f05f90be610782f885f7083c17d4fd1841e3f427f2c17b1fc9079e29f81e69fb314fc7ec41e18a7e07820f1c53f03c5079629f81e48e6713ec399474d841a1d32817c20d205d3fb627d8feca2a707dc06880cd22a3008c82f914f82ea0692857c53b03f642ba8a6c53b03f6127c37d855498e313f40fd8c70a13b1b5436990dd0d4642728a5c14f03a545260c1835503d314fc0f4506d8a7e060c1aa906ca28f14fc8365145899e06328a1c39909e145060a7913ca27f14fc2fb80cd022a008c0be900aa27b034c0e9513b83ae144c2175139872e12141f150918026059a2a1c535031a42442a150e1a23243841c5513787da108a89ac5010dee17943685133846a16fa898c03b013544be376842686fb12bc34d837c8f27055c3c9512983a204fa84fc0d102ca074a1dcc5cb07711f5606680228f5f14f41cb84f0837f14fc0df477d879213c23bac4b9172d1cce29d848d0aa11cbe3ea87748a8f14ec84f44c38a6a151c3d787ab0f621f743f0872f22050ee6257807322521344266818d0e621ccc3e987b10efa1f841dc86b906de1a2426140e38fa613343be83ba81bf037c0718022a20701cc2e59102a25b0f7c1ee85950b6617ba895c49d012a069427683e2a25312bc2e591290d6e133c3ef87e10fa61ec43be87330772063c1b7814f098944a603985cb224f063460a86b6a24b07cc0d3512388f6107a890c53902da076288fc455220144760a7908298e314ec638511b8eda0d6a88cc6e10dbe15ea3bdc7dd0ef5445e848818ea22b43a40c651118c464442889c72f0fba1d9c1ae5103a2060632888c61f0af5443e0bb81f1012a06927f8c63d1fe127fe22689fe8aa714ec37d8552a21b1a9c19a86d8a21714ec0fa90aea2131a8435b4ff18a7e03dc7f844bd895a12f2883c53f09fe07cc2a95105a1d60d8a3c9c68f0f25435629c90d48e6f14e41b087630ece1fac3ee87370fb60764881c4d10d6d27de2e385cb13ed44061c883baa1ff053c263c4f7098d43f60b68188a17b12bc85e50f985d643e287dc3f10a5943e624e813ca1ef01b40c650f5834643ce0d2817b067543c627681a48f2f4034398476f8f621e5a394c76f0e511e163f58784a1df0b8416f88f2a1731bec85c50ed891e109a875c18921d3423c3b344c7895e131a840c4af210131362578c4ca1cf172c038839108b20eea872c76d06c51f463e987d0a1c7137427786d4a1c3189c37a50df8a5a1bd484d862707f1437635285d30da1436e27886d10bca0e8a1bec37d0985131e34c84c6a113120c56b504d8a7242227d6c6450c963eb2635c34f02da0d74635904ca143433c359432787da14b2192c32509de0c9a358d0a10d6143660b090d782f613e40d350d58e7a0762869c0952001434680181d2a19f3ff43ec50cd81a604fa865c08b00fe008a864c68f0d65431e29f81b703c217dc06f811b20be0692819c4af206543161a487590ebf1fa43af50c38076035a3abc7eb0ead41ee3598845908a1d5a3cdc7eb0f36134a636c35118da41ea860c2e520ca3f5a85fc4af02c242f627c84c6a1771a2435950b98a76126427d854ea10f0d4429c8173210d1db63b7876c8f131f4c3c450b781a642d63138497084542ce037818ca1631a847ef50af893e1552856c5c50d6d429e29d81ef214d42ae2368542a0eb12bc83a5065a0ca1eba854c4b5095e059a853c18306aa3f62852c0ef0045428e2458446a14313341dd509f8926153a84ec5dd0af6426e30f86e10de942660768ff4a12f1dac3d887af0a8d1cfe3b7873ea12b12542a85093831242463d5908f8fba1cba846c6a50d4615ea845c7af0f621dac1b1508998da0762843c35d210b1d8c3b587eb0f621cdc3d781d90a1a151a39ec73d20cb41941af5083895e131a840c379098541fe29a8546a0fb034c23f83ed084141ee0b9904ca0f312bc26150778f621eba83ac161098d41ce0fd8552a0e3051c17c506f82da4132836c1ed1fb102961cd84f08147028c00380a4a0d714140d350698116400a816c505205917de0c085f6837f06fc06f81e08f2712b43c950678f5e41963d8876aa07b14ec0fc903ca0c714042f286d8a0c308d4197505f82be0564011505d8a76154a82dc53b207941661cb83e2a0af3f6c7e9c7af0f620d3c7e9505582da413439b87eb0e56414e0ab8188a09b14e41a781b103b1410625684bf1ffe3f6a3c9c4bf03121e4c3f4872ca07b13f4638503782ee069a816c17b034d409e06d8110a0431a4434b857aa03f1ec439e50179fb63f8e3d787b11fa71dac1ae4c718df2154a637c7af0f621f82636c35d18d71cdc3f5876298d30fdc2964c5b8a76407a62ac4f5098931361bc84c4988b0fd47f7474380ee16f63a187e50e1916ee2de85bb09e11b6e10585bd0db530fe2b78573202d30563f08c0b8f621cca559c20d15652fee365833a8007000c62a80cb186e0c045fd4ab381660a1a001c00318b5) (ReplayFast.packedGroup 6 0x1552850d0a1097547860b991e0a4cf15bc31552658372465e1fc852ca123407c3ad47558a660dc48cb430b897e1d54185479b8bd212741ef4799800e42423c8c0490d6b168c8244507801200640b343ab85e638da1d3c4ad074e1e443cc8ffd0f361c0c3ec818b07561ad21d4c04b0c090e9e256850709820ea40c5872b0e061e6c3f183a687530ea41d8879b0fae1ad21e9c533097d0f161e983c509e116ce2d985b109e1498e32082caa19f433c25f52618b3e412292fc171031149760a38166a3af1a3c29991d6897b0dc425e525b8d6631bc2a252598d42251292bc7a5211e1adc26881889fa31a147e85255890e15523aac76f0ea931f62498554980f31f460381091aad14d629a835ca4a70264198817b200149461bf816518a9493e3138feaa49b01b40c7524b8c4e107a924c5010bca0f6a923c009013949163bc8004a4870224011524188da27ea91fc47d088944c602e9130a47b0db429643a7874e1ad291dc7a3000948e60388110a46f0dbc21052358a5e1512919c06f0b8a44222f1c5db0bc615ea918c6010af51e7e3cf841906e548be03692170fc2302c0c651e381b6478c218522d8bd61b62915c0db03ad48a67b084b91b7d489e2f386d2a44b0e8c27851a581b646928cbc4bb232e10327fdc5331ff6465c25d52238f4a1ada384c7090fc1479e8f381d6a44316841c3521fa0ee41fa311c6270c460e2a90ec3970881486e042921982f2069290bc5c70d7148563d2877b22d5484e042817923e148460fb80950345481e0af8505240e0cdc902869709de138427386a50356408488c808520be400c634520f808e0e22906c505066e4814905c4ef034d48262948422a40f141419b909ca27f0e4489f52058a0a179c19b86d8a40714bc230837123294806025838ca3ff034c83e83ed23fb0e342ce8422a13b1bdc84e51fb81de03cc011519d88fa0fb48ce4feb88fa3faa8fcc63d0f8147de19b91f58126068a8f9c177037e17dc82f51f18a0a0cdc0d451ef8b4a181281ac627091e033c81a51ed89de06aa8f5c7890f5947a60bb81aaa3cf133c21741d986a606c40ec515182f245428f2c6ef0dad478e28981d6a3c30d4c85847e782ee1f9a8efc6010c5547761b7868920f1476e257852d098a074c0238417236d47661b78406a3af428425f51d5808e0e2a8a5c0c12295474e31e8440a3a3423c8a240f581ea402a8e7c49909f615428e6c1b72397060c1aa81e2a393060c80551c78ef60eea8e2c04b03a5470e1b7814f0989149e29384248e7705b41f480db03ae1ce439d87a5211e1e240c4842f029e133485d90828fd3036c3f440a58f121cea030c0610149470688c852ca37f06248dec4d10d6546ee1aa91728c5318a41f7841ea373073484151b78162035a8dac4f30a9d44268d38c15221146ce01e809ca353033c8d451458e721e1c3f443b7a28a0eda8d8c03b01ae004404e511d8d1244728d7c157031d46b61cb8442a357073c21151a987e210828d3c171031946961c8842e8d63171435849f9830a27e28d1c4fd0df2153a8d0c0ed088944be8408379225d467e076813ca33b18f42224fff9ffe12ea8cdc6eb0a59434606990d0a3330dc425e8405232f1e043ca5195897a3ff43d48544a32705f4011519181b20b9c09a518f89ba402a895d12b07c146362d0838aa317433c25d518987da11028c3c39108654616289842ea30716147e7518185ce04f289dc52f0a8a1ea47fe913aa2ff15147ff84bea2fb05f40a6517b81b210ba8bcc597071545de1f484050c8a10b28bac62d045a0b328b9c22d065945c63449154a2c31e948b0916906de1a242645167a2ce06328b7c04d2011459e8479166a2db31bc2a4516b8d6a13341da51698b8a1ae28b3c7ab0a91459680d91638f4e15228b0c77b0f4a17141da84cd0d6d44fe1f4842ca2771a3c25f512b89d61b5a877c04b0715431e1168324a147104429650978d4e1b5a842c39707b541ce01e8041098941060c2900780be13c24fcc17f00451fae27b86c107a241e23f4c53722751f9e0f890c68fcb07b489f45358a6a42123eec535212d1f6e281912a8fa714bc82047cf8a7a401a3e4c04520111f1616990ee8f8314f485147b98a7641ca307c2030c1d085610582148f6309144fc41db8a72076a2a4c5350a91089e10182268457080c1154283840a0a0a1b9c36706e50dd61b3837486ef0d9c1bb44c1895a1302217c537085d12fe25684be897712b425d41df8a72077a0ebc53903ad077629c81dc886714dc219442d8a6e10b2218c53708611c263d887088e4f1ec439347058fce1c123b9c7e70ee51ed63f387c48f031f4c3c047258fa61c923d2c7dd0fb51e763f4879c8eff1fa43bf47538fd21d4a3a8c7e90ea1145e3f585168ebb1fac3ae47618ec21f3a3d1c7610f811e3e3b0878e8ef31d843bc471f8f4a1c7a388c7a50e21156e3f2855a8e031f9438047a18fca1f222adc7b50ab51e7e3dc855a8a2f1e8428b479d8f46145a269c79f09a51c263ce84d2800b1c24002515f8b5608a61018228a15714d485541d982e614e40ec45458a6a15128aec01905fd456e3418149062a0bf2840c4f5210145660db81eb22af05dc0f151558d421aca84ac53b21294436282910ca2171bec885510f8a06443a7f8c4831fe140b619a902ca0e3083c8384c55895e315239ac0370e69))) (q (q (ReplayFast.packedGroup 6 0x236175822d011949f624e927ca0130b641ad44bd8912154426c84dd088614a40f041818a6612f20a2c181028a008a046c5e9012e12743cd8279011a4022040c2e701012a9e3d2877b0d6e1ae426686890d1e0ed44b1836f266d091e5538246a57307dc95c50c5836243128f9c1ed23e54bfe09892fe94d7297c53552c788b64b1a0cac03d032945fe297917ea57f136495f513184b244c27bdc03f1ef546562979194a67f13cc26252d183f24b421bec4f506f917de0f685f68e7b1cf40ed533da15611b43d687d10cad318e2578c62a66307ec61d503783d640da02fc05f07860e8a3c0c469081a1e0491a52cb87d24b2a936c1ed036e49b25edc36906d615ac2b184f526612ea65d48b5706062f6a99dc36906da034c24b8420a67313dc83c512386d20db4891533789e641e299ac36d06d612240768442a6670da41b5856b0ac613ec24d933187b60f7404b85eea65f124498f532d86d20db40698424a6571244210532984c619ea993c49d263d4c961b4836b0a060f82991d2491e420a5c783524985120a447a74fdd8a060da41b585e91fb9223622592492496220e446844f08c2220a446c88d08aa2202925c36906da492a506c4f914194c861b684b1036e14b23c0c7810f594c7e1b4836b012a140c1ee531d86d20db43138424a6373414692828d19e149261b4836b24914c3e132930ea6331414258836b0d4e05ec27853179b120c0c6c04845908a4782842c86506e221b2478c89b11160dc445548ef891207ec2aa4347890642121a2c3470a2a0d12475c53d0a7623ac4778a0508b227d2477c45d08de27c2475c53d0a7623c4477845511d50e3e023859d071d2d9e2328a308c7718ec31b857a96a708b419547b184061ec259cc53b156b1b2c37f4aa7954a19bc5b68b61047a2ae2552caa716722d4c1228aa4954f2d9c553823f15692d9e11e824b16cd44c60929130a62b0834143857100454c4e0ff8b36a6232c2458a828916214c3e2cc80450cf54c3627484d7039e069a5dfd08b1fb52dfe5848b2b052e2c5256fcb4d15ab139427384e909ae2efc56a4ac996fe2b241488ade96ff0a3c14d8b7e967b2b1459e829316ad2ede5c2828f15cd2e2e5c58299176d4c2e1248295135d4c2614d8bdea60f06c489053038b324c0a982c1cd03514c0e1359301807e19ea979c25f25e52efe14d8bbea5ff09c433882eea5fb100c4f752fba5da2c8297cc51d0a3618dc30952f58b6a08da976c53f25da4bd497bc353131d4bd69768a1aa5e716d402e8236a24f05b48934247848e2d94556823d1681091e123823b04822a92123caa7048e2ce2978c4291fc14bbe0298076a5db14fc975c34d069e2612974c9bd0a7e4b9e1a78976a5bf015496f52e580aa08a22ffc74120a240fa141c5ff05054b8e32685a90b9d4b8602b92df8b5a089a96ec0af01f14b6e3d39234a5b3089c96bc5cf25ab1e8c3a552d380b203e2968c4ff20b94b3e28286d89f433ae47d082491ea50286280850501411c6601983730e32031a966c02b1f9d07f627f81fd2129459606d845d22ca076a965c39108aa10ba447c891111e008a535ca6b14ca115453c52c99d6a0c047bc4a5f88ce297a963c45108ae298a52fc45b08da297a535c44f08c229aa962c4f70d3241e231cc639073a1102312c3ed08fa18941c0841ea5870f442cb8041071944ae280912aa58307e48e752bf89da0f240d252bd8b26166c36852158b8a485295dc4f90116058c0d252b982c213e426290830b42427c0e9913d019a0e2c04a915103494ade020859707a20e2a95ac6070b3e18aa4e1c5c70b8a270a506c161098927de3e887ac935b26bc4fb89ad14194ace01e80a09c7337bc703823f1c7106560ca809a807300d401c80311939227644e92b1110e119c44052b188da118444a489d915e221422b889ca55f1ca43d952ad88f6153a955c60d15654aa67458edd051a3a7a953ccd71dba0a6474f4de78606379a952cea119b20a6476f52a39cda0a4c70f52a1a05e183494fc0bb0a594a761488d929ef7098c8144e7f9cfe3dec148828f1a353dee7558293198d39fe78c8e7f053633ba751cea31ef63d0c1448eaa9ef70a341488e8e9d473c6478282971cfd37067bd8dc1060e3a8a94dc59f04314a66279905ca52f14c42a252958a62119c2a252938416082413c516d80920134262408d811a09e4022813ea23b1e94847911c8f2f11b48b690ac877b1714037818d0f2e0ef288ed155223a0622943c0f7232d429693a92871fb206dc0f2816503024292948c49d0bd20f8a947c4ed0302110c1fa8022a51b111c22284ed0a5207a2626c4f518994a2e2b385ec87cb010c02384c481030204072813481bf49d406f927503ce07940c083e4a51303840728022a50f3f6493a81b709ba06040f281d3098a02bc0238022a50b06ec0dc808d0102008a941c04524c14a0616e8e2ca19b1244866527f8ac20bea3f2c0eb027604f406887e4a4fb025c09e523ba476173a93dc4dd09da0f82073c39f01ce110a93cc2971d0549de2b7869c8f37025c3cd47d581a21f528bec49d027d407e0de917c8eb70d4c0b991e103621d6c80f81dea4eb05f47ec5273852a0a6c6dd52718e221efa937c44f07d210c2848d1e1212207628c9c181232549b607481e4a18b0bcc1a990c523c149ae07481e68e131c2435b5269892a) (ReplayFast.packedGroup 6 0xcc48fa5075a0064ae27f7c357188b3e046eb83011d8d2a9e27c91dd20e91cae9ea8aa70e564514044916b0f9f1a3c4b1472b81124514395834f03620d74826876312be133c3c283e901b61f3a395c089228a31141a781b109e612bc1ae9091209a1d8c4a288191036255c0b4901b06fa1ebc0ed86a901b21cac7f74c45811231148a251dd8d1245ae1a781b106ba413460c8766988b45ac1a7835d0ec631144af516ba2d625a42e291a585ca4dfa8b5c6fb090e46d2553d3d522d6022446593310112255c04491a508c617141a78aa70ece4d0c4a151b98eda0d728d2d14d12d145ae9ea91458112254282cc4fb0902153a052c1dd014a1f3a3cac4bb0f2a3ff480687d922d5410680986b29fe718441fc4f9785ca0d8a622c7850e7530663d291bc93f3036c08747cf88a610ba39dc46507d2469239cc4f321051cae1f98c190af508961b58224877b0d2c89343b985b60d8a17bc4f307ca4eea044cc6b0111065637791b8811306c40b6853b0d5e0ee448387932122294c50d84af09e61ce452d846b077a28dc1be92510e7629349a0848105ee02241a089bd0cf63e5c758922f00da17bc18380030d56372c8208194811305b43c98a532122286c0d8890709e61ce452d846b077a28dc1be873b149a12048da9251095e21fc43d853b0112176c88c846b07f627b48db80c50c2e1bc469e463f84de0d0217bc5c10b8e26f4044d251095e21fc43d81b102da0e5c82c806901120634801872b2036075c06c8ff3188a1f3c31f9373248627e42bd82f702991ce685c86fb146e153c9c88487149910b638b870e877305b499881fb229a296c9f084f318b6112c2448a4d146e42441f483910b8a0ee450d91dd137a1ce43c39145260e10b406c834b0c5a08b417382cca7c328dc3848a52a3bb1e943bd86b923ba0ed2893c76706c130563928110881711ac062861708151cc6391810e81c7449c0718730877b0ef460a836f0d124cda60ac06f0b8a063460a86b8a7bf0b849eec5c726fd4f6e3d880550e854f6634d9082a7af0d7435087630ece1d5c3d2908f061e45541828188a7ab29649e9cc6b12cd4f4604b83e28f131e243ca494d869e2532499c9b918d624ca9e7c5bb046d4f362b585750d5a4da2931c20b24c54f2e2b2856d0bd94f262b1856b0bd90fd61b683f520bd4f1e070905ea41715942b685ee9eff0c047bf5173a2e60564116917d865a0c9435482fea2e705ec9059172926302548be48c7926201c446351ef809a47ba9e2c06f185d4f0e0518c2e8caf185c32b43d787ae17d29e0c04924c14efe0a382fea77b15942b9862a8dc31b8414353bb89e6420c8c6933ea773185c16e80c51a19062e0b6818aa4cf158493353b7a05e14b2206c607050d1026204850908194ed68488a24a76717147e053b189b6137419553958dda4e849ca53af8b8e27028bcc3cb22f14eb6024816687370e6c04483e0a757036c21753a980b2026a9d3c96306e2255a0bfc325065a05fc17f522b82da48aa9d2d2c91b990c8e191832109e14e8e26b852ca743166c2ce84c8a73f27e480180cd03a504f6034813ca73b113c94b40e581ca0b2a9cdc0b301ad4e662d1867aa70b40cc9c25397a11e43da9cad033071613228d0c48b0c7a46829c9c53d072e318a9c8c46507224dea8c5c5cb0a66462a9c7c0b905994e3631d8678a68b14c49c6448389064d12862c4832189443e8f9910ea71b1a3c7ff51bfa0fe1eac3d2908f237d4e2e0fb925321e54e2621b84a69fff11841b88fff0a894e1e2228449072e12aa9c2d0450991243e230890ea70714c483f538182c24d9c8ebd07303491c2634787088f27475c2688792a0b313ec2409058a6ff06c41a78736a6fb1f1416c89aea6f70fa406d81d7014a10ba9bcc2e105b626ba9bbc2d906c54dd60d8834f21a91e4e299879298331aac1ce8c18a6e705740b28022a48713ec240839707b60f8c0209242a6e30d3c0b68fe7260d4dbe0d8834f0e794db64c18a0701b623da5ebc6a1143519365ca8bd10c9a2f5a931c56d041a15cc931536b850e157c824536986d612c42785265803212d493246538c2e194a8a7c5650ada17b4949415b89f2056c8a75367941a13e48c69074a2a313748a8536584d20f2c027406781ca08cc03353639a9e0c0c68e530b9d763d547d1930b1a554d8615182a106594aa626a84e303493d469548f51052e0a2479a4f519ede0a4478a4f4b9a2212e464b4f0b9e160a641458f289e173d741498f0a9adf3d2c6b784291ea14d7e2af85670be54d760ba814ca417136c90550f38a06025487992108a5714ac0e9535b85d6122c8cf5359a53608642d186f4a6af32846488297192d4d56107820b06554d4e27084b305fe0caa878c4d921e14d467d58dd109723e52033c39b00cd4d3e1f183dd0b2e18129a5c4f92695478602c803b013d246e28181a5034e026419d44518a0628340b083cd034901f6235846708a2246a03dc07b000201f2862c63d24391c2629991e08a1f43142878708a3c317148c5c37123161ae283dc6a120f6478295dca0d20ea4aec8c6481f82f6024c19881aa903b207440f8022a69b05e404381a4a69728340b090750b42074c1f2838aa14314cc1b8868f21414d263779074a4ef157c93b534781da46b624291aca68b18f456b534385b60d6a9a0c4fb090215428ebc15723ad)) (q (ReplayFast.packedGroup 6 0x22b618283071c6a37c442cd02904321876005856105fd14d62058a3c81032cdc29640618a6a273c0408061209a102c30e81fd14f9187620588af115a2a048c593e5152114d60308535139e187404080611ca2024c53e908710b206c41a7835d22d61dac3479077144215241988c250766392a42cc4f902c2283440f921b0706216483a4a7da2d61a2434790bf14f9394603084611ca143e69c1840a939f02040308c6b069e25a42e289cea0f73f4c498504d83620d3c2e28e4a8f2f0a6c7164535869e1e5c268853493ef1dac83b8548926311b42a445e18b4a0e32040c61d0102127c49885e1276924c630e808100c207544fb8357069e024c6138931076630ea4fbc0810c3a17868a2833101260bb40af822d04fa09d42f090488103127c9e9861d069e0d7463587dd1032206ca02852f01a642dc94289630102275e1f89372939f06c472549cd8166270e022936a92630d744fb8e4a90771d843a5483982f60d5a39bc4c5231a420a30ec7370c3a24c403083a5107220ec0fe840b139d20ee4ed89c303620d3c72548399ca211b42308839107627348c593e513ad39467e985488e6f1874030834f093e277439b8c3b9fc6152239bc45508c227544e783ed216d187603083a50d5e18742fa893100c2172c3578e690dfe15040fe840b27be2a1230ecc3b00c207541ab834f0c86172c72d8e530cb6198c336866f1cae3954728861d209a389230ec5fb0b961cdc169845508c2187261dc0610b9624c41a78c3b26fe413624f82d3141530ee2e58c3b0e6f1cdc4fb8360987705ec1d282d31875392e1ae904d0f131e243b34c3b92c24f9450449df809240a2498cc6b126a01841d286af1262127c2fa85cb0682391a498c061074a1abc49886ff0bea39a42e285cb13bd24c6357806118d60d041758e23126a259c72786430b960b4c723866d0cb6198c7228e4b1c92115423085fb0c3b18743e187a10c650b8623f91fe80c301841708c3b03fa15042058a66844b02542f492930a06025493e82ed12624a4405782249f43419c7ed437f8a06058c1bf4e41841e082c19749658d1e41ea030c2e112ca0d3c3578503012a07547d083571cb639045908b1f0dfe0cec993849d24fa17a491b82ed27a2018494991529f431abc1a7817b2716494c869815f1f421bfc72d83111c7e45ac18192229f430d3c0d8809521f20364a0349f78ed6143490f496585c22a9c8b5868f14dd258627c8161257644f429490b68cab27dc32a449f8df6127c2aa42e198d60b8461d895692b70cf4727494d8bd21bfa499c26f07c50f4612092de85c346049c086af081631ac4a6895b0922034ca04893306822584170896505d6189c866842704360f4498586ef1f410b8617085c720252586344868f21022582a04c09705ce4332a02c76b20ee41fc298895ca3034e0463586af03620d3c7e9907f0a9214c4a0281db01b2502422586ff23020d047275409893a0bac09d80d312b9460604b9180a80f076ca02d01b0ec61caa93ec2ed24f9019e0c28066a80701249cc538198d6255a09ec16d027947e607691f8a2034034880478b82f64e0239fc78b0e7e075aa00c0d908854ffe139826f027d4ff62058a3ea7a313ac26d85e927a14fee35785f51cd24fd62e285cb137548de04993f48edf41dc3b785450976112c91b53f98c0e02ea9fbc2eb027d4fd6176813ea7e74a2409a53f18c2a4c6c14982991e0d4fbe2949003070610827f3c16d1fce075a9f6c059004547f68fe8420a41f106c90753e9892a316a9eec2f106911cc639881daa75f158c0115285892e4a1209ec1d7031a036409e537d870213229bcc46d22c1238e0a792568f8b1f149be937911c54a1606982ed227a4a1409f50e9a1d20d8a839c0db26dd013e1c19073009d0dfe1bf907307ca013e8b6804ea27f113489f5223a052380290cc5cb0d7146961bc8a0ca28314a48a0518ba57213e40b08a0d037606e41c1802321964862809d0130d71439623d8550a143099c10b47e384de17d23cad0e50fc510ee21d84f08f131344911473b8d1e3932395c34f06b9114616f836088171cac9f484ff25a24d24228840b14a5114639593e909fe4b449a4840b08a2424451144518e564fa40fc83fb09fe05ec228938127da102c39d881f152a29bc2e287888e771cac9f481f907f613fc0bd845127024fb42058a950e762764170937e8f13469448f473b8b8a4eba228d3ed27d21cac0fc8c3b24a613fc2a8817b08a2102c4ec891f152a0b7c9ee40a587220292205d3e508161cec5eb90a1146d1cee39593e903f24d0461d93e50816286c4838a4d01b61d6a24dc5c70b8a26ca205d3e50e564fa427f81f90aa21a3c20589070936207c24f8a370e12462a205c68f27ca14cc39593e909fe07e42a8844b0e76296c3ca8a372682494c52689bd07d2485c3ec877f081627b239dc499090e28dc52683710e761e249f553ed8e564fa437d92d0a31728cc8c589ba8f2b14cc1b885c50f294fae29984baa0831a8482053e3869e4f8a9f4ca590e564f9e5538a5915264f96347916aa7c74dd42689040a2871aac8a140a581b60fa405253e1a0e606a29eac4f902c24d9c83993bb82f60cc40d4539183ee058487952438a0607dc0b09251269a41d6506836920e948be169835a8caf118c32b51dd872e12149a7500582f602641989004a28b) (ReplayFast.packedGroup 6 0x1714498846d0f56238c8b044c18b9e0dcc24fc7730f790e9e06d83a6886701bc35843a7a3c6133c219439d87da11e490e438180de0442170c06f14e50b0e31383ed08fa46aa13dc15722fd06be06d91e6830b0de462681cb0841039e29886150c3e039c1f4844f0a8a1ea43d5877f211e10148e190fc81cf219c434857a811b02340738061035e019c045807f012606140fe827b033226e42e583a50d5e22bc4f690290c86084c2fa8eb284f707f4437887121a1061613d808d01ce01fc0458067035e01841618381073a024c0a7818527ea0e9435785f5033201fc04582e113da150c24f85db20be0fc48fe8131227626dc16b8f4c873b0e9424b8627216a492c21383f1071a159482f4381858609ec04680e7012601fc0458067035e01841c093f5074a1abc2fa82e1227a27b48148543073a400c436853510650e76260883087030e7485a427b811a0584030808d035e039c13d80930d5e0cec27c81a702ea0e0213dc08d01ce024c03f808b00ce01840bd83a50d5e258450690bf20ea17d49fa821b13da20c437782131db1039e030808d035e07f452c850f029e18a413d80e7074e019c0d7808d00c2034c0af81590a12127c89d886b0315143e073808d23ea18a413d83a700ce06bc03080d3227a14a4284875b0b8a143c23f813f084609bc3788fc08a1f171429c876f142a29140b986a10722143a3b7c52f0d1e1dbc3f091688eb7018450c896514a11426225846d026e0364284462984f606bc046806102b60e0650690bf01a60da41c08383205627b48c590490de6083442782f31cfd09ee073808d228a053c35783a700ce0e94198827b103e13e40d7806101a6057c0ac82e10a86127c0c545dba27629422a1c46d139d14d6347923518de4862260c6af0aca15dc435869d0d1e084c76b449fa27621b2073c08d00c2019c1d381af03fa039a1d3c1af092e0b0c9fb41ad82f613e41c084f10d5206b2161c0d3035d062e17393f280cf02340d781fd00c20b0c033818b142e2594527418b80ce06bc0c58491011a4cbc04a83a70586018435790cd01a604dc24f814f02be502426045098eb62862260c0950d5e0cec0c290d301c2454224fc503012a484487a90f11265019e0c5808d035e07f4030849f10de019a24fc08d03160254281817b034a053c92981af074e0b0c030818500cf0254281817b034a124499780d3026e019c9e3418590d620c40c288728753116c51643a7831602340d7809505d643321cec52903a50b0e04681af234a02340d7806110c2217c8c541af80c2290c0d7840a844b0e7427841af80c2290c2a081af00c2089413fd34514a508960468061044a0b0c50986a1108a09fa161c225011a15040d7806108c214c42a287ab0f4a2f5c13fd0bb217d089604684f90a8206bc1d2878a835f018429a8061031606bc112827f1426259451d427f8a621abc04681af044a09fc0308a5b08ce15143d587a517ae4324529427f812a127413f82ed0f3649f42f492370fb60e3c1d486790b4a0b0c13c427f8a060cec87a81ab09da4d3c02583dc844b018452181af011a0254281817b034a053c030815f23ba294c526844f227506be0468061035e218c92141af80c206bc04682250a62296c23385450f561e9492190bf22e2213a112c08d06fe02540ad827f05da089213fc08d0d5e4e420d7c08d0d5e494c9c8418b80c228da0c2c52f0d1e433c90b413d89b647b2073c3a50d5e1bfc9fd40978922025c84083790d2a0f7c2ed86290bc502364568061011a04f44a880d300c214e40b680e72662125462d8a370b8a294c34781570d720e9c3eb87d90fc213343c28ffd181612fc260818b0a120dbc1d7806920fa04dc8bd8a4c81cf01840738a5900c2275c52940e78d5e190c37f806114b2034c59b80e70922025c0d790cc81cf034c03080e7146e14ac2e28931029e495c3d5413d80c22544030813d0112290a09ec0610a6a1abc32186ff166e290c23390f91cca1eac8478513030a43f451b814f26f102364568061011a25440308a5b01a60bb424b813f027601a406c81b11fcd02364568061093e296c4a880610d5e04f4289809705da127409f80d10bd20df4824827f011a0cf209ec061027a144e521879314a504f6030853502da0bb45218a370a6243e423087a70f521eac2a1901b0f0a1dfc8478069027a122c0d89091260e075c5268a1b069603648ba913e827b43f40a7813f1cca04f406086ef0a264764264449f80c2127a0d7c379225e0f7c1378e4e81cf05b406980e7089615243d387ab2036423c87e818d029e01a489e81af2322075a073c9d701a601840738a2f0b8a11b473193ff1c89275e29781570d1e46fa073c06101a6039c2a48e650f561bc48478423228243f2073c46d08b6218442f8a2d13ae0fb407343bf845a09d20c2c44b0a921eac84787a506fa494427a816d0c860184357911d21fa053c8198c5513da4124344869506d20efc359869f18c628840c28863277a185c3778e6c9443053c19e8a1305f6393c30b9395259106160c2939e93af12bc06993ef227a275c29649cf88aa292213dd3cb04f5127e2a0849f27f922be0308a55137214d424b862701a642dc213902f13da086c1098cc91d6a0a4c74048ad80c21abc1a089ed163a2c6c72786e70dde1bc47268e49115a362c0e881c7195e14b4149902f1c29)))) (q (q (ReplayFast.packedGroup 6 0x2932088c1110d3d075e24785e50c4e19d2088c0db10d21ebc28280fb0a720fec3d387b32036039c28883a70e520d2c0d8838303b20d3c0eb84ad0a5e286c43c887d02d2145c3538335065a0fac11689bd10de28dc4578a5b0c5e0b8c3c58111004e01a40d4814f22fe46542c6868d0f3d22be37b906287070d3c1a98a530706286a1d3c78520360e9a349c2df24710e0e19a86a7069605ec19683290a0a283485f91a502c20e0c34982ff0352004c116809e90df01c408882d513d921a6437845d10d121be02f8a8e90d3017c434886e915b1174073886f8f4e1a7a434c0e7069e297225ec1f50979219e08a91e0909f140c9a64831a1ba436a04bc09721bd1fde903920c8fd305f494747d985ba04423d7c1d50a8203ec0ff461387de184a3cdc37925891dbe0ec8a288e7f117431292da8d3f11742a4467d82c2131a31cc0db0e7e10c2020d2c300820e342d086d68c4b117407345df88de15222eec2d306c5175e3368663084d17562f386d88b8f1a9436c45438042003c0b3453591c201bc4e045138b321c2a117c22f04f913ae0ab909289871ad49be9048897f0db41b48424897712d425982fc88fb3fd4159839c87530ea42a18a32875311b41d443d389ee420a13fcb8d0a5907762ee86d281cf1e1480d80db03ba076c267918480bf017c073827f07a645ac344868f217e29fa13fc0e700be09fc1e9c531073f3f4c83f427f98d62572073c05f01ce07dc13f85030976290c298907f073e1e9c3d487ab20361e147fe87a514a61a3c1e993eb029e0dbc80289bd0d72171c2e086b3237a296c266834708f912ee13f8503095e42fc3448a430a6241fc1cf87a70f5605ec80d87850f4a1acc8de869f099a1ebc23ec907149a11a43f4427f88fa09fc521447da17e1a24521853120fe0e7c3d593d50f4a26f435c85cb146d09fe13f8a3681cf017c2a081d503fe11f4521853120fe1e9c3d487ab0f0a1dfc3d2908f12a205b428990fd01ce13d40a7818d14b61314841806908ce0dbc344925b0d7213342e0913922ee2932073c49d0a6241fc43f887b0f56423c3d2816d0a2643f41be84f5029e063484180690d121a5435c85c122720f8c1cc80e705d64e3223ec1d50a8207fc02f847d148628dc298907f03621e9c4a8901b0f0a05b428984c32242075c4de85090696036452d82eb045a0b34316863d227e29321cfc39f20fd07062ef81c088fb290c9c1839f8f4e406c0ec8a1a839701149cd41c18baa15ea0d6c35106c1025e258923c810705b49ba405f80be020c0fb8097035a072c82b81c0835b025c04181f700be06b40e5d3e5123d06b602f8083012e189c82b81ad03620d3c39581b902b21d8c3ee935d0eba142c9ee41c1952a11cc1a785490f661db49a18a08835b22ac45481b1069e459454483ed08fa108c06780d5004628241cf82d928024dba04bc05f154e020e02f8083012e415c4b1409780be07542a081ff0382020c04b81ad1fb624c454a41ad835a017a04bc1ad1fb6152454a8a6f08b6426454440838d5e15040e081d503fe017c0e5896910362064041907b12ad020e24884f506f231348408097235244b40419372839731ac02f41c180be07047ed81cb18d6258a0e5c1c10a9207542a081ff092e034c02f90b70c4e0fb4213837918d6257c22a895683831ecc3b6872b00bd06b63d3901b20dd0616801852c80bf017c2a48fdb038206140fb81ad0c4e12fc8d284ea835b112c213842307da06b40e5837911f60bb622e8a2c83970bb4480418580be15040ea81ff039606142a48fdb14a224c422d8a2f213229120c2c1851262296a0c2c1cb00be152451b8185149a116c52d41cb83aa15040ff805f0a923f6c0e690b707da293422a8a37189a294a0e0c05f0a923f6c06981cb038212ec25f8c4d09d724042398a50897f1f6447d8473146512ee069844b249612ec23781ad0fee240429e83ed0c72189425791c08977034c25d8a2f1202117429a8a448977313451b42ed88ba291202fc4bf074a0bb40fb87a91ffa1e9c357854100be294c34784bb06de073c0e184eb0dfe1f642eb8425084e0fb425445d78dd61bcc5f18fc717ca428a275ca5306de14bc25685390c4e3fac21283e70f350b0e7468edf052633620d6c46f08aa23fa02fc87b097e0bb40fb87ab0f4a1dbc25790bf09f228340b083830d120da41b79219137a20c40e790030dd2065437989ed035a017c3ec921514b5017e9dd817b05860ba402f8ae717be0a645ce405f8a5a13c4207805f0bae19f20d6c369095e139c275852d07de06b2422c17b06622d4a418c08527751f66237846d120912fe3b782ed0fb21eac3d287a91ffa28dc529852f0d1e12fc25d836f039e053c80288310c4e43b2418ca5b242e26f23edc627091e107a3cdc1b10f36145a3ecca0d06f228da3cdc9070a222932176c1d50a8207fc06987ab211e1e943d3901b12a2275c0b68a5321fa06340a78069189a28dc8818509036226f452d81d705da125c06c8138897714bc25d476f8ede421c3b7879b03ee31ac4a2479b8ede07542a081ff154e45ac3478a228f1711744fc476fa122286a3adc3ed08fa108a358c2d905be26ba314c4f507b5176e2f483da8a2b0fb491f43278a7a0c9a288c45d01b61e1480d85150a22479a29ac3ed218906161f684790309143e237806f22cd013e06a804e8a13) (q (ReplayFast.packedGroup 6 0x1d6448c8a1d069a25740b890b10eae1d8c8048a028eb306dc862895d0d5e226c44c81ed0bee280c84380e924da287419e8aa7069605c40be82f321620be43ea8d150eb2074c3a9875f029e0d141478308a18b1abc8628a8322b20d2c0f581b7113622643f3934b202e29fa862c6af113622643f380f0a1871ecc3b68a4326ee280a85dc05f03f62a0a268c1f909a142d628086a7066648b284cd1b3013a00ec0e9508781d2472283dd19309e128063538505221a280436a506b83ee0182832c16109f206a2831c505066e06aa826d159201f0d2c80b500190ce074a7fec17703d63fd6074900a9fd7419c05a491ba5a213fc9a447e783d605dc80591cd01de03cc82f891a81eb14fc8e693cc81e307ac26884ff0fce154c0bb900b094a03d4078905f03d605dc80580f1097a13fc0db81a52186074a7f3c03f03453f4e2d985f09f9f017c0464fb381d22a9a7d7c1771b120abc8ac4eb3812647dc19b815f02b2363c0c54e57a11e449a706c34b06b51c9e393876a9c0f165c3684da1818a32e26c7c505019a03446c7807f2196417c0ba906a9b1f45440d54d8d81a606dc8f981d2939f273c92193668a73160c29c460fa0a240e480e85590c1d36260f5900a9aa3017c2054ccd86f2107a607d1fb057649d207ac17901e92c6688b907e8c0f40bc303929e95db39543228ccc937705cc9ba49058b8a404a43bc177154d17d62fa826f04e2068a439d00f21cd21ae1f8905e90c705dc0f0485f801a217c43b886310e64d9c384886a91fb057c06881d28f8b0b643ff42d78f8a27b416ac2d513760b7446d42d585aa0b5c48248d191a2102c47e4713995603f461140758ef21c4c03a4a9187621c624aac179200d242e1828e20816f02dc0db80f88c130a4c73e44378c1210dc1fc43c184ca40ea015c02b25ca0f047e748c784c20862427c1fb0aa11fde0bd832884671a9c0bd850510fa4814196832920562ac4119800b013e06a23cfc34d06b91d3e3ee835e8bdf4af431545b189fa1be429ac1ef20b9134627f855089771bdc3fb441d8306089a19fc3551521021e0bc808720010c7626890ea84bb0d9c3cf425ba7421324841841d09ea4752103c2070a6a01cc036890a840f231c4aa406387fa0ebc1b9405184ba16c4103903b063a014425d825b0bde16d436286cf067e0c1c71e8b2f00c50cfe584833e80c70c4c03145ef8bde37bc189833a8bdf096c2da830706820cec0bd8313163238f42ca85ef0be512ee0288e071b42395c25d45ef8a064afc27844bba07637a45858b0d1c1a17d42ca915b0d0617bc2d984f50d390cfe03183131bdd096e58b83130975014681d8aed15d636046c48d83062616d403180510d9e096c6c9431d84ba16c4103903b109e36046c1831d1b260cfc12d44758c8e11d218ec0510632363415083431b0901461558d5115d62bb42da831d25e64bd40318c0f05420ab402886cf1b0a36547d782911b1e0414214874e909f0974103903b109e398c75985b50b2a17bc33783011c0111d621484749f5f19c41e285f4863b137418e80629d671b14731c301060a37fa50cca191c01213e12e884e9b431b2c707484fa0760c046f4433f8d963662103c25d1c0a0cfc4278313040e3882427c5b50b3208dc003867a840f1664103867a867f0cfc3658e3280c71b6c11b806309e10cfe6c38ded1c0a097419f83130602388219fcd870b6a08dc19f884f0be616541838e308b63097426d84ef0d7e16c418f8da1034a0cfa2d8c25d1b06381472b85b10d7e17bc2cc85951bd238361838e0c9caf19bc707425d84de09747024b6796ce240a728ca3108b2291a725c0110012027a722ce331aba03fc65f4da586361afc139833a9b430c7c9794777a75201648ac80f887b306841ec80a28e9f02b43bb80dd0e3e1d3a666cfaf1cae15347d94c6f81f601bc9e141818efe3ff40c04c63837a07825ebcd8b20e238d2553c1ed20152a460c180f714fb06dc0f44a3b8df64952519c4f9248607dc4e792ba945b0d548ac4a219ba20c047be4a199b320c0471f4a1788d2031405a92af021d285610493af0cf5284e27c816323ad101e34182fa83030dc40c0914b080d077e0d8817306a6077a4fcc1fb2531273e0fb918a936f160c3d8837312c31dcc3a2493384da067404d4901899e0eea471d38f050d06160d181ab02be138c27481790309238629f932083bb1a94351857b204207722a7c4fd0a9d21f628286d4807300e443e8c91006e333243ec02f0066369243cce911d66090c73a486f9b420c1475c41e5836e0792434cdff1b0212e46fa47af8b7648923cec63b0ced06be3c2901b035d132e9d3895c870311bc1c0442b899610ac3ce44bd81d612f23c5c4ed03c10e9e22e83a722c5089e0f78fd8840f01246c38e23060a38c42d180491b0e050c103804d1c4e0114655803f1846009410c823904d209447158e050762160c2d58055044e030e1b387450e921dcc382871106e6030c03b469f80160024346c2870ade0bfa317c0270afe100c29cc3b106e5145e0b893d68a230d3c0d893712242020c80d810d22c5076e0d8834f03b50fae0bd86a707d512b602f8a5c822312b47ed88690f5e044422e867d151112b6088845d149a0d3c3d3901b0362076c083906487d70cd49aa41118a92044417187b30eda29348048a0687070b941af42e3869e) (ReplayFast.packedGroup 6 0xfec129825900a601e43808153087a093c6c1cca5195307446c0443d994e07446c142538472085414686051bda381421e825301f64bbc6114c1f847216242e78645183e30866f68e0504a2388a60fc70d108f37a41568dfc8e1b09841278e0884b3096460f824f1839096612c82631bd118be2c487450e1a1d2a2f0c2390986085414686050a56161c131826d0f6d161e6f682671c4514ae60e8c2304c23092261c5ab076200b42c489b70f62185c96b42159c2a14ac70b84c30c0a37ac30a87790bc2099c1308c2114ce161c10a88988bc338742c483a5205208640058049007e15842cc8d8518423864032877120a21782032c03700c914ae302916f1bd5130e3028deb098614ac26186051bd618bc1e08e188c5f18146f589df1c5230843028deb0436385c6c28217195218bc3b890512052002c81282191c3a158470a85e1860a384c17e830d0626380c114c0550b56091411444c38c0a37ac30a8a6711320114814861514ce22640e886051bd618545338899008a38a46108d850b0e385c82284c30bc1161e3028deb0c2a299c44c80451c221ad470e8587108e10643df8e2f1c293fa62cc90469c5f08e412882691c0638642d583b10ca2173a423c0290c0a37ac30a8a671132011435a8e1d0b0e01941d888471c3138a63028deb1b4a099c70a4da5807e40a2588c65d1621355e02d819301351dde1578776996b19741e4805109e20884588cda5059d242e11f85ab00ae4b62397c72f0c311816148860512163872528c6e90a59256613786c50681242e3778e1e8c0b0a4430a829b1952074418386048f6f37c41488e148ef340942d190470ef2299c1308a508ef322641308cae8e1b1dcc3d183730c2e173a333c53b0dfd181694e8d848717011c1c590330c09167e1368199068108560e88d84800b0014333828f04290016002825b0b3e3dec61682931841167e002825b0b3e1c343788c2e8e1b00fc99446679bd60a4c333459ba77e40640e94005800a166c149828f0ccf37ec3788e008b3700146f582158536386c3788e1e800b0854386866704b6166c002859f118e1bcc378873587821b4a002c293000a168c4638e48800b0a4c6c991ef1cbe01a473580050972166448f87b7018a44ac93d850104c206944e5806d12b1085670a866723de385c013825b04c2231c814855d0b32167c2d1859b000e386470d8e1d1b0a0ec420189b7060a380c709831304291c3612d890b0e1a167c4638e148e1b096c485859f0cce47bc379870d118e390a386c25b1216199c9e0870d0de23662386c59f000a231c72641518e1a01ae82887b0800b0d9c0558205004e01a425c891f018a1cd43bc88c70346256403581510009242e12d8667121601a41e08b110b4a166c5288261068243d428187b70526361470e8e191c2e12e420183b114c11ede7358e5f0f6e364c25c8a61018a247a588c8c714a339241498e148ccf199c379890b8dde4a8a3dbce670762397a333c25b270a166e2cd80490e16167c81482611c91166e0248293205214ae1308e1484b7242c12d843d0cce167c2cd870b009a00fc295828b1b0a385c61081090de6387425c9385123d14ae12d890b0a561bcc65e452b84b610f4333859b007e2fac0268cb31216167c3858c8f09721edc48f82d905ba043465a852b14a11ede344859f0e164e12333c66719520a246524667852a0a2c6f5459ba4c2242a295c667197d10f612d890b1c2232ac1478ded0b3e1c2c0e981b90a56361c37893590de6412411c93851c62001c026803f1c4e308c25c891f060a0314389810b1c421cd46ab8e2905f21dc405b843d045a414471792df1c09096e4858b1126223fa484f81d10392166c301862b0de21edc37586f301ae025c296825b0076011c719828910d2307448f8103021a355421c8df68b37166c84fcb1305122c1a2cdc1d1213e166c2b087b701ae002c17f90bb05122a0a85dcdff060a37ba84fcd87051236027f4cb11121637ac0e88d850de60c1c70e4b11a506242e533889912162c445958b291c360a246fd81d1008a364c8db80d70d6a00647358fe918e30c1471d4b11852e0a346f58b11161e01140e880d7236e006435a8fe91c2636141828e1c9217299c44c8e111c5a0a446f6804501ae00640e88d87008a411c35a85611c620bfc4854a839c4229ee1828e3094cf299c14c82931c21299e70d828b1c5922666558cb9051a32a2275d1cd143a1d64543889b113206dc0f68a6712ba05c42758a7f213e037c1a5835d0ece423c87f818889d71d6454384eb18e22a0a275ca6712ba05c42758fda94cf06dc44d889914ce4ae4541904d14fd299e3ac903d150d1d663ac899b140642ec48c82d90f124324041895c81c705b42e2847100de038c8594789a1862a0c2888a85140642ec48c82d90eb2266c86680db14f64d0453385c5069e06c4804878921a9433650190bb12320b643ac936f1335430e2888a85217624648618fd68a23280c85d891905b21d644cd851115060d3c0d8936f2012459406c876b14f641dc31e85df2112299a288d0bb12321bec968895d0eb2266c2889371150601bc85c8a66a193017c0fc8a82a1771d644cd90bb011943160fa9086a16301bc23885c506c21d9c3bd908f1203240485947598eb2246485881ef1506430c2a48fd70bbe11745428a671fe229ea858d1cd218a))) (q (q (ReplayFast.packedGroup 6 0x2cc4056897c8dfb23dc1de806f26e227b22cbc6fb142227ac47b89432466283a05bc9ed214e260c05b8a11207a038e6358942816f27b42a089830816280c05b86fb141e165c1de806111ee0b94071894309a211ec9b6936e8b2f260c05b86fb141e27b40fc81fb1286165c47b40b78a82102c50189ed25a23fb44a189fb016e07ec47b868b80de4dc205bc9ed25a2250c2a0840b14063fb44fd80b700c2283c07188f68d0f03dc8ce45f580de171423890ad0fbe1f848068c0b120102de1de83a520b6075432186fb229a28ec63e85f500de31bc61782e92362391402c80b72131104e2968413236d17d62a088cf0bea31f447945d58d4e0ccc2ea467f83f6023231bc1711fbd18be16f83628c0303ac55345d589fa1bf42ea45e18132418a1dec9fb0e660ef42a08a030bc2102c2fed05b142117d6476840b11e9178682d884d10961f9c4c145d382ee36222e6c17701d207822cbc2e501050ef64fd89430b2e1ccc27d85412662416c50189ed11ee0b94426884b1422102c4c191cd13d605c43c98a09223a0ef485245a585660ac40f24597a39e283a2c3c1830d4e46ea22cc0db08b20e440b691d12165156e8b686b48a7325fc4c085c512f50bd617a87ae8a5748142f382e903ba187c31b8676846744342f286a710fa05ec1948233156207dc81644d395620caa261c6a50ba61b6220cc7530e590f669208a0e879f13dc34c909c873b00b429c438b9cae42ca124cef504923bba1b9c03d02cd0d4e0b890b2868705dc0f5900b036e40040d2431f89ee4b1434c84c721ba1b442cb913502ca4382129c06926e108864a19055141108561ac90672469079e0f3845513fd079e4fa844f13dd02b61c884d280f3053c0ab84c7141101d62c183ad0c960dcc24f85cc80bb180432c862a80a3017402887b680bb014403a916f1c85014603a821505260a34302805100ba32cc7fb821a80bb411c10b85a51ff101460288b07161237b46528df5008e094c02e8df70836035c26180b080bb094c0238b09160e01e460e826d1aae02b46f4805d2262027c0d083c309e20c7c9e740ad84da0e746aa82ef008e355c327857f0bfa02b43e187bb03ce0e9472580d707f618620f3c0570b56079c115874b0ec24bc41108dfc83cf16ac2e686af04da0c3419d40ad9aaa015c2d590510f4208ac05692f11bf902b61588df303ce0d4c1a6898e80f3193c2bf83b300f2355405682ab1bd2054c1598dfc82a716a42e7806b0f7502b6122815280f301a406c80ad00a6041403c42538afe03ec0928117025630746aa8df7015a014c327807980f237f42148fe104a6037203ccc1d1aaa0ecc03c82ad1bd1088632f8e0080f316ac12285cf25aa4072028c22100f232946fc80511be90c6e32385ad0852037431882538ec21c82028cded04de17f4028825305dd05060238747236d01466f6826f0a5637dc03480fb022e355405680530282190c32e8dfd0852037439087610c6216b40e8805082830c6c137814103a21b142fa83cf21e905062cb81408637165c4ac814183a2034c1c540798282389c3e48caa80eb0854149828d0c0a01e418d83d900ea05046558fe91c55050613083c1042e32da03ac02d0b120d9c30a8ded194a37e4137852b1bee0ff41d780630ee240c43c6825305de03ec08b8d5500ea106423a8187028237f41588df3068637bc1a0895905fe1b2c34386f487b30f643db452b8ce204ac177407580a600b42c483af00c6041403a44c38dce380220cc205015a014c38043d980f2391c10a82930c2a3fa41e08898863701e410a8293051a0c6c1ec8c2317d64c3c61543d9a6063dec715431b8c0a307430280791bf208541468ded05263294138812505de01e43028df9042a0a346f682538cde3802110c31b160e2c246f68ca5183a37e4136803b024a355c1ec82ef073a0884051809f00ba2c444aa42218bca167c65a4079842a0a4c146860500f20e941d883ad04a6088418dc31b042e40a401f8bea863709841338c2284432c1c5848ded194a30746fb822104da00ec17780a3013e219c6ab8661034201746c482cf063625521eac4f920f1094e3db8079076208541468e231ef63092110c125025630a203cc21505260a343028079044237b410b8caa844301e41108217042a01e4110858906ce0a4c2fe82050c2a1de48148f7b197a01245f58c8f00ca1dc420c90510f7e1ec465382ad197619142d485cd0d16156a110c079042a0a4c3028ca5044237a412982ad1bfa0f541fe8df702560bbc21ec6731c010f562c483730c8a17f4397425d80260bfa110c6050442307412cc2450985088612c85ab0c0a08541498ca500f217046f88125073a3554177803b1aae08845848b070b1217f40e8900b1b0209741fd83fd01ae37dc725866107aa0f1c16784f106370c6c1ab425d80ae02b41108367040a09741b9867f0ee24144380901d045605040a18e39061a0bf21cec03b024a02bc43382b30eee0e7406b42598c0a08541498ca504a700dc6544079842a0a4c3028079005a00dc6c18253051a098c2954253851a161c6114079842a0a3430280790b56308403c85ab0e1a181403c85ab0b52211a03cc215051a18142f08c210bc21c3430280790bc235540a9c2ab1bd101e611c862f0b120d9c10a8293051a081430280ad203a307c3dd87bd0f7e1dcc388837506e6) (ReplayFast.packedGroup 6 0x406c837906d10590ed62a983b500c1154e03092c111690d86030887f0a8e0d841da850325823f749938857106e1ff416f84991376209224cc53f02ee4f321dac8b526620ed21b0c0f500c221fc450836110ba0da41b68499061e117422787db0ff50c3e1a686a10a921e9c3d587570f4a423c8aa881b02e2497c182830e893b13d483c44998d420da4007802106d6007400b933b093a1e7c3b3876b0f4a41dc35b8fdb273a1704314888e86c3018443f88a106d228347ee932709320d843b590771fb6152422e891e86c30d341b086b1100912661b48a0d001e008400e801710aa20bc3fa852f08ba0b7c2a287b30eda0e44228834f10390ed61b4800f06d6005c27d85db09321c0a1c8d1590696446a056c5350dc62382030c547117a02b42a98061015a0ed41c844eb904a102c44943b59172206c284888a815b02b403083b50a8e227425083690dfe23c47dc43b59156222c056887f00c203d42a388a1072214bc22a83b5117217149968615267a0b6c42643b5a79212a437f93b311710e4605688b486a707c493540ad80c221fc1a980ad01eb151c45e40ad917207bc2a393c9015a473407a888b100a217440d82e5069a42c207ac1ef01e902b647081ef0ae2158c056862b014a13ac44586170b8a1b9c7e440f589fe03d21a9c0611172151c45e882d10fe01842a393c9111619fc1a9868b10090d4e450801d002e03e440d85c503f2356406d880483033b7c6a4828f1e6d0186030888b229a1bec2cb818125a2206a0c0c547114206041a983b5089a0e421dac7fb08b220821c8c5410722102c3f8439187221a4c41643538722225c4008829089a1a4a0c0c8a103de473429a855509ba112c80580d90722060421783e9113506063c3908f100a0d4c42e40f582ee03d2030c88b116a1c34450887f0a8e0ed445e939d0f4e1e1496580d90f561ea41f4845500c207b4553887709ba05a40c181b70a620604455885d223a206a030c5cb00c220b22e5cd5110590ed645a870d11424e743d5877b07f611541c8887f0a8e0da4007801709461cb404f87470ea61fcc2e5911f076a01cc1b887ef141a247a3a9d0e7107d1d1e400883d00e2000a396c805273a1e9c3c2913f0c5a1eac3bd83e907f611541c88369275620b417488e10e5a1b9433c85c1223e0ed403788f10e5f283440d472d9eca0b64426470d90fe151c3868729a4964c74313872d0ce621342b8801d050e003c2b181cf0e524124988472d909a15c400e8287001e158c394904917be2d841488b848e53003c1b68575096200842b181d1039e072417f90490a5a1b9c50c470d8a22225a381c09b07b91bf699f8791266d019e02f80668bb70da41b584fb0932176a349c1b102da4dea31bc1b1245515662ac8dc1060621ba31ac36906da4caa2fec5330bf918ce0e3852c8a8f21fc3198547207a206a319c8b50c6a20b41a786328c6b151c40d9159069618ce80b86328b6307ec84a454798d60da41b5882d0c664b142d888b51fb61eac3d9908f0eda1ca431a88b90dee223431b86930bca14041f0854700d2469c42e469386d21a4c40281ed267623c47304693a012213231bc1b706960d3442e926d0306151c40281e90a0203644458693107e161e19985868c6b16c445a81b70c6a0d2c1a6885d24da060c2a3880503d2140417280d90702222a31ad343109918ce1b492c5115517f61b492c5114517de179834d1eed165e249924a8ab337046e783011d71154e1b48a0c8a8f1a9c29f818326d114e6225931f1105145e11682ee892f332467882911a490f6631985590c690ef614d8e90863717ec18d40658b020ec4032435184ce4e6207fc0ff17d50c7e9cc86d083eb3414664828919e105161b492c481bf49fc33d4079814a01e450580df210e27aa06fc9ed0c860d347fe89430a2e405c61d8a111412119c1ec879b140502b647086eb265901e603c8a0f036e44f406980a50c4e125c99d90b7084e0fc402580ad109205147fa40ad836e44f424b80d30c4e109c02590b707e24cec4f685f710964dcc06f900f141101e605680a503ea0c7c5058a111406281c7fe894300f205c4849939c863f18040be80eb0bee06dc425884d141e1f5424581d3026e00f43f442218dee0c7a0fac0a5210e27a44218841144e27940fa89e709160bac3f241f5889e49b44f68173869630ea05bc6f30ce902b605280ad141627ac501818327063f644f687b3069646e2056cffd128627b41a68516814b029405680b72216283c0fa905b02e60ef450880e9215a1f5c3ab887724da0d2c31b8942816f02dc052822103de16c44f686fb077a0d4447b8a11141e456448d82e50b8a0d2c504868f20250d462d885970779088605b80a503de16c4883895a82e71a8450840ad816e27aa052c983015a02dc4f681f903f6154c4f681f903f614e42fe835102e6150437e893f217224e4110893b081625048d18487014a24f2110c6fb13da151c27982208dfb27b437e8a0f217227ea380c49323451bf60b98351222642ca2fec1fb03f223a4513893721721a2c4f1453993da14e42a9cc6b118114e617289bb18d624da056c0ad130602342fe40ad816e02b447b89eb130613fc2a989ed20b60ef45088a0f0d420b948569011035902b605b894311ee0ef41d2905b00de1bf44c0897902e2469c88486a10e0614e437d8a3b166a)) (q (ReplayFast.packedGroup 6 0x40405484010b120ebc38c4001814e000466e82b519da0a4466285992606095410d867b17e6341c012810508e900062148401021a040405484010852037400083d90f96031e38b80c6821b17ec38d87210f6a1d8431885570c31029e21485fb00ae16b42fc86310f9a1c1c115830d014e041e080831a814f08e45fd8d0480c719bc32d86630cda0b042e08643046e0ad40a180a7052e018c1c88c7f19aa330408385fb0852015c2d6902f0bf218c422282d304820e0c3e688ff17da1b2c383813b149608ac0ce91091295018e33680631a4209a41a94063a606166433686630cb6080c6408be719121c2c120805507a2043463d902f0e8a1d2401487730e22018c03b8c85074a1eba101c66f0cda4c0c09c865b020e080c6738c0104821c7c1348d268f5f108c822471f8cb6086c2eb8d3507fa2372101c1070bf6080c38f447587fa11d238fc4290cde19b498181390cb6190c2fc902f088a237c1348ce08bf316b4970883b0c61029e69e8d4519ca321c083842900ae16b42fc930317fe029c1e845f98b5a015c669823b25c2029e3a4874b0e3e1d8406e8631014e17e41434143846e0ad4337865b0cc619b41608643052a0a640a18e771aca3b3476d80570152040421480dd0e421d841ec41438b321c2c2cc814320911c163d792e0828719bc336930302720ad4331865b009a175c0a1800318e63194606810707fe10a4489902f0889050e0a18203847240ea0a1c04d004a1edc6be8ddb1f6e3f0c77e80a900ae4b8434f836704061d147c281430e091ede08485bd1f763bec6bd83d100aa02a421487af8e921c7c06e45bd875e0ffc46e85e9121108de337865b0cc619b416082cb0f1a16d42cc82550cf6001c11b83190f510b0615d82c10b7a1e342cc93030f5e1eec3e187b70f8e1c2c65047c7851a1c2c64a47c397e20a345ff47b784821eda3ddccdb051a33923dbc0290f1a1edc1468cf719fa0f443a2877300c645bc67a47b780aa00a43c68d3d1a8a04341e887490e2201dc1d7916f1a651ebe2de878d26060a641458f2d188e3ba4799805507a209043a487110dba0ebc78587a904d2086a2dec7af1a1a3db47b18ef108563a6c9818c4f00aa45bc81d8f0b04720ebc96f85bd0db91ebe3db842b05263c4c73e8ee51e1a1664981870b188236bc014916f20761ebc78547b79a1e33b46848cdd052233142cc93030e162fcc64b802922de40ec68387af8472018c4b092de8f534fc498d828b1e411e869f88f4e8f1b1e3414a829905163a223c6c78919a60a2467d4789851a0a5c6614787852a0a645aa47818e06290a3bcc40317851dde2008bc48eaf11bc2398a648ea712bc29647479e063f2c1228c788e5b28c451a805f130d1c36386846b08ce2432386c90908e6298a381c759150d1b8e38387c68dbb009c08580768637015c18d447580c60ebc818878d08e90c6e054831a8d6f3d2c68341f583ea1adc748828b1d011ade14a828f1e0d0e1e1c392211c0d1a4e0378c668d170ec41ba4635805a26da031c58900c518a60fb88fc8c4b04b449941d78dee075a2fec5311ffd126625a84988bb714c42fe45cb86220bea2a9d33500c10d4601f8350817b02f47f94547a246018229cc061106114de13993648a2314c43c0449989c64d4a228c533233110c635285b5259d10be11a832c88570a6c1478f108297052c81543b5852e0a64652439586020c147714393a4523dd21c8ce970532333a1c1ceb505323322124c249070621e2124c2491ce90e0e11d823f1e990d966f38daa86c3113c48e4353843240a42af8009050d0d0e2c592cc861f138c29642538a0602440d241d9860238d20dac18322f906ce0bb8352835b03e4166418980a238b207ac0c51a79019e81b83370685018603381b301ea018443f81ad031222d40da81f911720b94041881a836b1ccc2058788835b06b403381b301ea018443f8547036a22d499990a70fe106d61b4836b081606d427d93330ff61ccc24681f907ba094c3f741ad80ce06cc07a806110fe151c4508189035a102c0ec81b58ffa06d444941d9a66620120d6c1ad2122289a0d6c0db03b6406c3b1834f05ca4d0c0d6884283130184033882d116a13ec29a86e711c1019e0d980f500c221fc2a388a100ce06241b2830f0a0612642a487a70f661db40ec8361104e0e0c3f841d9a0360d3c0ec86250fe90c3e1b2830f10b9062603380f510fe06cc03088a1036a0e440c48549273a116c44a418986d21eac3d2908f072622ac27a8c5520f2053c34491bd0312206a1c9c85d069a405a1c8c1b506d2283404a8539264a17041c887ab0f4a1ae435b868f0d4221521c8d297246a22421b0c00f0042007400b834b069a456440e406780ce0d821b2c45d08b61ffa1b0c1b3117221fc450845b0a921ecc3b68f971009019e07a8061074a019c1b081ed10590d8603080f5074a019c8e6882c836b034c31a41b381ea018443f88a106c20ed42a981b3100a3f7422e85490f6620fc358876d08a20e441a7882c8367206c450887f00c203d41b083b50aa6172c0c18643074a14dc1b4836506da1f6c47086dd100a1fb4288845d07d214c49ce87a70f521eac3c287a5211e0d5453e80d9086210bc26784cd07260e542158189031a43dc35b86b3036606d401485812475172e43f859798d620b22a9d3272676206c288939d0f4e) (ReplayFast.packedGroup 6 0x386a3cbc2891bf50ed63cb83b51bf60a5465c47979bda1e5c655442d8f1a10b23e5c4250941106601f93030d6a1b4a184c4190611156e8b7855a8f9303b4320432982f606a426d83288f8f36c43e1cdaf053232523ddcf1519fe0a6479a47a98f520a2c1498dba8f53325c1468ca08e171c2c2b093be8f431ea43d0455b8ab641e2328d2270de619423dbc289052a340238ec71d1d4110b621686098f6e0a6c30447b7998a0a4467647178e2e3a4a3dad3231d020a3475a47af8b7a0a346d4479d94423aea3c7c2971a491de65ab829916811dde36f915d0dc11d862d985f28e431b84296471f9d2236dc1808f3c8e3b3c5c1478d128e373dc414d8d128e2f3d5c1488f088e2b3364750828b1d191c1e14c8b888b8303742e0438387063a42382cfab0dbb37441838eba8d03157c2b0867ba2ba0a1a331c1572405194634886970bce1e7231ac6351d820a247924635851a49e2318cfa7250634aa12ac2552075186617d82f90ade0064143451d8a3a1bd22fcc2911b75175e9248f068b83052c29645bd9b6236bc14b8d9c88a30fa422845ad85a24a9414b82951a9116566c98d950c8a3642045c08b034510b63c68e9b1e220a3c686442185b20b4c47243e39a3a3ab41478f1a876f2f5c6f883031c990a0e05d93b684cb299c44c42498492099474182931995099614d829119e509266968ec1051e3c92103c49705260a6c7404143839a3f6208bcf531d220c0c79e40678a0a019a064d33721de1ce2063d0e90319029e3bd908f076d01ee4888a6d01b6265a017c4f10b2a1084175811d09e2048408b8119095e4da42d683fb054a0414064802f0096029c1d283e32152061c0d582ab023203ec25a8143156e02ac013807b018e1c3a03dc24900f5050e13786cb24164a22017c4af0242046401780c9a086086c13283e2805f0aac08e8119153e00bc08e81170242148421182a5020a02ac1fd80fb0506050c05383a51616015408e812101f62c945838207047a03220a1c02f054a041405583fb001a050c5858055164a2c1c1038b27047a0ecc064c0c9085a1b72141c3fb040e00bc05580c90e2a40e41418b2c8b5b13c42d68420840f2c1c14782a5040d16b608e8525022e048408c91c5095e4d3c0534421823a048427884211649164e1228592884313c41758595022e0484290842102320f7408e8551153e2c8c1d783ff14ca298c0768a5e8b2b045c08e8abe8b27009c9ed459180a232e470d828f1bf5162627b84f08aaf166413285f0893f14041ee44779e5a34f41478ecc805301543d883b300521d0a23ac231065910ae0ab868f1b9d0f6626e83d921c51006005809e87b3165436c4389a196069213bc489233d04360868779179509265b58b5f047a2ada101cb0117b212e45e2403184ee09244d7402f806200bc577410d87fe1dda082c2031676043498182031676043401f820716de148425984af096a2dec1c48b75020a2b1c1ec8b8116e60c6c1338af30d0212e45be84250806272c121830516c62dc418982fc87b312cc25784e109aa168c1a8869d0dde1b62086c20316762dcc086822b84d240ea086cb7b021a080c59d8aa909be13548b78b7507c20ec41ec86f327822e041158af287b32dd4563820716de14845be842505324bf2115caa904062cec5b9916f16ea0ec41038b6f049a12bc25c806513821dc4128822a821b081c5b78aa9049a080c59d8b73008a043410b928303a2412435a916f04a22df4579857d17022dd45b1865100ca16ac24f85ce87a3059c0e681aa843b09a410e420784062cec103902504060f4459d4389840645bc59d420784062cec5c0820707120f461308b728713080c4ef8b3a840f080c59d8b73040e2dec2cc88c6840f2bcc1018b3b16e6098410d8b7509720e2455484df09c613542e083b107c2081c0d283d1042e2b1a1e8c4af13e6148406083d114c2108421281330cd60bba1e8c0c5072307dc48f420789be13541c485c107c22aa45ba83b10a4212bc1038b0f025204cc5638b7708420ffc530438984063dec59d41438b5e050a086c4af02190c6e25784b5058306641b94237876218d2115c06b16c5080e1018b810dde2e0a101c4b3096a0c0c17f8b70828712cc2588593246104361d283b107662dd49078b7680a7014c0818076820b073c58740dd896612d417f40a78a4212bc8fe838880c700ec25884b5015e4fb202bc4d52745000633686630cb619bc1608063000234347b68f631aea02a4080842900ae3d7405380dd1d3610ac817842281bb4c0c10d8c4f0472095402987051de1029e05492b7189e014c06e871d0e0e029c74d821b0bd24112053c42b056a3bc411e92e080af19bc32d86630cda0b0403180011aea3d8c7b684291a1a0404054864306960dbc01983ff0bae029c9818e9b0856164415a8ef1205e015c22280dd14721c7439090310f1e0ddc80b8476814f34347b183ff1aea3db421481010272313c48983af15ae2422000c0630cde196c331866d058200046b98d0905260a6c7868e97205e4c0c0658445020a04e407e85d71eb6100c489835304d235ba000c0630cde196c331866d058200046418293053635a46af902f260604e4604810b020a35c42eb85bd04720d4a000c0630cde196c331866d0c860004687829305363c4c74e902f260631440538f5f020b086c2f487ae814f))))) (q (q (q (ReplayFast.packedGroup 6 0x269a4c0c53b1302431419e49e9836e07bc29d897d1301269e37d86f9134e279e16d86f913c52796872884907da072402b49e3810626aa4d3cc6b134d224635986f912d51ace35986f10dce029444889e3130f1abc29d898693c71bec44886e70de21bbc357853b135e4cc433f89e713c6185c4f489e5095e13cc62d86fd0e7241e406482f702ca45e42af8283040e09e41a049e58c2e2792384c9a30e12265a4f4d2eb067a0d5c7c749e78cfe22624d7c8910de21bbc2a089af13c6102c30b88d9018a279465c81d10e712796735868f1345278e35787809397071c3a9902f0b2126be2a08a8508162262448c6af0a82152c0f781950f02102c496878d8f26268a07ac46b0c2e03d2359c6fb0866029220ec96912c6255c16d868f0b8a404c1a58891069a10744a244338d5e26cc37386f10a761acc3c689af08651e360fd933101a61254213804722de1642219c9b30f1a1ccc4e082d906c61d9c3d2877b18d622644d189970d1e10ca4e0c8d920aa247a3c6c9b30de21bbc2a681cf039a109c424842322de40bc3c689b718d622644d189a10d1e055c22f8ddc936f020c46c46b392d2258c16d868f22d61acc49690a724b12416347890493671b9c377853b09e641e439c81950aa2103c0e38752935f07bc4c3c1b71302473419e49819c922c6c9db805092ff05ec0d242f783a20bda427c84f09ba3eca4bed0a7067925ee4c7840b14852326464892a904320845fb496183a21642410c8211885256e0f7822709ba15424aac1ef231e1542063c16d018d25266168c1d05362faa462cbed17fe0a445f848bf918a22fa4a3c29b1a4125068f881fe927f0d8449044ef805a13ba49ec45308d2291a226ca6b14e22a042268a8a8293052417c446394be118a49dc17d18c5110e1b5836d088524e60089246926f002c17c431f807e0c7a2f3c5e70bca027a3ead2650fa91d0627181a88c1f003400f8166863f028418f43438522183c3a0834280b7016c80346bf807e4e621d9c6bf0d9e355c3be83b2804f015401349338a3616ca386c4710e1924be2e98357059d247680187528b1312bc2c4491b815203f448449198a7e41ea48bd19320150136022804d0849243e3538338921707ec93447c58f8a21d2013c02700ed0ece04f80a30a0a2552029c3b100a5054e1d98152920306649594053805a160c029927125c51d5e480871988d21d5a1b0c361122d0ffe08583ff0e3124064808467121d24262bf84031521240648b846d1211118e9638a6908c629da47ec463122923d61a68a2491e7169422448c388161c0a038c8c3128e01c449748c99292102c4a748c59192102c46248ed9336268c1b8899691d3249c20589188f5f30fc296441f93520d3c52d438d8532361a023d02f083e108c023838d0abe2aca2fccd871b020a5c6c945bd8f5e16f414485f891cb01446c948df82ee449246ec299195d233e6d290290092068a218c431140110be355842e9183334c1818d1a88a3185c22840739156236c03988fa915701bc03689b290e70fb4666482790e6486221fc43f09e111d63558474863b0d7418e8826914326a416d8982913b3d1c1808ea08f2b0b6416d89248d671e5435948998df626a2376c4f306d201842a390790dda4ab2413c35d20221aca3c4c06f00e224d2015c23d005510de29084368d171a9c41346098c120a643c444ef8b061a2a1ecc4ef07b1223627c888c84670cd411940c3804e030a219c4710865054e1228152912f07dc6c74089830e02222c2c58512151c4e0f58d8c8207083460740ff980e1c4c08180fe9127036c3984891869e24b237ed16f0df909e611682e704f10e2680f81be844b14f43558224837f05dc0f881bf071120de1b5836d106d223e72c8df3060638da295c6f70a5522360b1804e91070e5c24f48799fc602d2227c44f10f249ba2e6c1f10b9921e68f585448887110c030487780c24a22426c63d10990d1e2f28501068d21be82184268eab1a243aa486786661b523fbc6a70fed2156155832e82f305e403f81aa909b11ec8c4484b982a1da2424c47b226d0f16874925e82eb004c0ba922480eb16a403a42f5878a0bd2185c2f30615133626691c6908f140c04a91dc908705e40d54841a70e129a3ecc4710fb120fe19a86a710f920f645588a9004520ee2cc85a30dad20de2248060906307bc2aa482f85ca0abc719482985ca422a087c005021d209e0bd833526c114ae19b852a8fbf44043ef41f389fe07cc0bb81a4904b11842a4444583da1112410c29318b91f066e48eaf06023dda3c5cdb71ea60c1479e44978ab2122e377879c840f081c7908497051e3ad2222c63d01d6122c22287c10a521e2a40ece1d1bfe0a247184801860e3d123ffcaef16860c145ad47fb968a2bc41828b5c8feb331c74782991d551fce73783071b311fc66a383051a351f1e3d487c68baf0db42eb45938762164a220c36b06da110403047ef86d60db4030848b23a51fb631d867683cf079c50289fd08c227c22ebc36b0bae018231dc63d00c218ea121c7ed048609045fe47ed97de093467147e997e633741228d0a8f5f1ebc6cf47b5842e40a401f81348baf122c22144c38f6a175a0eec505098640840ee887c8fcf02cc98a47e580a239222ebc5d71d211f8627c855a8e2f05ec8b946358c6a1c5a3cbc0510f9a1e5c71647cd80a2) (q (ReplayFast.packedGroup 6 0x15340e78423084e40bc8b7842d05de09b410341038c6e1c8c09f40f583de1ccc02c40e58df2033407280f503f6040c0ef84d1012604c409386f107ce02920efc96b0cfe24b2081c0cd01ca046c07a81fb03e625aa07ac6f9020603d40c6cc6b1355040e37c81b701ea03940c381fb0de21b9c4c08a1081eb033437d80e5020603d433f86af030e4cc44cb85c5130622841dc84330ed21e043e886568207040c37c8a9c820719fc44c80f583f601a40db80f506960d743b3908f031e06340a7816903a6045480540e58df603340348541077a13fc26881f9089612f429486ef0de21be405290bf0f2a040c3c080e509020fa41a781df11d103963c086170f2a112c03484a5013210dc072846a82071ccc872810301ca0d3c493891f120a2442072c2e301ca036c5478a890d1e4f8a171c2e3027e1c943b493768207265c4d089ab1346171434781028a5312f41de86fb0dde1be485f89a6897b0ef429484bd05ca0f3225ec3bd0df612f45074529877a1bec47b84bd8f2a0f3221bc8f705de369421b88e688d7260c1778da512ee10de1098e9a8857074481643bd8df20ef437d80a5086e10ac21989ae886f25a463589a88857279c4b543bd8df20dce0f780cd00b24d0403086ef0dce0ef41b9411b89a2046c2e943e79b4a0ed21e6d1590ba60abc8ac85d305761b9c47081b709a21bc437780cd0a7609e401d81d10826037457a8b87060a2e5a13cc1b703f202940e9842d0412369413c809901e10ef601e853b00b213ec9a087330aa20f341e3907902ce141c00f84b524ca24642b3856f214e1ab21b9c53b036e01640e98733007602be06b91b7015e138c80542f79e9e0ef46824279807a08246d28279010a21aa13cd16f24c2109213bc17b0662069a072c2e510960d7a064c55b18b6032417b80e481a74cc40fd80cd01a612549048427008e44f48b786b30f324acc136842c82fb12f403081b703de1e0c7d981d302fa0dca0f9c6f10dce261c0524059836e016400b909880b306dc84c8939000e005402c891681cb04c42af80e483bf0b6c23580c506be1c9c089413f88be409a081c7df0d7103d60f2811b12b5039e01e925c81cb0a0c21640d5800a32e2046c92b011a253a066c0e70df6296c37c80cd08561bc437380a501aa07440f989e881ab02944be81b703de074c47091590ba6057c0ac810303bd033621580e70df614ec37886e70df2029406a80f503f64cc42a981af027e0d040e480d301a203342fc861705ce08b413b914f04f2411c9b5855d0abe190407287d484f31e5c8178ab3255614b42af85670bda193209fc1fb0a8206bc1a0827904c204fc24a80fc84f307ec99880a505ce04d421682bf05760adc21b8278835f15040fe80fd92f6297207ac0e70dde1bc437c80a501fa15342a581f9039e07340ca890701ea290c483884908460f9c2948a5d131e294c526868f036206ba294ca5d12a2294c34781571bc503f637d80e708561bbc37886e70df2029406a853b01fa07440e489070a520d042ca826104ae21bc02887a490df40bc151852d09c6138406e832e8b2b0b740e4853b03122c4c9db452989fe25fa07ec6fb01ce10ac37786f10dce1be405280d50a7621bc1a0852904c203f44e5873881fb0354437834104c2241c07e81d303761e9429d80510b2a0a1c61f86399cc638f41838dee81fb141c3cc80fd0c2e290c3998591205e0a1c212855f240103f66d08781109203e407e4529814a1b9c37886ef0a7614a439c86fd038e18e421645298de2029407386f9112245bc48392810c2e24bc0e98529084a1e02497c0a50de2039c37c842b0df61b9c06a886f11223f54283828704c922461da80a490df14ec27f817b0662069416b82ef038e277c44840d5867a0d5c39d84ff03f203542d885f90c2e395221bc8e30abe4a2a06ac33d09a2112c0fc84ff0e760d5c19d853b120e21bc0e881c921e24aa40588413028214b406a8045205e10dc31a826f04ae0f844978439094921be39d835710de09bc1308249054e2bb4729486f86ae1cec3ebce251962042461347a59bf639ac1838d9281fb252407e8cb88f07033406884bd03de03a44aa89170256498a3b7c83b208d17e6520867f131110ae07385f90a9607e40e686ef0df2065452e8a530856254239dd2f714351c2615282068bf314ec37786f10dce02942fc87390dfa07440e382070c7340bc3a945f98df21bbc0738a5d0e76294a0d7c45f035e1f5c8de86b90c8a18e22cac5f911ca2bac13792a10b291ace43782068d43020c4cb4489a0e6257a07ec0fd1ab51016635899a85c32494170896881cf1acc37d86ef0de21b9c37c80a501ce07cc8ac85d311c2057c0e881590576077e8fd82af041210b2073d0bf134e0b6c07381fd26621e0430b81df07d31c244d541df83fa1e0426884892662112c33f8a9714ea2a3c299834f06e20fa4202911b0f05039e85f89a705b607e427f80e71356268c34781df02f606940d581d1066225dc4ef82ef04264a9a0efd2eb20822612073d0bf03f213fc073817b034a06ac0e8833113be0bbc1da40e7934e0b6c268844b03f24bac1ad87630ece406c3d2876f20364bac2a0840b0eb21ccc4f280e70d42077c856807a81cf23e40738a1e934f2a744d493e515292246216902f0a5a2cfc5ca829b15951ace35988910de21b9c37c80a513d2) (ReplayFast.packedGroup 6 0x113a0b6c2430fd100a6122802882d703dc03091fa827f0e14264411b88c223ea089d35b234247e4076863d012640bc36d82ca821f12b44c740fd8b5a1c6c95240f58e3a1edc38a40f19a020a6c74640e986c63e8448f40e59b763d7425c8f6e81a7073c21640c789ee1b42053c2d90e9d02262378469145501ee0288e6c80d334ac7aa82991f4d016613686d8808f016427e80690f72016427e8069018e416c9688535038607340e780a5098e01ec4a8890714a603140ab804706ae1cec64d4047814a241c0628059098e294c4a8804700d2034c52d80890baa028c072407b80b2416c0e684c709fa01a429a92d100f62704465407b80b2416c0e684c7014a073c27e80690a6a4b4406282d901d201ec97583571936055c49689bb128901ee02c905b00d24b4427e8535039a131c05282d901d203140e781c32346011c03d80a681d3258c04189a2814f016435380a5018a01a4968844b09fa011c29d80a712d2185c07482ef216a0ccc4ab87550da9029e02c86a7014a0b6406284fd00d214d402380f105de42d41998387014e1b64037837125fe2fe2078c0c502ae325a03dc6a72346112c27e90b9090e17541c3807b0f12028c5fc84cb11da0dc422c8a8881a7029430b8643018a13f402380690a761a9c06980e985ba190c06293b91596180c2f740e582ae22ac5f44089a346112c85c90b505aa0222069cd4905de1bcc43340cd97922f742018ae480f701ec4cb834f03621cc2063c04700d2031c968895c818f016427e804700d214d42028a4280b301a402380c725a2016499890af11de07ec4fc8555089602943c0896b152e2a3c53a8a9d02ae114202cc059124e031e02c804700d2031c0669331215e27e433f878107d226a2066d2d10a8222fc4688c6b11b1031e034853503de06dc26e81e101d201a429a804709e64b4402c891f0f02232c29981570d1e0c2c85388f880b301a496880c714ba031c02c8950811342e482c8a3f083e263452480c50362224a02cc0c700d214ec06689ed018a016494c86fd039e070c0e68cd90e721bcc3748d490ea60a448178d0080b302243c980fb131614d40f784fb00b24f1451740cd808e1e02063c0cd12d603340238069014a0b6406389e2819b011c03480cd014a15043ac840b018a24b44188535089613cc27d87cf12c610742658ffb090e257a063c2d90a6a031c26e8725044e1da470640cd814a0b6402380690a76150446183630eca1da43bf8725018e03348da929909e6156c22581cf0386073439c933f0dd20dbc3a98759205e03146808cd905221022066c0470f1a1d62063c0fb106214d40f7844b09ba089c80580d90576043a046c17b05ea0caa023c06925a201a44858047120e011c4658047011a029406380cd05b626da066cc6b11ad031e0348493236a2702046c04700d214ec418853503de06dc24984d509ba078c805892501ca0aec15780a505b60622023c08d008e2542046c047011a029406680a5018e0b94034853b106214d40f781b709aa13740f180e520160aec1578188818f011c034808d014a031c066c92d05b21222063c831092625a2046c0690a760232023c0690a76011c046c47b07da4ab42aa84d5039e070c8cd8848808f023402380fd00d2031a023c0690a6a13740db81ef03c6078407a808d008e033403789ed055e034a066c069011a031e7f68a36814f265c263905514dd023604680c7008e033403484fd20ba07342a7844b07f6131c052811b00de0b949bb80f10ece1da4267816b02de1dec84780a70e4a0eec0c78367006e1f6408985c302ae02a41bb88232489023606680c7008e02340c6411b82da03c603791151f2d0236037808c819b031c02382e500d23fb435040c7808e01a429a84dd036e07bc0f1882f03c1011e03480470a9e11ec38080f11fda26a453984591519011e078804700d23fb44d48a5b05c2031c3ca8a0e808f01a40668fed023601a47f6849318fa073c8da8627014a109c02382d922de1acc38e82e90681046e07e8a3682074bac39d40fd931e116452640f180d207bc418853509ba06dc0f081e309aa14ec05282bb00a239b4072c4112335034e16e8c52819b01a495684d9109903260b8834d071502362388f970bea1714266876680d31be404680cd01ca01a44a8811b035d023637c80c9011a03942a086e70df6034c42f80fd11c203c2069c0e513da1bec064808d019a150404c82d5079a03f2064c6f9011a01a4072854106e62322046c06901ca03240fd81fd0b62125427e884f0119032637c86fb00d20394066853b0dde1bc437389b30a8e03244a884ff09a207e4872848d14ba040c069803d0332071c0ac887b120e28dc5298a4d0d1e209c4de8085045a008c24c90fa8207294c4b28a1a81a7296c4f6827705aa0bbc1eb849b1b4a36e474c83071ed1032607286fb13da1bc42a386e70dde01a4066853b019213fc268898f036e0f342e9915905a20b5415d808f04f2074420988df01ba041413382890ffd032607a892a80d3061c07280cd0a761bec03486ef0de21b9c4f680d303f64cc408184af09e60322081c0e50df2150407e817d0199034e07286f900d2061c2a0837301f901a60c380e500d207ec9f486f101a627b2034c6fb030e0394066806901ea1bc437389ed027e279452d898f120e0b740818a4c827f03944f686f1019a))) (q (q (ReplayFast.packedGroup 6 0x2efc45241e78062050c0a2812f02df20a47eb412f808e247c5df87fc81c704bc2ba802100c214f498c80e305fa040c1ab83ab10b9038e0f580e302de12fc030853d06da12c40f3416f81c6018429e931902de003c2b88021003a158c00b803120924c540fc810306ae0924335862a83f3005c010801d001e4c5401880610a7a0db4258842d03cf070c8cd416f81c6018400785710ac6110c22082bf056618f401890490c5610b2071c0610a7a4c642ba802105fa038c39480e302de018425881c90dd20c9a0b7c00f002e00843f381cf03a2158c00790490062156419b82ef05ae05ba0efce8f1d3e0c146cf416f903a38841828d8682871f1416e82db0ff104be00780210af205ac2e940e3803a003c06b40a586ae040c71240798c7a1102018c9ed01c605bc0a180790062029433e812e82df28b401840e3814a00c403c867d1412413401880790cfa28240529017069a0d3c4bc407980f2038c0a1c34f130504be80b8a0881c701e45088031014a405c50490bf0d1245ac4c14079806245641a5807911ee0d7483381e6806302944f6809513d6038c052894320fe14c47ed8a090a9227b45018c6b130600c447b8fd7025d038e4f6894301c602943d387b30f0a1db41ae836306960b445088c6b13ae260c504853f036e00c40c1833f11ee050c0f48a070d620364077845d045a05bc31682c9205e1b843a9416f814a461c0b781de812b0d343cf82f30ec61dac3ae9077012a41fa071c9ed01c602944c1803111ee07e41a689eb0b0e0cfc3588a0706c611744fb41f9814a30ec80b887908de2824501879b13f5079e0528fdb016a177c5048a03234a27ea0efca03189a27ea097c5df08ba283c4fd812f140d07060b8905282b71bbc50c412f8c4e0e12052c0a514150256286850b069101e60f88078806307b403c402b825e025401883990ad215ac2b3856d038200ac355855d03be056c330913283bf1aac32c913282b718ec33a412f8ad200ac0188399012a15ac2b3856d03821aac32f9132812b00c4015856d0ad604fc0b089cf200a0bba018c12f012a00c40158569027e0bbc11a8a0d05fe188c13c815b039e077a097c17b0d56418404a8031005604fc177812f0c462832097c02b00620a8c09f84f9025e058450690bf03924d9c0e786ef0dd2106c8ed807b11d62f3a097c12f0632077e2b685690aba00ac04a803105de18ec355856b027e05ec27c84af141a42fc9b386ef0dd2077c338840f0b7e13941d0891c83bf19d44998422825f1aac0bd81e6812b0cc4355817b04620cac2b484f9277e09dc0fc802b09f215a419886ab02f608c419593bf217a09dc2638475055e0ac41748031095e089425486f3039e1bfc7ce8ef91f4e34ac7d481071af100c60bd856d0ad628ca015d0bf02f612bc27c86ab005613c41d085b70b7616cc8a1803106620e1c02382250ada04fc37786f30cee02547508f731de63dac7b8823f0c8a276c4e989c508aa41d42548f64812b05ec25784f90d5600ac27885b70dde00c42d986f3066215b42b58a330cee0b5a015c03106620e1c2d3830d012a1bbc379812f005616bc5ef8b9d16c22db45f0858b0c9217ec14b823b0c361b8c81f402b97be2e745b08b6d17aa15fc14b802b1572067459b412f8b7216d40ef409580620cc41c38335217a08040cc80950de22cda04ac5a7061a08d45848b0d15422cbc5bf858f005500c611a84f9095e05ec11286ab0ad2159c09f832b277e0bfc85e81a921ae0064379837f0a7e146c986809525a61f841438409059616bc018409589f2025409783ec86ff1aac0bd856906564efc85e86e90dde13e426284af0ace04fc8a185b30b821cdc20b84af0fc20a0c07a803083cf08d419541df89ca1aac89941639312017c520413f82c642f437986e90dde011c09f84c706fe12bc0bd84f9079a0cc40f387610d2a284c446800f001a002451981c30ea610442bd860b07e6128c33a81df05de0b5c7b241e782c642f427c916d07ca0dfc446841d0ace1bbc379853d0a3e14ec0048629050e128c20481e7179d10760bd83cd0662058c09f84c706fe17cc00690bd0d2a003c2bd853d0a3e14ec27c916d07ca223437786f30c52128c20e860d0cea0bbc16b8b9c883b4be420489ad17a910462b3822507f110265648b3c880b2edc5b0440196c24c245734005800a32921ffc3031be10fb6211873687d30e3464743cd89f20f321f3c2931e2d0f5e7008e6d053632fa1eacee31f9a0a6c6a743cd82c64f821dec6a702f610c4269883e877703b443b43b986d241f403043af890a2f6a1c5c1dd0eae243447e8920845f1764117438789f2086c8b6939907a90e1623c887283bb1c640ee8a7108ca2a021bbc5d90b8d0dce5f18bc909722c0a1b7c36b06d20f6a042c085108509361268fd286cf14c42978a7e8687055c58c40df926e037a185ceff048a3f0217acf5918c2042469742e398f2319c25c8c1a85c330643d542d5956240ac0d48279802610020f0c3350d4e22ba0dfc1f103c206fa126c6bb0ef908f6855846d0b9219520f0c1770a7e06f480f81e105f603ac2b4868502e9089e242888283fb0d3c80441538c96054a0f9c3af07fd07be11e834283bf118c22641dd81f61c32029c24d00a504fe34d813e835f0cd43fb418d8dee19420bac4b502e90626198871682fb1bdc0ee416f8a62) (ReplayFast.packedGroup 6 0x1de456241fb83f636720fcc1f91d1507ee6d48293192107e676e829319ad07be0e683b483cf0a543c7418f967e1e1c561414f852a0a6c7b783031e8505160a188c106060a5c68141439a8e0a5c688412fa7823f9c9304121a05e02cc0e4872080fb01f4090812f08a61174540412f927e01f603e812f08b6117c48a412f80fa244c2398a7682432a2c1b0846914f10466772829919b504567858cf481c73bc47ae82371ecd027614682931a1101867918fa7052634aa006c00d10f5005670f8e01051e32fa006c015001a02746358061105600c408a81cd03da200c9bb876b20ee02d42ef8703189a2222030c00d002a027445489d711750056006809d030e0054104820f0dee038c30788a902ae371c6d583030fa50036006882b013a018440c80eb202e22a2006c015069e003437b80e3013a075408c81d50412083c622835707d6405c40741198c1e0fac1ab81cd1cb5038e00a86f70d32131c0e680e2801b04641a788150412083c0188121217e05840ad81cf0019048604e9017114d04668b5868f115245ac34490bf103101861a591591031006e0bd832e802b006c04e8061002a22da030c34f105500562a0801f0ed641dc7ed8031022a07340e7800d002a1bfc26388a8802b0834104820f00de0f8a006c061041a0824006820b041e005437986ef049239fc161842d055e0c043128d531b5a306c6d981ef1bc904561068051022a1bcc377807a822b082410780e30de239ac6fd83031c75038e104820f012b380471f83031cdd0186104820f092d007e9a180308037006c04e88b71176025442d81830d4e39041a581148037027400f800d003600543578061116e20644eb8095107a038c0c181150696451c0b78802822b430461d880308b6180444f4061813a150435786ff0aee08342b281eb01d61a7401880610dd601ea030c2090062174c8ac81b70a7e15cc10685650dea18ac157806101ea0e540e88b03044503ae0f585d3036e05dc29f84af09f2283485f816103a61ba40d281150281038e04e8209041e0cf4404850910a613d4071848b2105038e104814f039a393c37783b6815b0914618409d808e22ca041c42d006101e607a803080df0e541b24061841a08241078ead1e360a247a3402183ee003c759401d801e141444b8179034641a40e9401784fa144c13a400f90fe005c2cb800f116a00741b484f3015a4cda00bc00f003a0da4506881109e64cdc37680ad01c5003e00e8369141a206c03c8061001e3f3c00b84451059003e0078804802f020c00e80791116142445c400f86d200740378689013a01e4075888b18aa053c27a80fb0aea008417f8a0d001e0dac00b8095023215247eb844b07ba0dbc04d8273063a097c2f4834b064a289a08cc7b30eda4ddc01840eb80f2177c170850e813b00741b4872e80df00741b48a0d103600741b484c9029e127444585df00de445a041c01d013a0ebc0304079813a22f200ec061003a020c2438078810703ac00e85410232027403088bd10fe201445c840b05ca226c041847b09a2206a075c0eb10590076075882d001e008400e8017116a21fc82b883c82330ee4075812103f60464416809d1f9e22f2090c06106da46841dc809d0ae2158c2a986ff0c56003c010801d002e00c498a807a81d70274030800f06da00841b5801d0ac6005c09083b901d607b422485d70ba647240978031262a477c19e9049098504be030836d06d603dc479412191c20484373801d001e035c0db80610a7a0db4258919b002e008400e800f262a00c447085750ac61ba417f90491cfe0b0c18183d48243238403081210a8e11ec372883082430da4030924f0242005c010801d001e4c5401881b7013a14f41b684b10dfe466c0e7807a824301840db853d06da12c48cd84be8233027427588b081c7027440688170816201a04ec369258a048408c809d0772038c53f818f1149046608c8121825e22d208cc4b702320514316809d02860b441dc80e30a5e04844408895047a0b9c41a4121896e04640f3809d02860b441dc80e3031e221c958882506e2480c3d9876d0242055c409835b0ba6107a090c143013a0da4090811d1cb904660a1809d07720184007836d0231063e0a2862d02860b440c741e7828a18b40a182d1013a0ee409780e310ea21c4432818f88ce4a543d687d10ca600c20a2c143013a11040908836823314048d6811923b9050e04e83b9025e018429e8369001e15d4010801d002e050c4388865028a202c98c81f7141a0bf4423886d10c2421490185fd029e0c1c18291f7142a3a9a0a2c12f028602741dc886510e201841b4836d268e4b14430866310d9050e0a1809d0772038c0078571004200742b18017006218ac82493150f2d050e2bc800f013a00841dd8443089607b40fb812f0286176c40d812f116a15143d3901b20de20b20a1c09d0772226a097c5530139038e3f7809d900a04bc39480e3001e005c0a2809d02860da496286f711e21a4c445414580c20da41a3414381c6206a097c14501c6003c2ba80210ac6011c8248543025e1fe4405887510da21c42398157246a09ec3d58689211e070492682ff10a220cc1998558825f011c0a280310286038c030853d09620dac09781e71022228c0ab83c506c6441442b876702d21a9c84784f1031e1404037888483cf0514018814303ce)) (q (ReplayFast.packedGroup 6 0x189c85f8781124e29d454b80c506e21442097c22d09320ba4018827504661bac313812f04b6181c3a6827796122c5414a8ac084670624116849905d208cc03d82bd024219dc1da93030a26068a13ac22d093200c437881fc8467135c2738b7f04ee1c2c42241fd8fca2c74724812104f5044e03380eb00620d3c08986ef0de21b9c85f81fd00be1f9458e8b1b119e0aec1ad41fd88420d7c7d08a968227044c0f0c1cd1c9d05f62c893610769044e03380eb006205ec0be81a30352419402f81cf08420784089916f26b20d4c81490250dbe002c17f8329276208f454b82a904e9044e26d81cf0062044c078901526c21ddc38f41e18de64a6c382417d9b4a09e472583cf0226053e3798704822700c41a781cf038603c481783bd050e1b849af909b0cee49dc1518adf0ea503ae018817b001a1a9c08986f70a0a104c19a81e102fa063441f823308160b5430f80eb06560ad40a7416980ce0d3c0188169119622b4860896905b207f44af936f0fba18f406c85310a2a25720b4c16912d2019c1a78fcf12d6088480b896282d3019c1a782db1f9e0d7c3ee93750ed614bc0b490770a9224c422d896b0d4e258c4ab939312bd019e023806727a507d611682e70595044e00683330225019e6368067008e2892033c29f0d4e104c19a818d03ea019c558902d03ee0a0437792ce850340ac0058013008e4c0c2f38a99050200c416d86f305ed0a0613882ee80cf07d414f818d066a104c353887d068e4c0c378806700620a04345827108120bbc0fb83ea8503011c0338a99053e0cd4353887d00620d1c378818d260607d41788413069e10b414083450ebe1d949a1406780ce0a7c19a86a710fa0d1c2098001006107d6033829f031a0cd40bd84130d4e0cac15a82a9082e0d1c98181f4882f019c14f833502f61a9c5a9818d0d7e0cac15482b5082607d60fa8030831b0cd40bd818c80cf0a7c03386f70465019e018829f02f60cd4353832d069e011c54c82db045a019c0fb85171e91019e01881af066a104c3538067119e0fac3788ade853f0a7c635804727ce259a00bc331002d0a7e0238a9a853b0a7c14e828100a1104e0e7842a882319a4332910c881f09f4103440b807e20ec82443f59fb6419c2ee43ed8de603c21f5c0dd066a14140bd8fe5205a2ac49df83470ac209321f2d029040d039694d80e4831b14149828fe482270ba40c6407f85d64d6c8d0807f07ea40b408943b7a04a1cd2069c0d30f2d0886018800d09ee088433e84c7076e156c35386a30d4a07340e8833907720ba41da404f82ca013a1f1c57f0b5609142e743bd8c1a0a1a1d9c1ed03a50eb63dd8f6f0526344211dcf0504760a4c68140e584ea039209cc045007e04e21d5c5990cf10d362c183ad0b5213021a5cd1d19460c146a742c59b7e3d1c1828f74834b3cac69c828f1d91029e053807512d1029e6358a5a80eb296c02380a70dfe19f403a8a9903aa107c0d242bba05e18ca075c1cd03a2164415183b4802f024c8fa822d002d029e9688a9904a6029c0f589a900be2a72053d2d11532094c018800d057626a40db915701d60d2c54e8a950a5e029c49283ab07321e049a28a7285774b4454c81d5083e393c72d901706ae2a541888161217e1f840ad42539532094c157c6a7221a0cd40bd883f0a0a00c43798067039e07340d4930301fa4d840784253944e296c33e834d034b405c54a4067806220fc3798066829b41c4558883e80cf1a9c19a817b107e40b40578ab103a21e440d7832b0a2e0ad421640638a0a14fc0db817722ae17342e980ef01e60da40d38067034a074c19b825300c6008c1d9814d0da21a8c2e542239a620ec469d41c58c0e0b3a0b5c8e3059102be282817b066a40b440f80ae828305ac1e240afa1a60ef2048c3051d4501d64d481eb008e1bfc28286af0a7e06dc8ac81770ba63ff407782bb01e60b14157800d06d2019c81b81d30dce06942f080910de21bbc365821700c600c405782d7028216f47a8841307f60c1c74e8e991d2a3a5c01b807480d713bc03587708087010c0e28223236d0f566028d3919d608dc6a1436184364a6c10b8360879f0d6c81581d8879b01446fd43898ab22d24528414f8ab21bcc1034145829e0512117c22f027211fc320400f801e0e220dfc00f037d0f16007891682fb003c0be43c3801e42320c6c00f03190ee60079110876f003c1e74221801e08821d7c00f0a550eae00787128753003c8c943a1801e225a1ccc00f221d06160078184872b003c519418b801e062a1c3c00f0bc50e1600791f286ff003c25d436f801e42721b6c00f22310dae00790ca86d3003c82f4365801e4082161c00f20050606007857a8047003c01140f183020b0c14880f08357135427181aa86c3149c9ac414382864a9a1aec3a91462291c22b8a5486b7362c72683071be107666c581d91be10d265a38bb906062e7a1a3c5050dad0cf65c6877515e90c765b08ae7052a2e7218ccd4f1a7212e465142f3820a2e6c1458ae485cb3b8c1478d4e85c30f0412a82c8857f03743d7427d8cd23aea13dc8dd1c4509d613a87bb022a12e43e14275851a0a4c35b425f980a0a64629423d9b9a3de41828fa484773d0c68d828b1e3108d615b813484630f0c2c44225a4e64d5a107cb8b15a5050e0a1829b1ede0a540a1420d8a3e074a105c6330403) (ReplayFast.packedGroup 6 0x33c82186f106e5096e9e0820383962ed40e584af096a138c26a820300923dec1e842039ef6080c29084af019e410c21281cb068a12bc067904307822ebc5688aaf15f22ecc20183b102ae254a101c1d1008a12bc067904304121ad41014209842e03960e780e48397098410b8261253600c481289df096612d417f835307360f141498104819f45bc0e5825b019e00fc018926106620d1a067c4d509be0f842cc83dd0412096c0e580cf0062412481d85370bd20d1c95a86f105e50f1655d8ae1060a2b321cdcb0117b20c145d34387978e2bfc1828ba4841308242918521095e12d426f84d50092059c1c383e1043a07340c24387896a12bc02481670132277a12dc4df09aa3dec1e083e08397137c26a81cb261e3dec1f041cb89be13540e58fe907c1072e06784df09aa4c0c1ed81270062072c12d40cf841212d426a8387008a085c82385990736033a1c3c2090a4212cc26f84d5084a498494d803f07c218841c343b38212164a1d7cb5f16c214b21d5cb49168e14b21ccccbd194a0c0c656425b839e096a1bec1d106b7073c1ad40cf819e008a042c3690a0a021203ec44b00fa2b5c1c5409b80b6026a1bcc37921021f6c1be869507de06021a6c64b06990076006801c86df00341b74385866210620f8c3171fa106fe1cc8385206e05dc0f88fd9001e0c440df439f801a06dc4318507078901ce10b821b2536109a038c07300e10d6682492610755097e3d8874b0f461d2438885ab00aa160c1d882370b9e4ee403b40e3989e3d747788f6701c603142c940698dde1bcc82586b5007e4094034825104d2097c7b8839f20961ad401f90250de601a412882690dde097c8b78f6b06b23d821cfd04b0d6a00fc81286f300d2094413486ef18a6097e1cf825f18ed0e7e8b7839f1a9204247808fc90b263efa1cfc2991a8634e414c839584b233aa1c8cbd317a214b21b8c77309dd0d7e5568aab0a5909fe5c7827e86bb2e445c9852c86b30964779434f9a020a346a440698dde412c3798068868f2b443838bb4868b13543a04115851a046408a8cf904b22fc2198c2671b490ca69fc902f23350bde0e6912885bf2eec1818b4885b3500c35f81a885ab0cdc1a342bd830605220efc2bd1199076e0ef81db1b6a0c0c6de41db860220020ecc1db03b10b4e37986f100dd0b2e76c8de1060e3f2a0f1ce8d1b660c1c79d414ba2b61a0c0a585cb03c50b2631c93171b2d0af600b88da857703745d58b5f06062f8a157c04703fe0d6a154c1b7076500760fb801c853f03741a4429d9c9a0ffc71a42818a7a10ea13acbad16c20c0c5f2426586260c4416442339d62372c1838f9a842b040c1ab8fb11ba60c1c75e41fd913a36fa0aec1031fdd025603781cd012901be0378ead02ba3e2a0f2c10306ae3ed476383031f01076e0ed8ec5060a3a920edc3071efd07666e18da3060637520eacfb51d8e0c1c6eb41bd8fe638020d3ced11f8e0c1c6ef415d860e371a0a0c53f01ba0be400c81bd250e24ea027c00d09ea013c1bc8c4d235207340ae814082372d9c234811a825f011c0d38017025e11cc22d88d2834f069c523845f1205069e239845b11fd04be0d3845f025d06c6023835d002e06c454c899508aa267a0d8c0470362069c22b8992836311b422d8990834f011c4ce8017148d05fe0238999002e28f20b4c03100a20394151821702d205f609080dd160e2bac1808b1682d32c24590821325d104be02388d5002e240a072c12f00620144151816901ca0ccc0818b21163e0482072c03100a2273415080e482d302cc0e4817d02d2270c0ec417d8166011c06e86e1205e14b417486ff166d05a613082e9008e1bfc50c412f80620144089c2a505460792088ce791b360c1473940eb982230ca072c03100a20d6c0ec86830c320374151817f09ce048206dc0db1d0e0a6c67c40db85220a4c66840a59e3e3e7c1498d22810f07fc1324067839e1f9202fcf1b06063cea00fc1cf01e1005e00b805f003e131c838869909ee0d3c0ea83570ab60734447401f80ce31b400b8087144e0d3c511852f0fba007a043c05f002e019c0d8834f18da07540068a23006241544a28087075e084c169873d042a036405282eb11f21cfc2348a1f233a2872052c357014a3a4c0e681cf22de0d4c81280e4810f25141d789b080bf005c636806718d60d3c514894522d6405c34490bf1445005e00b8c6b02d1005e00b807500be00c40bd8067069e003486093430ed61f7483b852f0a6224c43c08087072a46944884087952e41ac48f405f8062005c0bd8067069e1a9c2828413066a19f40c68075081643049a182af0fba1bc4297839102f9005e018805f05d607dc00b805f03ee0bac04388cf1c462c7458d8df103fa0a2437586071c29021e0fb906b03620d3c19a89e104260b4c6f6873d01b21ed202fc06703620d3c01880eb010e0cc402f8421124e0d6439e876b01b2036c83b8a8f016a46743c0405f80ce0d3c8b5805f0e56405c34487630eca1dac85f901b0ea241dc4ec891f03b6152410982df02020a72043c06701d600c40bd800d0222140c08990d9010e069c1b4903506ce0e7a089c06703620d3c02f81cd200a1084493873d01b2036c2418a8e8223019c075803102260ba4097805f039e08cc13a875b0222249a13ac92705b234140628780846700c403386150de6)))) (q (q (ReplayFast.packedGroup 6 0x674665810b1869060637b803105d20bac04b80c5027e26f41098047032a07fc0b8835702063abc0c08ec4832b1bdc6f88dff03031b1405b4163808e3b4475d8e0103fe073c0ce8cd9021630f209fc6730ce219ac062804705d600c409f821302c61ba40c0910d03fe38020c0c10306ae2d2c5a68df3039e070c9db824882e73b6473d82451879058e01882130ce619c4335809705d60ba436981618dea147429186df02c2040c1ab82fb1be607340ec4161808e0cd435381ff226a0f3405180710242252209fc09705d226f200dc22100350436368890f0da5035e728846f05d9006e04b803105d2006c05ac2131379006e1748031012e031400d80d704fa02d206bc4af05460a8481789bd04262d247578103064a1ddc06ac2bf050500ae379810c80370ba41a090bf05d200c406a8341067612bc175800d003628342d0802b0de61ba4377869503024be430991b701e1006e174834102c20a8415182e9006203541a084f9067612bc1758097001a4f6401586f30dd21bbc34a8181050a184406b801b09ce1d4c09080f383860f5a06bc695001a0d0427c93d9067600ac0c086110dd20bfc80c85c101e6074c87a80d706f209e2079c341033a091c4de40d5868204fc19d40c581e60ba401882eb018a085c94d817300a20352062c0f300620ba410c85612052002c10b902513be369410d83c104220bac04b890705fe05cc062819502a9031602386730dee0f7c39680c502c605fa062c3df023603141118c36832b0ba401882190ac240a400582ff042e4a6c81289df03230d2c1498fcd03073e241828de482ab3c6c6d983051e7503ce174835281df1fc4650401b8676006c1a040c983fe391c7218e0904b2309205ac0ef040d02b615280f0812f02b404b81b5019202d40188213002e0bac17480f302aa060c32f86730dee0fd41a08107033e06544d1418380620bac05a80c9036a025c10980ad02aa064432e8671040a060c083c591194a37ec6fe8df7054a0a846aa81071bd108163748e01038603c481783ae832300c417580b5019206d404b8213015a03cc0aa80471c0207fc0c8819d0386060c37480f105460a848178205154a1d4c296927716960cd4081420584260a8c150902f154a170414184e1030f2d2c1978102830700c417580b5019206d404b80ad02aa03c401882eb016a03240da809702aa1bd40e6877700dd055610986690c4e1bcc700804703fe073485e818681e737c40e681c3081e2d1c81783ab0eee0e22077c1cf1be102b60da8031016a084c0e881cf02d237ec3348e00812f02d401881b50426025c0568eb51be2073c1038cc9054e0a8475b8e75054a35840838eb10ce63aea056c1b5016a00c4109827c812f3ebc05a8031036e06d417582e90672472c8a48355067e073c15282ab01e603bc1a083390d4e060c19781b70a7e1bdc06e83ed0dee084c89a8539012e028c36786eb040a055406d8293015a39c20efcfaf05fe0ce41a0818322920d543538854836b0ba40188173043640944ef84c9019202d4175818787ea247c53f8feb0c5d05ce1b0867300e503260648047002e26920b8c03105d20cd4345841108260edc10340c985d603240abc0471245032602380c901ef3ebc4b340c9806206dc05a8213008e0ba40c3806d0192060c8a48355055603dc1a086a7065e0bc41108a9302ae0c248d740f7806203660db914905560a948e581cf06aa060c174842f03060cb4354800d036a0ee400583e48193011c5128171016a011c01888f5245e4e5c3b340b5808e0ba44ee82eb05d2239c17480c9016a03dc06c803105a2285c9bb90670bbe3f6c2a4844b08ba27244df804f13a102d606480d9002e0bac01882e905a2077c50b8971016a24a41b187690ed61c9483b83810a9225bc22e847d12e502d600b80b50f661db49bb40b5816a3f6c2ef897112ea46944b740c9802e0bcc06482e9036e174c0f49149067226c415e85f681930ba417582d105620d141aa825b11ce05cc4d880c908ba271c84489d4868b005c179c2e912ed096e2e9893484133b8479c828f1a99081673b8ed3048a30e20aaccd119820914462410f821e2962052ce850526333a035c207014a1e840358f7b104101ae03581550f42081c102820905263b9c155891b1ad50826670824f204a277c10c90291a5232642b0800b060a0bfc68a420580d609640aac20702aa0a4c8b78f1c82ab081c8b78d1e81871d2c3d187450ee60ec41ce861707c501ae3d082071e4234941028f7b22de20847c983b10b0601ac7d290250f2208e41278dcd1dee01543d8874501861dcc0aa84ee80d745bc7c985830d1201ac4ef82192052187411e406b876208e41278ef70b56080c2e8868f00d5080e1d887bd0f7e1dcc388839d018a009a0e5c5830b0215fc7de405984e201620d5d30306a21b62086c6ef07ad033e25784b5275903367bd80cd039e033402281cb095e12d40d581670396033412d82091769033602384af019e410c101825b05e614842128a7f021a146426f84e109c6135425584a1005e112406685af0aad033626a84e1019e12bc821825b040614842128a7f039603348f2825b040612bc29080cf2086109453f82f30dfe033606784af20860332179c4af0a42109453f810d0ce60332086c10d15b22b741fe8ada84b7072c3788bbc8407080c12d86f3095e) (q (ReplayFast.packedGroup 6 0x1b9c37780dd008e14b402081e7024e02cc10080ad0426083c0c080b4824f011c01880f90de2082c82780110082079c37380dd205e14b429e86190dde0a1c1de856f277e08040e7812717762d241838afa824f1b2c0c08313068243cc0d640118022004c34640f98ace15a433d40418dce0374018902f0a5a14f427380570d021864377904f04161bc402380f904361bfc59c81b10be20efc02081d1041d010602383d30466010409387ca8437139c27480310dde19b437b85f3045a086c196837d0001086e13982f716fe073c100c143040205ae183822481f314f401886810c321bbc827820b0436196c37b85f3045a08740c0816b059a0a1407c421d89ce13a4196800103a24c34157421b8a7a011c59c81b109522ec2105c53f036e082c10d80dd042b1b9c9db420b842a1b2c35d86c90d8206dc29f866f0dce037415e85b309e23ecc06e83c10a7e0bbc2c385eb20e20be410580130745086e10a86cb0d821bc410d837d0105086e0188599042a1b2c378821a842b06dc29f86f1008e1bfc01886e70cde0374296902f042a130c2cc821ba08e1e8210ac53f036e0374296902f0456034a075c0eb182231641838c128417011c2968327086a0e2c119420582ee20e2101c427093e13941cb919683cf17ac4a641df8c8214f421f852c82930c840a441d7847a053c14c878a82e305c438f414f829e32620dac2df1741067e365863e833719bc36587e2832b06a49dd8148830f012410e80c70da2066c0b3418385a216b40c1834f1a9201a48b78195030e34e482485991a8634ac1988251072a30120c1c2d105320a2c79b80691f9a067c024869f0305067e14c916f1f7e412481485991f923e9c198825118ee0ecc78041878092061a0cad02913be061e34f834a83030c441ab417183ce0e0a0b1c7f5060a4d5c14c8da882c31ea46d7414f9a520c1468a41419a2e337c12c8bf480a745bc6888d471a6e34a41988c030456350412c8ce905720adc6a58053191504fe79f8eed189609647a0413d9ede36ec1828f4282370c34114410fa2de01a4085810f0f520a343f88d33006e1e841988bff02263394120825f045634fa089c31304a2037a087c069021645bc67d87bb192a0c1467787a10662043c81d80df06260452087c26904a20452085c28b05320362083c52d075e0c1c58140c583220552052c477018a0a6c05240d78536035a080c0d7051e3cd41838db081ff0ec42d582030ba1036679a80d91b6207343e640d9a2de3ca41828f211e320cc462380d92076037c797830d0626019477480e58ee216ac122905125c90366019823904d209441308f2f04be3ba206bc0cb060e32841488c94819733fc1488d46818b333c69e829119ed02f629d9312805700c43c881cd03a200aa05bc4e3030d02d69748ad4815b07440c7820a8147000c3f64097826a03fc044c907002e2362038c00305dd01b60e880e480cf141419b8376809f0b7416d890680871af409e401f85ca3cea00dcd4319b208fc6754005803e01ea001c00505d6025c483804705d23ebc00d867100860ce41a0833f0bca035c0014043803619c432e8665008600141758097120e00c4051804f00ce081a027c1b7001a011c15182a5022607a494681cf016a01b4213842301ae0dec1f883a88037010c002801b00e2022402780a3016e073405686190f3902de002801b00e2022402780a30086169433a86f30c4e1bac30f8141053902b6002801b00e2022402780430062073c0e6814f040d028e01880d90009013e7d782eb012e241c02382e90672013c19f80d680e3006c0028faf008600c40db82e90cd601c419c91cb2292073c05640718cd6006c0028faf008600c40db8071016e472c8a481cf0e1101c604b82eb05d2028c0388c5e816f19ac002804300623fc424780b502261f9205ac1b70a7e073c0e6820705460a9405e861903d215642718a508113006c0028faf05d6025c17480031f3a013e7d781b705d20ce41a091490d4e140415980b70da1006e17480051f5e19cc0278669008600c400d86f70681006e7cc806d039e006a036ceb1128e3e62001c0a300e2000a027c00505d6025c4838047016a013c06b86870111013e1758097120e02d4234845d0ce600147d782e91fe226d44a58a3900da013c522852f068502d633980051f5e010c1758097120e011c01882e91372084c05a8ff1127a28f40278a4f0dee1bbc1a08a570d1e3ae205ac2eb012e241c02380d702361a1c51e4043800a00c41e082e92536085c02182a500d606dc10c85612052002c0ef4043842e4a6c1e08353036e452403585d3067100161758097120e011c01882e9000a18b432c82a7055a0acc32f86610c7a19740218213016a0314080893d02c6086c6d2821707a90316768830b1b4a032a05acd7f1ace35b414982171919010e02389b912da0e9c4da4005812e00c417480b5018a001408582eb012e241c023803102c619a4021810f020d042e00280c5012e011c087843c8087073c6fd801b83a205a2002c01b012e011c0028a4f00620ba417580c5027e26f4109890703021a240858df708de11a451781d714fd001601882e905d6025c062801b027e26f410981810d12042c6f88b09160e1bdc0b083290c4e1bac0028043071e21a2085c6f705d6025c483804703fe073c0e6850502e208541b783570206) (ReplayFast.packedGroup 6 0x107c1888248800f009c0198041005e001c17383390682005c0284007808200cc173800701aa1bc4000806b06a637c2017c131008200bc003803301aa1b9c377800d00020a942e9804303a608340dd81b9017602441b5855f05ce0a8415181a3118e02b407581d880870104817802f0dce18cc02180030ccd010e01786e7205e18cc27381c700ae010415285d3000e00cc37886ef0002010c36b801713be4bb41ab8ade809709844ef4041804e01443778027000e010400086f10dce0354017820d0096049c14c81d303764dac01f803300ee45bc827813f14f60fa2025c60901da024414c81da8083001c06a80270de21b9c02580410c11012e0e3800700661bc437389df0092012c198809302221e82025c049000e00cc09a813101724daa017c00700660354378800d096a14940e9802f031e033c4ef80490192062a017c0070a4a074c28c84af096a137c27084e309aa00cc07d80d5004e0004066802f15862d445a38ae905260b040548105154604dc48482a70ce62d3c5ac804b0c8a01d40b340c98126369205ac10f075a08ec1828160800f030401980d5004e1b9c3778051016a02cc068936b000d00ce01386ef0066032402880b303a2270c16440c98066035401386e7016b01448278ab3161240bc15f4033804e1b9c0008033016a03fc03882611ef6068c127916f008e074c0db80c881ff0144827807104c203347ea82830546431c97d40b581aa009c37386ef00a22c1c5848091016a0b22019c6f1076a00cc00086ef0dce1bc401380d5025645bc4ef8239196e32cc13d833104a22fac07f8ca682630144013403380021bbc37386f1004e0354095813113be08e48b782991c56389c019827b06620944611825f1c0904c637883b4825704ac1da829900a2413c541838c825703b4028904f197a32b41828c8e824f413c0a7833122de0d4c0e9823904a2014c0dd936b004a047c1828c9f1926327412f8be8823f050468c40ed99ae2b140c7860919220c140488cc681ab1bbc3788027053603b4302821101aa074c05d8c3f0731035637786f1004e03b4302829b01aa037456080b481ab1bbc06a811e81db0a4409387cd052e03740e8816901d9049e14b821103a205a40ed411f816a2b8c1818ace81db07440908af7060e2e6206acacd06062b8203bc2a10469010e049804305a9011602280771f0e0c046f14077860e0c0c6e240459dba36a41828eaa804f009c37886ef1cd62cac5948dfb060e364c05a8960804f1bc437386ef000245bc06a82391cce39ac5958b291cbe072c724826104ce09446168e0b004e011401680fb236e0fec11b402d80aa0ec4016815100ed009e6168cb901da009a088d02f26d6015c2ad850681ff00b412f4027876203fc013868f06e21c3a07cc02d076201543a1822881db38b465c81091859035610c8561042e277c1a9859b0de21bbc4728c711cd5032e7de8dd9060a3e0a014cc391d9a39dc0148da8813b31d460b830518ad005e37886e70dee0ccc35e800100620a8417782a3054a0a9c04e80cb088e0d4c93680d5042625dc00b89bc81d74b9c4de40d581aa107c0758ed31d96191c76a40eb81d6193c3258eda81d73b343228ece81ab3af475f8ec31ac610a47d680a7133d032e35e86e700621bdc19982a10546027417786f10d9a000409581330262032c197904f01ba13c456f8aa525d1032e19986c309c613a418a80b506a60b22056c0eb0222091476b8da7060a3aa204ec4ed09be13941978091a05e0352045c50502ee0b62043c10306ae1f02000c001006100460fb815f0115001e16481d10731000637780871fd2073c0e880010ab21b2c008800704de066c879819e8023021c7f4800103a2076c0488615052e1ffc3fd81d1002102460438fe903a200043788ba9073600460908011012216f2043c001010e08ac1e080690a26053c3c582990de208f2043c6f10dde02b404380010ab202740a2814302c6076a056c047010619bc55a8206810f0004043809d015a1b041a481b5016b071c10a40ad813a19bc0e386670dde1b9c14f93b6813b19bc0238ab4810f000437781450dce010681780ac803b07e4065828f05363cd2008c14302423d42003c66f04de0bba000c047000219bc37f86bb0d961b9c06e80070c3240bc9b084e901a9001e00080470cde00c437f86cb0d92082c378800704e20b9c008818d20e20652008c04703fe1f92003c001008e19bc1e086ff0d961bbc0038561277e0042003c6f1000219bc02386ff00621b9c1e08071000e1b2c377801186b6011c000866f0dfe1bc401883c10d96081a003c00701ba1bbc0068147277e07440e381cd0ad215bc20485f10c66004400e925d0a0e012c101822709220fe200ed33902ca0f2c1dd813680231fac073400781ba1b2c364800d003a0e840fb907108123f940bd824c8003004402080010d761b2410586f1008e00c437b84c30ede166498190232092095481d818d001617642f5808705fe15bc00382e10f920b1a003c00b05fe15bc3b780472046063404380070e1603740a4809d027207d411782810941027607683a303620c8c106811f16f202745e640018de2011c37f80310cda196c261835905c2011400040418022082c37880470d961bfc018865b0456099408183570c6900460088c3f01750046018801101f21bc4105904f205e))) (q (q (ReplayFast.packedGroup 6 0x30401f8031004f4984013402d800234aa014c2672601009e004800103063dc41f38d12803305541a5828b0589005e1c982e302120c62004c00900610036000800d0e09002600c8017054a0a8c00086f30dd60a8420682a70012498401382bb0389009e01381cd002e1034004926100321bac1518001205e0a9401486f3005a0b9c13a80bd03121862016c017081a002493080190dd60a8c000902f054a00a49fc83af1782084c0754027802e1034004926100321bac151902f054a0a8437993f9005a0ca40008be5075e0c1c58240178002009c37a8777012a0004013851d0dea148c0908019054a45bc1a982630782098400b402780320a94153902f008e1ba4017821f204a009c12782e704c2000c151884100fa00a419281031f1900be3748019054a40bc000802f054607440e781c9054200b404040298a7e06dc014402f8002100400c802b00020a8c81782a5054200b437480f30a5900b627184e101ba0cbc53e8103016e2bf41808ba28033000400c86f300d200b407e4019805a0004817802f27f21034375800924c20064019831d0a5900ce06e87ff078a0a540ed4019805a40bc01793f9081a02e40049261006e073400c86eb00660a7c13b852c806f1bac02b90830ea6073413b4033839a0b041cf8096805f000437a86e1017200243bb802d005e41242cc916f0002060c6898f711eaa35dc7b58f610662246c629402f8002050c0a287f5060a07bc6d5402d800202cc370802d0e9a1bd2016c1d1039e1d340348b7f039e01a40be4029861e07a2013d02f22de013421280b326d5005e7d18f951f4e35e4695891b18bd00460008d1d19b20c04651400f80160004086400d862201ba005c0110016005c37486f30a0a003c0bd833505b20034018841301ba020c10780908023002c00b800f001a1a0c209818d00e204b42cd400f801a101c00b400d802e002c8128031001e005c00886c50016003400086f30d2e1a4401481970146009a014c0170de6002c0078071076a005c0e8815a804f01c400082d703f9003e00b869700160864282801700220cd40078001036600ac0ae400f801a0d5c015800e8023009c282800d037e0004008810306ae3e42008c0270022003428281f702f20b0c1d080010d4e02bc88681af205a05ec195807f06d2000c07082b5017e04ec290851b0119009e01380030a0a000400b800b0052085c04582d90d7e02240bd810306ae0bd2014c0010f3a00c40e881cd002e1bcc1da40278016000403882d71ea9008e00082cb02e61d1c183824b1835008673d83071e05007610b80012536277c06240178016000441f8031002e040c1ab801d25360d4c10b80df13be0644793401d800220fc1ab810303ca05340ea4017800200340f58062801714140008337002e002c36990e3035209ac382400b803a063400b8505066e40dc1ab800a803b0cdc2828017206e0004023809301320074273853d240a12a40d88bce803b00041c28017066e141481b801d04e24434010401d800200c41c280172426003404782c30132019c19b83650de61ba4348801d0e3e4d749d2817100460a343f38105016100862038086803b141417d82ff0b821a9c1f98174802f0cdc28281cd03a2008400e818d20c647a41028016803b00840068337039a02140ac81c70002019c282801d0daa06ac0e8800d06ca1bcc1428082803b024c0008067066e003402386a30d4e0bf4018837f04a60e14027801d022d00860068337039a02140e3800100ce1414010827100b21b4c00ec697003900860068337039a021400080670a0a418c1ec90e306da0d941fb8184803b139c270800d07860db46344017801a008400b400b866e002a00bc1030fae0222005d159020600047c8400780b6039c480823120f1000601886f10dde0004003800b002e07340e780d30f8e02d4811806b061a45bc1988113003a009c01682931e1604647878c41048a00a2016ccdd02da342c6838bf300530154061915e804f0a6408a401da2de007408582431a7e34cc5ff8ce5006e097a00ec0e31a19005e00381cd0016001c37886e70dde000400b916f209e13248178353039e070c212823903ae0cc4128801d0a5a009c09e80cb01de02741c88b69021200b2013c1d7066245bc013829900a6047c1828abc804f0d741af827f04b22d9200ec39b078a0e1c14c8403067a29fa00bc00b000e1bc437386ef205e073c0e18201028614b40b580dd0ffd002e0018017205e001c0e181cd0dce011c0058f7b019a0d4c29682e70a7e13a44a086668017001c0e186e7002e40bc02b81cd00161bbc000829f0ab2024430c90970ccd005e00381cf00161bc4000806a8017005c0058007008e000c17381ff066e1bfa00bc00703d6000c00381ed039a002c16880470dfe0ccc263801702ae296402393770ece423c07b8047152607045124017802e007452d8bbf152900760b78a5312a23f6c3d5908f0382286a00bc0e9120d002e0038071025a04a409980fb05a21bc4377800103ee07340f6833906821bdc00b801d0202009c8b790290432002c2b0857d05fe03bc04e80cb01b202ac0f98ddb1f0a0c147e240279da601141898028803b0d04263802700e6035c00e4027804e185c53f817f1fb61ecc3b683631485009e0238a99083e029c1b3874f1319007605281fb01b60074182864f1cfe) (ReplayFast.packedGroup 5 0x41c001823904ae09bc1658581002600341048019034e00741fd8415046e069200ec001001203c407a8659000e011c02e92670b3a0bec0d283df061a077407c40198cb204cc8519388801b0734000800901ea000c12b801304de0b2c11c801101e20b4c37581c3080a0aec023862d001a054c0d3866b0266129c93384390b960712009c001003236b2006c0010012101407882bb07f6428c20a81a7034a00e41a640038002002420280f10576070c30181cd05a61bac07a800700e201040fb82a9023a00341898315062e0d040ea80eb0046000c16786cf0b5e077a007c6890012003c0098261002f216400e400f801200040e7800e802700a4115916f0d12001c00480010026009c8118859022600941868239005600b401780330b1a005c798828b1ed500ce0038009000231241458c52802f0ec407c8229002e1d143b98374805f00240008eeb05163bca016c00900023cac1458f60805730146518d391a8633ac072806480530744024804b004d00860368fcc8037073c0de401980020082009c00900020062008c007000230f460d830718f1003e941807a800f0004003800f039e393a007c02f000e00b2005c00900023cec7e6828d1ee9001e00780070246049485080310012000470f801b1c01001e00781cf0002002c008800716662cdc01d8029062e004c1a086c70135004e009800e80530044203800680370a247194007801e073c00090a1000e2862005c00f039e004485080070002002c0a58a188017002c00d833b0326068400781cf214200ec00380011c0228645998b3706260c5c02d8e0f09e2027c1d283c9072e0f1c73492dd1cca357409785848037003c0e78013a1420024000826d1c3e38cc70082890061004600781cf0002001c00790a10379003e003802f000200dc008803f260600a41a885610696003c0098340801f003c12e80a0802700bc000801a802300bc00380011946002466c83071a9e0fb40178007002200046518cd9060e353c01a80370026006e0ce8cbe8027004c0008cd90672256418683131a8633ac00d85ab0bfe460a009c009000201e2003c199000e074401b8340800f0744017803300560664000803706721a9c003936319b24c0c18f8013030d001e3538199063600f418a925d09ee001a01bc009000209b41338078806700040e88ae6805f00bc018401f8012000400f402f800200bc00480c101e203d4021803700e209b437980330e0a0a3c0e68e00808700dc01780c10012000401880f504e201c2020c33900160cea01bc02f01820024000803101ea04b400a403380120004746805f03c6051c79182c10b3e07c4063402f9ef6)) (q (ReplayFast.packedGroup 3 0x1c00580090002001400180070016000400f81cf1cdd002e004800b118e09842d180168017002c004800100d23dd479d828b1a9d002e000904b042e4a0c010800a800b1bcc0024007806200240008f2300063eac3798fa700c20a448258eba800700040018031001a003c36e80071eaa0a2c1468630800f000436e800707820024000806b1f4e01b410b400780021b741e0916f0d12001c94d824f18be3be46e88f9526a23e8c18284ef1efa1dc481190510235003e001800103c1003600480011e45000e01886890002003c00181d10035000e0008689001e0aec004804701ea00540788405039a070c37582d30022) (ReplayFast.packedGroup 0 0x310006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26121 : (runProg 6 (evenMask 217) (s26121,get4 s26121 0) p26121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h29 h44 h63 h64 h78 h87 h90 h94 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s26121 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4040,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5484 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1959,Z6728,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z173,Z4592,Z173,Z173⟩,⟨Z1042,Z5828,Z1042,Z1042⟩,⟨Z2080,Z6887,Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R Z7413 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z357,(R Z4862 u96 96),Z357,Z357⟩,⟨(R u26 Z1315 26),Z6218,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2276 107),(R Z6970 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3317,(R Z7563 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u107 Z556 107),(R Z5219 u86 86),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1774,Z6442,Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z7173 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3675,(R Z7711 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z5694,Z936,Z936⟩,⟨(R Z1991 u110 110),(R Z6766 u16 16),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u126 Z2768 126),(R Z7332 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z191,(R (R Z4672 u63 63) u127 127),Z191,Z191⟩,⟨(R u87 Z1175 87),(R Z5968 u16 16),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2096,Z6913,Z2096,Z2096⟩,⟨(R u43 Z3009 43),(R Z7433 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z389,Z4894,Z389,Z389⟩,⟨Z1398,(R Z6264 u16 16),Z1398,Z1398⟩,⟨(R u109 Z2322 109),(R Z6995 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3390,(R Z7593 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z611,(R (R Z5297 u63 63) u127 127),Z611,Z611⟩,⟨(R u107 Z1830 107),(R Z6496 u28 28),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2556 113),(R Z7192 u28 28),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3733,(R Z7761 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4322 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z995,(R Z5765 u96 96),Z995,Z995⟩,⟨Z2043,Z6806,Z2043,Z2043⟩,⟨(R Z2834 u127 127),(R (R Z7354 u16 16) u28 28),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z247,(R Z4736 u86 86),Z247,Z247⟩,⟨(R u87 Z1191 87),(R Z6040 u16 16),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2179 u44 44),Z6932,(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨Z3089,Z7464,Z3089,Z3089⟩⟩,⟨⟨Z406,(R Z4963 u86 86),Z406,Z406⟩,⟨(R (R Z1465 u90 90) u96 96),Z6304,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨Z2435,Z7029,Z2435,Z2435⟩,⟨Z3488,Z7638,Z3488,Z3488⟩⟩,⟨⟨(R u78 Z699 78),Z5384,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1866,(R Z6628 u64 64),Z1866,Z1866⟩,⟨Z2628,(R Z7238 u28 28),Z2628,Z2628⟩,⟨Z3800,(R Z7836 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4556 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,Z5790,Z1026,Z1026⟩,⟨Z2060,(R Z6862 u64 64),Z2060,Z2060⟩,⟨Z2876,(R (R Z7382 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u87 Z329 87),Z4793,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1219,Z6094,Z1219,Z1219⟩,⟨(R u107 Z2233 107),(R Z6949 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7487 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u78 Z498 78),Z5042,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z6348 u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7072 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,(R Z7672 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z772,(R (R Z5416 u63 63) u127 127),Z772,Z772⟩,⟨Z1887,(R Z6708 u64 64),Z1887,Z1887⟩,⟨Z2667,(R Z7286 u64 64),Z2667,Z2667⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4074,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5498 u63 63) u86 86) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1966,Z6736,Z1966,Z1966⟩,⟨(R u113 Z2718 113),(R (R Z7310 u16 16) u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z177,(R (R Z4618 u63 63) u127 127),Z177,Z177⟩,⟨Z1096,(R (R Z5842 u63 63) u127 127),Z1096,Z1096⟩,⟨Z2084,Z6898,Z2084,Z2084⟩,⟨Z2946,Z7419,Z2946,Z2946⟩⟩,⟨⟨Z365,Z4868,Z365,Z365⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R Z6236 u16 16),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨(R u45 Z2299 45),Z6976,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,Z7570,Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z5269 u96 96),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z1779,(R Z6454 u28 28),Z1779,Z1779⟩,⟨(R u49 Z2528 49),(R Z7177 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3684,(R Z7729 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4244,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z960,(R (R Z5706 u63 63) u127 127),Z960,Z960⟩,⟨Z2006,(R Z6773 u16 16),Z2006,Z2006⟩,⟨(R u126 Z2777 126),(R Z7337 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4690 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1179 87),Z5978,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2100,(R Z6919 u16 16),Z2100,Z2100⟩,⟨(R u107 Z3041 107),Z7439,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z393,Z4921,Z393,Z393⟩,⟨Z1409,(R Z6278 u16 16),Z1409,Z1409⟩,⟨(R u109 Z2326 109),(R Z6999 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3399,Z7614,Z3399,Z3399⟩⟩,⟨⟨Z615,(R (R Z5309 u63 63) u127 127),Z615,Z615⟩,⟨Z1841,Z6520,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z7198,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3759,(R (R Z7767 u28 28) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4350 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5770 u96 96),Z1002,Z1002⟩,⟨Z2048,(R Z6817 u64 64),Z2048,Z2048⟩,⟨Z2844,(R (R Z7358 u16 16) u28 28),Z2844,Z2844⟩⟩,⟨⟨Z270,Z4748,Z270,Z270⟩,⟨(R u87 Z1196 87),Z6052,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2206 u110 110),(R Z6936 u28 28),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3095,(R Z7473 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z446 65),(R Z5013 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z6312 u28 28),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7033 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3505,(R Z7644 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z5390,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1873,(R Z6650 u64 64),Z1873,Z1873⟩,⟨Z2647,(R Z7249 u28 28),Z2647,Z2647⟩,⟨Z3818,(R Z7845 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z141,(R Z4564 u96 96),Z141,Z141⟩,⟨Z1030,Z5797,Z1030,Z1030⟩,⟨Z2064,Z6869,Z2064,Z2064⟩,⟨Z2881,(R (R Z7391 u16 16) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u87 Z334 87),(R Z4801 u86 86),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1234 87),Z6110,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2237 107),Z6957,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z7497,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩,⟨⟨Z512,(R (R Z5053 u63 63) u127 127),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6388,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z7095,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3617,Z7680,Z3617,Z3617⟩⟩,⟨⟨Z776,(R Z5449 u86 86),Z776,Z776⟩,⟨(R u45 Z1892 45),Z6714,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2673,(R Z7293 u16 16),Z2673,Z2673⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z883,(R (R (R Z5507 u63 63) u86 86) u127 127),Z883,Z883⟩,⟨Z1972,Z6749,Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R Z7320 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z182,Z4628,Z182,Z182⟩,⟨Z1102,Z5853,Z1102,Z1102⟩,⟨Z2088,Z6902,Z2088,Z2088⟩,⟨(R u126 Z2973 126),(R Z7424 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4875 u63 63) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1387,(R Z6244 u16 16),Z1387,Z1387⟩,⟨(R u45 Z2309 45),Z6980,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3357,Z7574,Z3357,Z3357⟩⟩,⟨⟨Z597,Z5278,Z597,Z597⟩,⟨(R u43 Z1789 43),Z6474,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2532 49),(R Z7183 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3707,(R (R Z7747 u28 28) u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4274 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5756 u96 96),Z971,Z971⟩,⟨Z2020,Z6780,Z2020,Z2020⟩,⟨(R Z2810 u23 23),(R Z7341 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z225 65),Z4700,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1183 87),Z6006,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6924 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z7447 u28 28),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z398,Z4946,Z398,Z398⟩,⟨Z1447,(R (R Z6289 u16 16) u64 64),Z1447,Z1447⟩,⟨(R u45 Z2331 45),Z7016,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3436,(R Z7626 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5362 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1853,(R Z6548 u28 28),Z1853,Z1853⟩,⟨(R u113 Z2603 113),Z7223,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3763,Z7806,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,(R Z4476 u96 96),Z88,Z88⟩,⟨Z1017,(R Z5775 u96 96),Z1017,Z1017⟩,⟨Z2052,Z6826,Z2052,Z2052⟩,⟨Z2853,(R Z7371 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z284 78),(R Z4774 u96 96),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1201,(R Z6062 u28 28),Z1201,Z1201⟩,⟨(R u43 Z2224 43),Z6941,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3099,(R Z7478 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u26 Z462 26),(R (R (R Z5020 u63 63) u96 96) u127 127),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨Z1578,Z6330,Z1578,Z1578⟩,⟨(R Z2483 u110 110),(R Z7037 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3528,(R Z7649 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z5397,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1879,Z6674,Z1879,Z1879⟩,⟨Z2652,(R (R Z7256 u28 28) u64 64),Z2652,Z2652⟩,Z3829⟩⟩,⟨⟨⟨Z160,(R Z4572 u96 96),Z160,Z160⟩,⟨Z1034,Z5807,Z1034,Z1034⟩,⟨Z2068,(R Z6873 u64 64),Z2068,Z2068⟩,⟨Z2885,Z7398,Z2885,Z2885⟩⟩,⟨⟨Z341,(R Z4808 u86 86),Z341,Z341⟩,⟨Z1254,Z6176,Z1254,Z1254⟩,⟨(R u107 Z2241 107),(R Z6961 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7508,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z5200,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1742,Z6406,Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z7111,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3632,(R Z7684 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z808,(R Z5474 u86 86),Z808,Z808⟩,⟨(R u109 Z1925 109),Z6718,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R (R Z7297 u16 16) u28 28),Z2677,Z2677⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4118 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z5668 u96 96),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1979,Z6762,Z1979,Z1979⟩,⟨(R Z2755 u62 62),(R Z7327 u16 16),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z187,(R (R Z4646 u63 63) u127 127),Z187,Z187⟩,⟨Z1111,(R (R Z5865 u63 63) u127 127),Z1111,Z1111⟩,⟨Z2092,(R Z6907 u28 28),Z2092,Z2092⟩,⟨(R u126 Z2984 126),Z7429,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z385,(R (R Z4882 u63 63) u127 127),Z385,Z385⟩,⟨Z1391,(R Z6252 u16 16),Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z6987,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3375,Z7584,Z3375,Z3375⟩⟩,⟨⟨Z605,Z5287,Z605,Z605⟩,⟨(R u107 Z1818 107),Z6488,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2552 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3715,(R Z7755 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4298,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z989,(R Z5761 u96 96),Z989,Z989⟩,⟨Z2026,Z6789,Z2026,Z2026⟩,⟨Z2819,(R Z7348 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4720 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1187 87),(R Z6028 u64 64),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2175,(R Z6928 u16 16),Z2175,Z2175⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z7451 u28 28),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z402,(R Z4957 u86 86),Z402,Z402⟩,⟨(R (R Z1460 u90 90) u96 96),Z6296,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7021 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3463,(R Z7631 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5377 u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1861 u44 44),(R Z6562 u28 28),(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u113 Z2614 113),Z7233,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3773,(R Z7822 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4498,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R (R (R Z5782 u63 63) u96 96) u127 127),Z1021,Z1021⟩,⟨Z2056,Z6837,Z2056,Z2056⟩,⟨Z2870,(R Z7375 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z300,(R (R Z4783 u63 63) u127 127),Z300,Z300⟩,⟨Z1215,Z6074,Z1215,Z1215⟩,⟨(R u107 Z2228 107),(R Z6945 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3103,(R Z7482 u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z486 78),Z5030,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6338,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2495 49),(R Z7063 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3574,(R Z7666 u64 64),Z3574,Z3574⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5407 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1883,Z6694,Z1883,Z1883⟩,⟨Z2663,Z7274,Z2663,Z2663⟩,Z3859⟩⟩,⟨⟨⟨Z165,(R (R (R Z4585 u63 63) u96 96) u127 127),Z165,Z165⟩,⟨Z1038,Z5819,Z1038,Z1038⟩,⟨Z2076,(R Z6883 u64 64),Z2076,Z2076⟩,⟨Z2889,Z7409,Z2889,Z2889⟩⟩,⟨⟨Z348,(R (R Z4848 u63 63) u127 127),Z348,Z348⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z6194 u28 28),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2272 107),Z6966,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3302 126),(R (R Z7530 u28 28) u64 64),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z5210 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1768,Z6428,Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3641,(R Z7693 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u78 Z816 78),(R Z5478 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1939,Z6724,Z1939,Z1939⟩,⟨Z2681,(R Z7302 u16 16),Z2681,Z2681⟩,(R Z4012 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4046 u63 63) u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5487 u63 63) u86 86) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1962,Z6729,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z7307 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z174,Z4596,Z174,Z174⟩,⟨(R Z1065 u23 23),(R (R Z5831 u63 63) u127 127),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2081,Z6889,Z2081,Z2081⟩,⟨(R u113 Z2928 113),Z7415,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z359,(R Z4863 u96 96),Z359,Z359⟩,⟨(R u26 Z1316 26),(R Z6230 u64 64),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2277 107),Z6971,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3318,(R Z7566 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5221 u63 63) u86 86) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1775,(R Z6446 u64 64),Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z7174 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3679,Z7714,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4229,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z957 u23 23),(R (R Z5697 u63 63) u127 127),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1993 u110 110),(R Z6767 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨(R u126 Z2771 126),(R (R Z7333 u16 16) u28 28),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z192,Z4676,Z192,Z192⟩,⟨(R u87 Z1176 87),Z5970,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2097,(R Z6916 u64 64),Z2097,Z2097⟩,⟨(R u107 Z3028 107),(R Z7434 u28 28),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z390,(R (R Z4897 u63 63) u127 127),Z390,Z390⟩,⟨Z1399,(R Z6266 u16 16),Z1399,Z1399⟩,⟨(R u109 Z2323 109),(R Z6996 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,(R (R Z7596 u28 28) u64 64),Z3392,Z3392⟩⟩,⟨⟨Z612,(R (R Z5302 u63 63) u127 127),Z612,Z612⟩,⟨Z1833,Z6502,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z7194,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3735,(R (R Z7762 u28 28) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4324 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z996,(R (R (R Z5767 u63 63) u96 96) u127 127),Z996,Z996⟩,⟨Z2044,(R Z6808 u28 28),Z2044,Z2044⟩,⟨Z2840,(R (R Z7355 u16 16) u28 28),Z2840,Z2840⟩⟩,⟨⟨Z251,(R Z4741 u96 96),Z251,Z251⟩,⟨(R u87 Z1193 87),Z6042,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2202 u110 110),Z6933,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3091,Z7465,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4965 u63 63) u86 86) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1477 29),Z6306,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7030 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z5385,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1867,Z6630,Z1867,Z1867⟩,⟨Z2640,Z7240,Z2640,Z2640⟩,⟨Z3810,Z7837,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4558 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1027,Z5791,Z1027,Z1027⟩,⟨Z2061,Z6863,Z2061,Z2061⟩,⟨Z2877,(R Z7383 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z331,Z4795,Z331,Z331⟩,⟨Z1220,Z6096,Z1220,Z1220⟩,⟨(R u107 Z2234 107),Z6954,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3185 126),(R Z7488 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z500,(R (R Z5046 u63 63) u127 127),Z500,Z500⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z6350,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),Z7074,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3614,Z7674,Z3614,Z3614⟩⟩,⟨⟨Z773,(R Z5445 u86 86),Z773,Z773⟩,⟨Z1888,(R Z6710 u64 64),Z1888,Z1888⟩,⟨Z2670,Z7288,Z2670,Z2670⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5502 u63 63) u86 86) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1967,Z6742,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z7316 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z178,(R (R Z4620 u63 63) u127 127),Z178,Z178⟩,⟨Z1098,Z5843,Z1098,Z1098⟩,⟨Z2085,Z6899,Z2085,Z2085⟩,⟨(R u26 Z2950 26),Z7421,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z366,Z4870,Z366,Z366⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R Z6238 u16 16),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨(R u45 Z2300 45),Z6977,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3339,Z7571,Z3339,Z3339⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5271 u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1780,(R Z6456 u28 28),Z1780,Z1780⟩,⟨(R u49 Z2529 49),(R (R Z7178 u16 16) u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3688,(R Z7732 u64 64),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4250 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z962 u23 23),(R Z5753 u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z2008,(R Z6774 u16 16),Z2008,Z2008⟩,⟨(R Z2783 u86 86),(R Z7338 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4692 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1180 87),Z5982,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2101,(R Z6920 u16 16),Z2101,Z2101⟩,⟨(R u107 Z3045 107),Z7440,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z395,(R Z4927 u96 96),Z395,Z395⟩,⟨Z1410,(R Z6280 u16 16),Z1410,Z1410⟩,⟨(R u109 Z2327 109),(R (R Z7000 u28 28) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3432,(R Z7617 u64 64),Z3432,Z3432⟩⟩,⟨⟨Z616,(R (R Z5311 u63 63) u127 127),Z616,Z616⟩,⟨Z1847,(R Z6530 u64 64),Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z7201 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3760,(R (R Z7768 u28 28) u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4366 u63 63) u86 86) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,(R Z5771 u96 96),Z1005,Z1005⟩,⟨Z2049,Z6818,Z2049,Z2049⟩,⟨Z2846,(R (R Z7359 u16 16) u28 28),Z2846,Z2846⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4750 u63 63) u127 127),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1197 87),Z6054,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2216 43),Z6938,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3096,Z7474,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z449 65),(R Z5014 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,Z6318,Z1572,Z1572⟩,⟨Z2480,Z7034,Z2480,Z2480⟩,⟨Z3506,(R Z7646 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z708 78),Z5391,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1875,Z6658,Z1875,Z1875⟩,⟨Z2648,(R Z7251 u28 28),Z2648,Z2648⟩,⟨Z3820,(R Z7848 u64 64),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z146,(R Z4566 u96 96),Z146,Z146⟩,⟨Z1031,Z5798,Z1031,Z1031⟩,⟨Z2065,Z6870,Z2065,Z2065⟩,⟨Z2882,(R Z7393 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z335,(R Z4804 u86 86),Z335,Z335⟩,⟨(R u87 Z1237 87),(R Z6170 u16 16),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u107 Z2238 107),(R Z6958 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z7500 u64 64),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z5055 u63 63) u127 127),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6398 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7097 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,(R Z7681 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u78 Z804 78),(R (R (R Z5453 u63 63) u86 86) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u45 Z1904 45),(R Z6715 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2674,(R Z7294 u16 16),Z2674,Z2674⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4108,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z894 26),(R Z5664 u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1973,Z6753,Z1973,Z1973⟩,⟨Z2731,(R Z7321 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z184,Z4632,Z184,Z184⟩,⟨Z1105,(R (R Z5856 u63 63) u127 127),Z1105,Z1105⟩,⟨Z2089,Z6903,Z2089,Z2089⟩,⟨Z2975,Z7426,Z2975,Z2975⟩⟩,⟨⟨(R Z379 u16 16),Z4876,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1388,(R Z6246 u16 16),Z1388,Z1388⟩,⟨(R u45 Z2310 45),(R Z6981 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3359,Z7575,Z3359,Z3359⟩⟩,⟨⟨Z599,Z5280,Z599,Z599⟩,⟨(R u43 Z1801 43),Z6476,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2549 113),(R Z7184 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,(R Z7750 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4276 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z979 87),(R Z5757 u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2021,Z6782,Z2021,Z2021⟩,⟨(R (R Z2811 u23 23) u63 63),(R (R Z7342 u16 16) u64 64),(R (R Z2811 u23 23) u63 63),(R (R Z2811 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4706 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),Z6008,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6925 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7448 u28 28),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z399,Z4947,Z399,Z399⟩,⟨Z1448,(R (R Z6290 u16 16) u64 64),Z1448,Z1448⟩,⟨(R u45 Z2334 45),Z7018,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3437,Z7627,Z3437,Z3437⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5373 u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1856,(R Z6550 u28 28),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z7226 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3764,(R Z7816 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4478,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R (R (R Z5778 u63 63) u96 96) u127 127),Z1018,Z1018⟩,⟨Z2053,(R Z6828 u64 64),Z2053,Z2053⟩,⟨(R Z2864 u64 64),(R Z7372 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z288 78),Z4777,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1212,(R Z6064 u28 28),Z1212,Z1212⟩,⟨(R (R u43 Z2225 43) u44 44),Z6942,(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨Z3100,Z7479,Z3100,Z3100⟩⟩,⟨⟨Z463,Z5021,Z463,Z463⟩,⟨(R u29 Z1584 29),Z6332,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R Z2484 u110 110),(R Z7052 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3564,(R Z7650 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z5399,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨Z1880,Z6676,Z1880,Z1880⟩,⟨Z2659,Z7266,Z2659,Z2659⟩,Z3830⟩⟩,⟨⟨⟨Z161,(R Z4574 u96 96),Z161,Z161⟩,⟨Z1035,(R (R Z5813 u63 63) u127 127),Z1035,Z1035⟩,⟨Z2069,Z6878,Z2069,Z2069⟩,⟨Z2886,Z7400,Z2886,Z2886⟩⟩,⟨⟨(R u87 Z343 87),(R Z4809 u86 86),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 (R u26 Z1255 26) 29),Z6182,(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u107 Z2269 107),Z6963,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7511 u64 64),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z5201,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,(R Z6410 u28 28),Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z7112,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3633,(R Z7686 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z810,(R Z5475 u86 86),Z810,Z810⟩,⟨(R u109 Z1930 109),Z6719,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,(R Z7299 u16 16),Z2678,Z2678⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4120 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z932 u86 86),(R (R (R Z5671 u63 63) u96 96) u127 127),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1982,(R Z6763 u64 64),Z1982,Z1982⟩,⟨(R Z2756 u62 62),(R Z7328 u16 16),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z188,(R (R Z4648 u63 63) u127 127),Z188,Z188⟩,⟨Z1114,(R (R Z5867 u63 63) u127 127),Z1114,Z1114⟩,⟨Z2093,Z6909,Z2093,Z2093⟩,⟨(R u126 Z2989 126),Z7430,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z386,Z4884,Z386,Z386⟩,⟨Z1393,(R (R Z6254 u16 16) u28 28),Z1393,Z1393⟩,⟨(R u109 Z2319 109),Z6988,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3384,(R Z7587 u64 64),Z3384,Z3384⟩⟩,⟨⟨Z607,(R (R Z5291 u63 63) u127 127),Z607,Z607⟩,⟨(R u107 Z1819 107),(R Z6490 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2553 113),Z7188,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3716,(R Z7757 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4300,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z990,(R Z5762 u96 96),Z990,Z990⟩,⟨Z2028,Z6791,Z2028,Z2028⟩,⟨(R u87 Z2820 87),(R Z7349 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4726 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1188 87),Z6034,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2176 u44 44),(R Z6929 u16 16),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨Z3083,(R (R Z7452 u28 28) u64 64),Z3083,Z3083⟩⟩,⟨⟨Z403,(R Z4958 u86 86),Z403,Z403⟩,⟨(R (R Z1461 u90 90) u96 96),Z6298,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7022,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3464,(R Z7632 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z5378 u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R Z1862 u44 44),(R Z6564 u28 28),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2616 113),Z7234,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3793,Z7827,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4510 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,(R (R (R Z5785 u63 63) u96 96) u127 127),Z1022,Z1022⟩,⟨Z2057,(R Z6842 u28 28),Z2057,Z2057⟩,⟨Z2871,(R (R Z7376 u16 16) u64 64),Z2871,Z2871⟩⟩,⟨⟨Z309,(R Z4789 u96 96),Z309,Z309⟩,⟨Z1216,Z6078,Z1216,Z1216⟩,⟨(R u107 Z2229 107),Z6946,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3104,Z7483,Z3104,Z3104⟩⟩,⟨⟨Z489,Z5031,Z489,Z489⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6342,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7064 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3578,Z7667,Z3578,Z3578⟩⟩,⟨⟨(R Z748 u16 16),Z5408,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1884,Z6696,Z1884,Z1884⟩,⟨Z2664,Z7279,Z2664,Z2664⟩,Z3860⟩⟩,⟨⟨⟨Z166,(R (R (R Z4586 u63 63) u96 96) u127 127),Z166,Z166⟩,⟨Z1039,(R (R Z5822 u63 63) u127 127),Z1039,Z1039⟩,⟨Z2077,Z6884,Z2077,Z2077⟩,⟨Z2891,(R Z7410 u64 64),Z2891,Z2891⟩⟩,⟨⟨Z353,(R Z4859 u96 96),Z353,Z353⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z6196 u28 28),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),Z6967,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3304 126),Z7548,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z5213 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1770,Z6430,Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z7154,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3654,(R Z7695 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u78 Z818 78),(R (R (R Z5480 u63 63) u86 86) u127 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1943,Z6725,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z7303 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4048 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5489 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1964,(R Z6730 u64 64),Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z7308 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z175,Z4604,Z175,Z175⟩,⟨(R u87 Z1084 87),(R (R Z5834 u63 63) u127 127),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2082,Z6894,Z2082,Z2082⟩,⟨(R u113 Z2934 113),Z7417,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z360,(R Z4864 u96 96),Z360,Z360⟩,⟨(R u26 Z1317 26),(R Z6232 u64 64),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2278 107),(R Z6972 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5257 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1777,(R Z6448 u64 64),Z1777,Z1777⟩,⟨(R u49 Z2526 49),(R Z7175 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3680,Z7719,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,Z4236,Z35,Z35⟩,⟨(R Z958 u23 23),(R (R Z5701 u63 63) u127 127),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1994 u110 110),(R (R Z6769 u16 16) u28 28),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨Z2772,(R Z7335 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z193,Z4680,Z193,Z193⟩,⟨(R u87 Z1177 87),Z5972,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2098,(R Z6917 u16 16),Z2098,Z2098⟩,⟨(R u107 Z3033 107),Z7436,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z391,(R (R Z4900 u63 63) u127 127),Z391,Z391⟩,⟨Z1407,(R Z6270 u16 16),Z1407,Z1407⟩,⟨(R u109 Z2324 109),(R Z6997 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,Z7608,Z3395,Z3395⟩⟩,⟨⟨Z613,(R (R Z5306 u63 63) u127 127),Z613,Z613⟩,⟨Z1837,Z6506,Z1837,Z1837⟩,⟨(R u113 Z2558 113),Z7195,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3756,(R Z7764 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4337 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z999,(R Z5768 u96 96),Z999,Z999⟩,⟨Z2046,Z6812,Z2046,Z2046⟩,⟨Z2841,(R (R Z7356 u16 16) u28 28),Z2841,Z2841⟩⟩,⟨⟨Z263,Z4743,Z263,Z263⟩,⟨(R u87 Z1194 87),Z6044,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2203 u110 110),Z6934,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3093,Z7466,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5001 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 Z1487 29) u30 30),Z6308,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7031,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3500,Z7641,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z702 78),Z5386,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1869,Z6638,Z1869,Z1869⟩,⟨Z2645,Z7244,Z2645,Z2645⟩,⟨Z3811,Z7838,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4560 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,Z5792,Z1028,Z1028⟩,⟨Z2062,Z6865,Z2062,Z2062⟩,⟨Z2879,(R (R Z7387 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u87 Z332 87),Z4796,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1221,(R Z6098 u64 64),Z1221,Z1221⟩,⟨(R u107 Z2235 107),Z6955,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3186 126),Z7489,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u78 Z503 78),Z5047,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1678,Z6356,Z1678,Z1678⟩,⟨(R u113 Z2510 113),Z7078,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3615,(R Z7677 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z774,(R Z5446 u86 86),Z774,Z774⟩,⟨Z1889,(R Z6712 u64 64),Z1889,Z1889⟩,⟨Z2671,(R Z7289 u64 64),Z2671,Z2671⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5503 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1969,Z6744,Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z7318 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z179,Z4624,Z179,Z179⟩,⟨Z1099,(R (R Z5849 u63 63) u127 127),Z1099,Z1099⟩,⟨Z2086,(R Z6900 u64 64),Z2086,Z2086⟩,⟨(R u26 Z2956 26),(R Z7422 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z372,Z4871,Z372,Z372⟩,⟨Z1360,(R Z6240 u16 16),Z1360,Z1360⟩,⟨(R u45 Z2301 45),Z6978,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,Z7572,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z5273 u96 96),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1781,Z6466,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z7180 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3691,(R Z7742 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4252 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z967 87),(R Z5754 u96 96),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2017,(R Z6775 u16 16),Z2017,Z2017⟩,⟨Z2787,(R Z7339 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),Z4694,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1181 87),Z5984,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6921 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3047 u127 127),(R Z7443 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z396,(R (R Z4936 u63 63) u127 127),Z396,Z396⟩,⟨Z1411,(R Z6282 u16 16),Z1411,Z1411⟩,⟨(R (R u109 Z2328 109) u110 110),Z7012,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3433,Z7619,Z3433,Z3433⟩⟩,⟨⟨Z617,(R Z5324 u86 86),Z617,Z617⟩,⟨Z1849,(R Z6532 u64 64),Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R Z7214 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3761,Z7804,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4368 u63 63) u86 86) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R (R (R Z5773 u63 63) u96 96) u127 127),Z1008,Z1008⟩,⟨Z2050,Z6823,Z2050,Z2050⟩,⟨Z2847,(R (R Z7360 u16 16) u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z275 78),Z4768,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1199 87),Z6058,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2222 43),Z6939,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3097,Z7475,Z3097,Z3097⟩⟩,⟨⟨Z455,(R Z5016 u96 96),Z455,Z455⟩,⟨(R u29 Z1573 29),Z6320,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2481,(R Z7035 u64 64),Z2481,Z2481⟩,⟨Z3517,(R Z7647 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z5393,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1876,Z6660,Z1876,Z1876⟩,⟨Z2649,(R Z7253 u28 28),Z2649,Z2649⟩,⟨Z3821,(R Z7851 u64 64),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z158,(R Z4568 u96 96),Z158,Z158⟩,⟨Z1032,(R (R Z5801 u63 63) u127 127),Z1032,Z1032⟩,⟨Z2066,Z6871,Z2066,Z2066⟩,⟨Z2883,(R (R Z7394 u16 16) u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u87 Z336 87),(R Z4805 u86 86),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1246,(R Z6172 u16 16),Z1246,Z1246⟩,⟨(R u107 Z2239 107),Z6959,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3195 126),Z7501,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u43 Z519 43),(R Z5198 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6400 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),(R Z7106 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,Z7682,Z3619,Z3619⟩⟩,⟨⟨(R u78 Z805 78),(R (R (R (R Z5472 u63 63) u86 86) u96 96) u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u109 Z1918 109),Z6716,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z7295 u16 16),Z2675,Z2675⟩,(R (R Z3970 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4110,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z906,(R Z5666 u96 96),Z906,Z906⟩,⟨Z1975,Z6758,Z1975,Z1975⟩,⟨Z2734,(R (R Z7322 u16 16) u28 28),Z2734,Z2734⟩⟩,⟨⟨Z185,Z4636,Z185,Z185⟩,⟨Z1107,(R (R Z5859 u63 63) u127 127),Z1107,Z1107⟩,⟨Z2090,Z6904,Z2090,Z2090⟩,⟨(R u126 Z2978 126),Z7427,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z380,Z4878,Z380,Z380⟩,⟨Z1389,(R Z6248 u16 16),Z1389,Z1389⟩,⟨(R u45 Z2311 45),(R Z6982 u28 28),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3372,Z7576,Z3372,Z3372⟩⟩,⟨⟨Z602,Z5281,Z602,Z602⟩,⟨(R u43 Z1802 43),Z6478,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2550 113),(R Z7185 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3712,(R (R Z7753 u28 28) u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4284,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z980 87),(R Z5758 u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2023,Z6785,Z2023,Z2023⟩,⟨(R (R Z2812 u23 23) u63 63),(R (R Z7343 u16 16) u28 28),(R (R Z2812 u23 23) u63 63),(R (R Z2812 u23 23) u63 63)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4708 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1185 87),Z6012,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6926 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z7449 u28 28),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z400,(R (R Z4951 u63 63) u127 127),Z400,Z400⟩,⟨Z1449,(R (R Z6291 u16 16) u64 64),Z1449,Z1449⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7019,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3439,Z7628,Z3439,Z3439⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5375 u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1858 u44 44),(R Z6554 u28 28),(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u113 Z2605 113),Z7227,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3765,(R Z7817 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4492,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R Z5779 u96 96),Z1019,Z1019⟩,⟨Z2054,Z6833,Z2054,Z2054⟩,⟨(R Z2865 u64 64),(R Z7373 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z291 78),Z4779,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1213,Z6070,Z1213,Z1213⟩,⟨(R u107 Z2226 107),Z6943,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3101,Z7480,Z3101,Z3101⟩⟩,⟨⟨(R u26 Z469 26),Z5023,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u87 Z1615 87),Z6334,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R Z2485 u110 110),(R Z7053 u16 16),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3569,(R (R Z7651 u28 28) u64 64),Z3569,Z3569⟩⟩,⟨⟨Z724,(R (R Z5402 u63 63) u127 127),Z724,Z724⟩,⟨Z1881,(R Z6688 u64 64),Z1881,Z1881⟩,⟨Z2660,Z7270,Z2660,Z2660⟩,Z3854⟩⟩,⟨⟨⟨Z163,(R Z4576 u96 96),Z163,Z163⟩,⟨Z1036,(R (R Z5815 u63 63) u127 127),Z1036,Z1036⟩,⟨Z2072,Z6879,Z2072,Z2072⟩,⟨Z2887,(R Z7401 u28 28),Z2887,Z2887⟩⟩,⟨⟨Z344,(R Z4810 u86 86),Z344,Z344⟩,⟨(R u29 (R u26 Z1261 26) 29),Z6186,(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨(R u107 Z2270 107),Z6964,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7526 u28 28),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨(R u107 Z542 107),Z5202,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1755,Z6422,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z7114,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R Z7687 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z812,(R Z5476 u86 86),Z812,Z812⟩,⟨(R u109 Z1931 109),Z6720,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,(R Z7300 u16 16),Z2679,Z2679⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z933 u90 90),(R (R Z5686 u63 63) u127 127),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1988,(R Z6764 u16 16),Z1988,Z1988⟩,⟨(R Z2758 u62 62),(R Z7330 u16 16),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z189,Z4656,Z189,Z189⟩,⟨(R Z1116 u30 30),(R (R Z5870 u63 63) u127 127),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2094,Z6910,Z2094,Z2094⟩,⟨(R Z2996 u90 90),Z7431,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z387,Z4885,Z387,Z387⟩,⟨Z1394,(R (R Z6256 u16 16) u28 28),Z1394,Z1394⟩,⟨(R u109 Z2320 109),(R Z6991 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3385,(R Z7590 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z608,Z5293,Z608,Z608⟩,⟨(R u107 Z1827 107),(R Z6492 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),Z7189,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3722,(R (R Z7758 u28 28) u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4304,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,(R Z5763 u96 96),Z992,Z992⟩,⟨Z2032,(R Z6792 u64 64),Z2032,Z2032⟩,⟨(R u87 Z2823 87),(R Z7351 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4728 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1189 87),Z6036,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2177 u44 44),(R Z6930 u16 16),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨Z3085,Z7462,Z3085,Z3085⟩⟩,⟨⟨Z404,(R Z4959 u86 86),Z404,Z404⟩,⟨(R (R Z1462 u90 90) u96 96),Z6300,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7023,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3465,(R Z7633 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5381 u63 63) u96 96) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1863 u44 44),(R (R Z6566 u28 28) u64 64),(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2617 113),Z7236,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3794,Z7828,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4512 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,(R (R (R Z5787 u63 63) u96 96) u127 127),Z1024,Z1024⟩,⟨Z2058,(R Z6844 u28 28),Z2058,Z2058⟩,⟨Z2873,(R Z7377 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z323 u23 23),Z4791,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1217,Z6086,Z1217,Z1217⟩,⟨(R u107 Z2230 107),Z6947,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3105,Z7484,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z5035 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6344,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,Z7669,Z3589,Z3589⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5411 u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1885,(R Z6698 u64 64),Z1885,Z1885⟩,⟨Z2665,Z7281,Z2665,Z2665⟩,Z3861⟩⟩,⟨⟨⟨Z167,(R (R (R Z4587 u63 63) u96 96) u127 127),Z167,Z167⟩,⟨Z1040,Z5824,Z1040,Z1040⟩,⟨Z2078,(R Z6885 u16 16),Z2078,Z2078⟩,⟨Z2892,Z7411,Z2892,Z2892⟩⟩,⟨⟨Z354,(R Z4860 u96 96),Z354,Z354⟩,⟨(R Z1304 u90 90),Z6202,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2274 107),Z6968,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3307,Z7553,Z3307,Z3307⟩⟩,⟨⟨(R u107 Z551 107),(R Z5215 u86 86),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1771,Z6434,Z1771,Z1771⟩,⟨Z2522,Z7159,Z2522,Z2522⟩,⟨Z3656,(R (R Z7696 u28 28) u64 64),Z3656,Z3656⟩⟩,⟨⟨Z821,(R Z5481 u86 86),Z821,Z821⟩,⟨Z1955,Z6726,Z1955,Z1955⟩,⟨(R u49 Z2688 49),(R Z7304 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5493 u63 63) u86 86) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1965,(R Z6732 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z7309 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z176,Z4608,Z176,Z176⟩,⟨(R (R Z1093 u86 86) u93 93),(R (R Z5836 u63 63) u127 127),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2083,Z6897,Z2083,Z2083⟩,⟨(R u113 Z2937 113),Z7418,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z363,(R (R (R Z4867 u63 63) u96 96) u127 127),Z363,Z363⟩,⟨(R u26 Z1327 26),(R Z6234 u16 16),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2297 45),Z6975,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3322,(R Z7568 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z565,(R Z5268 u96 96),Z565,Z565⟩,⟨Z1778,Z6450,Z1778,Z1778⟩,⟨(R u49 Z2527 49),(R Z7176 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3683,Z7728,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4240,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u23 23),(R (R Z5704 u63 63) u127 127),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1995 u110 110),(R Z6771 u16 16),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u126 Z2774 126),(R Z7336 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z194,Z4682,Z194,Z194⟩,⟨(R u87 Z1178 87),Z5976,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2099,(R Z6918 u16 16),Z2099,Z2099⟩,⟨(R u107 Z3035 107),Z7437,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z392,(R (R Z4902 u63 63) u127 127),Z392,Z392⟩,⟨Z1408,(R Z6274 u16 16),Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R Z6998 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3397,(R Z7611 u64 64),Z3397,Z3397⟩⟩,⟨⟨Z614,Z5307,Z614,Z614⟩,⟨Z1840,Z6518,Z1840,Z1840⟩,⟨Z2575,Z7197,Z2575,Z2575⟩,⟨Z3758,(R (R Z7765 u28 28) u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4338 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,(R Z5769 u96 96),Z1001,Z1001⟩,⟨Z2047,Z6814,Z2047,Z2047⟩,⟨Z2843,(R (R Z7357 u16 16) u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z269 u14 14),Z4745,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1195 87),Z6050,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2204 u110 110),Z6935,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3094,(R Z7467 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z440 65),(R Z5012 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u29 Z1488 29) u30 30),(R Z6310 u28 28),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7032,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3501,(R Z7642 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (R Z5389 u63 63) u127 127),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1870,Z6646,Z1870,Z1870⟩,⟨Z2646,(R Z7247 u64 64),Z2646,Z2646⟩,⟨Z3813,(R Z7842 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z139,(R Z4562 u96 96),Z139,Z139⟩,⟨Z1029,(R (R Z5795 u63 63) u127 127),Z1029,Z1029⟩,⟨Z2063,(R Z6868 u64 64),Z2063,Z2063⟩,⟨Z2880,(R Z7388 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z333,(R (R Z4798 u63 63) u127 127),Z333,Z333⟩,⟨(R u87 Z1233 87),(R Z6100 u64 64),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2236 107),Z6956,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R Z7491 u28 28),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z5050 u63 63) u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6384,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R Z7081 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3616,Z7678,Z3616,Z3616⟩⟩,⟨⟨Z775,(R Z5447 u86 86),Z775,Z775⟩,⟨Z1890,Z6713,Z1890,Z1890⟩,⟨Z2672,(R Z7292 u64 64),Z2672,Z2672⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5505 u63 63) u86 86) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1970,(R Z6748 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2725 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z181,Z4626,Z181,Z181⟩,⟨Z1101,(R (R Z5851 u63 63) u127 127),Z1101,Z1101⟩,⟨Z2087,(R Z6901 u16 16),Z2087,Z2087⟩,⟨(R u26 Z2962 26),Z7423,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z377 u16 16),Z4872,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1383 u28 28),(R Z6242 u16 16),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2307 45),Z6979,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3352,Z7573,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z5276 u63 63) u96 96) u127 127),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1782,Z6468,Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z7182 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3696,(R Z7744 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4268,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z969 87),(R Z5755 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2018,(R (R Z6778 u16 16) u64 64),Z2018,Z2018⟩,⟨Z2793,(R Z7340 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z221 65),Z4696,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1182 87),(R Z5990 u28 28),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6922 u16 16) u28 28),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3052,(R Z7445 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z397,(R Z4942 u96 96),Z397,Z397⟩,⟨Z1412,(R Z6288 u16 16),Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z7015 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3434,Z7623,Z3434,Z3434⟩⟩,⟨⟨Z618,(R (R (R Z5326 u63 63) u86 86) u127 127),Z618,Z618⟩,⟨Z1850,(R Z6542 u28 28),Z1850,Z1850⟩,⟨(R u113 Z2602 113),Z7215,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3762,Z7805,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z87,(R Z4474 u96 96),Z87,Z87⟩,⟨Z1016,(R Z5774 u96 96),Z1016,Z1016⟩,⟨Z2051,Z6825,Z2051,Z2051⟩,⟨Z2852,(R (R (R Z7361 u16 16) u28 28) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z282 78),(R Z4769 u86 86),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1200 87),Z6060,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2223 43),Z6940,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3098,Z7476,Z3098,Z3098⟩⟩,⟨⟨Z459,(R Z5018 u96 96),Z459,Z459⟩,⟨(R u29 Z1575 29),Z6322,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2482 u110 110),(R Z7036 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3524,(R Z7648 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (R Z5396 u63 63) u127 127),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1877,(R Z6672 u64 64),Z1877,Z1877⟩,⟨Z2651,(R Z7255 u28 28),Z2651,Z2651⟩,Z3825⟩⟩,⟨⟨⟨Z159,(R Z4570 u96 96),Z159,Z159⟩,⟨Z1033,(R (R Z5806 u63 63) u127 127),Z1033,Z1033⟩,⟨Z2067,Z6872,Z2067,Z2067⟩,⟨Z2884,(R (R Z7397 u16 16) u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u87 Z340 87),(R Z4806 u86 86),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1253 u86 86) u96 96),Z6174,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2240 107),Z6960,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),(R Z7502 u28 28),(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩,⟨⟨(R u43 Z521 43),Z5199,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1731,Z6402,Z1731,Z1731⟩,⟨(R u113 Z2515 113),(R Z7108 u28 28),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,Z7683,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z807 78),(R Z5473 u86 86),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u109 Z1924 109),Z6717,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,(R Z7296 u16 16),Z2676,Z2676⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4112,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z5667 u96 96),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1976,Z6760,Z1976,Z1976⟩,⟨Z2750,(R Z7325 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z186,Z4640,Z186,Z186⟩,⟨Z1108,(R (R Z5861 u63 63) u127 127),Z1108,Z1108⟩,⟨Z2091,Z6905,Z2091,Z2091⟩,⟨(R u126 Z2983 126),Z7428,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z382,Z4879,Z382,Z382⟩,⟨Z1390,(R Z6250 u16 16),Z1390,Z1390⟩,⟨(R u45 Z2312 45),Z6985,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3373,(R Z7577 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z603,(R (R Z5284 u63 63) u127 127),Z603,Z603⟩,⟨(R u107 Z1815 107),Z6486,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z7186 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3713,(R Z7754 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4296,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,(R (R (R Z5760 u63 63) u96 96) u127 127),Z986,Z986⟩,⟨Z2025,Z6787,Z2025,Z2025⟩,⟨(R u87 Z2817 87),(R Z7345 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4718 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1186 87),(R Z6026 u64 64),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2155,(R Z6927 u16 16),Z2155,Z2155⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z7450 u28 28),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z401,(R Z4954 u86 86),Z401,Z401⟩,⟨Z1459,(R (R Z6292 u16 16) u64 64),Z1459,Z1459⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7020,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3460,(R Z7629 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5376 u96 96),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1859 u44 44),(R Z6556 u28 28),(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2613 113),(R Z7228 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3767,Z7819,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4496,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1020,(R Z5780 u96 96),Z1020,Z1020⟩,⟨Z2055,Z6835,Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R Z7374 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z296 u86 86),Z4780,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1214,Z6072,Z1214,Z1214⟩,⟨(R u107 Z2227 107),Z6944,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3102,Z7481,Z3102,Z3102⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z5028 u63 63) u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z6336,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨(R u49 Z2490 49),(R Z7056 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩,⟨⟨(R Z746 u16 16),Z5404,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1882,Z6690,Z1882,Z1882⟩,⟨Z2661,(R Z7271 u64 64),Z2661,Z2661⟩,Z3858⟩⟩,⟨⟨⟨Z164,(R Z4578 u96 96),Z164,Z164⟩,⟨Z1037,Z5818,Z1037,Z1037⟩,⟨Z2073,(R Z6880 u64 64),Z2073,Z2073⟩,⟨Z2888,Z7407,Z2888,Z2888⟩⟩,⟨⟨(R u87 Z346 87),(R (R (R Z4812 u63 63) u86 86) u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1296,Z6188,Z1296,Z1296⟩,⟨(R u107 Z2271 107),Z6965,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3301 126),(R Z7527 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z5207 u63 63) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1756,Z6426,Z1756,Z1756⟩,⟨(R u113 Z2519 113),(R Z7117 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R Z7689 u28 28),Z3639,Z3639⟩⟩,⟨⟨(R u78 Z814 78),(R Z5477 u86 86),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u109 Z1936 109),(R Z6721 u28 28),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2680,(R Z7301 u16 16),Z2680,Z2680⟩,(R Z4010 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4208,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z5692 u63 63) u127 127),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R Z1990 u110 110),(R Z6765 u16 16),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u126 Z2762 126),(R (R Z7331 u16 16) u64 64),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z190,(R (R Z4670 u63 63) u127 127),Z190,Z190⟩,⟨(R Z1121 u30 30),(R Z5966 u16 16),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2095,Z6912,Z2095,Z2095⟩,⟨Z2999,Z7432,Z2999,Z2999⟩⟩,⟨⟨Z388,(R (R Z4893 u63 63) u127 127),Z388,Z388⟩,⟨Z1395,(R Z6262 u16 16),Z1395,Z1395⟩,⟨(R u109 Z2321 109),(R Z6994 u28 28),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3388,(R Z7592 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z610,Z5294,Z610,Z610⟩,⟨(R u107 Z1828 107),(R Z6494 u28 28),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),Z7190,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3724,(R Z7759 u28 28),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4312 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,(R Z5764 u96 96),Z993,Z993⟩,⟨Z2034,Z6800,Z2034,Z2034⟩,⟨(R u87 Z2832 87),(R (R Z7352 u16 16) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z244,Z4734,Z244,Z244⟩,⟨(R u87 Z1190 87),(R Z6038 u16 16),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2178 u44 44),(R (R Z6931 u16 16) u64 64),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨Z3087,Z7463,Z3087,Z3087⟩⟩,⟨⟨Z405,(R Z4962 u86 86),Z405,Z405⟩,⟨(R Z1463 u90 90),Z6302,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7027,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3467,Z7636,Z3467,Z3467⟩⟩,⟨⟨(R u109 Z659 109),Z5383,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1864,Z6616,Z1864,Z1864⟩,⟨Z2626,(R Z7237 u64 64),Z2626,Z2626⟩,⟨Z3799,(R Z7829 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4554 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5789,Z1025,Z1025⟩,⟨Z2059,(R (R Z6847 u28 28) u64 64),Z2059,Z2059⟩,⟨Z2875,(R Z7379 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z328,Z4792,Z328,Z328⟩,⟨Z1218,Z6088,Z1218,Z1218⟩,⟨(R u107 Z2232 107),Z6948,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7485 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z5041 u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6346 u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2507 113),Z7070,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,Z7670,Z3591,Z3591⟩⟩,⟨⟨Z750,(R (R Z5414 u63 63) u127 127),Z750,Z750⟩,⟨Z1886,(R Z6700 u64 64),Z1886,Z1886⟩,⟨Z2666,(R Z7282 u64 64),Z2666,Z2666⟩,Z3862⟩⟩,⟨⟨⟨Z172,(R (R (R Z4588 u63 63) u96 96) u127 127),Z172,Z172⟩,⟨Z1041,(R (R Z5827 u63 63) u127 127),Z1041,Z1041⟩,⟨Z2079,Z6886,Z2079,Z2079⟩,⟨Z2893,Z7412,Z2893,Z2893⟩⟩,⟨⟨Z356,(R Z4861 u96 96),Z356,Z356⟩,⟨(R (R Z1305 u90 90) u93 93),Z6206,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2275 107),Z6969,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7556 u64 64),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z5218 u86 86),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1772,Z6436,Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z7169 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3672,Z7710,Z3672,Z3672⟩⟩,⟨⟨(R Z828 u96 96),(R Z5483 u86 86),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1956,Z6727,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7305 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26121 ok26121)
