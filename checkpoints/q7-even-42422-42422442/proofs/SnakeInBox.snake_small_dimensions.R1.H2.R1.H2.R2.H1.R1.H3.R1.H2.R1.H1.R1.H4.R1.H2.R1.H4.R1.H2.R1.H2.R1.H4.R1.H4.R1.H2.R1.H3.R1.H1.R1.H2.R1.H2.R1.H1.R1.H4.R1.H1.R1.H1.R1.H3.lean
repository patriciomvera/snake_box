import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s35023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 107763280150566) (lf 57349)) (node (lf 100616656707719) (lf 8855148803294062952464) (lf 8781478938181588418608) (lf 100616656707719)) (node (lf 141300197728441) (lf 8265060179407863906358) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876163) (lf 1062930883167813644) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499207) (lf 3342701) (lf 127557308317776) (lf 110510650499207)) (node (lf 128654404575394) (lf 7600815246673852039192) (lf 855787295641944120) (lf 128654404575394)) (node (lf 8560262138234951729288) (lf 1728524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 1044932977064558604) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 878307491057238046) (lf 1153025969217847332) (lf 9346855575561)) (node (lf 62125695639569) (lf 819741997492781086) (lf 1153049061915164752) (lf 62125695639569)) (node (lf 53331750412361) (lf 1099005866588143720) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 8560036925811680657422) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119309428007061) (lf 1008913531129298998) (lf 9003056034351061729318) (lf 119309428007061)) (node (lf 828762948696850582) (lf 94563637510188) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118761350283414) (lf 846767998537875464) (lf 118761350283414) (lf 118761350283414)) (node (lf 16846282943) (lf 6494019607249497178132) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 1335443) (lf 3506497) (lf 17181261866) (lf 1335443)) (node (lf 31338833174537) (lf 1008885487811018768) (lf 8560226095687728234544) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 112155823800378) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 16375513100) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3506557) (lf 846768000416923684) (lf 7379454313395251101828)) (node (lf 97318390292645) (lf 819738698957897752) (lf 8781587028970692018232) (lf 97318390292645)) (node (lf 44535388872717) (lf 1728700) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 129754989428748) (lf 16040943787) (lf 16040943787))) (node (node (lf 96766755192968) (lf 864783498371137576) (lf 1153055656032239652) (lf 96766755192968)) (node (lf 1080961228892078224) (lf 7527172388865490616350) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 114912858317001) (lf 936823494652559368) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347121) (lf 1153019370671587342) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579283) (lf 131952334995514) (lf 7010564482205951082538) (lf 10671579283)) (node (lf 101717107875993) (lf 7600959372857044434988) (lf 101717107875993) (lf 101717107875993)) (node (lf 761883) (lf 7231916385199915925512) (lf 761883) (lf 761883)) (node (lf 3252619) (lf 1153018271562596372) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 114361155321906) (lf 13221568645)) (node (lf 128104447402149) (lf 8265006115321614434320) (lf 7010591508201761865778) (lf 128104447402149)) (node (lf 15503843527) (lf 927847081992372288) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 792724797103849484) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 1080953530431176720) (lf 6567833613938326896676) (lf 9887652990688889487364)) (node (lf 34637904994347) (lf 8265006119719660945432) (lf 1062953978281427006) (lf 34637904994347)) (node (lf 990906280989769924) (lf 1098994318561935396) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307497500845) (lf 140753058463756) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46730922074117) (lf 864785690951942188) (lf 1153018272770555942) (lf 46730922074117)) (node (lf 3825623077) (lf 7084324435803647606824) (lf 3825623077) (lf 3825623077)) (node (lf 8855446076609906966728) (lf 6493920521460625080328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958565) (lf 8781695092272004923406) (lf 958565) (lf 958565))) (node (node (lf 87421577519247) (lf 109964249694280) (lf 1044938479052324906) (lf 87421577519247)) (node (lf 12886450348) (lf 109955995090990) (lf 12886450348) (lf 12886450348)) (node (lf 1126020867216195738) (lf 1153022668803866632) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 3326223) (lf 8707745989688981749780) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13960183888) (lf 13356032135)) (node (lf 128105521160329) (lf 711652307095502872) (lf 9002893911361545863218) (lf 128105521160329)) (node (lf 110514274869385) (lf 8265069198701746569292) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129453998121) (lf 1044928579017981964) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81605370723245044590043146) (lf 918841536568459288) (lf 846777896021721124) (lf 81605370723245044590043146)) (node (lf 61026049777679) (lf 6346436652957855711262) (lf 140753461805166) (lf 61026049777679)) (node (lf 114912858267791) (lf 1098994319501459506) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 114358739402766) (lf 16040943823) (lf 16040943823))) (node (node (lf 12282224791) (lf 113260637044782) (lf 1153022670817132582) (lf 12282224791)) (node (lf 93694038668630720082395158) (lf 900812289283145768) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 130851011411976) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753864687800) (lf 129752305074196) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1351717) (lf 6346364587667236257808) (lf 1153052357899960362) (lf 1351717)) (node (lf 105565935550622) (lf 123151745450030) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 9529573388) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227941) (lf 101166076067876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 130853024677926) (lf 1106053)) (node (lf 1035927981128999074) (lf 7084306408210998558736) (lf 936852088397889584) (lf 1035927981128999074)) (node (lf 1153027620231151800) (lf 8855446061760190873654) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 11140382732) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3457393) (lf 17181573200) (lf 84122371432581)) (node (lf 1417261) (lf 6715389545532692463640) (lf 1098981675520393272) (lf 1417261)) (node (lf 5302231115) (lf 127557509644300) (lf 5302231115) (lf 5302231115)) (node (lf 16175145129) (lf 140749434142732) (lf 16175145129) (lf 16175145129))) (node (node (lf 44531361898505) (lf 107212987596830) (lf 1153029267752779812) (lf 44531361898505)) (node (lf 91882494582086001678942224) (lf 8264961087021922041886) (lf 9003083079038570184784) (lf 91882494582086001678942224)) (node (lf 53331750412305) (lf 140753326932051) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107217) (lf 7674611224670521081870) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972878684850667668) (lf 107215269134394) (lf 1153052357631524902) (lf 972878684850667668)) (node (lf 4362543159) (lf 819749695819005996) (lf 4362543159) (lf 4362543159)) (node (lf 5973385241) (lf 8781397851398063046664) (lf 5973385241) (lf 5973385241)) (node (lf 16779165886) (lf 8560054943508725055508) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 872488965) (lf 3195205) (lf 104465416306736) (lf 872488965)) (node (lf 26940786647049) (lf 819734302656217104) (lf 1153035865627951152) (lf 26940786647049)) (node (lf 125907571875973) (lf 123151745450042) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 792723697592205324) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 878288798419763216) (lf 8707610890496253411364) (lf 1138699)) (node (lf 130303739125925) (lf 819738700702728216) (lf 8781695115361749106744) (lf 130303739125925)) (node (lf 59928551661581) (lf 15570985064) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 140750239547404) (lf 1941613) (lf 1941613))) (node (node (lf 114361021636744) (lf 927833893154439208) (lf 9002776811174164250662) (lf 114361021636744)) (node (lf 1466419) (lf 8855337962174994251806) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 6051171642093026263048) (lf 114912858284177) (lf 114912858284177)) (node (lf 132506789224625) (lf 882808890587643918) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12617728148) (lf 918839888039215168) (lf 8707664936990316838954) (lf 12617728148)) (node (lf 12953526441) (lf 8265060173910305767468) (lf 12953526441) (lf 12953526441)) (node (lf 1007643) (lf 1153018270757289992) (lf 1007643) (lf 1007643)) (node (lf 3178761) (lf 9002812830075578630164) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1105927) (lf 3375445) (lf 17181327410) (lf 1105927)) (node (lf 101716168335497) (lf 8265042144118633463824) (lf 8707691962986127622194) (lf 101716168335497)) (node (lf 40136939708425) (lf 1080969471202066496) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 882796790993436684) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270128132100) (lf 878294296514854936) (lf 8560081973902582349860) (lf 9887797121270128132100)) (node (lf 26941189316623) (lf 900803493995544600) (lf 1044942878306795588) (lf 26941189316623)) (node (lf 1062970472298815684) (lf 140748629106726) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994218401956012) (lf 140753461166092) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 83572884127876) (lf 107213927120940) (lf 7674647266661679644710) (lf 83572884127876)) (node (lf 7852154917) (lf 774711500521963560) (lf 7852154917) (lf 7852154917)) (node (lf 8855446076609906933904) (lf 9002677715489687502856) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986798647) (lf 1153052356020912142) (lf 7986798647) (lf 7986798647))) (node (node (lf 104464276209814) (lf 112163272949836) (lf 8560145027595900534826) (lf 104464276209814)) (node (lf 35738356244511) (lf 131948912001070) (lf 35738356244511) (lf 35738356244511)) (node (lf 794717) (lf 140750105935880) (lf 794717) (lf 794717)) (node (lf 3358995) (lf 9002947938064399990804) (lf 3358995) (lf 3358995)))) (node (node (node (lf 40134925950981) (lf 3514795) (lf 16376103028) (lf 40134925950981)) (node (lf 8560118005452542083208) (lf 7379409281792660979736) (lf 8781587025672157134898) (lf 8560118005452542083208)) (node (lf 119311039013061) (lf 8855446073854818779212) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 801737494051029004) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 1008895936929988632) (lf 8781478931584518651940) (lf 87420906365063)) (node (lf 62125695688749) (lf 756691604454309918) (lf 1153052359242137662) (lf 62125695688749)) (node (lf 131405532717199) (lf 1044951124375568440) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 17181032462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759301641) (lf 131952334995502) (lf 1044938478783889446) (lf 31337759301641)) (node (lf 105015777091763) (lf 864783493069537320) (lf 105015777091763) (lf 105015777091763)) (node (lf 680007) (lf 6567779555349635563528) (lf 680007) (lf 680007)) (node (lf 1007675) (lf 6493992585651732906004) (lf 1007675) (lf 1007675))) (node (node (lf 125905692598437) (lf 684626313834856464) (lf 7231925414389403238448) (lf 125905692598437)) (node (lf 1441187619047669808) (lf 900819985864540214) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 141302345441489) (lf 103363622584332) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 114360215797796) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 101166478721066) (lf 1597573)) (node (lf 1384489) (lf 7084324422609508073488) (lf 140750106263600) (lf 1384489)) (node (lf 565315) (lf 105558753935418) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 12348489740) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3449251) (lf 17181769832) (lf 110511187370117)) (node (lf 24741897609229) (lf 774702704428941336) (lf 8707718987882426777656) (lf 24741897609229)) (node (lf 15772278987) (lf 14161182740) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 1044936275599491084) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398541) (lf 1080971123556745246) (lf 9002947946860493013028) (lf 44533509398541)) (node (lf 106114751766673) (lf 86867056214046) (lf 1153051262549065832) (lf 106114751766673)) (node (lf 44535388905489) (lf 666607512983797768) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192074417) (lf 846773496498749454) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 112163272884282) (lf 846773498377797674) (lf 1269787)) (node (lf 35737953558553) (lf 1008900880973905964) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272265) (lf 6789167505832317108232) (lf 15101272265) (lf 15101272265)) (node (lf 17248952545) (lf 6567833605142233874452) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 129754184122416) (lf 1409392645)) (node (lf 57727112224777) (lf 927820693310488592) (lf 1153049059767681072) (lf 57727112224777)) (node (lf 1026930679425286276) (lf 7600959383852160712768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 855774093314916364) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 878301992559493136) (lf 6567806592340562624548) (lf 10403045515)) (node (lf 130304812916909) (lf 927825091356999704) (lf 9003074058645175894072) (lf 130304812916909)) (node (lf 114912724082885) (lf 950356289404665892) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129722466349) (lf 1098986069003108364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403094675) (lf 1080956280485314600) (lf 846773498109362214) (lf 10403094675)) (node (lf 63225610002451) (lf 8265069173412979130398) (lf 63225610002451) (lf 63225610002451)) (node (lf 132505178579145) (lf 6567680476157833232392) (lf 132505178579145) (lf 132505178579145)) (node (lf 9445818464106941382832) (lf 7674728318260832927758) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120958896783508) (lf 105564055699520) (lf 7231952432688632627242) (lf 120958896783508)) (node (lf 34638576115755) (lf 1080958476085788716) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 8707664918298619166728) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 7674674278363839266836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 114361557975096) (lf 9597689991)) (node (lf 97318121808009) (lf 8855355968876922372112) (lf 1062952878098710578) (lf 97318121808009)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 1098969576328445964) (lf 15638257863) (lf 15638257863))) (node (node (lf 43432789811215) (lf 107212584632344) (lf 6789203550022498926628) (lf 43432789811215)) (node (lf 34637770743847) (lf 918817892505059352) (lf 1062963873886077008) (lf 34637770743847)) (node (lf 100948774286038799349235726) (lf 950360688256548912) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 1153002877996924942) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691241495) (lf 100066497314862) (lf 1153019372282200102) (lf 3691241495)) (node (lf 7852204053) (lf 864783491727212584) (lf 7852204053) (lf 7852204053)) (node (lf 679955) (lf 96766150443016) (lf 679955) (lf 679955)) (node (lf 16443580601) (lf 96766955749396) (lf 16443580601) (lf 16443580601))) (node (node (lf 303139) (lf 1008919579315667022) (lf 8707746001783609655338) (lf 303139)) (node (lf 34638576148527) (lf 1008911876090232878) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 8781713109969049321492) (lf 3359007) (lf 3359007)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 129755123646526) (lf 40134926082057)) (node (lf 32438747504683) (lf 8264852997332330070040) (lf 8781695112063214223410) (lf 32438747504683)) (node (lf 119310502109321) (lf 116007603634184) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789404873) (lf 1044931877552914444) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113810124955783) (lf 756694358199435294) (lf 936852087592583204) (lf 113810124955783)) (node (lf 35737416622097) (lf 8264916051025648255006) (lf 9002947964452679057476) (lf 35737416622097)) (node (lf 1071971074416656526) (lf 116012436914256) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129856913457) (lf 7010501416418004992014) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573028832560988180) (lf 864791194952532022) (lf 8560172046994641551398) (lf 10330573028832560988180)) (node (lf 105015777091735) (lf 8855337967672552390696) (lf 105015777091735) (lf 105015777091735)) (node (lf 974871) (lf 7231862342004387381256) (lf 974871) (lf 974871)) (node (lf 208915397509228) (lf 7231862348601457147924) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1026913085091496068) (lf 711647909048991760) (lf 8781451916583824146480) (lf 1026913085091496068)) (node (lf 175926222979120) (lf 1080963973643714614) (lf 175926222979120) (lf 175926222979120)) (node (lf 140752589619408) (lf 9932275724) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162411) (lf 134151425392676) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 127554758180906) (lf 1597575)) (node (lf 57727112241189) (lf 79168729890832) (lf 7674728336952530599984) (lf 57727112241189)) (node (lf 1663171) (lf 927851479636181050) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 13959299084) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3391869) (lf 17181868148) (lf 110512261177481)) (node (lf 59926672416805) (lf 864774695634190360) (lf 9002893914660080746552) (lf 59926672416805)) (node (lf 1679437) (lf 14161362986) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 104466221613068) (lf 15906726091) (lf 15906726091))) (node (node (lf 97316511015049) (lf 107213658374184) (lf 9003074047650059616292) (lf 97316511015049)) (node (lf 132503030800529) (lf 7600923336363444011038) (lf 1153052362329145452) (lf 132503030800529)) (node (lf 62128917192777) (lf 801715503818178568) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 8707655914397899292686) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3959644171) (lf 123151745237027) (lf 9002803834970951778346) (lf 3959644171)) (node (lf 3825541145) (lf 864785692092792876) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 6567833598545164107784) (lf 14564270233) (lf 14564270233)) (node (lf 17248821441) (lf 8560081965106489327636) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 101167015591986) (lf 4630683653)) (node (lf 57728185999369) (lf 7379562399781945344016) (lf 9003083061446384140336) (lf 57728185999369)) (node (lf 98531217785703672605851654) (lf 7600977398250670227520) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 1062939679260966924) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 900827137522073616) (lf 7674611236765148987428) (lf 13624500363)) (node (lf 1062952877965025450) (lf 7379562404179991855128) (lf 1153055657374416952) (lf 1062952877965025450)) (node (lf 130306155323589) (lf 950373881590972452) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307900154029) (lf 140751447654412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7748434236364146507923) (lf 94568939208748) (lf 8560081975002093977638) (lf 7748434236364146507923)) (node (lf 133053122240658) (lf 8855446048566051340318) (lf 133053122240658) (lf 133053122240658)) (node (lf 132506252353737) (lf 7674485120582419595272) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662515) (lf 8707800029585975410702) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777399830) (lf 1080969474624847936) (lf 9002839863767970807850) (lf 10551960982613777399830)) (node (lf 11585104751532957909034) (lf 900819985864507438) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728667) (lf 7674674271766769500168) (lf 1728667) (lf 1728667)) (node (lf 3293453) (lf 1153022669609173012) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 134152767569976) (lf 10134610055)) (node (lf 128104447385737) (lf 1080943082922999824) (lf 1153025970157371442) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 8855365006862502707272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 828755793682972684) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 107212584730648) (lf 8560090981101837107236) (lf 43432789794823)) (node (lf 61027123585067) (lf 8855364980474223640600) (lf 1062977068025610344) (lf 61027123585067)) (node (lf 114912858300615) (lf 1071972721602969648) (lf 114912858300615) (lf 114912858300615)) (node (lf 13503521126143398363182) (lf 97866064740366) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282175639) (lf 105564055535662) (lf 8560118003799113007142) (lf 12282175639)) (node (lf 34638441930803) (lf 819747495050919976) (lf 34638441930803) (lf 34638441930803)) (node (lf 64327135043605) (lf 104462731952136) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248755897) (lf 104463537258516) (lf 17248755897) (lf 17248755897))) (node (node (lf 1351843) (lf 123158389325908) (lf 1153049059365027882) (lf 1351843)) (node (lf 106115691372703) (lf 1080973869248479278) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 1153049057083326472) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 91270471270436) (lf 3490079) (lf 3490079)))) (node (node (node (lf 79791760605869320014209030) (lf 3342697) (lf 114362363281476) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 6715371531134182948888) (lf 9003074055346641010738) (lf 90068884478223274941366282)) (node (lf 128107132035209) (lf 950356287525617672) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 140749299908620) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764490) (lf 878301993499017246) (lf 1098981674178215972) (lf 927828394321764490)) (node (lf 35737416605713) (lf 900806791724908574) (lf 1153052359644790852) (lf 35737416605713)) (node (lf 44535523156041) (lf 140751649931332) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722499121) (lf 1153011674090078222) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84122774184073) (lf 927848737836482614) (lf 8781587019075087368230) (lf 84122774184073)) (node (lf 100617327796375) (lf 8855446054063609479208) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777815) (lf 6272640657369000624136) (lf 1777815) (lf 1777815)) (node (lf 208914994790492) (lf 9002749779680795328532) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 88858040197222780681601030) (lf 7379409277394614468624) (lf 7010591507102250238000) (lf 88858040197222780681601030)) (node (lf 106115691389105) (lf 7527172402059630149686) (lf 106115691389105) (lf 106115691389105)) (node (lf 106994141370981130044981282) (lf 801722100888010764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326251) (lf 97867675353126) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 114360350015526) (lf 90117)) (node (lf 127005875314855) (lf 6346436645261274316816) (lf 9002839867066505691184) (lf 127005875314855)) (node (lf 141300197728433) (lf 8265069186607118663734) (lf 141300197728433) (lf 141300197728433)) (node (lf 1876131) (lf 1098959680723648524) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325703) (lf 3342703) (lf 129756331606096) (lf 92919001325703)) (node (lf 1053936882281627786) (lf 756688305919426584) (lf 882808893406216248) (lf 1053936882281627786)) (node (lf 8560262142083443769480) (lf 116009482878988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 1062947375842476044) (lf 15638241449) (lf 15638241449))) (node (node (lf 26939175854093) (lf 900827138461597726) (lf 7674728330355460833316) (lf 26939175854093)) (node (lf 62126769446929) (lf 7084369466302363254814) (lf 8781713142954398154832) (lf 62126769446929)) (node (lf 62127843434569) (lf 140753059340392) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 1153012773601722382) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119309428007049) (lf 105557411708963) (lf 1153049059096592422) (lf 119309428007049)) (node (lf 855785096552431766) (lf 1008900880973807660) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1777753) (lf 7010510420318724866056) (lf 1777753) (lf 1777753)) (node (lf 17181917422) (lf 6567806583544469602324) (lf 17181917422) (lf 17181917422)))) (node (node (node (lf 1597587) (lf 3522881) (lf 97868346441776) (lf 1597587)) (node (lf 57728185999399) (lf 1080943082922688528) (lf 8707800048277673082928) (lf 57728185999399)) (node (lf 97926681115943859833552900) (lf 1008918473160097850) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 2097164) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3539325) (lf 7010510435711887654948) (lf 7379454317793297612932)) (node (lf 103915728511147) (lf 7084369463003828371480) (lf 9002947957855609290808) (lf 103915728511147)) (node (lf 59928820162573) (lf 14161526846) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 130854501072908) (lf 16846250155) (lf 16846250155))) (node (node (lf 114358941237384) (lf 878307491728326696) (lf 6567806593440074252326) (lf 114358941237384)) (node (lf 1080969475564863632) (lf 7600959365160463040542) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595533) (lf 1098953083653816328) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057660081) (lf 7674674275065304383502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 131954482479162) (lf 7231925411090868355114) (lf 10671579275)) (node (lf 12416639145) (lf 900814489111822380) (lf 12416639145) (lf 12416639145)) (node (lf 778267) (lf 7674638242969750470664) (lf 778267) (lf 778267)) (node (lf 3293443) (lf 6789203541226405904404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 127555295051826) (lf 11074183301)) (node (lf 101716705222823) (lf 8855301925681393827856) (lf 7231952437086679138354) (lf 101716705222823)) (node (lf 13893165191) (lf 8265069192104676802624) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 801731996492808204) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797105876965343236) (lf 1080971122617221136) (lf 6789194542823244169252) (lf 9887797105876965343236)) (node (lf 26941189349391) (lf 8855301930079440338968) (lf 1098982775300456510) (lf 26941189349391)) (node (lf 1062963875027697860) (lf 140751649669156) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1080994218402152652) (lf 1071986461069115404) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5704458261) (lf 878307491996762156) (lf 6789203551122010554406) (lf 5704458261)) (node (lf 3825623061) (lf 7379472340983537303592) (lf 3825623061) (lf 3825623061)) (node (lf 8265082710607389065360) (lf 6567707497755597504520) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958549) (lf 1153049057485979662) (lf 958549) (lf 958549))) (node (node (lf 105014032031887) (lf 1008916280780783688) (lf 1062952877561839658) (lf 105014032031887)) (node (lf 1564735) (lf 112155286781998) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 882808890184990728) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 9002893894868871446548) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 15570796648) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 6715326495137909162008) (lf 1153029268692303922) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 8855365009061525962828) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282160193960349040712) (lf 1062942977795899404) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 81605370723245044590043142) (lf 927848735823216664) (lf 7674674287159932289060) (lf 81605370723245044590043142)) (node (lf 61027123585039) (lf 756691601904173086) (lf 140753864458356) (lf 61027123585039)) (node (lf 131405666967695) (lf 140751649783858) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 127552879132686) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159239) (lf 13086916654) (lf 855787294433984550) (lf 12282159239)) (node (lf 93696104730989123407855654) (lf 927833887450021928) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729159) (lf 17180983304) (lf 729159) (lf 729159)) (node (lf 134155989614776) (lf 130851816718356) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 3020234789) (lf 684626311284719632) (lf 1153055656434892842) (lf 3020234789)) (node (lf 1581121) (lf 131948912214062) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 738668406630367244) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309861) (lf 12617809956) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 17181229094) (lf 1138821)) (node (lf 1035920284480454790) (lf 756683907872915472) (lf 1044938479454978096) (lf 1035920284480454790)) (node (lf 1153027620231151792) (lf 900825483422728250) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892515) (lf 11408850956) (lf 1892515) (lf 1892515))) (node (node (lf 92918464454789) (lf 3482023) (lf 129757942218856) (lf 92918464454789)) (node (lf 26941055131685) (lf 774702702684110872) (lf 140750106329144) (lf 26941055131685)) (node (lf 13893214411) (lf 129756532932620) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 103366441500684) (lf 15638012073) (lf 15638012073))) (node (node (lf 44533509398543) (lf 1008895937332641822) (lf 8560226089090658467876) (lf 44533509398543)) (node (lf 106114751766697) (lf 864777994169171998) (lf 1153052360450097232) (lf 106114751766697)) (node (lf 62127843434513) (lf 140753327775852) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107185) (lf 8560054940210190172174) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822186296669536392) (lf 109962102112314) (lf 1153055656166457382) (lf 7969822186296669536392)) (node (lf 3825655849) (lf 8264961094718503436332) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 1153012773199069192) (lf 6510288969) (lf 6510288969)) (node (lf 2105585) (lf 8707628896098669903892) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 107763951239216) (lf 1409359877)) (node (lf 57727649128485) (lf 8264961079325340647440) (lf 8707908134668730171440) (lf 57727649128485)) (node (lf 1026932878649893058) (lf 131948912214074) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 801730896981164044) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 89619861717008) (lf 8781397866791225835556) (lf 1006739467)) (node (lf 130304812884139) (lf 8264961083723387158552) (lf 9003056044246666379320) (lf 130304812884139)) (node (lf 59929625468941) (lf 15839420524) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194667) (lf 936856480001851404) (lf 7584194667) (lf 7584194667))) (node (node (lf 3422724115) (lf 92369916166184) (lf 1153014974235623462) (lf 3422724115)) (node (lf 3959873587) (lf 918821191039942686) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353743) (lf 6124958618387998687240) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419117745) (lf 1044938477173276686) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14765211796) (lf 918841539252813888) (lf 9002812842170206535722) (lf 14765211796)) (node (lf 12953526425) (lf 927836086876094508) (lf 12953526425) (lf 12953526425)) (node (lf 104576584825608356753915930) (lf 6789203534629336137736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211529) (lf 1153019371074240532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 12617973816) (lf 1006706695)) (node (lf 128105521160359) (lf 8855337954478412857360) (lf 9002839868166017318962) (lf 128105521160359)) (node (lf 57729796874309) (lf 8855446067257749012544) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 1044926379994693644) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270329483268) (lf 774708756306296856) (lf 8707655926492527198244) (lf 9887797121270329483268)) (node (lf 61026184060967) (lf 8265042148516679974936) (lf 1071964476071067716) (lf 61026184060967)) (node (lf 1695823) (lf 140751649685542) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 140753863868428) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 8560090982201348735014) (lf 1237015)) (node (lf 7852154901) (lf 8264916056523206393896) (lf 7852154901) (lf 7852154901)) (node (lf 8855446076609772716176) (lf 1153002877594271752) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248985321) (lf 1153055654555844622) (lf 17248985321) (lf 17248985321))) (node (node (lf 104464276209806) (lf 1008918479804039244) (lf 8707718980185845383210) (lf 104464276209806)) (node (lf 35738356211759) (lf 918839882200645678) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 8560145008904202862600) (lf 6241820749) (lf 6241820749)) (node (lf 3375385) (lf 8707908119275567382548) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3539297) (lf 2097340) (lf 22541666230281)) (node (lf 8560118009301034123400) (lf 7526983234382605828120) (lf 9002947954557074407474) (lf 8560118009301034123400)) (node (lf 128107132035269) (lf 1008919572671791182) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960348811304) (lf 828759092217905164) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113809185431687) (lf 1008913529116033048) (lf 9002839860469435924516) (lf 113809185431687)) (node (lf 35737416622121) (lf 8264898036627138740254) (lf 1153055657777070142) (lf 35737416622121)) (node (lf 131405532684431) (lf 1062965522885083192) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 6125057700878335901710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 131954482479150) (lf 140750106181670) (lf 31337759285257)) (node (lf 101717107957927) (lf 8265006128515753967656) (lf 101717107957927) (lf 101717107957927)) (node (lf 679959) (lf 6789140484234552836104) (lf 679959) (lf 679959)) (node (lf 2056435) (lf 6567779561946705330196) (lf 2056435) (lf 2056435))) (node (node (lf 774711505958748292) (lf 8264825971336519286800) (lf 7674647272159237783600) (lf 774711505958748292)) (node (lf 175926223028280) (lf 918834384642457654) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709823844560) (lf 1044913185854963724) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227943) (lf 127554355527716) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 12617859114) (lf 1138823)) (node (lf 26940786663461) (lf 774698306382430224) (lf 8781505959779352690736) (lf 26940786663461)) (node (lf 581699) (lf 1008911876090232890) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1540108) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111941) (lf 3187075) (lf 130857722298476) (lf 110512261111941)) (node (lf 59926403964965) (lf 8264916047727113371672) (lf 7674728341350577111096) (lf 59926403964965)) (node (lf 13893197963) (lf 950349691261059092) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 1062950674377408524) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398537) (lf 774711505823563816) (lf 1153035864822644772) (lf 44533509398537)) (node (lf 132503030833297) (lf 1008893184392511518) (lf 9003083092232709718120) (lf 132503030833297)) (node (lf 62128917192781) (lf 9126903816) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363537) (lf 7010555459613533536270) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080595979) (lf 113260637044794) (lf 7010555475006696325162) (lf 2080595979)) (node (lf 31339772715033) (lf 7379562415175108132908) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843417) (lf 846770197561163784) (lf 1843417) (lf 1843417)) (node (lf 17248952513) (lf 6789194534027151147028) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3375433) (lf 130853695766576) (lf 2483134469)) (node (lf 31339370061833) (lf 79170474819600) (lf 8781713125362212110384) (lf 31339370061833)) (node (lf 1026932878448541828) (lf 900825484228100160) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 882795691481792524) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 107212047859728) (lf 6789167521225479897124) (lf 11476787339)) (node (lf 130304812884133) (lf 83568521330712) (lf 1153051259327840312) (lf 130304812884133)) (node (lf 130306155323595) (lf 950357388916310052) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315497005) (lf 140750642249740) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 94568939110444) (lf 7010555472807673069606) (lf 12013707411)) (node (lf 133602945163411) (lf 8855364983772758523934) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912724066449) (lf 6789041405042750504968) (lf 114912724066449) (lf 114912724066449)) (node (lf 9445818463007429755056) (lf 8781532962685419290638) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14765490324) (lf 107215269298240) (lf 7674674290458467172394) (lf 14765490324)) (node (lf 32439015923739) (lf 8855446056262632734764) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810587) (lf 8781451894593591590920) (lf 1810587) (lf 1810587)) (node (lf 3178765) (lf 8707691946493453205524) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3539285) (lf 127555697705016) (lf 10134560903)) (node (lf 128104984289445) (lf 8265069165716397735952) (lf 1098981675117740082) (lf 128104984289445)) (node (lf 57729796874249) (lf 8855355999663247949896) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 140748628738060) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863553039) (lf 819744752580083736) (lf 846774597486788644) (lf 43433863553039)) (node (lf 25841409253391) (lf 8265060162915189489688) (lf 1071971073140834384) (lf 25841409253391)) (node (lf 100949364644900102929465358) (lf 116011094638640) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503521126143666995246) (lf 90169483231246) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268893331) (lf 107214597963822) (lf 846777896155938854) (lf 10268893331)) (node (lf 7852040213) (lf 918826688060964904) (lf 7852040213) (lf 7852040213)) (node (lf 1728707) (lf 97865662087176) (lf 1728707) (lf 1728707)) (node (lf 16443449529) (lf 97866467393556) (lf 16443449529) (lf 16443449529))) (node (node (lf 319523) (lf 123151745450019) (lf 1153029268155433002) (lf 319523)) (node (lf 34638576148511) (lf 1080969471201902638) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843421) (lf 1153035862943596552) (lf 1843421) (lf 1843421)) (node (lf 3408159) (lf 9003074038853966594068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 130854635290686) (lf 79790579942186610048679940)) (node (lf 25841543503883) (lf 8855148807692109463576) (lf 9003056040948131495986) (lf 25841543503883)) (node (lf 128106595131529) (lf 950340894362599432) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 1062946276330831884) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 711647915559436422) (lf 878294296917508126) (lf 1044938478649671716) (lf 711647915559436422)) (node (lf 62126769446959) (lf 819741997224280094) (lf 1153035866970128452) (lf 62126769446959)) (node (lf 1071971074416623758) (lf 140751649882174) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 62129856716849) (lf 7231862345302922264590) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84628054252196339615170568) (lf 878307492667850806) (lf 8781532975879558823974) (lf 84628054252196339615170568)) (node (lf 101717107859607) (lf 918826688598081576) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 8560027915313891016712) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 208915397509212) (lf 7674584206371291693076) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 1026915284114751620) (lf 6715326490739862650896) (lf 9002812845468741419056) (lf 1026915284114751620)) (node (lf 106115691421881) (lf 7527136373262611120182) (lf 106115691421881) (lf 106115691421881)) (node (lf 843877) (lf 738671705165299724) (lf 843877) (lf 843877)) (node (lf 3195179) (lf 17181212708) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 129753781469226) (lf 1204363)) (node (lf 31339370061863) (lf 864770297587679248) (lf 8560172052492199690288) (lf 31339370061863)) (node (lf 1613893) (lf 109956800512058) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 15570108428) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3416479) (lf 6494001601647080685604) (lf 110512261243017)) (node (lf 59926672416781) (lf 927825091356901400) (lf 1153029269094957112) (lf 59926672416781)) (node (lf 59928551710789) (lf 14161412144) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 107764756545548) (lf 15906726059) (lf 15906726059))) (node (node (lf 114908697059465) (lf 819747502097350696) (lf 1153051257985663012) (lf 114908697059465)) (node (lf 132504104607889) (lf 864777995511398430) (lf 1153055660864077932) (lf 132504104607889)) (node (lf 53331750363153) (lf 828737101985054728) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057856721) (lf 8781442890692871716878) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 123156241842234) (lf 1153018273038991402) (lf 1302683)) (node (lf 35737953443865) (lf 8265006130714777223212) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777817) (lf 6789194527430081380360) (lf 1777817) (lf 1777817)) (node (lf 3162371) (lf 8707655917696434176020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 12617924658) (lf 4630814725)) (node (lf 97318121824421) (lf 7527136352371890192400) (lf 1153052358302613552) (lf 97318121824421)) (node (lf 13893181639) (lf 918839882737614912) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 1071946878649925644) (lf 15906676933) (lf 15906676933))) (node (node (lf 909820593553129611) (lf 89619862028304) (lf 8707628904894762926116) (lf 909820593553129611)) (node (lf 1062952877763674276) (lf 7527136356769936703512) (lf 882809993186279486) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 1044951123033391140) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823949) (lf 1062977062656868364) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 107213926907948) (lf 8707655927592038826022) (lf 1220629)) (node (lf 1089971177395601554) (lf 774711497971826728) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085524113) (lf 8781289765007005958152) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846315699) (lf 8781587005880947834894) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 1080971125838446656) (lf 1153022671085568042) (lf 10551960982613777399822)) (node (lf 11585104751532957909018) (lf 100061195714606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056395) (lf 8560117987306438590472) (lf 2056395) (lf 2056395)) (node (lf 3326221) (lf 855787293226024980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 17181376568) (lf 11208351879)) (node (lf 101716705222793) (lf 8855446040869469945872) (lf 7674728338052042227762) (lf 101716705222793)) (node (lf 99135754527527676485861384) (lf 1008916274136907848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1071984270166769830) (lf 103365501861900) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 43433863667727) (lf 864780748853870616) (lf 8707664933691781955620) (lf 43433863667727)) (node (lf 61026049810447) (lf 1008889885857841176) (lf 1071984267280367720) (lf 61026049810447)) (node (lf 131405666967755) (lf 950360688390766642) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194347) (lf 101164599672846) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671546515) (lf 107215269134382) (lf 8707691956389057855526) (lf 10671546515)) (node (lf 31339772796967) (lf 7084369471799921393704) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632900) (lf 114358336749576) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15638143161) (lf 107762072190996) (lf 15638143161) (lf 15638143161))) (node (node (lf 1368227) (lf 131954482479188) (lf 9003074050948594499626) (lf 1368227)) (node (lf 12953575607) (lf 112155823800366) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 1153051256106614792) (lf 778271) (lf 778271)) (node (lf 3522847) (lf 93469494558756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 79791760605869320014209028) (lf 3178861) (lf 129755526299716) (lf 79791760605869320014209028)) (node (lf 90068884532266470469812234) (lf 756688304174596120) (lf 1153051258925187122) (lf 90068884532266470469812234)) (node (lf 8560262142083443769540) (lf 1044951121154342920) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175145189) (lf 828760191729549324) (lf 16175145189) (lf 16175145189))) (node (node (lf 927828394321764486) (lf 89620801339422) (lf 140750106165284) (lf 927828394321764486)) (node (lf 62125695672337) (lf 86867056115742) (lf 8707908152260916215888) (lf 62125695672337)) (node (lf 53331750412365) (lf 1062965524495695952) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129454063665) (lf 6789149494732342476814) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 101715094462613) (lf 100066497560630) (lf 9002947947960004640806) (lf 101715094462613)) (node (lf 105015642742935) (lf 94561892679724) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 6494001586253917896712) (lf 1728711) (lf 1728711)) (node (lf 17249034479) (lf 1153011674492731412) (lf 17249034479) (lf 17249034479))) (node (node (lf 88859811120685952419553314) (lf 7600770206279531741200) (lf 7674674293757002055728) (lf 88859811120685952419553314)) (node (lf 141300197744825) (lf 900819986669961270) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892581) (lf 828743699054886924) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 101166210285606) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 127554489745446) (lf 90119)) (node (lf 127005875298439) (lf 756683905322778640) (lf 1153022671488221232) (lf 127005875298439)) (node (lf 141300197695665) (lf 1008906378532257846) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925351) (lf 140747420631052) (lf 1925351) (lf 1925351))) (node (node (lf 110511187370119) (lf 3375473) (lf 130855843250256) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 8264898033328603856920) (lf 936852088934760504) (lf 1053936882281627786)) (node (lf 8560262142083443753096) (lf 14161510412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1071954575231434764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898509) (lf 927848736225869854) (lf 8781532974780047196196) (lf 44531361898509)) (node (lf 91880723694654925561987088) (lf 7379517371482252951582) (lf 9003074071839315427408) (lf 91880723694654925561987088)) (node (lf 44535523123217) (lf 1071986467847127148) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192107241) (lf 6789167509130851991566) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 828746454143238280) (lf 105564055535674) (lf 1153051258119880742) (lf 828746454143238280)) (node (lf 855784546461073558) (lf 1080958476085477420) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288981) (lf 8560036922513145774088) (lf 6510288981) (lf 6510288981)) (node (lf 17181917374) (lf 6789167512429386874900) (lf 17181917374) (lf 17181917374)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 101166881374256) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 819734300911386640) (lf 8781587024572645507120) (lf 57727112241161)) (node (lf 125907840344261) (lf 1008919572671742010) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 747687700647411724) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3383707) (lf 7674593222366639472676) (lf 7379454317793767399558)) (node (lf 130304007577771) (lf 7527091320773662916632) (lf 1153035866164822072) (lf 130304007577771)) (node (lf 59929625468997) (lf 14161576004) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 17181409292) (lf 15772246187) (lf 15772246187))) (node (node (lf 936845489248256136) (lf 900827139132686376) (lf 6789167522324991524902) (lf 936845489248256136)) (node (lf 1080969475564830864) (lf 900806792530427934) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912858316945) (lf 140746615259144) (lf 114912858316945) (lf 114912858316945)) (node (lf 141303419314385) (lf 8707691943194918322190) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12684845205) (lf 900825489529700416) (lf 7674647268860702900266) (lf 12684845205)) (node (lf 12416639129) (lf 8265042159511796252716) (lf 12416639129) (lf 12416639129)) (node (lf 1007691) (lf 8560081958509419560968) (lf 1007691) (lf 1007691)) (node (lf 3350935) (lf 7674647256766074994708) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 129754318340146) (lf 13221666949)) (node (lf 97318121824393) (lf 7527172381168909221904) (lf 7674674294856513683506) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 8855365002464456196160) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 828753594659684364) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 734173610880778264) (lf 846773497975144484) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 7527172385566955733016) (lf 140750240579646) (lf 61026184060971)) (node (lf 1062970472298815690) (lf 950357389050527782) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218402152620) (lf 1099008059235991564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268876947) (lf 918841537910636588) (lf 846774597621006374) (lf 10268876947)) (node (lf 7852204083) (lf 7527046293573482151976) (lf 7852204083) (lf 7852204083)) (node (lf 8855378520966094717072) (lf 6789068426640514777096) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16443654372) (lf 8781713106670514438158) (lf 16443654372) (lf 16443654372))) (node (node (lf 105014031999119) (lf 1080973874818842696) (lf 1071960076816597034) (lf 105014031999119)) (node (lf 35738356244535) (lf 5637619758) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 936852085713534984) (lf 6510321749) (lf 6510321749)) (node (lf 3457297) (lf 1153029266679037972) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1122313) (lf 3473761) (lf 15839232108) (lf 1122313)) (node (lf 8560118009301034123428) (lf 711652307900809240) (lf 8560226096787239862322) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 1008918473160163404) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040680) (lf 1098971775351734284) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 87420906365067) (lf 89620398899224) (lf 8560118002699601379364) (lf 87420906365067)) (node (lf 1450033) (lf 756691602709479454) (lf 1153049060707205182) (lf 1450033)) (node (lf 131405532717255) (lf 116011094704184) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080995317913796814) (lf 129751902421006) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6715326495144419672198) (lf 123156241842222) (lf 882808892198256678) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 92364614352936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974937) (lf 6125057697579801018376) (lf 974937) (lf 974937)) (node (lf 140753059381432) (lf 134150351650836) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 88255274378863047984037892) (lf 684626312090026000) (lf 6789203556619568693296) (lf 88255274378863047984037892)) (node (lf 35738356228145) (lf 1080987063388209198) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 747675606019325964) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326245) (lf 104464611000356) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 96768432144426) (lf 1204357)) (node (lf 8486322021408760414342) (lf 8264898028930557345808) (lf 1062952877964492848) (lf 8486322021408760414342)) (node (lf 1153027620231119024) (lf 918839882200645690) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990891) (lf 11811553292) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 3506545) (lf 130857453863016) (lf 110510650499205)) (node (lf 26941055131661) (lf 7084324427007554584600) (lf 7674701319752812838968) (lf 26941055131661)) (node (lf 15772262603) (lf 17181597708) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 882806686598234124) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175837705) (lf 1008913529518686238) (lf 8707800041680603316260) (lf 26939175837705)) (node (lf 97318390276241) (lf 900806791725006878) (lf 1153055658985029712) (lf 97318390276241)) (node (lf 53331750395977) (lf 140753461993582) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 8781415869095107444750) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 972878684850667656) (lf 109964249595962) (lf 6567833617236861780010) (lf 972878684850667656)) (node (lf 3825655833) (lf 864785690750566444) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 6494019600652427411464) (lf 6510288921) (lf 6510288921)) (node (lf 2105569) (lf 9002776801278559600660) (lf 2105569) (lf 2105569)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 114361021104176) (lf 2483101701)) (node (lf 31338833158153) (lf 864770297587777552) (lf 8781695110963702595632) (lf 31338833158153)) (node (lf 918844288368394372) (lf 1080987063388209210) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 828752495148040204) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 107212047761424) (lf 1153012775078117412) (lf 2885787659)) (node (lf 103915728511141) (lf 864774695634288664) (lf 1153049060304551992) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 15973638254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 1044942872669356044) (lf 7584194637) (lf 7584194637))) (node (node (lf 82814444134824463330082835) (lf 1008898686447255592) (lf 6567833615037838524454) (lf 82814444134824463330082835)) (node (lf 3691405331) (lf 8265060166213724373022) (lf 3691405331) (lf 3691405331)) (node (lf 123709085573265) (lf 6272532570977943535624) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107210014928) (lf 1071960074937548814) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120958896783508) (lf 927847087293972544) (lf 1153019372550635562) (lf 120958896783508)) (node (lf 12416524441) (lf 8265069181109560524844) (lf 12416524441) (lf 12416524441)) (node (lf 1810643) (lf 7231925392399170682888) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 846777894947979284) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 104465953177656) (lf 2617319431)) (node (lf 128104447402121) (lf 7600977371862391160848) (lf 1153022671622438962) (lf 128104447402121)) (node (lf 44535120437257) (lf 7600977402648716738632) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 1062940778772611084) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 878296495538143256) (lf 9002803831672416895012) (lf 1171471)) (node (lf 34637904994319) (lf 8855337958876459368472) (lf 140750643232836) (lf 34637904994319)) (node (lf 61028331806735) (lf 140748629205030) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080994217999302828) (lf 6789068429939049660430) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2080579607) (lf 1008913530458210348) (lf 8781451911086266007590) (lf 2080579607)) (node (lf 3825508373) (lf 8855211866882985787432) (lf 3825508373) (lf 3825508373)) (node (lf 696403) (lf 90169080578056) (lf 696403) (lf 696403)) (node (lf 17248985305) (lf 90169885884436) (lf 17248985305) (lf 17248985305))) (node (node (lf 104464276177038) (lf 1080976073842098252) (lf 1153025969620500522) (lf 104464276177038)) (node (lf 35738356211743) (lf 927847081589604398) (lf 35738356211743) (lf 35738356211743)) (node (lf 761941) (lf 1153025967338799112) (lf 761941) (lf 761941)) (node (lf 3408153) (lf 8781695095570539806740) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3162467) (lf 114361960628286) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 7600770210677578252312) (lf 1153035865762168882) (lf 8560118009301034107016)) (node (lf 114912455598217) (lf 8855446074954330406990) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282160193960214593576) (lf 103365904564236) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113810124972175) (lf 1080953530968047640) (lf 1153022670682914852) (lf 113810124972175)) (node (lf 26941189333009) (lf 7084324430306089467934) (lf 8707800059272789360708) (lf 26941189333009)) (node (lf 1071971074416656582) (lf 1071972722139840568) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946225) (lf 6493992582353198022670) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330428896601853558792) (lf 100066497347638) (lf 8560145025396877279270) (lf 10330428896601853558792)) (node (lf 101717107957911) (lf 8855301938875533361192) (lf 101717107957911) (lf 101717107957911)) (node (lf 974919) (lf 846766899026231304) (lf 974919) (lf 974919)) (node (lf 2056427) (lf 6789140490831622602772) (lf 2056427) (lf 2056427))) (node (node (lf 1026915284316102818) (lf 8855121781696298680336) (lf 8560090987698906873904) (lf 1026915284316102818)) (node (lf 175926223028272) (lf 100061195747382) (lf 175926223028272) (lf 175926223028272)) (node (lf 140752589652184) (lf 1071934784021839884) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309863) (lf 129753378816036) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 104465013653546) (lf 1204359)) (node (lf 31338833174565) (lf 8264916043329066860560) (lf 9002866888664269963312) (lf 31338833174565)) (node (lf 1614019) (lf 1080969471201902650) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 12751192076) (lf 1990819) (lf 1990819))) (node (node (lf 92919001391241) (lf 3219847) (lf 134156257230956) (lf 92919001391241)) (node (lf 59926403964941) (lf 819738698689396760) (lf 8560172056890246201400) (lf 59926403964941)) (node (lf 15772246155) (lf 14161313828) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 1098979471933243404) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 878296496611885096) (lf 8781695104366632828964) (lf 10035389090457605750796)) (node (lf 106114751733905) (lf 1080950779504181278) (lf 1153052362060709992) (lf 106114751733905)) (node (lf 53331750395921) (lf 738665108095467528) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363505) (lf 7231916388498450808846) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959676955) (lf 10939433018) (lf 7231916403891613597738) (lf 3959676955)) (node (lf 4362543145) (lf 7527136367765052981292) (lf 4362543145) (lf 4362543145)) (node (lf 15101272217) (lf 7010528434717234380808) (lf 15101272217) (lf 15101272217)) (node (lf 17248952545) (lf 7231916391796985692180) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 134152230699056) (lf 4630618117)) (node (lf 57728186064937) (lf 1008885487811117072) (lf 9003074054247129382960) (lf 57728186064937)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 936838887815544844) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 864780748316999696) (lf 846770199440212004) (lf 13624270987)) (node (lf 846773498580123812) (lf 1008889885857628184) (lf 9003083065844430651448) (lf 846773498580123812)) (node (lf 130305886871749) (lf 950360687451242532) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 1044949469739221004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013723795) (lf 107213926809644) (lf 7231916401692590342182) (lf 12013723795)) (node (lf 100067571941522) (lf 1008893184392724510) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709085556881) (lf 846754804398145544) (lf 123709085556881) (lf 123709085556881)) (node (lf 1990771) (lf 1153029266276384782) (lf 1990771) (lf 1990771))) (node (node (lf 1302559) (lf 1008911880586788928) (lf 8560118005998136262698) (lf 1302559)) (node (lf 67623924949035) (lf 100059450884142) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728715) (lf 9002812823478508863496) (lf 1728715) (lf 1728715)) (node (lf 3195149) (lf 8781478922788425629716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 129754720993336) (lf 11208302727)) (node (lf 101716168319113) (lf 8855364976076177129488) (lf 140750106279986) (lf 101716168319113)) (node (lf 99135164195684672269221896) (lf 927851480038883400) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911047) (lf 792726996127137804) (lf 16040911047) (lf 16040911047))) (node (node (lf 43432789794827) (lf 878301993096364056) (lf 7231925407792333471780) (lf 43432789794827)) (node (lf 61026049810471) (lf 8855355973274968883224) (lf 1098992670905106512) (lf 61026049810471)) (node (lf 100949364644900102929432590) (lf 1044951123838697520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110620845065368920025317422) (lf 91268994875406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671562903) (lf 10939220014) (lf 7231952430489609371686) (lf 10671562903)) (node (lf 1387172460663029780) (lf 1008898681950552104) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1990867) (lf 101164197019656) (lf 1990867) (lf 1990867)) (node (lf 17248887001) (lf 101165002326036) (lf 17248887001) (lf 17248887001))) (node (node (lf 352291) (lf 123156241842260) (lf 1153035865225297962) (lf 352291)) (node (lf 34638576082975) (lf 918844280247222318) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810637) (lf 8781695088973470040072) (lf 1810637) (lf 1810637)) (node (lf 3440927) (lf 1153051256911921172) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3228009) (lf 134153170223166) (lf 79791760605864921497911300)) (node (lf 58827026571307) (lf 6346436649659320827928) (lf 1153049059901898802) (lf 58827026571307)) (node (lf 128107668971721) (lf 14161084424) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257865) (lf 1071953475719790604) (lf 15638257865) (lf 15638257865))) (node (node (lf 7600770206283894702214) (lf 107212987285534) (lf 1062952877159186468) (lf 7600770206283894702214)) (node (lf 62125695688721) (lf 86865311285278) (lf 1153049061109858372) (lf 62125695688721)) (node (lf 1071970524325265550) (lf 950373883738456132) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 62129722695761) (lf 8560027918612425900046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330573028832560988168) (lf 900827140072210486) (lf 1153029267886997542) (lf 10330573028832560988168)) (node (lf 105015642841255) (lf 927833887852838952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777875) (lf 8781388844198808289288) (lf 1777875) (lf 1777875)) (node (lf 208915397443676) (lf 8707601874500905631764) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 1368103) (lf 711647909854298128) (lf 1153019372953288752) (lf 1368103)) (node (lf 106115691421873) (lf 864791189650931766) (lf 106115691421873) (lf 106115691421873)) (node (lf 876645) (lf 765693303332175884) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 93469628776486) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 130853293113386) (lf 1335435)) (node (lf 26940786663433) (lf 900799095143514128) (lf 8707746005082144538672) (lf 26940786663433)) (node (lf 46734412161093) (lf 1008916274136809530) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 15838576652) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3441021) (lf 6567788577942053109796) (lf 6198790635083801870468)) (node (lf 59926403915789) (lf 83568521232408) (lf 8560226100085774745656) (lf 59926403915789)) (node (lf 59928551710733) (lf 14161428530) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846282987) (lf 114361826410508) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559503) (lf 878301994170105896) (lf 9003083054849314373668) (lf 114910844559503)) (node (lf 864788446778294416) (lf 8265006123018195828766) (lf 1153055660998295662) (lf 864788446778294416)) (node (lf 62127843385361) (lf 103363219914760) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507057856689) (lf 6789203537927871021070) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 123151745310778) (lf 6789203553321033809962) (lf 1269907)) (node (lf 106115288719513) (lf 8855301941074556616748) (lf 106115288719513) (lf 106115288719513)) (node (lf 761931) (lf 846773496096096264) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 8781442893991406600212) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 104465550524466) (lf 10000343173)) (node (lf 101716168335525) (lf 7600923328666862616592) (lf 1153055656837546032) (lf 101716168335525)) (node (lf 15503794375) (lf 8265060184905422045248) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 1098968476816801804) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626571) (lf 107212048072720) (lf 9002776810074652622884) (lf 42332338626571)) (node (lf 1062952877965025444) (lf 7600923333064909127704) (lf 936853188714823742) (lf 1062952877965025444)) (node (lf 130306960629957) (lf 1062939679261351972) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823917) (lf 1071984262045827084) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46730922074131) (lf 864785690750451747) (lf 8781442903887011250214) (lf 46730922074131)) (node (lf 133052920774802) (lf 6715389554328785485864) (lf 133052920774802) (lf 133052920774802)) (node (lf 132505178546321) (lf 9002650693891923230728) (lf 132505178546321) (lf 132505178546321)) (node (lf 1126034063570387122) (lf 1153035863346249742) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10551960982613777367054) (lf 918844286085726280) (lf 882808892466692138) (lf 10551960982613777367054)) (node (lf 11585104751532957843482) (lf 1008906378532012078) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1663131) (lf 8707691939896383438856) (lf 1663131) (lf 1663131)) (node (lf 3162383) (lf 1098981673104474132) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 12752224318) (lf 13355835527)) (node (lf 128105521225897) (lf 6198817661073102192664) (lf 8560172053591711318066) (lf 128105521225897)) (node (lf 114912455614661) (lf 1080973869248577608) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 855777391849848844) (lf 1908841) (lf 1908841))) (node (node (lf 81604190059559036492267526) (lf 878307490654584856) (lf 9002812838871671652388) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 1080947480969510936) (lf 140753059151976) (lf 34637770711055)) (node (lf 114912858300559) (lf 950373882530496562) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 12617629710) (lf 16175194343) (lf 16175194343))) (node (node (lf 12282159251) (lf 109964249595950) (lf 8781478932684030279718) (lf 12282159251)) (node (lf 34638441930775) (lf 8264961092519480180776) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762089264516544363790356) (lf 127552476479496) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753864818904) (lf 114359142055956) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1400995) (lf 1080987066810892384) (lf 1153051258388316202) (lf 1400995)) (node (lf 12953575583) (lf 1008918473160097838) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1153052355618258952) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 96768029491236) (lf 3178789) (lf 3178789)))) (node (node (node (lf 84122371432583) (lf 3244397) (lf 134153572876356) (lf 84122371432583)) (node (lf 129204227498123) (lf 7084306412609045069848) (lf 1153052358436831282) (lf 129204227498123)) (node (lf 7969930299079227113608) (lf 1098994316682887176) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 882803388063301644) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394254614662) (lf 107212987383838) (lf 8560145024297365651492) (lf 927828394254614662)) (node (lf 35737416572945) (lf 1008893184392413214) (lf 8781695128555888640080) (lf 35737416572945)) (node (lf 62127843434573) (lf 1062977069569114216) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510992464) (lf 846767998940528654) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 101715094462601) (lf 107214598209590) (lf 1153035864956862502) (lf 101715094462601)) (node (lf 855785096552530086) (lf 864785690750468140) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1728663) (lf 6567788562548890320904) (lf 1728663) (lf 1728663)) (node (lf 17249034431) (lf 6789149498030877360148) (lf 17249034431) (lf 17249034431))) (node (node (lf 88859811084653856798556166) (lf 711647911599128592) (lf 8560118009296671146032) (lf 88859811084653856798556166)) (node (lf 141300197744817) (lf 8265042165009354391606) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 882786895388639244) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 12617826342) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 129753513033766) (lf 77978150488493595035746308)) (node (lf 819747502366670982) (lf 756683906128085008) (lf 882808892869345328) (lf 819747502366670982)) (node (lf 869299194305118384) (lf 1080963973643927606) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990887) (lf 11006148620) (lf 1990887) (lf 1990887))) (node (node (lf 110512261111943) (lf 3408241) (lf 134154378182736) (lf 110512261111943)) (node (lf 128654337392778) (lf 774702701878804504) (lf 1062952878501363768) (lf 128654337392778)) (node (lf 1663051) (lf 116012436029452) (lf 1663051) (lf 1663051)) (node (lf 16175145161) (lf 1098976173398310924) (lf 16175145161) (lf 16175145161))) (node (node (lf 26939175854089) (lf 89620801552414) (lf 9002893903664964468772) (lf 26939175854089)) (node (lf 91882494649641645491191848) (lf 819741999237611550) (lf 1153051260938453072) (lf 91882494649641645491191848)) (node (lf 62128917192783) (lf 1099008065611399276) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363565) (lf 846770197963816974) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 972861642219094152) (lf 105557613084730) (lf 9003083055948826001446) (lf 972861642219094152)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 8707610875103090622472) (lf 5973385289) (lf 5973385289)) (node (lf 17181819070) (lf 7231889370199221420052) (lf 17181819070) (lf 17181819070)))) (node (node (node (lf 1089541) (lf 3178821) (lf 12617908272) (lf 1089541)) (node (lf 31339370061861) (lf 7084369458605781860368) (lf 9002947953457562779696) (lf 31339370061861)) (node (lf 112713432342661) (lf 1080977167783411770) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 765702099425329164) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 878285499884830736) (lf 8560036937906308562980) (lf 7379454317793767399556)) (node (lf 103915460059301) (lf 7600878297068635340824) (lf 8707908139066776682552) (lf 103915460059301)) (node (lf 51132458639373) (lf 14161674320) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 1062953972912341004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114361021636750) (lf 918841537642201128) (lf 8560054953404329705510) (lf 114361021636750)) (node (lf 8855301943827363070096) (lf 8265042151815214858270) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132505178595529) (lf 78074452492296) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314353) (lf 8781478919489890746382) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14832607381) (lf 900827140743299136) (lf 8560090984400371990570) (lf 14832607381)) (node (lf 106115288604825) (lf 7600977387255553949740) (lf 106115288604825) (lf 106115288604825)) (node (lf 614427) (lf 8707655911099364409352) (lf 614427) (lf 614427)) (node (lf 3514795) (lf 8707664924895688933396) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221798021) (lf 3539279) (lf 134152364916786) (lf 13221798021)) (node (lf 128104984289447) (lf 7600959357463881646096) (lf 8560118010396182773810) (lf 128104984289447)) (node (lf 1646665) (lf 1008911876090396736) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 103365233393676) (lf 1892455) (lf 1892455))) (node (node (lf 9887797121270329483274) (lf 878288798956634136) (lf 7674638258362913259556) (lf 9887797121270329483274)) (node (lf 34637904994343) (lf 7600959361861928157208) (lf 936856487249707076) (lf 34637904994343)) (node (lf 1062970472097464516) (lf 1044951123167608870) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 140753326931980) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10268876933) (lf 94568939421740) (lf 7010564480006927826982) (lf 10268876933)) (node (lf 3422855189) (lf 7600833269868454576168) (lf 3422855189) (lf 3422855189)) (node (lf 8855446076609906966672) (lf 8707529810309797806088) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986896951) (lf 1153051256509267982) (lf 7986896951) (lf 7986896951))) (node (node (lf 87421510402190) (lf 112161125466188) (lf 140750106214442) (lf 87421510402190)) (node (lf 35738356244527) (lf 123151745237038) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510321741) (lf 1044938476770623496) (lf 6510321741) (lf 6510321741)) (node (lf 3522833) (lf 8707800032884510294036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134925950983) (lf 3490145) (lf 15973449838) (lf 40134925950983)) (node (lf 8560081976655523119240) (lf 7084261376612771282968) (lf 8707800049377184710706) (lf 8560081976655523119240)) (node (lf 128106595147913) (lf 1080976068271833164) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 140748897206284) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 113809185431691) (lf 107212584943640) (lf 8707691955289546227748) (lf 113809185431691)) (node (lf 26941189365777) (lf 7084306415907579953182) (lf 1153051259730493502) (lf 26941189365777)) (node (lf 113813078204559) (lf 950373882933149752) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 130851414065166) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 123158389325870) (lf 936852087726800934) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 1008898681950650408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729111) (lf 6493992579054663139336) (lf 729111) (lf 729111)) (node (lf 2056315) (lf 17181081620) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 7526956208386795044880) (lf 7010564485504485965872) (lf 95119098552453)) (node (lf 1441187619047669808) (lf 864791188308705334) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 801718802353078284) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162407) (lf 107763145932836) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 97867943788586) (lf 1335429)) (node (lf 1035927981061849222) (lf 8855193839290336739344) (lf 1071960077219250224) (lf 1035927981061849222)) (node (lf 1153027620096901296) (lf 927847081589604410) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 11945787404) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3252619) (lf 134155988795496) (lf 92919001325701)) (node (lf 59926672416811) (lf 7379472332187444281368) (lf 8560145035292481929272) (lf 59926672416811)) (node (lf 13758980235) (lf 140751649488910) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 936849882931986444) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 1080953531370700830) (lf 8781587017975575740452) (lf 44531361882121)) (node (lf 132503030833321) (lf 918821190502924318) (lf 8781713156148537688168) (lf 132503030833321)) (node (lf 62127843418185) (lf 140753864646772) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074449) (lf 1153014972625010702) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 972878684850651272) (lf 112161125400634) (lf 6789194546121779052586) (lf 972878684850651272)) (node (lf 35737953558569) (lf 94563637608492) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973286937) (lf 6567806576947399835656) (lf 5973286937) (lf 5973286937)) (node (lf 2105537) (lf 1153014973027663892) (lf 2105537) (lf 2105537)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 127555160834096) (lf 4630585349)) (node (lf 57728185999397) (lf 900799095143612432) (lf 9003056039848619868208) (lf 57728185999397)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 103365099159564) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 819744752043212816) (lf 6494019616045590200356) (lf 2885804043)) (node (lf 130304007577765) (lf 900803493190123544) (lf 8781713129760258621496) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 2097363) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194605) (lf 1071964470836232204) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 1008913530189774888) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 7717969971) (lf 927828390294700062) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595473) (lf 6493893499862860808200) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014896) (lf 8560145012202737745934) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14765490330) (lf 927848738507571264) (lf 846777896424374314) (lf 14765490330)) (node (lf 864792845495894168) (lf 1008900880974118956) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 8560090965708674318344) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 7231952420594004721684) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617368583) (lf 3473749) (lf 107764488110136) (lf 2617368583)) (node (lf 101716705222821) (lf 8265060158517142978576) (lf 855787295239290930) (lf 101716705222821)) (node (lf 48933166948361) (lf 918844280784126024) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040927463) (lf 1071947978161569804) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 89620398587928) (lf 1153018272636338212) (lf 25840603766799)) (node (lf 61026184060943) (lf 7600977376260437671960) (lf 1044949475376562256) (lf 61026184060943)) (node (lf 100949364644900102929465414) (lf 950357389721616432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 8707529813608332689422) (lf 1957999) (lf 1957999))) (node (node (lf 3691192343) (lf 1080971124496269356) (lf 9002812839971183280166) (lf 3691192343)) (node (lf 7852204069) (lf 92362869424168) (lf 7852204069) (lf 7852204069)) (node (lf 942163) (lf 93467615510536) (lf 942163) (lf 942163)) (node (lf 17248985273) (lf 93468420816916) (lf 17248985273) (lf 17248985273))) (node (node (lf 855771350710796430) (lf 113262784577614) (lf 8560172049193664806954) (lf 855771350710796430)) (node (lf 35738356146207) (lf 105558753935406) (lf 35738356146207) (lf 35738356146207)) (node (lf 761933) (lf 1153029265873731592) (lf 761933) (lf 761933)) (node (lf 3424537) (lf 1153049057888632852) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3309923) (lf 127556100358206) (lf 40134926016521)) (node (lf 1400875) (lf 711652309645639704) (lf 8707908135768241799218) (lf 1400875)) (node (lf 128107668906181) (lf 1080987063388209236) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145191) (lf 882802288551657484) (lf 16175145191) (lf 16175145191))) (node (node (lf 113810124955787) (lf 1080971123154092056) (lf 855787294299766820) (lf 113810124955787)) (node (lf 62125695688745) (lf 774706002963824670) (lf 8781587035567761784900) (lf 62125695688745)) (node (lf 936862535504150670) (lf 1098994319904112696) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856913489) (lf 6789140487533087719438) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10330573011789929414664) (lf 107214597996598) (lf 1153025969352065062) (lf 10330573011789929414664)) (node (lf 105015777091751) (lf 7527172394363048755240) (lf 105015777091751) (lf 105015777091751)) (node (lf 581655) (lf 7010501413119470108680) (lf 581655) (lf 581655)) (node (lf 1711434936395595868) (lf 846766899831537684) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8412490009117514285188) (lf 6198817656675055681552) (lf 8707664940288851722288) (lf 8412490009117514285188)) (node (lf 1441187619047669808) (lf 1008906378532044854) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 140752589652176) (lf 140747017928716) (lf 140752589652176) (lf 140752589652176)) (node (lf 3326247) (lf 130852890460196) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 107763548586026) (lf 1335431)) (node (lf 22542605918217) (lf 819734300642885648) (lf 1153025970023153712) (lf 22542605918217)) (node (lf 1630403) (lf 918844280247222330) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 13153894412) (lf 1597603) (lf 1597603))) (node (node (lf 110511187435657) (lf 3375485) (lf 17181802604) (lf 110511187435657)) (node (lf 26941055082509) (lf 83566776401944) (lf 8707746009480191049784) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 14161330214) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846266603) (lf 140749836845068) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750792) (lf 92369915854888) (lf 1153049058962374692) (lf 10035389090457605750792)) (node (lf 132504104607913) (lf 7527136360068471586846) (lf 1153055660595642472) (lf 132504104607913)) (node (lf 62127843418129) (lf 792708304429219848) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507191877809) (lf 8560081961807954444302) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644179) (lf 13086916666) (lf 8707655929791062081578) (lf 3959644179)) (node (lf 4362543129) (lf 7600923344060025405484) (lf 4362543129) (lf 4362543129)) (node (lf 1777865) (lf 1153014972222357512) (lf 1777865) (lf 1777865)) (node (lf 17248952513) (lf 7674638249566820237332) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 17181311024) (lf 2483200005)) (node (lf 57727649128457) (lf 1080943082922786832) (lf 1153051258790969392) (lf 57727649128457)) (node (lf 5302198343) (lf 8855337980866691924032) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 1044925280483049484) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 878307490117713936) (lf 7010528450110397169700) (lf 11476885643)) (node (lf 1062946280693907620) (lf 1080947480969297944) (lf 1153052358839484472) (lf 1062946280693907620)) (node (lf 121510062301381) (lf 116011094540324) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057873069) (lf 1098992666072973324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013756563) (lf 819749701120606252) (lf 7674638259462424887334) (lf 12013756563)) (node (lf 133053122240674) (lf 1080950779504394270) (lf 133053122240674) (lf 133053122240674)) (node (lf 132505178579089) (lf 7010402333927667777544) (lf 132505178579089) (lf 132505178579089)) (node (lf 16846332147) (lf 8560226076996030562318) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960965571011592206) (lf 1008913531800387648) (lf 8707691958588081111082) (lf 10551960965571011592206)) (node (lf 11584834533905444192282) (lf 864791188308672558) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056403) (lf 1153019370268934152) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 9002839851673342902292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 130854232637496) (lf 13355786375)) (node (lf 128105521160357) (lf 1008885487811330064) (lf 7674701316454277955634) (lf 128105521160357)) (node (lf 99135754527523827993837576) (lf 8265069196502723313736) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040911015) (lf 801734195516096524) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 89620398686232) (lf 7674647265562168016932) (lf 25840603750407)) (node (lf 34637770743823) (lf 8265069170114444247064) (lf 140751448539216) (lf 34637770743823)) (node (lf 100949364644899552838074382) (lf 1062965522348212272) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13503521126143666798638) (lf 96766553096206) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10268893319) (lf 13086703662) (lf 7674674288259443916838) (lf 10268893319)) (node (lf 1499191) (lf 1080956277062221864) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 12617580552) (lf 1728659) (lf 1728659)) (node (lf 17248886969) (lf 12617678868) (lf 17248886969) (lf 17248886969))) (node (node (lf 417827) (lf 123151745450051) (lf 9003056036550084984874) (lf 417827)) (node (lf 34638307647519) (lf 1008916274136809518) (lf 34638307647519) (lf 34638307647519)) (node (lf 794719) (lf 9003056017858387312648) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 1153055654958497812) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869319544422404) (lf 3309929) (lf 17181425726) (lf 79791760605869319544422404)) (node (lf 90067113590792198824411146) (lf 756688303369289752) (lf 8781713126461723738162) (lf 90067113590792198824411146)) (node (lf 119311039013001) (lf 950349690455752712) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257833) (lf 1098975073886666764) (lf 15638257833) (lf 15638257833))) (node (node (lf 927820697673220230) (lf 819744752982736926) (lf 1071960076413943844) (lf 927820697673220230)) (node (lf 26941055115281) (lf 864777994169073694) (lf 1153051260133146692) (lf 26941055115281)) (node (lf 1712209) (lf 1062965523690389572) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 8781388847497343172622) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573028832560971784) (lf 927841589735833654) (lf 8560226090190170095654) (lf 10330573028832560971784)) (node (lf 105015642841239) (lf 1080956277062533160) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 1153011673687425032) (lf 1777863) (lf 1777863)) (node (lf 1711434936395595868) (lf 8781388850795878055956) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 30239724216359) (lf 7084261372214724771856) (lf 846777896827027504) (lf 30239724216359)) (node (lf 141300197744829) (lf 8265006136212335362102) (lf 141300197744829) (lf 141300197744829)) (node (lf 876647) (lf 792714901499052044) (lf 876647) (lf 876647)) (node (lf 3309867) (lf 96768163708966) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597579) (lf 3473729) (lf 134151828045866) (lf 1597579)) (node (lf 57727649128487) (lf 79170474721296) (lf 1153029268558086192) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 1080973869248479290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 15972810764) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3473789) (lf 6789149506826970382372) (lf 7379382255801213173892)) (node (lf 11068532859376786243596) (lf 1008889885857529880) (lf 8707800052675719594040) (lf 11068532859376786243596)) (node (lf 59928820162629) (lf 14161477688) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 127555966140428) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844559497) (lf 107213658472488) (lf 1153052357497307172) (lf 114910844559497)) (node (lf 1080969475564863656) (lf 8855301933377975222302) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62128917192721) (lf 882780298318807048) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419347153) (lf 8560090969007209201678) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269899) (lf 123158389325882) (lf 846774597889441834) (lf 1269899)) (node (lf 12953526455) (lf 7527172396562072010796) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 7010555456314998652936) (lf 1007709) (lf 1007709)) (node (lf 3227907) (lf 9002803822876323872788) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 107764085456946) (lf 11074084997)) (node (lf 92919941079177) (lf 864770298930003984) (lf 846777896961245234) (lf 92919941079177)) (node (lf 13490512007) (lf 8855355995265201438784) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 140748494503948) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 1008913528579162128) (lf 1153014974101405732) (lf 42334217707533)) (node (lf 26941189349415) (lf 864774696976515096) (lf 1044939579771912254) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 1062965521542905892) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057627309) (lf 1099005860212703244) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425491) (lf 864785697394393132) (lf 9002803832771928522790) (lf 5704425491)) (node (lf 1089971177395601554) (lf 774711498777133096) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132506252353681) (lf 6272559592575707807752) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007157) (lf 8707908115977032499214) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 918844288233209928) (lf 936852087995236394) (lf 86441664369572064459407374)) (node (lf 12953559213) (lf 105557411708974) (lf 12953559213) (lf 12953559213)) (node (lf 2056347) (lf 9002839845076273135624) (lf 2056347) (lf 2056347)) (node (lf 3293455) (lf 7674701299961603538964) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 13154877508) (lf 11208417415)) (node (lf 128104984289417) (lf 6346391613663047041048) (lf 8707746006181656166450) (lf 128104984289417)) (node (lf 128106595147973) (lf 8855446071655795523656) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227497) (lf 882798990016725004) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723237347941498886) (lf 900827138058944536) (lf 1153019372147982372) (lf 81605370723237347941498886)) (node (lf 61027123585063) (lf 8855446045267516456984) (lf 1071986466303623276) (lf 61027123585063)) (node (lf 131405666967751) (lf 1044951123972915250) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 104463134605326) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546503) (lf 112163272884270) (lf 9002839861568947552294) (lf 10671546503)) (node (lf 34638307680295) (lf 864783491727310888) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 129751499767816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753864818872) (lf 127553281785876) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1466531) (lf 1080987068958376032) (lf 9003083058147849257002) (lf 1466531)) (node (lf 12819292319) (lf 1008919572671741998) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 1153055654153191432) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195173) (lf 97867541135396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 92918464454791) (lf 3309933) (lf 17181474884) (lf 92918464454791)) (node (lf 94569476931722) (lf 7527028270378879615000) (lf 1153055656971763762) (lf 94569476931722)) (node (lf 8560226109437932765320) (lf 140751649439752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 936846584397053964) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1187857) (lf 864780749256523806) (lf 8707718976887310499876) (lf 1187857)) (node (lf 62126769446953) (lf 1080950779504082974) (lf 9003056057440805912656) (lf 62126769446953)) (node (lf 44535523155985) (lf 1071984268823871592) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510795824) (lf 7674593210272011567118) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715094446217) (lf 1008906383028650038) (lf 8781695105466144456742) (lf 101715094446217)) (node (lf 855785096552530070) (lf 918828887084220460) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1630359) (lf 6789149491433807593480) (lf 1630359) (lf 1630359)) (node (lf 17248936127) (lf 1153012774004375572) (lf 17248936127) (lf 17248936127))) (node (node (lf 88859811120682653817520134) (lf 8264852992934283558928) (lf 8707691961886615994416) (lf 88859811120682653817520134)) (node (lf 106115557171377) (lf 918834385179476022) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990885) (lf 1044916484389896204) (lf 1990885) (lf 1990885)) (node (lf 3211569) (lf 104464745218086) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p35023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c37883eca8e71b6c36e8618a8e3166c0c4546f871a0d92a36c8a510bd51ae3e881b887b30f640b081c8a8d301f4a33c08926a550ae2cd942aa6d3057c9b45465834603940e3546386062d32a19c5890a9a50caa30d33128bf0faca2ec86728b721a441054598b2e1a1c3b247998b261e62a2bc58d0bc551560ca87690bb6054419583d30776204444d87d303714cb69968b48a8a70f8c1e05451828e0514012544f8ba6164c3c685eca89b2cf4570944b82c24cbaa24c5d30bd94cb699683c0a88f10ec2415445a6961dcaa21c89b113150d62c4854d0b8a50d2a20c5db079206540dc532d967e1da42e6854d0e7e4cb42c1859b288229d2996c5cd167e153439f879916961614a1f8ae1265a29d4a1ac143286950fe3cc8b4b0b0a1da42e6854d288629d41d58155031204eca1f54438b0a1da42e6854d2883050ca1f47998ba61e642f6543f8abe50f6428886911421dcaa1dc77326964cc2a1cc32b07752136448884ca86f15342c294358abe4d3c99854338abe05c4a18c84b11361f32a17c15503114d2e9a58898a85b19bc30c876d0db61e0a996c3ab0b364cb2a15c15903114cb659f8769032a176c3c787650c661d143b5878507860f6c59e832b0776204444d87d3265950a63b48b3ea84b0f34a12942787120faaa12c5db1032206c452889b0fa2226499985a90ee5508e43487d8a8430faca0fc7d1114a20629f2c15906fd125624a85c083cb00ec0f247e780ea1f9c44987a88cb3076c32c93e4a80b076c2c0865928094de6306861126f1507631c86caa83702dc2e054198b2e1602a0bc69b0501505630686c4a827166c3b1538983be4e22a08c69305b602bc13c540f8ca6091c9e3540d80b21602a05c0af05a609e2a04c1df06ea0822a03c5970d161d8aa02c0610415500e0598282a80310442548422a7ff1fc43ee53fd83be1ce419d482d90ba20b29fdc0ff01814fe69e087dca7ef077c2ff833aa7eb192c33453f387f20c929f8c43f00494fbe05680c8a7db10442ac8420867f077c00a833ea7d702ac08180c0a7d31b9c36153e78c661a32237c46f0d194f96030820ca7c719642c053e1808a4d6a9efc739066d21d64478874a7bb1a5436253db888e12649d147b5912a1ed29ecc7f50f424dda3cdc79b000d1e763ce8006a7af18f436253d58c921bc433253d38d461702991c1d9264512f625e84b50b814f462dd84c483e3076431b81f0a79f18f49e6c1d903e110ce20a8432a79701842c053c98c9e1a329bfc69103aa02b4254937ea78f016c10553c5840e08240098605050d4f0e32081ed83b207b29bfd37f04f14e4e01a80ad09524e169c986b4910307649c247a58f4a22029e0c8930fcd4efe0ec80470c8607c23f5c625082200d4254874308451e863d087eaa77b13a42e053bb8d864ee634b86990b814ede0d385c0a76b1f9c44987fca76718640128205004a4ec60b1838283e70764320873903e6003419d53af8fd21fce44a87f2a73708ec0ec93af03de17ec2fe939aa75f0024005820b0c0a0a0a9d6c69b05054eae39086c4a753076400581f2a74f07640f953a58fe21eca366c1d90d994e8e20a80470c8610ba9d0c415008e190c218539f83b218dc0f647f191261fc29cec3810af21d8a9cdc20b00260a0a264c7630af20e0a261c4c90b5e130a9ccc48f09894e5e00a843f029216642415395a6a606c29c9c0c9272321fc3dcc85d0f714e3e3db882b911e20aa9c6c0ad052a03220f5c1d903d54e2e0ec80470c8607ba43ec87d0fc3223c3f042858d4a02e4142538982664e1e39c833ca70b190439c833d001a07ca9c1c7b301914e063508282a6ff1ad443dc7f1112621ea366c335066e00342ff81f28d931b242fe86cca6fb0ac4362537783aa013c16981fc9b3f1f0c07dc8a50fa103e607c801301f5291e52393771b3e143c27c8a54948f4df46cf8a4b09fa291a9bed37d18a613fc62c537d8a2e142c626537b83be4de60ce833ca6ef1474288850518c5367e5268a510a0629126cac04d0c9607f26c6c1df26a6009409981aa9af3367c6bc8d8d058e36526cfcd9f1b060b046bd4d9f85a20afc6cf5375833e4dce05c85c0a6e34dc49b98d95058634da9b9c2cd058234b29b8cd9f1a5e0b5c6c6536f81661a6c143536d950e050c5c04837911620da9b5c5910a7617aa9b4c0e926c14d9e3958324a6cb087c1098d72a6c7164c3ca85eca6c3066c0e3446f88de117c2c0535f8d421b929aed35d0df61be4953535da3fa1bd48ff5339a672073c242c1a3004911fe242857708fd4d6e20a863f08654d660ec864303e529b60678a6ca6af1a7c34e85c0a6ab16640c54a6d94c2034c5365353833a067c01253518b3206329a7c8610cdb226c425466b8cda17cc335534d834602ea9a5c89b10c1211624984f48f4f1e9c42253498876122c29084eea68f10ec27953458e760cf29a1cd7b1b36088c6d253418d420a1a3e5c7d1114a1f2a99fc3a5031f166c0c64185831e15e40c2533d816e0a1299dc6490d261b5299cc15b0342073a99bc389078a0cac1b2533586560d52999c3cd26594b6637786eb25b14cc62eb85850b8a178a997c19b03914cb60a881b8a657175c28f858d0bcd4ca62e385d70a2a4c9e2c685dea64b18442fe9323808607ca990c13306754c7e0e881e49a3f4c7c019802d1a3d4c7e71980291ae1) (ReplayFast.packedGroup 6 0x53d6343875ca9e71634998814310c622443e78171029a2bb4a25c3df289553c621d8580a9df1cfc3b154ed86a20d4c87054eb90221f4aa74c4670b01539e0a78b86a9cb0c0438054e390a22282a70c159031503a607280e90049178e2eb85e2a9bf176c0a681b8a99b1404a664835912220d2a6ecae102d9536e3e78891103a0faaa6cc155012e061aa6bc4f9175152ce1c794b2a9ab0e943b2547d8aae160237ec6fd099e1aa4a3e544d887614a4a2654d385da07dc7fb54d187be1e12a67c6df0f0520ce41f88328abb15342ae54bba9760fc2a50c5db2941533621b8458a9970e3c17f83ee8f47001c42e87a29687176c5a1538183ba4e02a64c14d02e1531e11c8d76a90313dc2848515172e52045ca54c581b62df2a61c43b167953062bf818690a321a442847c7904a1f1a9d6cdd51aea08646c4483f914a20fa0bbc1dd275905b60bb856702d935e60388d78a97f1d74a2d9484a97b203440c54bb82e252e653a881c86cf159c2b28366a96f21aca5ac82307e152ce17583cb07cd52c621284c29113222c44454af8af21d829a1d13904724d0a489c5db122552b61e4814d283f0faca0f9440a847176c17880cf28460fb2a55d443103552a62bf837ea94f122c2e054a5890e1702a51c14d286552860dc949fa83e0fbaa4ec4e301f1526e04b9350a9334d4c0d55497811201f401254958ed250f2408c89b102152362a6841d0ab52036452880ca8d351a40c25421879a5084a465493a8ba0fba411c8251045210e4458842a9031b7c21d946d891613b2a2bc10d206d4f7e8d083ff057e479a1ecc19b07b1177e2c585190bbd4cb62ab8148969b17143a19436969700f403e9353035d2d262c99448968f01b40b74b45883a41e2433c58b0a3617823e8c8191042229443487d110ce52040dc4b43a8ae053443581b90fb720943ed4b41a09641a41a78fe2967f174429a85ea967705c4570c86314eb22443e74913a84206e244cc89b11321dd219cc8191042229443487d110ce06e42d085e2814f4cb40538b410f1e2cfc19c8b4512261d842bb85790b36164c2cb8a7516922d2c5a185c5168e175ca368b3b15c206540a681b924ae4c9a5a3c4f70a3214045a68b4709162cf636f84ec967751b49ef8ae09227029c5a08b3f0f1e4cb41c383ab073e29d459e89130eba15e42c98b491696050c59d8ae128db0f74a1fc7850b7e072259dc14f287d244e0538b41075629d43ad8b3b073e2cf40a78387167e1e644898b4b15c250fe1e994929677050c5a44913814e2d0459f8b490e8650fa19cc0a716822cfc3c7932d0f322d2c2e38b3b06721d843af85790b06166c4898a7528da51ae2eb81950bc2217c452814d07aa51aa19ccb3b014e2d043cc8b4b167e1e3c996838707560e7c53a8b3d029e0f4419c875d0af22d240a1949328db2b8448ac3dd265d0ce60538b410f322d2c19c89138a2614345a6868716850ce60538b41073e2cf459f8b3b07a20eac53a814f0f322d2c2c6832b0b8e175c489891506722b840ca81b90bc2495ea3687d086731e3c1ee932f0f0a1e1c0ad876d0ed6193c19c948524ad524e2c685d7032a1f2c0dc525787ba066c0e5878724ae524627186e4a9131db43b58618a8b715543b5873c8fb31f64a2d83eca8c70b6c907544d81da13ba33dc7432869029e33d878d16961e2c053944d0b922d34a3183c3291217f43028b3f0ed252444308867113621a444c88210eea0fb435686f90dee1bb45a2908d210a14cc3465491a6622d22a47c5d50a4a122c2605489967e0f0c2eb8b4d07c6244c3b49489167a522c45287d1291a2b849b4820716760c7c14082f32066403416a8ff6a91b0544a20548b8b92175c40c885f112e0fb42f286f90ee952261e18b4d07c6244c1ef8ae116760c7c140819505e640cc80683ed05b6508e41094230375518e5a687890ece1db459f94630b92175c839948907da206c410889b10d2226443387750dd61792a44c6ed0de241c483794878c621b12a26c67b0f161dfca26547d890e131aa26cb4d07c62cec18f82f320520f3c1e5944ca8c70f241e2944c8cf719eca3e542d90d2219a33dd32d28c61d74a4387830c9e1b3c3c2876112262454343867b0dbe1c3c3888b43285a2cec5a385550e7a0da410494890be22d2aa44c4370b1614042ec85c90bc645f4914885f0592229441f84d4a90f4cb4a31875d122624543b5948528fb0f8c1e0947ca8f704cc19a5463814e15e42cd8a751692164ca318b4a8f971f2c0b8546392264cc442f8867114a21a43e8882128c651ec570936126d20f7ca3f80e5040e2cec13f900b057e4082a3dc14d28822cfaa31cb3f265e2b84501c14d2881029e0538a030f162d343c68b4b0a3e175c2e485e510ce21a44108b3f28f6518aa3fc3c307d9029e1f1831d140651fc81b40a5814a002405354858cf650b2a31c78b28c60fb2a41c39107dd52062b385e2a8ff0bc459d547d969a2d0459d831f05e64842a3dc3c7167551e62a681430abd51de17983eea7bf0f5459d532da65a513c5a5532da7be0f0c996947716821e3c2048b3f073e2cf41e88b3aa8ef0f8c9ef932d20d61d3c3c5904b07ca0c7c81354758ed21dcaa14c32b249d4f7ea148b41265a2cfc489905d07b62cf419593df207550a6a14932d0e7e17243b9906b20ba22643a5878b0efe226c8318b4d20ce)) (q (ReplayFast.packedGroup 6 0x5841ef837eaa8f16ec26355458406196aaa1c7430abd55061ef8788aa7f014404f553d90861f5aa9dc143286554e602084c2a86350c40b65537891a1862a97c03d013d54360599380a9ff4d5c2748496a98b10ec27754998da2034c79d5401829e0e340ba46bb886a10ec35d535b8b2e15fc23d935b0ec54dfe24784c0a6d710dc268534f8b2e4dfc20d94ef0ab51aeea978b968be318e436240d981b213dc9a786bb0b261e542f8534f8d7603649a78b95173a143c5c985d326d5226e0b1889aa69f1aec2c98b3e8f9f4d3c2ad46bb8f9e03645cd8b7d173a13dca00808b01322e4c280850d172e2e5424585d5291e131435d8430a82f1754a4c54018f9e03645be8b9d063213dc0944b7d8a32141c5c98b970132165c34595028f4f10742ae84ad107a213a267c80d101e20fc1b084cf09aa169c2d282d307791bf62ae866d10c2178229ac7a71119036606c86fd0a7e14d45ca86c90f1a53fc5ce48a582b6009237ecb9b114a1bf25a2c6ad0dfd1bf637e8b98927b16342f346fd951a163406c87cf0b8a505c2f0885f10c2218c432883f0cda29d4444855f0aba1cfc20d9407172610745ca85250a6e17545cb8b9d086e54340b7845116fa1b4437e48a5927a2e6206cc0d90b262cfc2f88b950f2a22945ce40d981b22e62098c63f085d03665cd80d9168a1714546858d0f9e24fc4a18d5b0bc23d7403f808b10c629d40b7814b029e05345c38aed28ca009409893c587be072206ccb9b0b8a2a342c685e10f9e01945a288610cda15749e28b9510be20fc07d940101b22bb25a2d4c50f9e2a3449f8943027605ac6ad807f011602649a98b932a122d12a9ac0cd086e1352a99c6d109a95316a9894c4968b2e542168b44aa63164c2e985eaaa5f1224268552d8b4e1342a95c623263d543e2f0934f0abd5316a628b9aaa0b056c09c54f38cae083aa73d3570dc9500642f8861107e19b42ae841b278a4dfc5ca8b930baa523c260940102462e5c24380cd09a1505e546858d0b8a050c2f08ae1282d531654687cf20a20e8c5c3814f0b1a17242f0886314ea53cc0b854c38f4620c2a42d43102dd4ec610093b0a8d70534a875359808e4d62a1dc0fb10be179aa1bc489099d505e3e78a8d070e0e8ca73540b808a10baa00c435086e2e5c076848b09dd4f1620d841d26fe2e4a9cbc4b30b814dfe345847e928318d42154449800e1eda06cca8d01b22e4c0a6893d0aba106c224948f172e531444a493d82862a3206cc065151a053407f87cf0422250449e84470b2e1a2ca81848308fe2e5c21a841b112a157406a80d9005604f403a879d0f554df621d847aa64f0e4c993536582c6365602b8580914b1b243569082913705740124839895a133c41f88388dfb176437e48958bb254122ebc5c928750ce62eb83388fa3175c3e8489380124e5a448c58d28d5223e3c5948491171714a1b4883852a4dfa43cc389266921be29394c290cf175c43341e58c5e0792436c1dd278921a60ee941690bb074ca05485b8c4e500242cc69726f9215e10e9364904b08946ca41bb8bb606ea0fcc1d303f1179e2eb85e683fb074c0fe41fb83a607ea13cc1d504f109de0ea827684f7075413d441f8822107a210c4110841108e208842289a31764268455f8a9a157a2adc54d0ab515862a685608bcb175c2f241bf8bb606fa0dbc5db036d06f62ed81bc89af176426b44d58bb21352267c5d9099d134e2ec84d2902b209440a480b904a202a2d5c8690b55001e44780068f5b223c3d6479d912a1e72414c89510511f7e44a87de907b222c41e47c591161f12403c891100d1e7e44d879e9077226c41d47fb91361fea3e4c8a50f9104b6452812c901f22944074817902e220a42ac81710f120be40b882e8873217421c47bf90ba1efa3d7c85d0f5d17e644985f88f37224c3cd47bd91261ef22fcc86d0bf120c643785f88b57216c2d547c990ae16aa3cfc8590b5515ce42a8572887320c421c412d8f9204b2003c79f000d54a632581ff83a607fa2efc5d70bbd549e0a881b98bb606e2a92c58d0bc3175c2f055238502183413f952180360cf2a8fc19b2a3b05540e453338bb64ccaa6ac59b29a953662cc94d8a8570e94a15547b83be51eaa08c1d52821500e0ee9402a78f076c9e3536f83ba4dba9c3c1df270d546e32b935ea68b077c9a2534183ba4d02215c415085510c620a84308e7b155439e533d83ba4cf209cc557027107be0ec81ee841b076c106420f83b6083a13fc1dd04fd082e0ed820a8413076c104420783b6081a24bc419092d10b620a842c885f10542174445882e1112143c1dd050d0a060ee828085070774141433d83be0cf219dc1df06750cd60ef8334866f077c19b532183be4c8299fc159267d503e0ed940e850b0774142539b85424e6aa8cc02528a2054c0c35517812e545618f81288f9f513c3e7551380821302a88c5970d0e1d8a3e7c7cf151953ce0a18b988f9f2e6c5cc858d014e4cc443188910f9e0e640a194f329cf539c0b8550f828605c2a86c14d029e2bb4a258b86aa1704eca84c5d50355541e0cd81aaaa0b06dc2d384d0a9fb540c5cb8483090214cc20d94fd1729540e21d85290905540636494ff8d5a425aa7ec6ad29f71224256484b90c2226c425854d0ab61cfc3c5875ca9f300540a45327829e16342eb817515c24c9aa7bc48b0989) (q (ReplayFast.packedGroup 6 0x492e1478293218143768d4918d053242c27d1c63d26453dae7d18fa921ba0d447b54fa9869e0d347d44fa3a4963e8c1a990d0ac9f18f40f649ed8cae2e4a4f3c9e70a2a147c56a49e793da144c4f3564d89a6592e2ce85e0ac93171c2f056478b8e144c2f0564581e203bc0125643820e3ba2b20c8770ccd58fe304860f0dc958f62fe86e4ac77083c32b8788ac73022c09456378dbe14bc3985635866e1cec3c256338876138c241563189260092b17c699092d58b66a88451205558ae1649008ac53066c0d740e9ac1e03a4242d60f039a072c0af84848367022c03f8024835306a42d981b2ac4f14cc09456258b1a178ab11c5ff066d58860cd9508ac3f03b4093561d8cce586e42a87e4ac3303949a056178b7612fab0ac5790afe1202b09d03b1eae0d1c7f15577aaee107ab08c53d025154160d09504ac1f056c997560d852e0a747cd560b95560cac55a56098cce581e03a96058f5e21dab01c4e30a8d580624484d2a867050ca1948a582be2292affc5b12bfb0f743c255fb8d5a57e63b48774ab4b050cad255f7833a57d624b85c0abe7067419a55a7ab4e06faaf8c19d035957be2d588a0a8671734a19543da87a157a404c76d0f110d562af880906a94c36986926d0692444aaf6c7e10f6d57ae2c495e98b9a1d0ca4a954aabcf0ad49b782bcabcb202499a51a187a209c48d055dfabbe579caf29190abcf0a2c14b8e5aabcb0a4473655dfa18a577c85a55e385160a648e155e185264832aefc28d1c5d57760978164a9f30024a7c55db8086576632093a6abaf002c00d8148a9471714a5147cb829a1f2ca6f4475808a10ca231c47508c61602aeac6510b01574e2e2855eaba316142c485871595573e1958a2aab9b148426055cb83aa0a2c0f245ef8bde41a2ae4c14f02e1571e09981488abb10742ae55c58e724c82ad2c5cd2b4917beae2903a8a5714ac2f755c586923f8aae1c5d5035d20264288808ab830c1c3f9c7f30ffd56fe6f08d27021a3b5aadec51f0bc956ee1e6815106730ce41f555b981360e840ac9350ab6f1e9435a55b58d6a21ec13c55b3873e566aad8c06b02d956be2cb868708f556960a787432b491e9e2c387a6ab5b510c3b955ab81660092ad4c2f5022d1aae35594c2a7af1a6c9eb55a7aa7a1352ad2c38d2865568e0a195a1871a05c2acfc06f022d567643587c7022d566e3cb9458ab3317142f05597819e045aacac74328e9564e3279488ab231d943b6876b2b1f193c3198618ab1b0f5c06781bcab1752243c1558987aa06eaac3c6950c3156163c78760ab0722445c05581a71e107aa8ac0d12a2a134aabfc68b0ec955f61ed94890f0955ee0f78009041555e61149204aaef20bc3f2532780d6172499355758dc61b8430c5449834603bc0e346bb888a160206cc0d90d761654a24878d0d7555ce44b876eaae31da43e4556f81f606eaab6c3bb102b2054451556b8f1a1d82ab4c48f098d559ea1685e2aacb1f1c451556382b20632ab0c43b09d9557e450942d0bc92bb6041815715d9557604b8184aaa716f42624b9b8c7e10c25cac59b0d120eb43b246bb97362e5435d55178b8a1614286841d0df92e660758024972f10c431d84c4972b2e6499888610cda2e642e285852a2d2e4e02d820e8d771aec5c98b9b173217142c29553172a143420e85e110c219b45cb555b8f161d92aacc3ad2aaf02540c2552782aa51949b49450a00701941c38184972f1d0c2ad4b878d0618625bec48b09e92bb62cd83ad031528463218432927f05549b046bb81b22e6c5be86bb127e05fcaac493f97362df406c86bb012e28445cc893f172a145404880850136166434390030a4e11945cb848901b250ac5c3952715da05542c085ad2aad549e2c285c50bc2217c41f80fb02a203440de84d30f160f0c3678786a0070364a158a11172a14540538599200611ec9c584330bf608344a1500381b250ac5088515014e19640f58943a102400c10c8fe8927f24fc4a180d9012202149a985d5078206b2a1bc84310c92e760aa818c909713eca1b46bb973217142c2884b172a1aeca8b866d10c22e7427b85e0973b2e5406c8599173217142c28687090610ec5cb84fb0bc11aee06c85990b8a16140c3815515da2e7427b853d14221aec2f04b9d81b216640c3857f11271a1c241484b81b224fc4a185310baa554c343814711264d4c1e081ae8d772184336885f107e03642cc86871096149c5cb80d10e861aec2ad841b0901212e06c85990d0e11fc20d884a971b0f4c0ca952696fb2e645cd8b9d16fa284428f85c50b0a1784430866d2886545caa98b950d5a1d0c5c6876eaaa71754aab554382ae5462a8ac5a7036d53f621d8546a69f1a543634b7d81b2025c5ce934f09ee2df4a8a534f973a036404b85990b8a16142f08861107619b4a8b934f030e06145ca86c90afe1ab4a7e87510eae1d0c98d55178276550a9a7c0970a66545c1d6868b269d55362ad8a8da9c61dba06cca8d2a9a2e7406c8b9b2903174c9b140d981b2284428d94811725553627b80d91422147c28e8b9b2aa62e4a546ca8d2a9a16245cc554daa9a2e62aacc78b28b1555e1e081b2971b1da45c6555581e24d82aa9c5d30b2217aaaa6d44f2a9955460b09360a90b050ca42954aaa9b1734546954d1735553e02281aaaa9b1784430866d2a9717340a19542aa93) (ReplayFast.packedGroup 6 0x16c42df81aaaec338046f982991bed5d7e0ef81db070153062bb94c0ae6f120c23e971f8c6a10ca529c5170a2613f4529407b8a9a172c3cf407980f2000403d5571832a55c2b6cc159012a0e840c648f991ee23e401254c58a5253122aec5cb0ab959d60ed96d890fb0a7443e53b5843e4ed29aed35d2ce950ce3a19432abf7173cafd54858b125212a7fc5af29fd175e3a185d6a8470f3ca1156ad87525cdab4dc69b2e3d5a3e146969a98b3313462c56838a0e5a3aaf0c22f2d5924e62e289388ae30d442b8558d8aee5a0a7d4c3411f51154614595e088730544ac6412d8aa204b2209c41308715aa602996a8a69b124c9a6524b807e492aaa5c0b304fd4dfe2ea937ea78b05849e241e58b12552a0e8c1d103c9216e01a885aaebb183430386e50e761e2237ec5850b8a1bf2badc7d9037558c627984f1088658c2bacc5df0a322194babc8890e055d562e094ff816a53fa41cc489107156a603695a8aea71224b4c57518aa6105c2cd8580ae9f5d3c4ad83d112e55d3e1e383c512a55d36093812101321502ba5c58d0b122762ba4c6130c025d1e3a29584ae6b0efcb9a5745812a1a32ba1c60f0c024bf43629741882a10642ea8537098150f63a1943ca75b17142c2894f8e8652542af47798b9e1de24a2c9450d5a1acc4a74945939a1abc4a252fd8baa4bf26eacdd5275a089411890aaae7f0eac3c792aaae7b14ccb9955858756166cac252fd882a106426352fba5f6488437692fcae5714cc260517f9ed63edc1a08f78a22b09440f74dd59baa45fc10b911490af35ecb958857214e08a46c2573b882a105c2cc8480ae7358549a8566dacda46fab9bc3170d1209aab9ac311081d5cce20a8417012e166423e57318a5e5cb2b97ce6b1d260a3c72c572d8832105c59e572b9af636948648217227156be20a84172b5d5ca62cd97278aa6105cb92c1590b015c8e0688ed8ae4305841c1571f854a1b1ab8ecf5306923d32185d3a706164f32b8dc9ab083a26cab8cc0e7092613bab8bc78b0f055c56b4686c30d2e1e0a546c5cd151a157a5a2c51716890ee6293937c876f0ee42d483b6970f19dc5c355918c9e1a7430c556b8b261e34ab587872b221e12b89c2fb2e251dc63b8859f0ef15c4e35786fe8b2b174c2ca57118b3e16a45a1570f8a2230d2b86c4b927455c2e4309598ae13002400580fcaaf7194c11d86372af55bfe13f828100165bfab83c431098120960e98824ae0b015404e5703ac361992b80c1dd0506183c01256ff8bfa07bab7ed4b726615bee02a8122adf311e405154df832a537ab7bc63704b200fc0f756f58f5e1f8ab4fc28d2d3d0c9e38e83269107189c44156f38d2209e2b78c65704115bbe02d8206979b2f340688a1aaddb1a3c35a533b899a4ceab6cc6532db15bae02a820aadd3015410356e780aa5b96329820aadc7040406056e18202012c03956df888e1502b6ec58b18655b6eb6b87e2adb3082c00c8618adaf1ee406056c3809a5b0ab6ac24500aa5b4e32b820aada30b5c0578278ad9f01340ff56cd81fe03e2b65c05101f95b263498278ad8f192433356c5809e0b84b61c64d03f95b06373968c8d731ae430c56bfa6ee4ebca0856bd81664d02b5dc5e50bce16742b184d0ab331614acc56b9893e2dbab5bc6672d6b21543f756b3815e0b0c3f9c7f306095ac632b93c6ad5f02cc02d80fc8b2b16542f652ab8b361d922b8c34d21f10d8e87592ab0456480a1b0c3630ae20d82b56c22b0462366ab55c5970b36028ab54c1792bb95a9e01a841f271e030ab52c69b054a500a43ec6292d4621f435a561d8c925872b4fc0ad2d3d5876311961d2d45524634a86570e125242b51c033263d5a8623693a2ad3f1a4c16283090fe71fcc13c53b5809e192c1648309276a07f2b4ec5f30bee1ad2b4dc0ad057e09e2b4cc4370a021342b4bc6d10a0e134ab49d6931f62438c1a3924498b33164629850118c55a561a6834321815a4eb498fa5069a435ab49c34106863dcab48d691069a0d0c86d5691a1ce0d1c9244c4d8a263132b47c4fd0a063142626c5070a32313262cc4fb0a1a3162b46c6950d855a2e7b38ff3069a416a7e3cfc7221a0d3494f568980a605e4821534d81de4d32b43c4350d9e13d2b42c4730c6a010421856838afe119c0c356818c6218e43ae567f8b1614042f0567d8b16179ab3dce6d218a0a7490656798d061d8ab3bc0410c6a11cc2175675a53e47ec37b929ca11b424c81986f7211959ceb3990e5214e08846b95673ace608541168d84ace736ec10b9158ace32224432440b8636102ab29c2d112a935ee6bd822b043e08dc6b24d7baca608c410c8d7aaca7594c6b3566f9aba401410b8fea9afb59bc11882191af959be8a582171b5d410e01e80a29ff33f7c7fc8219208559b687882911d395996b3696651cb60a4c7175665852a5992b36cea121ea0a448e1566b8432087c8624037806e00ec0198dfcaa1f543cb3489c50a2626fab34c5190a1a2732a87c9df1386140c4e849398b0a543a49bc937065624e2b33d0f11d3a0a5c9045665853a42d2b31c28d1cf559868fa9205068a0d0c1a0923d1f42576c867565f9c7a446414d90ccacbb0d247eb565ba19e38fc14d911aacb30ec4810565786823fcab2ac6a10501594e112909aaca341341a08fe4a49709440f550dda1ba492c8f7828b21b5)))) (q (q (ReplayFast.packedGroup 6 0x38fac65c51b0a32290ac64c63f098d631e2838c0eb18b1da42e4983131874d2c3ba58c18b8a156ac23c3c9308d60ee245983b09e962fe3578774b17b0be417e80a696fb1b3c21a8b7cb16b1b3c37f5515b16a5452c5dc82910e554562849514b1730344c5bd515316b15bc26a58b387aa2d0aac4c1952b1162c60378458b15f122c2909560b15b01b408b564b8fae03ec421885f2c961342c55c5a10bc162a61ed8786b14f06dca8a85a1107e217ca9258a58fae03ec421885f2c992cf62458523167956260679588b147122c43758a18a5e2cf2c4fcaad06562a8a0d8c1b10981528e0a194a2b1271464c495437a86e59fa6e8cdd12216085c8bb4c318a0e30c2c4ec5bd0355626e022847caf1b144cbc6589998220f4c5fa589781320c34b1358958a32144c61758938a023112c48c63b0865623e7f982132015623620e8adab11701145cd58898402018ac43c29d206162163e883ecb10714642f35881902e1fbac3fc4372cfa217c425c83f1095559eab38820b0fb010c0f5587b85fe0bac5ec58799ac63fcc10b900ab0ef0484094852901f961d60a883cd037961cea08901ab0e3048409480cd09ee1342c23c3cd308d61beb388700b0db0f94813586b80865e5ac34c3cf28ed619e1e78bc0b0cb16c43c25863886e13e422a45358a0610dc06d86d10a69618642387db036d615e281843701b6615ac2fd403024d5c1e30286c4984f5c1c28c8501184d5c1e60c8507183d51a62ea9509030a51a42de80890c065c1a1dec1950ed20ef2a34d4692a1161761ed9798a67b1a6c99e585b8b9a50f2a89c5d50b7a544c9a948158b7a06ba1dec3d504e21abc1de88150ee9616630886c4b0af0f5436895a6b0ab1aa4b9782950536463aa99c4372a655fee2e697fa8ad715ac0df540d80ba50325a1c5c91685614e27d8c0eaef71724bbd58518b3214cc241584f8a6e04a25cbcb97098152861e68151294161369c886b4b0970bc408b58498c020092c23c3cf1769611629b8126b087122c29284c4b007600c4304779a8861de2c20c82307d960fea5c83f08fb31abc3b841b98fb206e2295c52b0dbe16c43c1583da9f254bac1dc57b0b814e662ea80970a66589c09182b1273203f2c1bc7d1306d60e63b4976f0ee560de17983ecaeb70c0c068975aab2f0bc4acb5835878260ce35f84c4b06317242f1556faade206229ac7010a6a1352c17c3cf05e65282c16c303206960ae26f8580b053208c1f558278b9e1dd42d284acb04b14f43995823a06e358c1148ff2b0430c0c50b581f85fe0fc2c0ec2fd07dd606e1798a1eb0330c0c5f2581785fa2de2c0ac2f105fa2d52c09c63b085560461f08784b01f52ac1f4580d86265842c05c43b0a525cda9aac15901360e849aa58098b9e51d254dc0cf01a22a6ac03c7a10f6d15a606884890b9e176c0ca83c90ed206ec2b487d30ad61e7ac02c36d0b014fc620b93f0b007510c3b858018a2e0bd4bb857ff8f6a1eaabfec81d07dd5dae3e28116928341e44a090808a571e4429545698bb6122406884ff2ed606dc2b4879f0fa55fee0a1943caff30a2c87d57f7891201eabfac2ff16b91f9e412804d0fcd5fcebf98be505fe2d52bf9c2eb05e62de2bf8c5cf0d665fbe1f58913103616a444c41b18b7a06c2bf6c54708f5527e178949eafd713f406d9600afd34d0405c819f0b8113c636f84f0afcf1e243b597a4afcb44847eb834724fd5f8e09484e302415f861e783c9178d5f7e1ea8bd0afbb0c4cbee556daada51d2beec2b70e3e04a2bedd615030d5f669f1820caf7717ecbdd57d78832124ca2857d580a203cab08c0972c2128460238a10afa710b402281a8afa301b46b157cf82660cf2be6c6f125415f2e2218580af93081c104805f27c502e605c8286af8f07640ee82b4af8b0efc36457c38af20e02babd757113d137626e85c0af8318ec34c86c2af7f0efc3649094af7b1a6c36157bb8c0a1b0abdcc69b050d5ede0218148ac87358cb219036af6b15e41bf57b381a21342bd8c60d050d5ebe028809caf5b0f6c3c257a9af524152bd5d2a721ce08c46de57a99ec205ac6af57a7855e1b22bd2c37d0706057419e57a38c0e082a957d1ff254e1bc4957578384ca5e0c1365691ad223ecc7ba83411f4d5e864f582f5153d55ce3b495712ae55e7e2ff860d0d8555c62ed9570af3b13ecb24579b8c7a4e9a5ccc0e717315e6618d879308195e5e32093ccac830f4457e44f18a5e13c2209c4132c815e561df81a8af270f54a6f5791a69651d2b8cc6152e315e3e35b8618a9b3549ca6c578d89f63112bc5c0ed26c153f624094fd08fd5e2631d84748f9f143420e87cf0bc15c6621d94f12e32226abc3c4f109ea10ec2a55785ad1a2024361578380aa083abc0c5152c915dfe2868a4aaefb09c41de577ba9925de65709624aeef222440f5775832a508abb9c3e929561dc2bb8c6d12c0214d437f56018da25802bb7d4ab07d95db6004800b01e5527e06783cf293e06f2bb5c48901a206dca9e84d09a0b0cf41c2467f8d5a1dc2339c6730cfe522267eccd719fa1bc468252c1833e06ba928d2c123860ec49285769882e154c2c055f78036155cafb5767aece48c438d9236aecf1c9438f922aaa8715e4aa157659d960d2474451d1a5364acc2548e96a32b465414d828d23a1465690e8295232904e60a98138aec7) (ReplayFast.packedGroup 6 0x282cc0f89e8941728cc50594ad13f9282ea258a0b1465223e447876b2e2d282ea278a2914ae661c50589e8b30f17242c69567330d65fe17983c707d9607e3cc8a0b147d55f61ca981e8f3322f445d973f0f1e56143198799145255f4c0dc6070e891e66cb189fd14665614c0d879914ad606e2e483d3032a1cfca59556d8ed255b2a59c769065655b252cc3ad280d282ea5989fd14160f3c50f4a0b8b2a295c51981950b921f441f583ed072a282cc91981b14b116563c68594a967166c0cd951f278a0f0c5198a29143e0cac1c4997f075a282ca5981f7103220341b0597fb2fe50bacd7c157010a4d4233ec3970b1a19f41f559ad825e0522cd5c6310ebd61b682e986d20954f669ec885cb3530afc16282c31ff6415cb588edab34f3d5c83483512095669631a8430ada31a44b6859a3893e113420f59a1880a0c7accfc34706963fc2cced05d0762404accdc37328096666056827b8d2209eaccbc6bf098558aeccb90332c563b9accbd997059e0b847fb59979dae0b2c76a432785620c9ab87d70f14816656009800b0141664e0828e0cb3231bacb76596b805e65ac03a598f8fde1fe4cc6c1fd000a09e2cc5c1610f1266262df81ceb30f0e44c9255c987225722cc2c6df2b1558a61df9628929f17344a759838342071acc0cf5532ff51ec81c5431828650c40f2597d832a06e2ad6c5a12b59596683b9659209165eecbd834d068e4932cbdcfb906823eaacbcc21704524502cbbcf67068e4122cb9d97329fa152aae7d5cf146965d66e48451259965ce2cb85930a95288e51182fd06022f4a511ca2305fe286acb8c015003603dacb7c6f10dee4c62cb6c33528f604d40c3487d895221f2cb5d6f503a165a643085e4b28b4efc9e6863709016506ca09944a79f4f3c15c81eab2cf413480883b120716596450942d2b31658e0aa8914b0930764c2493ccb2c31ce419b595fa0661dfc81b595d832a05441e981beb067175424585233065656e0258029020201d2cacc61d0c96114c37a8666b1e31884412841f10521fa2b3dd5e700864f3c9e682b90bfa494e05982869c5f1424a9e456facf638ba0b4c58f0ade05a422c50f9a4a643e41a09288b1a306140c681470afa055cc68430b83b263c41855957871607dc1959142b2ab63a46715953828e06a2ca8c3972865653e2cd8760b29b00fc0f8594b80620302ca4c22b2d4538ce05580c48593013c16481fc806f00dcca48df3007238caca4c031006a3dc2ca3d0c321ca087c84f59459fba3f8411a8fea9edb3db41a590eab287066c0e5567bb28659ec14b8ea0b2870a7414c8e6c9c5f43d4717967ab2836504115822720a56506817822f204964fe9f186bab27b1a8c140537d8a424df2c9dc5c70a2a1792c9ccfd725720d34890592f8aaa1d12ad4c51d2b5162b628d98acb22b0f2ca3b58a5850e1a8c3c1459d8a12629442f99150b3962ae42f98aa8f3b0dbcc9740bd88221fa43f688290f3a1ebc20f80bd00e964de006800b054e0a0c306833ca70712a49c1593580521874254993388a2107ac98c2a92f3564be11e8206b25b016402e8581030253e2c95c335066e0054303820eb25303fcc658c350a3a312ac93c3ab255564961e283eab2471e2c5ca5921860652dcade591f872e0faaa80c69b28052dfe02a8245041517b637385930f1a17b42e8950116fd64760b1837eb18325c4bafc1592ebd62e63a18938b16f0e241f3575f874a5d7a340c6810cea5222c0ec395303962ae0de81bb0ace62aac52c83f01f662e2c30c7d7314a210c2b184d48b3b17942f3859d30c154f62e485e4aa5b034407d883f2a5a0f0c3c386cf316d537ea96885f2a7950eea1d94dea95b0e5ca56560189fa5802a7fc5bd29fd574e2c295d2af831614c6044b5896a5f022aec5870ab902e635280b8899f0f442675383806a4e0ac89c58b0a360344c89448d891a1a9abc8c5c92f2260c2c8dc06532331a2c24059178e721d125b0c06b16c1641e2e498c2af6715dc3b2553d81a21424c8385e70b4216742b181bb2a7a5ecac30c56730c164562d085e4b0c30344c3084d2aa2b034428499070bca0f0c42f878901f620fc3679514a6674cc442f80fb266616a42eb5841b08221aac89c4372c95644635f84c6ad0b5a1402084310c7e1d8ac87c5092a59643628d967cb21704ec5a65909872a0fc2c83c5090bca54b442f59058e4a1c6426148958a1203442c58867086e217cb25883f1129640e1c495ba96772cec2f3590192260facad6c5a92b5a206ac7fc6890ec963f63208744aeb31984bac58fb85724f3c15a4e2f853638ba3ecc7430fb163e62e485852879495e21c92570bc963de0118011029163d609997b6b1e72cec99558f180221862c77cb8704d963b631b932282df2b840b758eb8c721d12c74c5570aaa0ceaa58c533296163861c783eeb127036cc704c378b1a0e44add4c319862624c61b4c318a3230c21c9c06b0725639e343847eaef71634bbd4393872605d2a96c83f01f603440de81bb0ade54b2c72c14d0379638e2c698308cfb51742f346718cfa19c2c70c3cf0379637e1ea8be6b1bb0bb408b46718ce21862c6dc5373069636624780bab1af1afc26284c3091a02e415d82b9061e4efac6ac5c90ee9634e28f85e6b1a34d4c2e058cbb19628e428f8c36b19f131c261848b0a91633685f911b052a)) (q (ReplayFast.packedGroup 6 0x153e32e841b2dde046408e836f1a2611fc70c854f1c2115ce16882d905ae382470f96b11bc1153e11c96b889a720b443b86628937100c7f9412d9a9e0a54d12812d005e381c24d829504a2344a24dc295051e3832096da251a9e0a3c14a812d1c1a381c325849a825b353c14a828f1c1a04b46a782950826126e11d8e0888276894198cd4f052a381a096c211066244346a78295051e6894689812d1c190cc61088d4f052a1a4414781d5344a09cc16982d505a20454689812d32be40a2096c2511c0d04563138411009a4d64438887310ee4f042fc879b10521ebcb67854f334664cc210807700ea053c19887470d62126c2c4813d022a1f0c3e2883f025a134c2d184130ae54d663138668a4971aa4d11510d8c961144017862731e2209435896b6a0330a240f5403980724fb2705c28926b1353ed128fdb0512353c9ac90169a9f1aa4d128fdb249668dc80c824f1a9e106cd08901f344e44347055019b46e68947ed8289326a4e7c80c5935b44a3f6c144987d2496353cd128fdb05124e2c80b8f4f1c1664d441393c103d600349e181ed203e17fcd13834b201e0cec1ab836b1fea07fe026864b044a07fad13da271e9d68de3549a14a4971aa49259a14b46b0a24d19c03f03d5492ed128fdb0512492ad18c05302fa0272d12c293053a382ad08c2892786576caec8211004e011c01f9a33342268c49cf823b049e68d480d8f6120f6689484597a9200e075405684110c96013403b87a927821e6cb67812b06ae07cc8225a35852a3d3c80b901920223fd4228993502d6013441787b100ed68ce10882891be2683c70e8e171a264e7c11d824f0c4e386c7048e1108a2192c026816b00ee1eac3d8882910aa107c3588666b447688c70956b58c965ad2d18cd5f052a353a88ac03f222968bebe7937b035568b6250810f14890c9e1ff825d064d68ae80982911fc5443614493230c3618f48865a2985123e8c0d4510d85124e7c014804303d6084411d910d052a422c83d9a25200e192c026866910e621dc41487af083e02fc03a510da036406480b8ff5326a1144325910cb44f0d448085a25a116114483d5a23a0ca0a548095a21b442382c1458e06b4430a5c1468fdab43f18343a25a1db17619aad0dc60d0d956866223809eb42f21d43fa5a15b422683ad09d03506a24092d08da1105360a548065a11a0360a348185a0f9c1a38741478e0ab41b0254cfe58e185fa6382d05c2f11aa168263b485d6aff71624bfd57fd87920654bfe5a078b2e0e8cabf5a059fee3f7410b8d50b4074f142df9540b40322942c053e78b3653549f38760b3fb166ccfe59ff862a025409044d5886e141426a59fd875a0632cfdc2f107d967e62cd878b111e1d72cfbc66d2f8167d60fb900ab3e74d8400c801f01ed33fe37686f719fd67c61e683d3182967be3ae8761170e0ebaa5cd4b902d967b601f8184b3d70bac1f359e9abaa1a32cf3c5ad0b01679620e9862b3c7107490c57fd872e1f2e0a187ca980f17342c3943c97e3301c5f84c0994ea5ff2603c769289e30242eb8c06b3c351d444b88a101f650b4a2099df8ace60c2ceec1951685676e2cb8764970b2e1443059d98b2e53c2cebc13b31f167560378d5aac531754b1459d382a651c2ce8d5430319673e2ea819b2a4e06aace6c5970905672e2ea8815098d67260ef81db06f964ce3109932b31b193434982d53319671e9e087f126ee17dc42e44678aee15fc2bd95d504be119c34659c584ba1a326e8d9c5214a08946e859c583c208c46e856b583fa5ad43324f378a0a670c38b8f319e623cdace1cf411e66114469d4f319a7211447984d1f805e347ace0d6f10f1166fe31886c28e5b223c39659bd8baa60eacddc3a50b3653543b08633322d4d4604d9350aaab055caaa54dda9ba178acdcc2850d36506c14159b7868249e2ccdc691015a03249d28278b24f061c12d8188b01f603cafd54b387a652cac59c155038d611e3748cd6ae0f1ab4bb95649816a03daaffce0d02023542579d8472bc62c041e38af2abc70f141e58af4ab4f4e3c064558588a25a9aa76c1571b294d8e9b18fdca15f0a5485754198bf65c1a9b1d00d052238325dbcbbf15ee0f4c5db52df87620b441af8bb4a5b305640aa83e097071cac19144dd838613722f6c5ed17052e1633681e48ba317449b145eda90217b45c250f5a8321a32862d0c525b24b3c37492d0a18b4b4c96d86f525bd154686295e30aa24642862d0c521ea0a3c85a52898e22223a7d6d2891f5943868708345069e434a870d0e1069248fa944d4ed25114e7e129939eaad710dc28280d12b4d4fe6c9386332b094bb603e809702fa1aea8d0c59b075a55fa886d8bb0cd128ce0bf8a3294af00b4b6793f9263d28fe156924a946700f412d81192f5d287eccd97c8942718a414e96a29417282c88686272205282e317862925d927f635986ad176127a62fd8653117b1d143b148bba69659223ccca0b147e1e645098a33141628fc1ed8a1f13d2282c51f839f117a22ecab58a5707b227f4514c1953165284e5198a1313fa51545144a13946628a40cd8a0b147e0cac48a83dd02b6650c19a878f2bfe06bc1df8a132a96468450f4cf399e65f248b7577d8ed25df2cdac58b2acf559c1f659b38b92647e2c685e310d6208cc8f59b18b1a0e5ca5b9830b03f53442df93c49417) (q (ReplayFast.packedGroup 6 0xc4c15b93cd0d120cac1c6872f0d9e133c4734839935610dc20a971b1072405c16a90009a1314e44b980230c260cec4d588e3289e26dc4d385010c1e18044dd86c30a821ab41959266969314fc29c88dd289e26dc2c688e3135e26ec28385c90bc22184a218b3f2bf626aa59fc415083225e62ea972a91cf217cbce479582aa67ca29fd7490a7d167687090f88b2706949db453f8b2614fca27853911c622dc2ce89cf120116764db850907a6537a2c9c5390b265ca44b945938a7e166ca278553082e164cb92859c8ba3026c345973a8b3b0f0c47180110046007c00c8981116214242e8459391c6513c29f859d130222c40088023003e00642c9459d8756184c01181592b51164e2c9859d0d9e1e363c787868ba3537c2c9d96311f114fea27853911c65d2429f4569869a40e229fc9b70a7e26acb9e89a70a0256844d9453f936e26cc27d95a080f701ec4d9453991ce164c8bf8b4912f2238c99996b90b2606541e4853911c21744477975b167e229a29cc60f0c02126424485cf0a7223bc36195fb0d5a225c3c68d092ae114e62b488a707920654ca6814b002200643ca853931fe14fc46f88c9014613e4cbe89130466374a999c59511cf239c4bc88eb22fe2d240ca83c92e5226040a88389122545fe4738979139e513c4754b4991ce24344bc8595118d239e47387690b9245fc1e4819513a31f445a483eb0ace60c442f8861101e27428bfc7690bae24227bcc86b1046509a5a4c5c90ed20f240ca891328821f4c40889d1a8860eec1a2947491cf25e447185c9139e239c4e8936d10c12746b3f959911be13dc28395af11dd273e0aa97508a7314e4ad749af8a7a56ba4bcd4ad12f21da4bfd8908897f105420c85d5097d25e647195eb12f22d244bc89d92e96661cc18897d10be0584d2494d107be20fc2cb85bf0f0e27040e786cf0a0254d24bcc78b0f1a276c4ec974b306221ac411997f12c5241619583c52481238ea27890511c627442c6983110c219b40f289ce920b24142ca89d0920b273c7bc89af0aa6105c2cd97512e4a05544bc9333120943ae7b5917f06860d1c875594d8b265da2bcac6090032692a7bcda4f12f23de4b9498f69ef3693c4bc8f792856238a7d4c25932993de630086130e8a273c3a1801102863ea47bc9795274d3ea6d278979073e273c3a186010c261d140a18fb700460cf47d45a5181ee4d82d27c9cf2e9256944715a4d8f1e0f742045a4b862a082ad24c1612ed1691e09d942ab48b16dc2c054cd8b165332d21c08d02511b667168e5905263a4a36bc6d70bee1b62d20c2ad27855e3e35e978eb47f205c3fc40df8d1e037acfad3b9290d00e630f8451007165963209916b0c70954bcb56238d225a3aad0c5c932ca5652a1ec14f2b414db6a219594a28f040c6894833a28e06aa268c437083a1224c31883309a12deea16953c950f1d0cae9493786564122499d62327991f0e3e1996316f61da42f685c9150e16345c0936d28791f0e3c780a707ba0d5c49987c333e924ce05383570f1e24dc0fb8932926f076c0ef893722a168f60aa9a0cb4770e44c8a4c09829e3022bbbd7770dfd3026036858f072205d66048174b4730534a4f53f1890611fc21393f0b46f08548fe58ff874663fad13c3db073e1e3cb268784b44b1e3c83b479180ca53f2295c7910a5551be0a7832b28dd642617e9908b423166cb6c5a0f80ca5002c7fc5930f2a63fab28c09b33f957beb28903ca8d757bcafd51c9872e51aa5a3c58f168d367e1ef8786837f05340678d9f037d3cbe79782c3059a4722797cf2f05823c2ac9fd3cb327d5f5605a97d4a287427c1a391428abf17342af5913a7120e02802d005045e3f62c55c0d13226643cc55466f8cde1d92cd1d9a323f6455c10990e2b347668c863821b2149668e10a8227226d657e6cd8d7f042635aac9ac13b035164ce4069336b1e3181cad4c33d06fd367e6cf95a8affb0e3481c56fb805e64cab5cc01900460594bb455e58e86050c0f2838d2bc95ade1ed8382ac9b165c3408764ab274564115912eaadf0e5ca18455f8b0e157aa6bc533098950a63c395930f094fb644792aaa6ef5bc4be493598b6e1e0a925c03d0291451e022842ca21b622c2614e17a8f644b26a7c58d029e0e4a570d60f066a451a416c18102f616023f6c1cb0b7e57f23e1c2092dde081c304800909091f06ab783e68f37163403582ed0a12034c08b87c30f8a20fc432964c8dab0f14a1446638b125ff22fcc5f90a02535a2fccba509f62e7a2d1cae12b9115ce31887050d89134e025845100ea5814335449b85a6013c9bb80dd0f7e1fb2209c62108961bbc269841e822b0a2435481152cca0f04d1281150d5259946a7828f09363f7208ac1151a9e0a547058e1686631924333887127820b5441240df8dd6193426680df0daa205c3e0412d86a23fc208ada25066204546a782951c36353c14a86a905124e7cd074115a496353c14a828f344a04542288e071c1a28fc68941159a9e0a541478e0d025a492c6a78413052a0a2408a81eb147e07b40048d130bf6082c704854f844a443208ac41b052a1aa414481150ae6130c70a83f5063a14dc18f411584e60a54348828f03aa0a242b98e1507ea0c7418f854f1c12192c16982d51bc20464689802f044a04522a7c5731c2a153c6f082db1c3e195c38b96fb0415) (ReplayFast.packedGroup 6 0x22ca1aecb852b3106fe267807b11c622cc28481bf13460be44c6953d10c629d41ae88d90a7e23f446488428a7f16342cb8415082e69244b78d4f123e1a2cd07848086bb238c03d84cf116606fc17c898d0ba21424a9e885f0b2e184c3048023003e00644e7972701ea23f419d896f041a0344c87972306be3b5217cc5dd00f6238c4598509088e152403d89a31166238c00f801912ae03dcb1f9498837f133c03d88b311c6004400c853f131a06fc4c482f911b2027c036879300f622cc471801f003203d43eb88fc85f3238c03d88b30a12007c00c83ab0f2a03d447e899701a262ac2e297291db622541ae896e837f06fc49d853f131a0be471789970b8a239c46c88f3139e23f2479c89502965d42473c86b0f8e62b406989568a7f14c4ad744cf899e01ec29f898891931b444ab453f91e601ec47388d92e822cfc4c68c272cfa217c464814d0a7e23f2464c0fb00f6238ca2588c911f923ce03d88e711b216344b79741167e2634613967d10c629d4ae48143132d239e03d88e311ce5d244c448e7ae7a263428089972b32217c07d89cf2ea223f40a588c9b126255a421c14d01a21424c3098a68faf0344693439d873a61723c9c01f00321e4c1ee80f70fd91f563b485d9091251aa3e7d11b1d8e0a448ee47cb851a388a359c537332d14fe30786090dca680a29cc19530ad13561ef998a837f175420a8419322105961ef94d102c2662203dc8e30022183c00f80190a7214fc03d80ff037e14240b288dd0b92549443587c709aa256c14380f701a6224448086b3022e0b9417a89bb0f161f2cd0383df013e4dc23e5c8dd0d661f2c4b946b380da1acc2cb89a68f972374a92886314ea1e6e2c694008d67105420b806500da64644d344d591ba238c284952510d61f1c491806b12b60e4e06998dc82cb238c03d81bf0a1203fc29f944f082a0044307801f0c1200641c9809f09aa237c0b288c900de0a1c07b820b11a2034c1768d391a5a34ac697854905aa1ca479b416589aa059403d80ff0a7e004400c8393013e238c0df8509289e183c00f8609050e23443cd80d3041e1aca26ad44f0a7e01ec0df839302ca135407f80110032027c3c788e30a1218243cd820f2d5a1524844479b8752184c01183db2b511ace00f801901ee183c30496ad0a921b947848eff05aa3cea26ad76901fe004400c809f11c614243098023003e18043e780f70d660e7c3a9833b09aa4f340698d291a620d2469e46b38c120064105860f003e0a1c284861300465adc19d84d501a634b46998d2b1a620d6c16a879b1239135648c932712a5059603d80ff0a7e004400c8393013e1e3c47181bf0a121824300857909aa05943b286b30f961a343878d5b0f9f01b403589248f9714fc3c784d502ca15e43b2860f0c121f2a359c8e30a12183c30486b30f971a2437246b391be03fc0088019013e1824300868d11921c3ccea416580f614fc00c8023073e05941ee80ff0032007c35943938f1e14fc2cb976907261356011801931521e1c1ee81648727165cbb4807b01fe1f2cb1f41bf80f603fc29f944f0a72238c0088613004600644db88eb0f1e06fc1ee95fd0b7e0e4c19d84d50b2e1f3c04e83a92afd1f3e2cb8981082a105c304801909021a2c497820d00d6362c6e6835f1b6d1f2e2cb84150022105cacd8687075268c424044d5a89e01ec07f8539136e238c29f81bf07ba1e3cafe85bf072626044758011003e006404f89c300da03dc4b380d307a234da1c9c01f0032058407b81ce837f1e3c47580ff0022182400c890d032a03440a681b70faa29d426a86cf31521e1c4c096b90786160c2cb8967041e0e4c04f89c3037e24bcb5689de89ab2434475814d032a03440db87d71112210c3e5839f09aa270c2cb95b3340e1d944ef892f0cba142ca7247cb91d624340a6819513025ae41e985972ad6270a205c5850f9d102630786092f321b9203dc07b0a7e513c20488a7117e16342058387073e22c447388a9032a0f4c3e5879891cf007c00c88e6881701ec204944f0a7e229c471801f0032102c45488e787ba1ace07b9942881722fc2c6840b1186141c2f3885f01f65e4c456440b8f1e1634a2c88ad11725e4c06d84370a02592a204c07b0022183c00f86010f1e0a1c2048311077e5cd415a83a927991026a27853f099e1e3c00886090c0200644738409073e0ea410781ef0d660c6c4d7840b01460f7447944098c1e1804365878f0a7e513c2079a4d08120c6c1ed89452d72165ca87854125a1239e30784cf0c021b2c00f944f0a7e0a1c00886130046182400c833d274e1acc18d89af11ce5e641cf83a9041e028c68483a9073e2d244794d09803200440518609041e23544a989751af224725a4c32b21ba1f0a479d6b90eb6215c48e945511e5239e0088613004618041f981490e8a20e68758f6b068a0d247b646b38c1e1804365878f0c121b944a298a90f0e0f74b5c85972a1e150498344cfae8258fc3c787832e8616fc1df95c280f7513c29c88e3136e22dc5a489a70a0201ec97e86a90ed21724c61967c80f7513c29c89b71356171c47184891692269c280853f11ba17643b484cf12020654a92807b10c1133e29c944f136e26ac2e388e31692269c28084370a7e23742c680110c1e007c30486010032512c4b9814f1a121e2c4ad8287041e20e435486b301b2))))) (q (q (q (ReplayFast.packedGroup 6 0x4eea546c5891519405e438887327821ed4a94800101913ef6c9d990d189d3eb6395854a99eb12a467a4f6f8c7264ba67bc4a319ed353e28d851f18a52e3600c801f01e525ae2c3948c92cf01b4a4249638baa2e5a4afc95f0a2e144c524495f948a147c628449f893e3acc97984a325ed25762269a2c89cf15ec27385c0893f127c98384a11d8d127e24f84a91d71256e2ea84c48ae33eb42b88f6f069e3ef24abc015003603ca4a9d8cf0a9524d62ea979e91eb1a4c16a88f492331a4c16a80ad11eb5b0c9d7827881bf00a40878074809f013c17080ab01bd23461ba992a915b22b41789818915b28841798a5a8f3768849b145d187460cda0e6c1cd00f61e6c29785d112ce106420b801f00321b7c3c584f50f0e03cc4ab83df07ba273c4a9895b330e23423cdce03039917460e682fb8a5601ea0e6d44f039a25ac4b3807b0832105c17d88f501da5134277895d09ee1494b3e85d112bd0bee0e6807b082a0beca47895e85f725ac4b381cd05f6257428c967d0ba32184a2195fb12ad0bee2e4807b082a106429494c52e660334468814d2c4a217c07d948f036e257c2d486ad320d07364b5879b039a24644b58967115a17444ae8d6710ca222443587c70a3e258c06683dd2c52547c49a88d105f662b24b1c96b00f6106420b84f50d9e5c4c6a7491992d6259c0e685d112ba359c42f80fb11ea4074354878f12ae2e344a9901707b661922e8c96b00f6007c00c85d101e64d243cdc91912bd17464b588ad12c60bec49a81cd12ce17443cd49198d5a40723cdd93b2c52257a2e8c96b115a258c180891912ce105420b886314ea165c34585d134921204468895300ca1e6a6a7d6291269258e45681cd12d6007c00c89631a9e03ca4b1c967115a25ac03d934912be64ec432888912c5353e2cb89670a3e105420b83dd07b2650ca8f8953019a2344995886310d629d43e38d4f022e646c48c496380f6106420b84f526921b3c5a2895e839b255c4b388ad12d6147c0e690452b32258a822c5972012256c456896b082a105c00f801910d6208c3e39045019a03cc08b9a4900ca254cba7848129961a2c48c504590c2510c4b5807b269257ec4af41cd92ce22b4804896b12ba359c43588230f8e259c4ad83ed07865d3c1e4972911ea23440b098ad019a073280ec8ad12ce147c2e4901d10c2510c4b385c92bf2255a80ec5e512cd405e20c84150d5a131c4af5009a01226ec4ad82f5116d4026804896b05e2230a804c2f3060622b2800c45108412ede5798bb69a1300ec6844ff580525b827b6c53334851fb61ee87ec9ed70f34af14f3b852e6522205c5c708152cfe1478b3e9e730aa49eb45738d2a15ca79bc369066d347e0328d1e9dff16d4a7f4ed5807e618a717c2ab2679380eb96807a9bf35cc403d42e785e20b9c06c4dcdb3924eca350c6a12fd136fe2aa97189b3713f4bb84d8581a660023d3c5cb0f4d35e62e695949acf162cc414d498b1a532269ec20f1a73017c9e54d378ca64aaa698c5fb303534be1e4997c9a5b06542e498849a570c0ca5083ef0b422084a1695bc9a4f17542194d098c5e55dc0e84c2782662d260228148967f0b0c05796f294ab26bcaf68a12935f00cc2518105018904de09b938692e70a6414d8e068437681410d89731fb1086e10e821b32bd265e1a3834b224126464c88997218e087c88549978432084c9104991a2ee44dc11590a492e7089c7fd493ba1ce0a6c716492f925e24ec9a182350466361249dc92f1afe44bc11b9158925f24bc49d821d043e36ea49dc92f1b3608948fe492f8436088c1108da4924b24bc49299470436088c864492f925e564c113822f227124be84f909b046a429a492c213043268da0e4c5c10afa0722491c69b2839247e2fe9a1e923b59747bd48fd89f62952479d26b1f920d0c95148e79b7e35241a18db491c737ec70183451bf1232684688c90dda1bc484548c9a0621ba481748958b3202440c347d7824e5be40904569868e15a20d1d6bd0396068c9a047938f2640241628ff48f270b2c15f901c85f3111c22241bfa0e2411480d92df200d034683890730dd641b2051c0db079e06ea03dc0a300f6513c4cf40a3837e034417c80a30f2510262c69a3b28ba591a051c07b11c6004400c89cf11b21f5c4c483dd0f1e1e1c20487ed2c320e7c1d489ed123e255cb1f89af063626340518d788faf273c46c858d09f6171c2f0886b10461f5c4c68597135e69244d1896f3476255a3ebc9cf11b2163427d85c70bc221ac41188612886217c41f987f2ea61b3c06684d512de0e441f583f107861e243c387670f161dd437689a285f306fc17c879380f6264217cc2f90f2601ec47185c709f61f5c2f2885f107e5fac4ab47d780f6268a3c9c07b11f90be603d88fd11c601ec0df82f901a1133e11a822f1acd0be64d78991131a162cbce885f107e5d4c06d895681a306fc03d88e3099e0be406888fd0a121e2ca96885f1c5d03462ee85470032007c07a88e3099e142403d86010c1e1b0c4c888fd134603443568f3885f306fc2ee807b082a004420b80190f26151c17c898d0b2e11f423d89cf0d1602723c9c79311c601ec3eb84ce9087165c24047d793222624717886310d620d441189970b0a1f5c4b79a492e52165c46c898d00da67923ebc9cf12ae23643cac2f10a7f0f2ca4144cf80f6) (ReplayFast.packedGroup 6 0x4ebe91b829d1cf132ce1a28cb2a71738fc867828d217d24ee49d90c2a65b0a6c8734fb9b2723ee41a783511ef53ee67dc835321d948562fe85ff2a420a0a8fcc1432a2d479e8f391f886ff15f41bf51e7a42a0d148f352c3acc246ec1468e96a39717f4140512185ca596c14c82971d8d40167ac834320793fee89090051ff544868909053042a3faa890c21904463f82875c51f2b3a4caa7b1cf611ec61ba47af50b786fa195c85b50c98a3e1c0a81dc76b0f113eee81d8fbb16824e248644fbb9f7640ee825903b06820d141a190691fc661ac7ab484581de2112865c6030c2a1d12864d04b1fc60d347ab50b78412647410550a59fd241441a090409f773eeccd39387001a5e5a7ddc0432f9e17fc9e64ea7a50243bc753834f069a4b0c9c48fba9d4f4a048778341249d16762ce87849cbb02240c24e319c6208b411990c89c6347f411490e4995f1724afd85132abd329e3c59810994b1664a814ca3b2c2653a64bc31b309d324e2e498be991705540c34c899cc6432c8cb82911ce524161c4890499071bdc4414bb7b3023f841a4905896070d041a2912094ab0a7452a43d795e62edc58183d107ae2c2a581d8df160532066408c83216e0a547184c83853a0a4c72e4c819d4e43fc14891ca98fb1b6414a829d216531debaa81ce98e731cc63b91f30682433263bc34f068a430263ace69068a39da639d20321860d248f24c71a3d647ec1a2922698a706541e487d107d531462cb878b29e92f561ca99ea96df1ce479b49bd8dd25bb2215c627006a107a18cd02d1ab6043470c425d8f121c543c240df8b02320421583190b0216b408e81190b7216d44de8499098a5a9464c8b6f01be0114852844709064cb40b3818d04ba0ac40d7425da81e046407f825d18fe02b40148bd501871eac3da80c297ab332c03c425d84ba668206fc11d023216d42d684c501be2dbe15793a12716094c24140df8b5a04742da84c52d4a326424c811901fe037ca078b6f192602b46548c95052253945cfc62304624c7a5b7cc7718e60d4c7b78c7c81bf046463a8c930b5a04742da84c52d4a3264056849901fe2e7c5ea90a5088e325c026811d01fe329c64a8b6f042e037a5eacc932d4a32640568499001e43ac64b804d194e32545b78ca9042e114c06fc0c52ffe037a5cfc49916de325c64980ad018a1ecc3f888f5195926f62c089bd08552dbe64a8291053a3264b528caa937b16e42d6811d0232553cb9b90a491eb1a4c16a8278885704742c0842b194d224e11282d50fcd19c60568217052223d2215c5810632320408e85b50b5a130408c847d0bd610ac2da8c75194a11342508c53185e314462684ed01da32bc5ea8b21079e1dfc651442b8b020c64640811d0b6a16b4260811908fa17ac18a831118ea329422684a118a626f45b78b9f18a2313407384ed27025ac408a8c97195608948758ca88633160464085810856046408e847d0ce216d42d684c119ea32bc3938ca7194a31d418c8313089a2e7c5b78cab190632a408a939b044a325a215c5810b5a04742da9769348a10ac26286718e4232ba215c31306324e2c08c811d191210ac9d78893193231c414a8291197d10ae2da85550e221c7431a8893085610cc353800f0ce132261898319271604640538c8398ea325465782310e4e32a2449c11d0b6a16b426283130232500c2fe8893085531c66388c8b19060a4c0538c8d04621c9c64447e780521f9aacdd92f0eb956562ea94f6ab27045470e901b05223fb2ac8c3710b01563e31b82530d19561e2cb847caaff2d5c28f8a04aaef0904b58556b8c7a0acc991459d8ed65e94c548657041600540b195a88ae315c4be7859caa6b4b148e382d122d554b6cce903aaa1f4b14a879254a8e71daca398786aa1f0ec48e354ffaebe25faa72d5ed0189537e09d818532f63ea49e5d0ed0686437a45dc513117657ea6c0d3cb1b0153463568c4aa9430cac5fb4b8d882e01ec6fc8b8d0dbe13d296fd2df20155266c6185e0a7bf146cad052418e865e42570c3d12482493c9ef8ae0a90715e4a4194aea92f1dac3c3973f27f25642a46c12f0d755216bb787749a7b4f8c69e54838c661d92a35cb5d06562d9a9ebd75f2e524f5a9e5d3cb22d15176a4b8186a89b29941e38a60a84f010c0f8541d901e20629ebc76b0eda16dc0ac83a50b365354b2693ed170e57549f353cb8462428267dc3c5307133de35697572bf533d667b8cf519f5332e6658cc3042e31fa65dc2ab10d131ee65d822b045231ea65dcc77046e32ea164c21f05914ede10f98070591154e2aa85532b1d4ece9ff96f2992700cc0188c92a75f15ec2ba9891302601042414cf7894233da2fbc5f72d1d4dc634993430de219243fc88170da54db69d280c4a6c75b5c3fb5343858a5b2299ec82f0f76032a999c57d0aea0632993c25703e14b4612497048593192c16452678c4608643258666a2ff047c15b5177888e0292387c70f2c0543ae32790eaa273155c87cc17f249543ae2aa85530c62561a870c6950dc94376025810700e942ee12296e6a14f15542ab833ca14b16d42d68b970859427e2ba85c0809f04140274df585120a3c9918df4a1374834736829523214236c2a972f051a46da839d85523fd398e731829705360a3485d4e639c4e38e41458e629c4f0a3c14c8e26a08b0d3ccdb501d8c72)) (q (ReplayFast.packedGroup 6 0x61269bcd3727cd5d2e2ff9a1aa1ef43dc751829123895cc61c198f104152de65aa8a0d05ea2de23a0c31330891aae3a086aa87f70fec1fe91f689e3121c278572f85e25cbab7ac02d00ee5bd45cf5153ae62454a369c693009a193416a81fd31021b4aba4c28d1c255d167f9834920915cde0059736ae8707dc1b05741b02a288417882eb14195cf6189984eae770bc45ab5737891e2e5ab9ac2eb14455cce036806f14f534b61e48d2c8e5b1e2c3964a57842e295a6dfc6131b7d58c65d39630937b18744de53b385264eca713c29b1c4d4006310900094ab02ac52a49af853a26ba99dc6ef267559361129958973f00b45cf442b895210aa491c2ab12451e7602d879c9e77188c79d55ff8dba1b6c36f807b0c31527608e949c817b00a405e49e98c0e27a2adfd64d31dd0cc61128330a7db1e2c9f6472d974e1cb2a5fc78b297d36fe2948dbe935f02ac4d7449b815e126a99dc2db267537460328dd0a28f56fcaff8107228d5cc61e283cb14315cbe06787c0ae5b5414a2e570589c216025bdcb7b10415196430953ca86f50dc2449704a8bb0554a32945c8fdb105c20c87ecae57529ca735727861a0482b91c16304020e02b90c2f32ee55c6683a8fe5069240f2b8bd023206a0d247ee571387962bf2695c3cd1a555c1627c936aadf30f3cc1b56ed86060bc45f156e78606605ab70c6df2e2d52f6a2f993a86cf52f41b356d7808e11fab64cbf117ca07dc5bc56c389de01ea9fcc6ad27f113462c384f909a15ae6a028382ad6f0e241ca8b5cad5b0a74709553782aa5124078953700495a961e599faac0b19acb02807887731a1c2cb83b8ad2b07dc66897c9225d59fea028380acc3055c03e818cacbb2c3420e8b0ea8ff206ca3f5537900a53b23dfc6b909861314212953681bb1efc06e564d83b60764131564b85e6559ab24c5a5077558fe330845aac535dac40f46b98d821ae2b0cc391307e5722b04c80f076d57f628386fcab7b0f7cb90543f8af250faa31cf1128c64642a42d17f030d054e00a81530d75104e3248412a88b0e245554b8d88322e329ebd44530614a06303948495c70bcc17f8ae2a47f4f5c3c15153944a0f1c50b435fa47e454c1af9280ab630c0c17f8a0c900b16e40e34355865621e41aa880529bb159c2b29932a9b7047c2614b2b87122caaa5bc2f3304105a65a3851d02d12b362808acca933165c3ae54858c1a1b9232ac6550cae16043ac8382a8e70bcc1e583ec8bb3028c2ec87d2a83b0bcc2898700a7f3144c37f52ed8722536cae4525785e61ab4a4240f1a89203c401248999b7a1602353c81b0d522262248c4910d4d49362cc80973015450e0ab818c9ef3182c30886e498cf5a04b8a4c65873256c2628d7870a8d313e289953c85c70b3417186fe98771bbc9054c21a8e61e125ffd93d0f0516762e4876929310e7e1cf878f07b6103418a859c96570f141958b2b07d12f6ec9083eb0b42167c5954b738a3e495a5a1c3c733f52caea0e83ba95c30e94ca74ad18efe419a4f6cc512b79272604b9744938f0434812438f879607dc1c798e110322084406942d06ce178a3f6c4f500f51e36610878d16562dcc61d89c9138e1e3c3f68ad12e7e4fe4a1483db28aa2ffa3f6c78d1656513c632819516860f545ed478d989e30ec1ec8bff189e30ec1ee878f32c62b443c68c210fda58d4b5e89ed071a0cac5708bda98a30c0cc204c4f98ce2dcc5958c510f32512c5ff8bdb0796313c7bc9830989f27244e3858b0b1a313ca6c8ad09f7b0c0ca5b4c5198a2319ea278c6498a32f6c61083c705e20fb440d8821288650b47de85c928ea56f439f8c5118cd436e1cb83f0994b025c6524b73a89e31945b98c6717b60f3c1798d2d18412dce86d8ad132462dcc1ca944f18ca17246298c20a1b7513c632858d21b603ec42f9830a1b7280c61050c186f664fa6dec05d0af61704273964896b70a546de4a7996b60e5c1c48a7896b72d6c1c68a7c9efb450c7be50459f26480c1a591e498fb1634a6e46d998fa46dc36c829121cd060e0c192ec9c5743047158299208943061a083452cbd2c0e581924d21be0d3c93f4e2b9c56430414d90da874f0e9caab52b99fe64124cb0947b1ecf42641a98f6696072c0c8768349257157e6b7796e90241578e026864b2c110b3e8e282cf1e0d134e01784d2aaf316bc2d980baa39b0a348e051c3a38645bc160912aa3870afc16391cca137426c6e082271b51426e11695789d43471cbfc9210974f105c20c84ed00f52e8619597fc92d7172c4b545f98bf22eb45d3850d174117662ec97f69cb7426c72d91c3051a3a828e1d1c31cb70a6c1478e5a9a0b181c68255b3b11e40da868d1e521a20a649244e63822a41524b9ce6312e63fb414b8e1c9cc73f74c438e0c9913398c64455af807e5bdcaec875eab530a347c88f9f068a3e4a7c6c29b23193e0e7c18f8523720d2c8ce4f839f063e341a191aa9f070d441a28f82ab3b0d14aafd1991cca0a6c8ed550386a23a5aa72d4e5051a0a547cd54e59bee0a3c70053a9a64617fcbe75215850209fc2fe93a8a11b4854c9b93a6a0e7423483953cb85160a5c73350afa9ca433a644cc8927960a7485753cb9c520a4c72a53b3815a4ecc5094f7bb2f64f2c7bd54f5a9ea540c7c9834723c9540e1a683411f2153d686196951ed153968cd82911cf1) (q (ReplayFast.packedGroup 6 0x4b0a715c2e51c5551a6aae946882a7155c0a9559b844a578a713c5752b3537d66fa8e26a92f1e3ca4b47e7844a1f9a9b8c2c526e1596e27d8ad886230c4418a87c2a7974b643c2450d8a1a28e29d7c4030f354e2e14490af10d2448689093af2cb542be85793cb271568ce733829d217d2a561e283c7152968c6a308c2ab45b0eec2b383452f21592e1e7964aadbb1614b6e53d78b924f5ad10c78b17fd686e0ca9a1aae571754b95577d87be547a078c1552a0a2254078479f8a9a17343cf4bffacaa2ffaa75c3d3032a033ca75977cb43b4084201900cb4370f54bbe47d58b9e1f52d07c115212d681614691dca8f31624a3c5a0384b61d92539ca73162b2c54af58b36b2bb050c7ca54eba9d66572cf2ce7933ca48dacf1c50f33c55ddebbb83f0b3ef0654a1c59f385ea2f3a67cccf91a1612a464659eb9b9e34942548ddab3cb12a490f59d58432362aa71d4e303c966de0ac83a5070166ae1819838b34f053ca9d59a1a8562fc268dc5cd1a35544e1ca9024a497066c9254963aa12544c2de800912c5492e0d5924b26c1544ea8485bd2a26003c4b1599d82b20e840c45629ac520fb2925c15b249516ae24385aab32f00f4ae3598dae0232223d3c5cf0aba1e9c42685a5113a1dd2cc5c38d17e55ce69f09738a1cb36ec9548e91236a43943389158b3130c341e05983914a4cbacc0d99f208e0d4c7ef597d9aa240bc1188fdcb2f740a470a810d1ab165d670881011db5271e6aa89c71c21653609d8bb6b053228c1e298288373053417985cf079e495c2d481b8a9c30e94a705871abf61e32c13c83b2886609abb9c7432ee5211e0f287988fb765343cc456bb0e204844208847019a1e7c3ed856ab2bf0a241e05959829a34baca6d4431af140ae6a8902b08a240ba68dc5cf0f192d6e68d8b5b1b214e46251939090ff128c43f4dc38a2628ea626cdc3189965261b98580b28f23f452d5001805e4002963c8430a8131662bb9680942f192c24d44f998b2317c63484f918d91a863c086a093c71e6450c8a172bca278a6e2c135066931369678dc508a24b1a5e6cc4d17995ebe05297af0b2e010423d593f807e4f32c9cc28d1d3906c62ea81b0b26f056ccc156c3882e1064b615933801a0cd2c95d4f9308132de65b8cd3052e3212065c0cb1b3a39b40879208888313b4220958ab0bb617432d591d8c7266aa8e0d0f31d3e0a448e05885b456384aa31c03d3109000e0019342859f0b3ca314edd9dba355a87ac6532dca018487a533bb47e4ceac8dc289050564662289a1d2df56446223854a9dbb384c0808edcad67041cb59590f80a63652c7fc03f2f2d5ad602696b4b1070134c4153d18b624f42aa3c5b12a8d554e2d99552a1eb017c87a58438baa610ac78c597014963be2ea92c12681637e8b391bf05aa4b4a96ac34f25a9371e28e895e94a300245284dc39b8e4b242298dc29b8f112c2268dc6b1bb05fc95558c3825e05ec0a4561b8b360eba6c0c64b0c461994b0d96a29adb35b46c058bbad061e0a6b6d8bb043208946b658bf8c4608c4b818b9eb17743cc6e3821722d162aecfb8860b15302ac0809584b10312a4ad3573b8c961992b9ac7430f31032e06598809447575c9a04a0f941e5cd451182ed1485283e507973b16d9629e14482809a6334c43af589397ee5694623588f829a6542c46c8a526c1073e45281ce8197044c0868e9c818f031c00180ca95873124ad28ac2b10f53e4b555885a9f20272c41c02900e9620668e987f8222356ac31c19d0291618605080a50b3653b2c2ec5770eb9615e3f8998c859f0b3c16282c31e5915162238544b0ab18bc01d841f3176499a217c447085d613e07f80f2a7df0a449f75845a7de57b4b5153ef80664fba43dc87b332115ce1448572937b17d4b47487f8c3a26f49c8887f00061ee406353b582064ed2adbc691057e56dccc7584182fe410a061c0290156030ccad583f847a5ac2c1bc2bf03f9608601696db173d606e3f89342b03311ac9d1581784560afcc0ac6230c96499c438887327821f7c0fe8001263d4d3e384934e948b29146a7c5151a9d29462fd820a91fb23f45285807857e192c3338855331d5ffe3298241278d5b1e37496c6adc75b8cbff90dc94270864933961b142560060028074a22b18f41579114affb02acbfe5581ab02032abfec1052d4d569e01a95a7083d4cf601a829b09524cf4215577f85125e6a522ca450a265dfa40ac5af10295fe60bf81a8ad4f112cb53539181964e44cc856a789421884b5355858c3a12a4ac257f785121b22522ca510a322912b71c0ab2dc55cd61f19734afe72fdc5e881f716d5295e3258a56a88b0e5ca2251c98b124722bf4d7f316d6312c1778bd0af3b30f4623841d18695b9ecdd967eab6356c4b738c4b06022daaad8ca5b2b622902bccd97525b95a0e3519252979b5a0c62b850f18c128be2878a4e80e328bc0388a0696332c645e680cf01b628f258cc9f71632034c57b578795a6623456554a1a942304ab2ed65d16215dc634d80b928360a1abb7d3790b814b8e3a192e2aed729ac537841d14d15da63568b16a7a702e49e954d1a9a230f2badc6f72d6b1874b5a41bf822a06faa0ac5ff28295d5e80f9035051a3882ba9c1151ec15d3e14b8fe2ad5b4194b568fe286470a2419153e7843a42b2996c297265907aed1981eb0086) (ReplayFast.packedGroup 6 0x29e1738a151296253405399cf29b2549c49f815517522e9406680ed01e22eb426880650b36061a053c0a715e225241e040a7835203c40a2814702760b9c50a894b129a166c36a8159267e5b6403280971696029c5d285ad0baa161c2c08ba9086a10742ae884f106e115c22a865d0cc213dc2fc94d517662e64b188715024d1b5657881a901e20b9c50a894b129a2e2c36a8b4b0b861d0c4fe8b908dab2e2c2cd8af117222524cb680d907c21b522f6d09d27cd0b9e173896701b22e441e28aef17150b9e4b380d917220b9c5498aef288a2e2c1f58819101a51bc2b292ed028603c2173c96701b22e44548819b2a3a512c2f68b8b05ce62dc1c4832b103220344078361076e0b541e08ad195a241aa577d44b15232bc45c8896701b20654a1185ec92cf259c5c58a9115262e44af280f092cf2a44549894b129a0f64578814d344e2e944b380f095232524cb18af092932e444a4813b01e2252c4a687690b9a1d0c6038ba513fa689c5c549fd832a52ca4a4c3ab172250aca388b8b1b8a0cacb9f878f29be3eaa4a3c5070f872dec1f8459f8b92314a1edc8191042203ca1685e107a316842cf83ba862354e49f840f181e2513c5d740f187b62bbc5c789470f32512c5c480f101b20f743e1831107521e3c20640f187b62bbca258b8917020f440788a910b1a066c1c883eb25da208409d942d2a1262ec2f1494787b62bbc4a380d907b22e241ee8b8107a268924a3c947078e2e024a3c0f1152216344a38821285a4ca4995990d0bce1e345d88ba30a12628c5d54947b3f62e02078c3db15de24fca8f8155019a0f0c4fe80d91a561e645958ba301e22eac284894707d60fb41c393513179251e40c8821107e50b4b5d40f18b3234ac3cc83db15de0554a8f893f1292251caaa80ef170251440c4818701e2026c1b480a7063a5bbca698b88965727f406c8d2b0f320f6c577951f078624fc0668949128e643428d886b10461f1c5958bab2aaa03bc5c0945105ce612c80183ee965734ac3cc990d10be20fc1ed8aef127e0334b4c85a50b4e34ac3cc89fd01b20f6c577944b17022e241738b2a9a570f6c577893f019a25244a394d9339e03b45d1878d317650dc5d549fd87b6658c57743db9292251c4fe80d90f1e2e3c6958b8907b60e7cd1397ad0f322e8ca4b85c90a36560c5484d2b93fa03645c7878f06ae0cac82486cd257127f6d088b890b920f340a88949128e0e24add83eb12265fbc2c185651032206c41085a90d522034a21942d06ca1dcca9e83290e7e52fc5d889fd1a56141c3c6879930862eaad08da110f322e3cbba8b80b4232e3c5c083c91a5a67741758a913422029a981c2e526064bead35c46108e21602b76d6ed0f315cee111973ab4d336f4058805d01e55f7e60997df16394c3e0309948a467376410b9182a45b047ca605223900a488491586eb2459201640286f50dde48ca402c80524454bee97d86f30df24c3a981c6f10df64c0a6e8cdd11ab5596eb2d8f548f971f2c8104459819a1162d33c3491fc169961a79098b4c70a548cd5a618d5e5d62d2fcff3212e0a747115913827605ba69bc1591a6e644c5705a5d962657ac59a5a5b83ca1e32c40d7c9124961de56b80db153d523e03d8529174d353e20a948f00f5291604c9876945f353c5228a49145e296a5bcc627310128865108b789b8f25ac5fe4d4f9a9e371ad2cc6ad0b1a16726e3cdc718be14446345a5798de57ac6165a55969a2f12d29d5a10f312a363a18143151905066bc8c04827b050409e8006b49f2184d26c66d150d692e0fb86ad227522f630386771179690e13289e92f054f4e9e98286b47f105c20a847aa287020c8a15a3b8e86157ad1bc58d2f2124be49798ff124908b688b92ad045a3762cf4d79f31d565f65e38a35019e2c4acbcc51d2b3d64cea7499e88aef15dc2bf818cb177171c2e2878c95572aacaf58c04b0df57943cc5825ab4a1e621dfc3bf0f1e41aa423c8610cda211ab20d253024157c6a3d95f1066924cec99893287a70f4cb205817842240dc80595b3043a63fc6b15213af3e0cda436c1f7226621b4b7896ef2326484c16d8f12aef316f42d984c09abb65f46ae8d4d046e3faa510d77914420c045f253e7b04a605ccbc93e6b04b605c6bb82131b15605e6d49979219d5de617682ef14b50cfe10482070c0e0cfab38d67127f13526bbc8d489abb65f411582291ab905be2c6814d02de5892b43cfdf06863f8222cc51f060201bc3308d7d2d0e1162acfc3012b3d5a561769694a51761acc7f818487f70fec945565b869e3d32b2bd05b068a4122b1fc9e904155416037963e872701bc1c9468786261a1aa2ec5410251054e0a9945c9b87147c6e150d98a12311284ec75710ad35f62ef85190cc261ba6b4c7570b0219646be90d9213a08946b45225acae41221add05b20920d6c80548058dd248920d0d6ef100a5f220a9c155034254140e3833701da181c0a94ad98172170256acd63206e04347114acd80d60c048754ac7958e141c5664ac795b214645634acf959e144cb2d4acf95aa141c56746878d0e60926c0c2191b01030e08080c2b02b0864c0a4df58516605a698c6771a612f3614d8df489f32f3427c4dc781fe371ac44c78b31755b1e30e96c682c7058cc4443fb87ee0feaaf1c3a527c952160aa9484a4af173c92b52c38512)))) (q (q (ReplayFast.packedGroup 6 0x27c3c689db1382162c1cf401f803206fc4ec401980da353c0df809f082a183c30080110032270c4ef89cb083a1b0c356907a8033004401186cf00da00641728d4f013e171400f89bf139a59a42ef8d7d10ca249c444830d128a1bfa00fc5850022027c1cf88371389004600c806d1a9e01ec0088419003d0e7e01186cf00320b940e6d6712c8d008e00c806d174e04743f6401f8b2e531408c980a80330ee40368d4f037e01ec20a80110c26008c00f8019039a26dc4d5839f11ba5ca419d924d1366269cb8d9517081604ec1a9834b2ab2612486a439f837e0ee40e689b70b1a07340368d4f077226ac0df89b7013e26ec45d8988839b027c0e6839f082e23bc04f8397037e277c2c6806d1a9e27342e785e310d6208c1f583c71345105e1cf81cd00da353c1798417097e66c447044bf85e6173c25f85df10d6208c86d85cf097e177c43588230b16592ca3988c72896235225fc5130b9e1794179886b10ca208c44484bf21b6237a25fc06d00f6165c294948f347e1b3c32e941c882f073417981bf073e01b46a7807b139623ac1cb98f713b2105c0a189c31f423e4c2cb85290eae68fa20bc8eb082a63dc4ec841d32b90e7e0e6806d1a9e06fc04f807b082a0044926841713be270c4e589d905e60e7ccf1441780da353c03d8011082a493430980232e520cec04f8417139a27144ed9669083a1bf481f834b0815105e0368d4f00f6004492681cd05e60e7c81685130a3226fa1cfc1cd05e6273c03d97290772105c271839f07720f8220bc9cf2e520ee41f086010c261d14ba889cf00465ca419d878915e65d8c0bd91e687bb050cbbd43b9813e01b46a7860f0c020efc36380a70022007c48a9795062a073414181ef11960f742018c81128a4774168918485f70efc4b980a6837f01b403d852d2a61027e6fc806d80f6004400c8909037e105c3c883b9013e182429582fb138626dc03685110a4612fc5d381cd0e16682a288c60905f6272c17d852b0f2218240df84170772270c48480110032027cbe889b700da144430b872b3416073230bcba71ba61c540e682f11b450bee17d84168a57182420b807b0a5622fa304c5c91212004400c84170772027c3c881bf0c26185c30486010f16380caff84f70fda1e1c06698890786219ca92885f10d603ec3e398e510de24044d3944b315a0734107879290df5f44481898d2896661c4ba4867916e22cccc399dd1162367c45443b980f610541dc47919212229c0df88dd00f6105c29588eb0832073417885c911b221bc1e399b511bd105e20b8909037e237447788a7289e23ac28f953d10d6208c4a488d8882f513c0df88c3082e277c43390090f21219e28a851b139a22e44e24791882e277c0df89bb2a7a21ac1cb94b4882f230c20b85890f222e14c6947918f22230c0df89b70606219c4c0899f0c1e18041e28c09138622e43614867837e26dc4339a49121a52b44cf47918f22105c48498f702863d823c8c6a925fa1ab44e5441793b2230c0df8791117226cc18184168f2306fc46187911356252e2e4839732411e46461858d31a62194444886b0f8e147c43381bf082a1ab44d9830321921bfc32e86cf0fda033408b8791082d230e43388bf0f3216340df88b72662218c53a91c909ae22a4d2488b0917301ec20a84190baa5732433c59710ce22e446188bf108e359a4a4d97f0399219e2cb81bf129226dc4d98867134d25262cb8949138a276c4ef88678b8a2e1443349498b2e0c0c20b89490cf6270a4a4c5970606105c036956e882f01ec20c841713822764036851d265643ac43280cd111213d4b6186cf0a961bfc35492fc922357b49f743dd877e25241fa88ca837f244400c8023077e007c0089701122a029c30786130c0225343628321048e252c1ec83dd067606fa4a6c7291c05244630083bf00224e9c48a89090c2663dc3a281a912220ffc3af494b877e029c00c8023003e0044b8081150c1e18043c78b8d0d8a425a48ac3bf0c1e007c48a828312930efc05380110c024e9c6444915877e01ec30784170c021b2c59e86c49213180448486132e8d24461df80a70022183c011801f0c0200643cb86c51196100ccc649098b2a5ca4484898112fa175c3b4896e9213165430086130e8a273c48a88a91212240448685cd0e860e24c9090990f16244248ac91528aa262248ac3892ea2052c48a81cd293e1e6248ac3892ea2052c2e68743086923361c494609197183c00f828301b10ae672d82b9014d20de3a1840a8bf340fc827834520f90e7e3048019041e0734307801f050e0f5c8c9913305a63c4a15dcc111816107460640f1a0265d2481340d985765994053c0f1106e17e406c839f0756029c5a6813b28e23714b9f878f29bd20de1cf80a701e2691c5a64435879a64021e8c3c506560fac40c8821101e50b41e885e2873f17e406c843515161e3c1cf8a8928aa0cac52f89151b8a41221cfc8cb119a029c1cf9a2713c203c49ef8a8e886b029c2c69831086a21822fcd4530bf105c6997814b02e11b562e499e08bf303c40539935169915b6a2f98308abb1e2c83544d7829e568a268d9771fe5115e2c285c50bc6218c53a91c888ab175429b8c972e6e01f4a288962814f513c0538a9301e257ac5c844358cda079407842e786560e34406880f107e51bc1b083b70ada0b5426b85a72c91) (q (ReplayFast.packedGroup 6 0x4852305c4012f8a4152304d40333fd18067ea834324f515461a18e828a6b53947c5452b9fa63e9c1a28fb2853b28bc8524299ac1a5d8214bc299053a48d414b8298897f0d3c1a98fb2848f091c87a4459af8a006220bc3bf2b26029a1fdccb90b810a6676282991ced0f6e6398e2b21a24cb474a83491c590e3eab599ed2f350d66b3191e483bf0d640ef838f09fe1424634438fb28e0d6652983590a0e142c527435994a629340f1c51f18c1077e63688fd0a2a318a0c1d1bb25660a5474b417db41e029a0b7c03d313505a6aa784c2803b0044cf7801783c600740b488ff06b2005c46d816f028626c20b7c58d3062218c53a8417287a25c20b4c011003a078c00b88db06b2172430a861103b2076c0be813b2c4a5dec0b7886110c60e1c1c6839900ca510c41a8a7512e22484ce495bf04d20f0c32e86890d165c444dc89a5192605a4053830d116905f60be814d286626c20bec58d03b2077c1c3838d107225c439f99c907865c449eb4017802e078c00e859b31820d644c286010b9227f4a3a88ff114250bc428813b150e26c200bc17d071e005a0bec13b003a078c1c398c107f60d6200bc01d03c60d6400b813b169a26c200bc1e3003a005c3ab87510c02060a00bc1e306b200742cd83ad07b6005c0be89b9124207640ed8459194a26b42838dd10a6648b44d484810d5a106cc13946488b3078c1ac801d137222d428f835903c600744d895a1130905f64dc82e5124217242ee81d903b6182c30189a50d1a162c28c86610bbe5d646e8886310d61aa435786ad106a1f1c05389a902fa22d42a4959f091611620bec2e503ba0764a42852511fe256429a89ac802f0d640f1801d13720f6c1d68921001e182c3018017219605f44d2868d01421464330811f13621d0c97f417d82fa26e41d689210b3607640ed81df012e22d428f852b0eae3fe44a1999f08ca32442c043db803a078c1ac86150c060f6c3a281db03b20eb449085ed02fe26e42e484bf0aa218063a189b08aa30eb449081d903b6077c0c1875710ae025c45a830123e643341a38f9e897f26e41d6892103b2003c0ed860b0c06005c4d2868d0b16146433085df10ae26444318065014220d4a66845b136226b420e852513510fee4d88743150e214c405933513090f6e0f1801d03b607641d689210f1656ca1c7c1e3003a185430189b10e8a1d0c3c5818383b2077cbf2401d803a1854301818286b740847f982911c45060e3a2878b0a5500761ac801d134212fc4aa818311f60d6c1e584bf28c226520c1c2f30b92251cc3483cf2df2592c4c981bd0b52162c066925713164d244c74021a30a0b5498c401d803a0d641fd8417030600842e48bf111a627b40aa88af2f1625dc28395a112f5060e2e4802107120f6c0c188ed05e60fa440d94431af223920c1c32b0712105c2e481df0aa2060c460838f20720eb449841838b36055419581d903b6182c0ef9a3d2f1624c4cab81f7198a45440c18d688aa30cac1c485c913da0bcc1f4881910362034a2183611af207dc3cc9a3d12550f6e1958021119e25a40aa89ed115668f4bc5891712c2532c283881929ba0f6a1fdc58d072e15b4010c41707f500761ac81d903be00742cf86d5068a0d3c7ef401d86b2243c00e88c5072e1634cc398310ada23dc43583c33392208c1d1957d11e100760ed81df003a0f0c1e288f702b20e1200ec90f03c60084007801d03be005cbaf88f90aa20f844824551802e0074010800f2ebe23e41d688f1120e532ca558d788a5707640ef85119fe641241a49098897f0e5c46b975f071225b220ccfbd31a50fee1e283c712a10fe62e28389334d0d6e20b896c86b3513c0ef81dd07f61064485899b082e25fc19581db06b60fe44ee878b235a0d648a8435ba89e0fec20c890b1336105c4bf83c506b60fa440d94431af2275220cc99b295a23a4a2a94fe882f076c0ef841587be05841c2440587460c921fdc1e3289e26d21adc38906b625fa1fcc2f312c90d7e4cb891c86b70e5cbaf88e886b30afc4b2428b83ba0764be395df014d078e30881e30c060efc1fc828b03c6100c1df80a703ba076464441e383c60efc05381dd03b242ba0f1c01105160efc05386150c220764010800f003a180c0ef83f507fe37341ac81e30d8a2fc4357927b25660d0488d41e38022184401083f5001e0074301861507fe37341df80a7062e246c0f18951077e029c0ee81d912da09c47ed435985160ffc0ed81df06b50a2e1df80a703ba077c145861103b2180c1fd8359082a105ca8790d305264eac92843598022077c30a861103b20084007801d03b6180c20c8955097e10147538dcd12da0d641af44bf83ba076ca9a43fb877e029c0ee81d91d4207740ec83bf014e1544301861107f31e5c362428b877e029c30881dd03b2180c1fc85510d8a1e5c14543f987fa0a2e1df80a703ba07640ef90fb24aa471c750834105160fe41fd441983ba077c0ed924f233e594c8a24417882a07641d88ea7080a4b1220ac1dd03b2077c8cf90b5068246bc202950e8773575c13f439f82ae1d3ca76818c85f717ecb1e41bd9032208407d942d33be06f20dfc5b12c2d027e00881dd2b5501ee49298ff0ec5008e008807d004501b6008859b2cc20614011d4670355007e13598ed04c500661df80a705f6100cd2f4011803e0064008806d1a9e) (ReplayFast.packedGroup 6 0x166c03d890d32aa22b469e890f2d920c948a049178f1e2fc4616891728aa2ce248bc155122b695c56f478f985a1da46258be528962ce4bba94ad14b62b7c0ac83a52856526c3c7490d8c122432487c59b075a67f4651876504be4792485c159341a0e94a15949b1a6d1e3e62f813b180e31ba364c3cf05e216142e2956687fb1e3c1fb859518960ff4cd0945518290ff609d8b4d18910fde466819b2a3e24fc28483bf07ee0ff4aa595c30d920ae2284c8cd0b36512c2ca890b00f6165462588cd002e24fc09d8147028a18244818c491486311428498b8919b01ec3c78b1e80f701ec2ca8b39119a50ac09d8b4d166d233603d8bf115fe0f2c2ca8b39119a2cda03dc3e30b2a166c0cd944b2a3e055449f877f0efa005c4858147028a182403d99fd173a0c945078c9b07831604c968dbd013e069c9e798fb078101ee1f1859b1216051c00b893f028a240c3048bf1071205540bf8051080e027c05a807b2ca21524b42937f03be339c2c9928480f706841928a0f01424804668912f231e53a416a807b16ad242e00b893f02aa547c0cd942f0356061c3a783ad0b5a17542c0890b121b23740a9490ba7e6283c48598610a9628bc01f92271f2e0d4c863490b88761194cb881df244e3e5c19a834b23d501be4f28a7b00de2aba484c12d270e15a20bec3bf02f91e4e3c990b1217a0d148594907a782615a3dfc79b0705004600887be920b0044b964903802259120a9c01102a5240600889628883004422048ff8022680247ec0113119073e00881ce91f70044ac548f9802254da35cc0110d7123de0088c2091e30044bc741b3802206ca477c011285123b600893ec91d70044ce848e980222e62452c0111149239600899f891c30044a5f48df80224a22447c011111d237600894d891b70044c6848d780226612340c0110d012356008941691370044a3447cf8022550a339c0110ce51e6e008889a8c3300445c340e9802203a2242c01109091826008952688ab0044aba440f80225462203c01128a10e9e0089488873b00446c6438f80224e5218dc01126a50c2e00893388527004430c402580220092140c31b07fe0c2a0f5c7cf319a0a4cd19401f875600441df83a7028a051c00b801f071e4d4cae1839d0d92101c18a81eb01b20a042fe860d0e8a15c2203c3bf11b6029a1cec31b080d0e3e2cd9660803f0e9c1df80a7073a004c00f831506360c2c13f987d2b25007e1ce807d00260e9c1df80a7024209fc02d801f30fa0e3c644439d881e0e741c7c3bf071e029c434879a873b004422a8283081e0e9c00b9451077e029c30499ff016632241ce93228c130e9c2078145077e029cc3e8c89050217f4306833d0e8a0f6a22ac011081e0e9c00b9451091e1824b0884548c130e9c0d38147077e029c3f694d7098e4e8421891cb1911103e00883a7002e51440d381a5028e05141df831b05060c2c46b848f29ae427c5cb811f31a10e9e0088e5d030a01f41d3831b03520a0c00b9416874f00440c2807d1cba0e9c1df80a7002e07aca0b81a905061e5cca7870b12464482203c407081e0efc46a979b264a07ac30482b891b715bc15c81eb013e67fa1cec5fb073a555c04a831b077e007c5c999fe91b3180cc2c422d845a236411782311b812366a6390ec91af004400b85bb0b7e4f44aa3811d008a0094c9e80ba852f0a5cb2f48d587ee0efc05395df0ade1a6c38f985e82af055c6e2994d1071233e1f088d282af00442bc8b41119e1d8c318857d002e371441c945b034e06949dd93b9170e230c0aa815728a2123c2c9877d11a70f5cb8c48cf9b8a2c0a465c78909b65d72463d2d521e123165f886ad17e5230e53c838b072a0e6455148c1888e1a3245fcc31186a310c2818c4a91734f8c1c0412d917222fc1a6812c917f41641a98fe08ad322fc2b49686917f3d4c7aa83411e9922e6b2d8f64916f18e4c8b420386fa080c85b48b384226202458c26d041522bec659929148122ae8679205068247d2454c8a9196a33bc1a48cda915322a46598cc091530d041a78ce0906f416cd328ff28fdb32ec1df80a7106e4ebc3f64837877e505414185d5345e32ec18580a72ad663f41acd7571f060d6441b485984220824492480b90163a541a48e7a90170d041a78e868fdb0efc3f6830b2716029a3f6c30b1e720efc05387cb8f9640da185c3bf28325054141840307ea63ac4548f392c9e18f411d830b10b21a64405837d0fda41dc96f904891530efca0a98eb114f100c58197cf1f7121be008998290cf100c17283bf014e388c7f982913439214e8ce90b3068e3e121acc35106960d6241bd5a911c5202e2ea90a72edd1fb62ea8c990b82164c9bd8f828f271e4c8dc834123551e4e1a7834923391e4620083ae8783029c1e095de8e170efc3cd80a68dfb41cc363828f052a31d222cc34b20b10a0e22c83bf242a0efc053811505051abe35786c706862f347c046c79f1a395a357d4e5051e0a541a18e688c2f11443f3460b8c2e41ca141d7c5212e0efc22c97c5014e100c200860b0c82576caec88810016687c1418613a0e618541a185348a5714ac309924906964ac2305c4012f8a415430597c52f7e0d447b046138a560d441a192788c17100c22c97c5077e029c9d4860b0c26185e30a8345246a3b1414691da8c2b47bc741828d2351184e22c860f877e))) (q (ReplayFast.packedGroup 6 0x1cfc3648437028205fc04b807d0112008c46a8bfd180a170c600949512d510de442824d289e1b241c38339032a0f24515972f177905061268339032a0f2444285db07c6513c0a0995f0626276c4cb87692c2230045fe852f0b9e300c21b84890ad50506a2783d90d920e1c19c83c9110a0934a2783ad16ba0bfc1f4881b28860502364c24d036a0f8c00b86c90c661d2c456c3e111dd1b261268339110a513c45686c9145522b652d944f115a0f641268339079222140da83e3012e02545fe96b716ba19841f0928e94b722b439f824d06722214a278a5b145615dc0c28c0502761da46038bfd30a25ce252dd44f07b2093419c83c9110a0c0cc1c85cd180922b62cd955a8d935dd45de424d8d924cfc1d281590b36154c52d838100aa0934b72967f04161d8c2fd992e849b4cfc0ac83a507020154a2783d90b36005cd06809b048a093411f88ad25561d8ca7a877d0efe101c53c8cd91ede611c66a4a79a182124c2c94a5b8672513c2a98a5b02b268344568329032a0f241f68819101e1da41dd4a5b8aa629e24f4d0a70b364e1c52d833c8d930e940ac859b2bc60e0c853940502b20e941c1933f2bc6166c1268763271250aa339d4cf0ce658da1d0d44f0e86301219cc6c906720e8454481590b36154c1d29a0d13d229e41ca8381193e5012544c3e3110a0ce436483a1036a2fb42eb8b4d26621d9c09d886b2ab2208c5ac957d194e2fc21d0c6c90b920ce454483a13246286451b964b0b0a1e621d0c6c9019e2a2419c8885176a513c0ac83a1178a166cc9181bd169a2f2435486ad02762f0c0c593550baa5a14c674a8995121b2450380cf169d2a263648339110a2a245128553146e55f4410942d26621e62544c3950d92172419c888532126484410942d26622fb42a98c2a93d3166ca1596d902762d345b246c9a89e0ce436483d9178e0bccbf0888517de0e942cd8a8902b206d499f942b00ca2a2c9c4838113d25bacb6c95b9146a65f460e851d2c512a2e442944f17de0ce499f83d9178e0bcc1d29413289e416481a839504be2d9a544d44f14a529e685383a50b36056499f942b27125f3c52dd4130bfe64ca364d44f110a2fbc2a9833994b61b2419c89b50b922acc2c2964b152d0ce652d8339079e297e22b8bc494b7513c55a814d13cf654461446c98d92279a19cc58d029a0e5c19c46c9a89e1b24c478ab48d931e2c998845710be21ac54b80fb10461b241e78bd507da279453d82e50bae1a242d4963701462ac24f3d44f18522acc5e289e18b1a05341cb83cf067122164f08a5b071205441e680173206244c1f585830aca168440c880d06ca0ca444249e194be296c1c483cd28c230ac52f8a5b02a20e241e689130b425184c8183eb10322084a1685e509ee03ecc3a80cd0b1627b43cc89e113ce306a52fc3892841296e1c48151079a507c1c48151079a513c48985a1086a294e3a18c28949b0bfcb834a15a31642b41a4915093cf025c09149e1986e2aca442c8850869277e31f9685325e69aa4eec5fb1179154e3c599230b36005c91f8159074a535457086db0aa65b9a4edc313025127662c6943a93ab687cc8d48858e7e2382425d24b0241158e2b1884b1109273e3be8ad8939b187432582250ccd272ec498ac0938b161427b9a4f0bcd270eaaf9235052a39da4e0d18d0c2a0a5473449bfa4464c0c37b92fa8d674efc35949bb8c421144acd40e581ca55e24dcc743188126de0cd95c2936b513c1ec8add34122ada0ded3310e86600a067c3cf019e06f4cfd49b393ce03b456749b187322db24d6d47b27122b82144c28921190ee614483b893570a249ee48d985125d2a053c28911b1004600880a69353579c05346878d0e029a1dfc3bf014d269e1449a20934b0a245ff49a3851250624d0c2892829267e144934e8e831d040534997ae7a029a4cad727014d1ae635c80a693270a24c76498f85124ea24c6c2892429262614495ae930b0a24cdc49818512521a4bfd17f014d05de144817692fb0a24cfa48f191e2029a4bdc28930f925de14495008d671acc053497585124e7a4b8c289278525be1448b8292db0a24c9e4969b066029a4b3d67b014d259614495d88be30a242f84963b1ae029a4b0d897014d25669cc80a692ab60340534951afba029a4a6c2891f4521a6144886892930a24abd494785125bda4a2c2892dfd24c6144965492570a24a86492785124e02491c2892c9d2486144954a923b0a24aed491b8512548a48bc28928050a16144828491030a2444041f3851207ca366c2890d992456144932485670acc05342af855e029a0f3c1e7014d1e3e14493a685630ac405342ad855a029a155c2ab014d0aa615480a6854f0a9c05342a18542029a152c2a5014d0a8e15180a684fb09f405341ed851207b20f7c28903dd0c76144831c863f0a2418f432185120c8235bc6b7014d0c4e18980a6861f0c3c05346bf8d7e029a365c2890d950af615e80a6856f0adc05346c18d82029a0f4c1e9014d1af635e80a6856b0ad405346c585121b1213fc28904fd0c3618680a687b324545f8878f18de30b41ec8b39077e029c6bc8897101e686c5f2491597ca1e3c48a891732c62ce248bc78f077e029c48b8a5b29d630b248bc78f003e2b7c61695e518dd243e2c4814325d91e3e48a8c4b0f1e2fc448b8c2d28aa2ce4195838913ba) (q (ReplayFast.packedGroup 6 0x55c85388a882af0efc15882b30556272c1cf81a7034a005c9dc81570b2e501c3b18631337e19d43408b3907f20a4cb9594a715de53e4aeb873d28f60e749e2803d1eda5c248a3824d2c56086cabf8af082af0efc15882b30556272c1cf81a7034a1aa4a2781570af2166c3aa94f92bae098c25e97bb3026157c2c9962f05761dfc27484db2f6a31dc093820f307a28bc54742bb98e653e409d944f0f120f0c26e95490bf22164459839714b22cdc15d979d312a2762459ca0500465daa42cd05934ce40e226ec1a7289e0f84bc1820f26c25e2c82188c309ba28bc50797cd21c9157e2bc813b0efa5ed4997978310b2230c50044bd85620acc1df82ab13960e7c0ab87550b3653e4aeb82630af212f43be97b5265e234a25ec49905620acc1df82ab13960e7c0ab87550b3653e4aeb82630af2069c0d2813b289e529c57784bd2a924cbc3bf855f117e2edca278397158e51122afca931646244225ec4892149098e0d381a52f9e51ec39d839d2f3e4f14a538aef007a5d74244826d06ea264452d4157834a069c9dc87630c6266fc1fc94f92bae055cbe7947b0e760e7430394a7007a1a34bae90c104c5055e9dc8763337e18c400b945b0526186432995d502ae5524bd2877d294e2bbc24499a314b50fe63188017028a0fe424785930efa0e9c9a293e502ae57521fcc147080e53b4475439f834e069435480170e7e3dbc31c874b0e9a22dcc7587372776181c25e94a70b262bbc24c972b091e0fe42af839f080d157e09d944f29f211142c0812f029200f41368129041603dc49291470f3228349d68a0687f3005c23d857f087e101c2af9a431166230c4ed8911148a141c1fc8b36948b513ca3597e923c90fe6a2783d917e22ddc1fc89b48abf513caa4967f148a42942b5855f0e81272e159991d1396069459e8b3316052cf615989cb271220da4e5c9cb1ef52ce687a85552ce92cde6248c15166e26d2599d715002e3dbcc7586070e6e2cca59bc76915192cceb9588fa965700cc05693ef0f6e1ecc3f087f1263e17d413c4911a1c647ec74791b312224a72591c34123d639fc8d292651223244479d4b1f86824a9257fd2a1068249a2578d08720a20d3c7f44aef89764e5a575d5ed018d2a3e1338a8e95bf0d4c7ae4add95ba3dcc888835121c52b7656e8fc9069e3ec256ec34d06a64a8a55bc6bd322d2ac6c118a5a9557357452d4a939c6a42e4863910b221e02b49b84a919d6e0d2473f4a8f90ae296a545c5c51a912a26ad08a7094b329645334a8186de0eba52dc5db14b6008c5b48a79ab422d7a52dcae92b422b9252ccb0b2bd62c6a526d44f34b92816a278aad157e4eb45604a018bb662ec4fd80231a9229f24fdcae915ca57ac52e490188ea473a1afc35f21be240493f49f9a5d644041a4925893b72a045b195eb16e9274611b8e3093973ee4c8e9916932f3d9c7f94347868e444486b834b1ee5235646a83491cfe49946c0914891ab3adc97f8d8122f50d1e46a926b068e3f224bccfe920820d248434955a48a438c1a492a292030d4c7d548e1a05a38640818ee091ab0d241a98fa4910b2aac5f747c1a89e272a286d70f0a2a14323a0c79f0e8222ba3cfc79f1482145c1ec479f8a2a144c52147418e821ddcc578dc3187d1dde2d590d914851d061ec8c3d315e16aa364c58d318919ce339851f0a362ca2339c9f90a3228022b5d44f0b56008c2b5851f0a0e27ea2edd44f15d6008c5b545d9abd628d22e5d44f184a31acaf58ad68b5716ac621850b148116ae28f8507147915ae1f3850b04991586a2781bd07b1157e011807b14e513c6a2784f10a020f8c27e83e68a035e342838c3889e30f64bc68c3e8913513c45f802309120f64594850116651226a27848907ce140c59344898a32141c591443782522812092c2b102490f9ea278b310046310a1f1d44f165a008c61e43a1a14e0ce664a8c91068e3272126d44f13fe008c52041bba36a4a9c14a8e9082833b3477783471e3902261a897528047008c19c819507921da42e489d080470ce4a56944f01120f64011833915b635e4451882300460ce4a2780a3b2fe2a7a044c3390046513c044995915b6008c19c9959289e2a7c0ca83c90a9a173405183e70f825cbc40c80cd30ee27ac2789570814717343a1854d0f160ce43b48023032a0f242ed944f070e0e54a2c8a851596574434497b30146212444b855f0ab61ddc1a1841b2f0e1aa41dd85d5098e16ac40940a38b9a153454f819501f655c4ac481bb090e27acc50987681130ce4a2780230282198c3b482e5032a176c1f180170f162a7c17882eb13d62a143398ad7014617643e98ad301121e7a0a0c0230672513ca568ada8113121c2ea98da804706d41f1824d07c22214a27824d011228ac0118c050b360ce41e48017074217340a0878b2c6a23820a0d9ab07b10226a27808907b222141268023180a153419c83c90ed20e842e68d79112e2284ab88851090e0504603856117fa106c4bc8a5918025adc5268b5c82832214126944f180a0ce40448d791146208c1e4819507421734ab683d902760d0caac97f507d102261f180170112175429b995f31b6265c4aa8741016a01f4203890081132214126944f180a1d0c442824d289e301460085cb07c6657c0448313109a58446e34089913a51d419c4023849a0ce44428017289e) (ReplayFast.packedGroup 6 0x4994740925d116e47b236ec05f00aa09b4a028653802a0024317c59b029104967b78171024a018402f87530b01049613181710496049403d86bd077e18bc1d1801707c20fe2317d44b086e083a092c125041610de30398ea824b63ac02a805b00f61afc9f086e705560ac4354860704120dbc09287090e3e5d9c98a8ec123b2590cb4f412580f61afc15582b1024a18bc7979147086d18be23f92211ce2486c4ae8da4849701ec15982b10e321f8403d80170ca623c438c82b104960844b75945b0ea2426a125c07b002e194c47885550e320acc3178b0304961d6c50f462f80f61c6438d82630d7e4f843a8826184c22c7c936417184c601ec35f82ab05661b7431787050e3221b4455817127c21d44130c26106823a2445b926284c34a6c45b8e9682e304eca278b03142a0b9c0b8838700ca05fc13082cb16aa29dc469c5c918f922ae436807b0e320acc1098227142a1d448b0486d80f61c6415982b10fc30bd43a888aa8c5f0ac431791ed06920d0491791fd05621d3c918462f8dba098c03d86bf05560acc15883bf0fc2331c8a58e4b224e0d241a08033022202b48c0915927c245c431784a1116e031410888570f6e05fc41583af083e1d4c9b2844730811f8636e826300f61af435f86e70556084c4368111116e240415f830910021ff43f087f111d122de08884a115d60742436c21304c601ec35f82ab1d0239841a48ebf27c23ab4ae587dd120e3af43838ec08dbb1b7403d82b10e361c64914917d00f61c64382871b04c61afc15582b304264c3498591d527c2241c97987dd2b951b7603d90910e3e420235bc07b0f1601ec35b86070dba63acc2e46b780f6069c0d280170d7a234c35f86b7074e23ec46b85932eaa57dcb17893f0faf002c0a446e58c464c7c3f288550cca19ac325844b1c911b2649297c902c2501232ac10d01810fe63c588f684c70acc13183f90ad113ae47589ee87f31d3c26842638566157a0abc0e5036501ee159815700f61f5c131815707f20da4c3284eb0b7e1e12275c07b03550fe685395f3066e1cecbcf85d5294e4a043c1426380f6055c15982b1077e0fe4bb184eb2be60cdc49a826289d71d643ab90a70d520e941b6836907461e242c086950caa1b94c1599d909d6049c05286c91aba176a364c1bd10da008c55f86c9182121b653786c91621098e19b82632f3d0fe603d83f88faf134435cc74f0abd1946b6d931e8b9742fc7c7835323c5158615989968abf6604b8e8f648783157ccaa42f5a19e48f41a491f485cf05c41738349235a3a246db867122a10b9e8f18ecb231619c46ef4171a4fa0d2498e407b834a01ec17381710c722cca173c07b0fae51ec0d2815702f60604159801718ce5a0459985f928b61d742c086510d7101ee3eb947b0276055c15982b1289e0efc3ab87590e9e05c41d6817f05ce01ec1fe82f507822fdc6098a2106561d0c8f943c187824eb451643c1a28e147cb7785ed14f10bd65b4879910ae5bbc8a3407b8eae1d641d6817f05ce05ec3a7947b0276008c03d83c105ea26421e0c17f075a513cba083c107ae0f84cbd824c8783051c0a2817f02f60eb43ac947b034a513c49f951f03421df42f683c128d6333a17ac023070e161420c82f5034217b44a78a0685eb454c4f983e113de2b8c43689f085cf005cafc890d025213dc54741718fae51ec0d3813b02ae0e1c15886a9077e0bd42b082e70b96162445b933110c6518453a83c302e20f5a45bc157070e1aa4a2783d9116e2ef4af28bc6916f513c17995eb17de0f2cbb945cb82ae0e1c354944f136a172c55a8a9f152a24422e5c5850b96253c54b45cb936a055c1c382f30b960fa41e583c71541172ed26881a85cf513c17389b515b62a7455983c705e61da41f494ab31a90b9e011944f116e0f645268c0518522f8442583cb05e6033407683e90b960b9c40c48b78b1a1724c62991f178a0f2c5f645618f822cdc502858d0ac22fd460894550b3a2c6c27b85072c3e31022b0ca050e86538c3b842f585660ac435483bf116e15843e08b37140a4cacb8b886105ea19b45438bce8ac315844c8d6ed2e2d15862b08743305922de1df879913c622dc8a98157070e1aa42b089118e865c8245bc799140a57ac51647d7834a055c15982b1077e1f5c45b8757278a0e941d194f92bae518c6ae80f313f6451c475c023141123a64de96a28bf3429c2fc48b78fae055c15982b1077e0e941d19463116e608ca2790372fd2283cabf851f05e6282245bc7d702ae0e941d19463077e0acc15888e88faf06940ab82b305620efc1d187d721f204a427b88b711d3512c55848d38aea3dbc3ae48b787461d5c9e28aaa8faf055c1d294f90746069415982b1077e155c09788b709ee1f5c3ab8759278a287c2c08a8f08ca61023ebc2b10566055c45b81330aae00341d295d729f20e8c0d381a50fae234c292901d0a21234e1588121289603f23ebd4f9023661043eb853333d2526245bc12f0aae0e94aeb94f9074604a4093984133b2512cb6548b3af9e14422fccce30abf330c1a48d0e89d31504474812089bb1d4428844bd936226d21fcc19b28965424909421b8b3650ba0abc21b116e055c159812c873f513c1cecabf155a568456042bb9c62274411890c284c7429c1f083372eba1daca53421b856615a40abc9cb05560acc15883bf073e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x657c1f983a908190fce1f992c28dcb2594005827f34291b764b8821112ca00fc705866b1b4e487489d922b009a54a4310845101791af61a190228cd7259401f8d17123a37dc013800b12e2382c73784111ce6189cc7e860d0e6a1ce473481d7068604ac7358257047a39c4720866b009a192cc8d8e550d2209cca6146b784aa68d2335ced51c16345c2a78e6e8ccb0a142624653b42e5cea2b0c3bf02ce0e5c25e830d148514be2b0852f1fe215861a78341208d14be1a28fde83eb07d46794437a7fa5714ce943f985a24eca19fd22520b50bd69a098a485670acc17a91ff23de0d0c7cd42f585ea0cfc1a18f9d0dd23e6219fd1fd0dd2480217ad1f10dd247b2159c2b30dda1bdc7e6927106864aa2159d2af05660d0c7e586f11fa10ace93786f124ed0ac6228960485570eb4a094003800610da131d32f04c305846e2424ba20222ac972407b8ebe586c3ae400380f61e2c0014205a2520b2c8ef4003800608141b48f370e7251ec2b04229a89e2212102c07b00062adc159824b106d05c61ba833e824b2d7c9d68b6880c344142288d7480771e6451c841d1475000e03d800305661e2c7f9400384c60acc092865d056200ec030822910ae000c311807b0dce05c438f870711aa0814332866b27aa192c2298d88840b0acc32e82b110ae01ec35f82ab2f1221b20b8ca151b025d92030c17104c20bd403083a5040d018617a817104c609840c0817b000601ec00b806107f20814d22873d11e10fe603d80172de2239217ac171075a098601d817100060494131807b0dce0bd4a7c82110c460e8c1078647317e199443987df2d46098217ac01700f61af41df817115020fe201dc03b02e2098c01e817f25a205c4131817f007a00ec092807b0dce0aac114822b05ea0d24329852f0c9636047428e570d2637d49ec84472a7e379a297d14d224614bc721465380f61c1c8a8807b00061c1c35b976485eb04941148263000601ec35e86bf0dce0aac17a87070ca63b2c35bc12500f61b9c6c0465380060acc50a42f585ea44a472891870a5f02b43298f3a85eb08ac31182f503a25a8c7588e652816111c6fa42f58c965c0a114c003024a188c15582b1045214bc1a491991cee48e417a913e8a5f188c89691f11cd2463417ac219120e09963ee96a28453000c03d82b305621c1c17a403b8076000c15982b12e2d00ee114800300765d92130cd230692346201dc263045204940b8800300f61afc37382ab05660ac438f870712a22a4489c87592f1208ac311826110da1b949ea803b1d5d09861248a1e84971e2c03d4229824a08ac07f80030c460aac01996a30fc61ee406080ad201e0d2480f41718006049431182ab05660ac4639880b0f2608ac01996a3015a1f8c3dc93fb0566000c1558793056231cc40580ad024a188c11596a30fba1fc49a1826300f6188c11596a30fca215432e86bd0d7e1b9c3af94132a223604332940b0c8e60f4a7c88b1116d000e092826300f61afc37393e102e2000c38f87070e9e08a431181d10fca215433586650896192457f4229a07e0d048274003849605c403d82630d7e4f8409286230562000c11487e510aa197403d86e70cca191c1324003849605c4131807b0d7e4f8409286230dce0aac29782610c8e195c332887110e61fc43ef96a3263e397c0018eae84cb01ec00b88f10e6e3dbc35f82b305625b841328b950fc1098603d852f049605c413186bf27c23dbc09286230cba0aac15982b10d6e099497c870904c2474c75992f3049202b408898211b9d1ade8e98eb3015a5a8c329d3ff268514be0b881250c4607443f2885527aa05c40e887e510aa092c03d82630d7e4f847b781250c46197437382b305621994335864708a2112c132852f0e1209841248dd28a5f49f46ee834104924ada132c20b0412194c98786dc849705c403d82630d7e4f8409286230cba1b9c15582b305620efc43686b704ca1994335824b27aa192c45b876525565f0c29788c31afe11448aa48b78e3e1c1c8bc8e4f116e45ca474c451089636e246bd0432d123652436c62310e221cc9e087df03a25a8c98f82291c92397c000864b306d14be7b7865d00f61afc37382b1002e19943358647088e23c439b983d0b261f8429781271dfe1cc235bc263024a197443686b6915745bc6c08ea890db0e9403d86bf31d61f8439b96e08fc33dbcc7595d70e6e58bc2c946b7877e10dc35b83e0886f01ec35e801707f1092e37386650cd61924325913d226a1c24225913684530744b518e6e82e33dbc092865d05660ac4115821902e224943a7914082e308443f08211086e5782092c26305660ac40b8824b024a08441148f6f0fc210dc7188dbb044f089c6d24437886e5baa3f0c753143d08a610887e111560d249238cdf23da287c114886d1b5d22ae1088d01245e0d8c1148a1f1bae21b601e80552d5504960b8824b00f60494436834911564bfc38f9316915705c4125812510da0d2475f82b1245e0aac8eb807b0dce0444b4f93130e0e4c5a436c12502e2092c03d82ab056249cc74091ed234e18b401980ad263e1f743f8934324e21c1c93a47e186820d3c939412582e2092c131807b0d7e0aac15893e1024a21b41a08e8124ba47b48d387e1015a074438487dd303649c2436d1fd252a3a448da81d1015a22dc3ee929d0fe21c249a192a88fc3) (ReplayFast.packedGroup 6 0x104431080392562690448e821104763ecc8ad804d03e61fa405e8829027e40020f9c04d0c9607540ff882506ae09d40f99249065b0cb419794c280734a1c08392970c421cfc4d8897b03da40647d9852b0bf6002401c88b7104e0d5c9e081ff0416456a4d8c451042208ec8ad864b0cd202fe228887310ee20a43d796fb017e620a369c6e90da515462a8896493433044ad28be6932329746978a7a8e17093c385498984be680a4c2cfa91daa1d92038c3c9283d01be03780712e662d823edd8b70fb6206a4b2c9e50ed2513c4b289ea92db16e4c87831a92cb175c3cc495d82764eb24a8c5572f6d24d6129831e843f0afc026821e85871e64b7699f31891041e70582ac81bb0b0c59f8107009603743fb48d991b20bf41808c4891b32da41818b76817702ec01248b1815a2de2453cc99190a0a34669470b84a61d920f7c1ef10d20efa0ebc1d303aa075c89141ef877e07bc38585b303521c2e0f783bf11b21c2c31e956b0562248c3c7800d07520cf41ac470b8e1607be1df88d931d607bc1df8283062e248c46c83ff114d07be1df89350c7a07bc18b97f68d9718443654859998617023cbce211c0e0d24707452f8a5e21623add1bf32724822267c75b0b020db46e242398472133a201c7970fd90c5618a840312a222c41df4951862a100c49a41c9a65e15fc0cd85d5091651b43bd81c8928b3c3478586ef1e1124d6c4283be9263101c2cd9142890b583c4818484922f66bc203431588060c543908917077e0c5c4a24925a50e0a5474548e988a623a4949431588060c54480977f077d0c561df83150806688a48bda23077d0c561df8917062a251248bc91708060efca27828512622484628890d20c1245e20183bf1223570c13fc19f04fd243627b81df268e28ba47bd95311ed07be48081ee813b643c04e4901808606a2111c22321ce08648ad40638afa15ec2ab806291ef66bc4754223844608bc85486e9215523c60d495c3007a0c6a475c5d50dc9239631e804303dd23866758ced0dd233a246ec28512da506c13f48d5b10a2614b5648b7a03207b400693f682ef05dc0059930916321a4b5648ab8f3651f4012488589f653ea440c2311985168e2c685a331c51b7e1c8949288835b842dd878b0dbe1cb42768c5908810fbea5c83ee843f087cbad486d85222caa418c29130891efece487be82d317540b4406d802e01b2282c51d2a090e4e282839290174f3c39847e1805e26ea3d1c09730a1135e2c484d68a07140ca9946b78d6e26223c9d95f00050a2614482a68e7b322415b45f18be2000a398d5df05691b9618d81ae82a72374304942f02aa4cbc482836902a51b760bf992a8d5f0a3cadb456f843e601a1aac38906a90af62b782bc8c27184c15a4311802e066cc5995d711f9034e5df80d3181d003e005800f001a0c42335c2191b051856aef86138e4203622d9c2b9129a577a2a8ca6d15362982031c0630049134e35f84c2896723842598de102223b5a259c10b3325104e813974f1c2510360bb82a887e7097c08c832485632474320896512e2382c01f866b325e104cc7e8737056212cc1f98d47081a1f82259c2111f3616cc46c86e70d1212643c943f3923a19accb298fd0c1a0fcc1c38965001612cc2f886ae89670ac4c7e860d32ca19ac1f9838712e20844705891d0dce1a24259849911b215443098fc11f96043448b84d31d9d12ce4b886890dce0ac433582111c1624742598fc132323f2a259c9710d121b9c15898fd0e6e104c320992f0422382c48e84b3323237f4146840d1f0d12ce15898fd0e6e104c320992f123a10343d142b1b1fa1834cb2866b07e625940058343056217c4c8d8614856324744b88e0b0cd66594c7e83f3068612cc36e816b04221b9c34486e511b21544937925f021a0ac2372c97107e61a243738e0b0cd66594c7e834309661b74108849910160a34372873c8dbb08448f791e90b6623643738689093264648f644b3b2ca259401f8d9908261904c97866b12ca00fccb298fd1b62346439b828d1b1e1036717840d0b81104e1f989710422259401f80270016382c320991731fa1b742d988d90d1212642598731068620c46ad8d991b5e36b468c8413051a36cc4938d8e90630d0c24c86e702d620c48f6991923d120c6373849910160a34086873d12ee20c492e92651e3e11340614831b2325814229925a90173a04c8c8e7c8e7b469cc8c91a28e6325c44b2803f123a382c36e85b30d1263f446c84b309321b9c108800b0e7a1cc449387930f461f84c8c8f87051a37f23f0cd3f051a34423d1cf89051a37fa3c9cf991a8264647ca473d8dba16cc3cb995e8dbb190448e99170cd60fcc1c386dc8e0f2fc41c689b48dbb0a1430946afb236184a2a8c5511c0119ae37286a907e6247432088810d5d14d674483431c090fce4b2800b0c82687cc8d98fd0e721c1c3a783f30e7a19ac4e09a6307e6382c33591950822075c4b8870704ae08f41088965007e009c48e8535232e369c89d922b025602b4228804d0c96188436e87a3017a0cbc412827510611cf639e829b34091cf6733828f1d8d1cd67119097053640da372c96500161b92383c96500160fcc83986e58c8227521f9c40d07e516ce4d098ea881b175446c98ea87e70fcc48e81aa87e7382c4b885b30b7a04dc3728e2f31fa23644d084c10e3e)) (q (ReplayFast.packedGroup 6 0x10841bb947b006d0ddeade940f09a900de210875704361d2ccaf8377038e0ab4001878b289e0cdc19a85ff001a00dc192868b334a119c7d6846f8baa254a233d44f15ba118e2618a2e806f03fc9b09507061a047469388c315ba00dc25f86248843239c1bb81c70f161d5c3aa8421031a50ac12f813313d11086caf90a70eaa0ddc2c095d5038e0ab4001878b0eae1d2c21081332f9e06940d393450bfe18342e0846704c61a2c1869a6908c6502cc1d84b109122bc2231d44f319e254c4868af084c7098c34684632bae2492210c2ad0eae04b2131c63508dd071ecaf90a70f161d5c3aa874b04c60ddcaea8581038e249c2108003056e04b4222d0a7026606940d3934515b110861bb90a7002e18dc7d48289074e1e241ba84210242451cb1589f10046286a210c65d088a04a4d34976d034e349c210444580ba118c27084448843000ca279a6901f21754cec8420924f071c13188e7866e1cec1f08788838f657c13183770006066c9e281c7066e1834929873d0e96657c0cd93c528f60cd400683370bfe5884219826306ee071c30692530eaa1d5c853858100ba5754001878b289e19747d489330d161114bc5842189c21082315d44f182657ac6234377826a0ddc9a2878884c71d5ccaf877b04c618ac3a5812c831306240ac8dc48c57429c00189b10b25098e7d48263026618aca3d4263b2be000c31682630e1f1754c4e84c684c71d5c7d4878b32be000c3a5862d0512513c32e826306f2152c210ca2f128238648439051063200d44aa4379afc65172131c7571f52657c001877f0e9618b40c28263214e513c223868b126607c41ab8009001a239c27b846314b60de4493870f01fe0e7421097a9204a413c99e8e108843513c1cf802314ca2a24210439da89e0e641ca839c924f04848a3892707322592473d5870afe5cc2316c8e7277d18ae021933f029112fe25f92b11d2a4ad43149390897f18b41a984bf1f6a4e446fd4625806e27343158e2d21d2439c3129390939b38f488e9119220e189c9c8462b806e0d446f98f711eea3ddc315939085330d4c14c49cb866a18344e0c01b050d26f69bc8286937728bc57849b181721cf24b7c6072baa5f3c454495586a237c47a78f611eb602b425480c50f6e20ac3f54927938e5cd482c49258986561c21d95f486ef0ddc6e248f382b20e02473c68b27410d2e94c8faf0696490a13dc017289e1a2c30c848d09221502039c2ad00060a9c7d488270a563e0c056827b0fea1fdc3f8882b0f5a1ee403988e71a8a3edc7c98029021a1fac0628faf0932128cc0c8fb091cf000c29582a71f06209c05682ad1f521b1c47383451a861956014865491cf239c014810d018a126425184a911e660647e14073854e3e0c41380ad000614ac1568fa9270600c449286c706a20d0c6da9261046604340b593bf00e60904026914e924b209c01880030a560a9c7c180ad055a3ea449288e724064a6408680c50932128cc0c88f2924b00c405682ad1f520d2c8f286551b55238e2958827053621de3639044904f209c471487388021c643f6470da89e152c517895486b3193c386958f0e960e1c1ac86370e1a193c3aa874b1f520e1c0ec877b28b60a4c22a869f10e6164c2be818d12a121ce001944f27421e3c2a084f910530e1c4798351068a3e923c7c5d5098d1296cc58aba86b318dc4c9878f06b2002c493442188422c1c10d8aa888434cfcade8a6e8303010c993875d0302052203bc61d0dee192c026802f08a22734438887310ee4f0441487af2d9e107c2108077029e1294a9d48eb94d632bc53248b7aec20a6c7ba46c78d8e0d441a191f28d8f3e7c1a28f90851f41cc3058c75051e56743634827904e3a1c1a18e94904f0d441a58e7a904b02cc39e47ef8286259235dd92d0d7519c68ec8dd9262a460c33891168cb7196c2bf8d048fd31e6c1c246b18a961ac236cc5b5325e3dbcc6446cd802a155c09797d88d6328bc844466b87861e2215ac2b52ee20af2286ce59236242cc6c88451304208c4111c00532d507563748222837707540dd42738baa1aa4c67403ba89e28b45138273144e28b4b9a8a410b9200ecc918a0907160caca3a89fd112e27dc406951f07865d0c50d403b944e28b4195859b2e6a29042e48a4328ea27f445089f7285a055401d85df14360cd451c965114120c940d081f705de44b2197d34b189d0cb61d1876284eb654c4754217828e50aa01dd44b0036289c516819b04ea06acc9b801501ee175451d85b1001a085c216803b0a1a5b842a5907884eb005445a840704e761bc4b2421782b6155ccec41f3807e5b5a0eac1d522da085c6e541d5846219aa0e9c2310432361a0ddd0fd214608946b74183a22e42b41128d76820f0e9403d40bd8286319201cc6d9037641cc01c80bd16b628fc7458295235d02f601c810720e61b6405e8183052a449411d81ed0bf64f1cc548f048307391411d81ed14a2406205ec039020e00bc208861d0db2074c325804d0a9e02f40ff83570306396434882730d9a0cb473d41838072041c026822508a200bc8398295085602fc417964d0f6246cc03a818301fe0c544b74107a0e61b640ea82952362041c8d741d5a0e61b647468e59020e249205ec7ef10aa1fa441484512df61ac44e64039a0e61b648db8e9303aa02b49438a3f020e2d6c94b84510052) (q (ReplayFast.packedGroup 6 0x2184a219475000e2c2a033c5850bbe5664b238c2f30861222003c5cd0e8603fc3b9877128ea16943568c0b130e260c5af8c0d0a32177c330984310be21844318ebf181e20fc3368835018e53349b595d30f6e01a403380d5027e001a007c017010a166c0a98037289e311c58d8c110b921da40078c330bbe217c430880f28861dcc39f828f17ea6264cfb400f802e02146088769289e311c2e4859b02a62c6ccaf8003006e025c652933f18822fd4c4c850713fa67dc39f880f0556225c5b4800f30e106860bd961527c2504a048d6612c7d0216a278085188e02140d0878b289e00dc048830b0e9e0f6458e859b0a9a173448f85f106b2056499f89df182606546bc8897114255c442884870f1e53441f187d512d60f9c61a843b013653c423d95b126ce335a1acc085012206842e6944f04e72c741398bf68617513c0d08b1d051e2fdc62385cd04e727f460941a1a89e1d0c6234091a89e02140aa80912ca22dac62387431482166c3c5977d2fd22fdcbf98bd1064a06841c5913f0e9e5a52048d44f188e1d0c61a8587182635e44a788a102762144b10896b187902163c5808506165b740da85c9006e513c1fe98cb2efa02442f3803b182230cc43088630ed222ec2ce9443106a1e343b982732c421cfc20d813b05561414092430b810a00dc3c583fd31960d64185873f0e860a3c5fa945518210c2e2e480850f160ff4c6585e510c2510c336944f0ee251d43568c0d04e6106cbe08c10810b021418589f70f16142428f835981222c6a185c30b289e547c3c5977d0efe2fd45f387412b410d2ecd7963f336d0cbecaf800303361754298983527a216d444c430b810a1e2c28483570076147c048830b32be000c1a59769162e2c2c3b4832f31a90d2e1ab8155127e5944b77878d05860c945e79a4b16d10c2e1ab8b1b02aa24fcb2896ef05860c945e78c112c422da40fb832b1c2d02463a195a12b32218433694432ba61dc409d86ad161658846064085810a0d5c01d878b28aa17241fe8b73177d021604285c9114250b42f293310f160ff428f8798810b0c2c2e48017006e0d2c147933f0e7e0214048877328ea0c6c3b385c9145a3034a8a85d50db2529c607434b97ea35e45f3430b89320c2c1a5878b11890d2e0de8bf4861700dc147873f0f160ff4356832f0ee1003e04b87a3296214cc32c800f279a3742162cdbb2bc235aa14cc58d07a10a3e1d294128073182c37e8039051e0d1414d89c2852f03f42738580850b40e422c8f5484f7383c6a981011db10226044909484c753cc1ef8161061508160cd88fd2af206ba0f8c389083105e69c4833e80e7000c01b8337066a183439d801b0f060a1c38882b6806f1d5c1428297053200dc3a581f1040a098c01b87570e9607c44548285000601cc14b82b710721d540bc86050cea235cb204205a8b620e400b83a7040a0a4a131c0370eae1d2c0f88839052e0a6414280170cee516c1d382050c3107c63a5828500e60a5c14c8003006e005ca278fa9054e04a4392945b03e21a2c33b8619074e09ec34f83790baa4e8426341f1850a098c14b80731f5204a427b82a70e961d5c0bc80ff000600dc9df81f1284e00242958877104e3e0cb7282c511860e74aa48a5a858b02b41a5803501821edc3d9882b0fe2588c3f5915e82f31d5c039803701921d540bc81a72aae07c43a5883882f301cc0648017050a0a5c14c80032cc20c6c0d58407058a3ea40bc8825024e1c944e4874b12dd0b1600b828500e6032418d81ab080e0a5c001803702424ccc41281f10e96516c1bb40c9828e3972039c74b0eae00dca2d83590532005c03984470cea1a2c340829301920a5c1428037284e081600188a9056e1a942c940c9850a000c01b88390a560a9c3168f83104e22c41a54073806e01cc064820510710326039878b006e516c1ac82850006005c0d281a7028e66941628fa907b501ce01b852f00e6069c0d2878b006e516c1ac82850006005c153804312a207c430c876d26ae09ec248848d148e4142039c359052e0a140018037289e20e42958877054e4e840398f83104e0d2c0568691006a189c25480c90f6e1eec41587a508461ad4af586f92b425e821acc03704c60a1414b852f06b21e2c34581f1008601cc363944f2b6268241614359850a00dc29782a70006005c24a945b08c6254402181f10eaa0d6430c86770eda1244a7c948d0291118e14280370a5e000ca27878b2742118c237854a88c7513c2318828892b00dc2978fa9030a00dca2d852f1f52005c0d281a700860f6e99981f106ef1864498876d09290a5e1428037055a1d2c14b42c5a89e633c38642998c6618dc01b82978eae14ba142d95f04c700dc1df8401062a21cc131874b07b5098e439831508020efc01b82b11326238a01bc74b006e0efc200831510e6098c1448285214e0a5c14c97cf0e76164a14cc29912760d4445b8f6884c700dc4398315342a0efa102cfa90309071e10282c5057e461a01bc74b0eaa1d5c3c5995f0006429c0e380370c9e1dfc3bd8377026651ecbe781a5034e164c2ff860d097e1354346999704c615fc3129281119605bc6df46258f160c9226ac64f055a429ca27868b061a5cac46589ba897f4cfc0ac825f13d10ddecaf81c70eae1d2c1bb44679582008c538442194fe0e5455d4377855a04b201bc1c70eae) (ReplayFast.packedGroup 6 0x5c01b806d01da03a4037878900d258ec17d9281023a046c3a28763075e099ccaf81e680df001c01b877b32be5a0cbb18003008600f415b830d023a230c103879125424a7494f91b31ba2455c3698d5a80db003c0e2944f000e005c01b806d0b76657c00180a300de15242a584852c4201143c7406f838a056c064961500de0114bb140c9800616ec00b944f08da1e3c2a38485007a5d8a051c06d0ef616ec007857f09da056c0af80f7000e002c037c1492ec501b6033800f038a07040b0857f0afa15e4a278007002e00dc3c4995f04c2028c036806f114a121401d80b505f64a042c987450ec60d1c1d782ad04aa0c62051c4e30a92580c2ea96210b8202d4258886f007a210a037c00f038a1e2401b80070af205840e0806732be09842be801700da229424280b505f64a042c987450ec60d1c1d782ad04aa0c648a989650f32050c7df406d8f125af400181691dfe164c03683470e9e5a4a036c007006e07cc0f3803f1ab6230c3c8806f248a4a341d891b280cf003c0e281610afe15e4003803700da024c3c4806732be028a033c4f7002e00dca2781c9090a28bc03396328147000c27b81c1002e513c0ef85d502d2131405a88a4812713dca2785bb0ef6657c276800327a2077a036c4f7002e513c07680e900d25d8ccaf816f008a000c0df84f880d3005c074878925020bec3a28763075e6624b1c406781265eba007d44f000e005c01b819b32be000c00780690276069ca7c95d7265e4f143bf87c100da13dc3a0806729ee05a426284c3117e00942da80b934d6165cb1389610d9a0ab409288c30f224394bd586f5010b01244da406d8f820e7c2c6835d17ea24f44318a75287901a6007944f000e4cbc1ef877f0f825884c5d8067073e163402485e110c219b4a219a5b03ca57ec60840678e8226ccbc5850100933054af58c4880571ddc2d583d8801f001c007944f07b20124015944b045100ae1cb944f029e569461489d713a61da41e2832b324a206440d881d101a203ca218a7506c20d94a1c85650e8e1d242d081970332500497687730eea00ac02686aa8093513c1ec8adb156a35e445188230145003ecaf819b265e4f141e1877f0006001c01b85c9323e26d446489ed05ca2594ab3830d0b06230c3c880850ec5001e0038023006e003c024878b0a1206842cd80230e86019c03480c90baa04fc45087d901aa000c0ac828f074a4cfc4ef86d900da130c2329724827f50b442895992f8215ac339841b26f903562c280231af22c040f889f481931d0c011933110c2510c6bc867f161d01a63a1859b0192035404b94c100d2673433684f72e1503562c285cd0e860354430866d28865f046bc965c81ab177cb238b2081931754a8485bd32be000c262870f09ee106cc55959880cf17343a181a10046513c06488a1113e228c42888891046019c593858712d6156c1f1841b0f261c3a036c5d5289e0a3c1d2891f0be201b4c6740678046513c06a8b09074a019c09f89fe81ab008ca2780d513fe556404b85db2ec6530417f94cb0f4667341e18b2d09ee1e2435698b481ab008ca27830301a9019e9aa80668343166c011944f027605143a185cd169a0324450885134762c9c589835516120a3c1d295b9270e0d2a06ad713316d0326a278d791625019ec8485da80931e2c00b859b02a624fc0aa951f033600dca2785092efa1df43bf995f0006012403389bf05460ab419283ad0556649c4988437034e622c9a69569016a077c2e083fb11c20d0466e406782aa15242a595552892101cb10404982aa513ccaf80032a3e1dfc3be977d002e166c0a9893f006e594419296ef137e019ca098049030e588444a84650a8e16042ab88f88093111c001801702a624fc0aa819b02ce069c0a2814702fe36f448199450b02215c4128cfd01ee33fc0248cb118f25bd466a4067802e166c0a981552ca20c94caf8003127e1d3c945821b104a245a007c59b0046005c01b944f0f161424007819b2a3e055449f81530efa1dfccaf800301921d3c10d8b9d034e05140a38067122e277c6de88f92ad25fb2033d44f0e9e086ccaf8003002e166c0a9879900ce13dc28e910d12bd0326a0982ab27e62322033d44f02aa657c001951f0efa005c2cd8153127e066c3a7821b034e622c4a98dbd319e16043c68cf5190d003e011878b0a12513c01b8067166a172406480d50e7e1d3c09f8b252cfa2184a21800e827f025caae949b0aee1e8c0d040d5806e008ca278b3501920a3c1558b0715d20bfc09f80d50bcd04fe011886b104604fa06ac02301aa04fec5b83c5162103562b285670046206440693371621032628c8507164a32945974085806e1d3c48f85f120a6415437b86f50f85019e011878b0a12513c01b8799166a147c2e4953d324221841c3944328261cfc007d4751621001e3c5995f0006005c042859b02a600dc1fe800f0e861734003874f2cc2032418d80d5027e019c04b8ca52aba526c4ac81a080cf019c6058861081619b4606950b2ba504fead093ad09ee04ec44d955d312903562e68743289e2c74609876913fa2fdc0ac942b293604ec6038c34800f0ff400785cd0e86657c00b859b010a054c01b944f051e0aac13985cd0e86005c0a98007012e3294034866d109a218444e959928ea631a034d5d32f8204ec20d97da800f17343a1800300ce)))) (q (q (ReplayFast.packedGroup 6 0xc4cc2180c709ee122409184610985031e156879701fe126406387b30fe20c34151800312f2047c52d966f1baa1ba4c3940b5806e001c00782e532be0ab404980d106260c343a787910eb204fc0a081a5027603fc1c38003002e055c3cb945b2e3205bc0a5857d0afe0dcc0ae81a10d9e1dec9ab8593016a1fa487c8027008a191442184550912125c52d84991ff259bc063865f0cc21edc415841f1fce0d2483e40b5a89e123c24980b5036603541f197df0d5a5dda06ac0d5037f06fc54c8aad07aa299a0dfc02311d506cea2784f709e2048c01183f100ca207453a816d159e29c20d0c0170cb61e241d38b490c8905be1c28a1f29f216dcb69878882af0db409997cf214e4d14bae85810b8213943c44141870e000ca27855f06d20db48539763345e16043c4975d308653c426f80c302de143c2898c1d18b657ac565413f936a01240118a7281a31e2c06840f3a11638747f68d81200d034604980d101e61d3c007995f055a0c941d188ce81e71014a3d40d1864a024c3a7995f055a157c1d195f30355030e8438adf1fd1024ecaf82ad0282513ccaf80d1061e001c18682ad0006024ca03852f184e254cc6789ba812700dc007995f055a0344186944f061e06943a6938901261dec3bf95ef07ae0df4101837f2daa539cb9585c109b6511c14e4093b2be00dc003800f055a0344186944f061e4e24a7c95d701e6000c06187892bde40ec2dd83d70e8a0df4a54863f048a024c27a88432a8e150c85240c3b2be00dc003800f055a0344186944f061e4e243a694f92bae03cc0d2813b00060b9400b83c30efa0f8409f81490f36155c2e08581018624343a099bd004615ac539413fa9f2575c079813b289e000c022803d027e4294cb989530f1e030c421413f89ee130c48640c3a89e429407284d90192154458c8023018619f44ff40d1b2be0ab4001800f000e513c09f812501a206641ca839915322b045568a670ed21724c6a819507aa225c40783bb06520d141a0969121fe32fc65e81a50efa5294ab94125800e003c27b839d03310346a27995f027e1894189800711860ab4001800f02ae04940cc8395073212f454c8ac1155a299c35683d508420344c218171157a141c85241998bb6065c011839714b9065e5af8a7d16a228a45734125b2be001c46182ad05ca003c01b8ffb0bb65f9c1e18125345e0e040a5819716be29f4cee8ae6832f003c0038397132104962ed8197024a15a20cbc5db11860ccc4848125827627ec011812482af00dc3bf90b702d2055c2644169ad625b54091413f8f1604fc3bf995f055a000c01b832502d2047c82a905720a63f846aa86490dd262fa0b4c32501fe657c15682a30006001c01b819702d241520cbd95f032d04fecaf813f032f0ab40a0416f8f1a0f8cb7e9895187d055e853874d270e658409a96b8828315a40968137035504fe09f832532be0ab41518003006e050408e811f1c22413482990111fc23b6c6aa82d704624ecc82a4141827e0c9407f995f055a0a8c0078007006e05040ab81698276513c708905320223f8482880ad0dea60841ec88d31369055e00191b7253e3a4c056800325224a9cb5383d7252e309c85b414180064154708905720a621fc828413fb2be0a8c00180370dce1c543958e1120ae4134829905520224144347861d094602b416c95b481bf037c2bd805d0b8202d414b40d58b1a2cea051d4f92bae6942034d6fd0f19019e3158ac0801f1e2c0038037289e003c03380692aa24da49b0995f0af2650c1e1877f01ca03543c8963f014503569b0815b0afe005ca27899503660c3404c924b108a049c2ea85408147657c001936104c215f42bc80ff036a1d8c09f814102ae265409088c30546028c06a90e482af492c0d39693023e0aca0a0d36102b6005c15682a70242212c0ab98fe827f657c108839d027e0ab4c7f8120827f084400186c9054604fc94e897f2ce504fe0ea915d043243a2072c9b507b219f402440d581aa011428680e51c8a45548ad8efb315235fa072c64b09363c9c79286d31a6503564298141142e3df2051d361002e229418880e52a0d01a627b8067001e513c003803700d2049caa8936132be15fcca1830d0efe048c3c884f309f202349ad406989ee1754925812280cf003ccaf819b000e00dc9b093c50af2028c03388c30f220c943b1936102be066c9e29943040e028c3bf857d000600dca2780d500d2273c0d5986b0e7903568ab8f231d1e4a748fd935d2769028eca1877f26c215f4001819b002e513c27b890d0baa05a44e798d9114901be0f3873c80d316bc2ea8c5080cf513c00799430efe0f0c0cd93c532be000c003803700d223241518037001e513ccaf800332861dfc003819b278a0f0c03480c911920ab4172936104c2052c2bc80670ad21d8c09d873f00de03541cf83ed104250b4051803d0621035606180d500da16341c6979117cd0356a278c1317422fda061c39732ea0fba037d44f007625941cb867d2b9e40e2033c21132be001ca2783870e9e019c3cb855f027601bc1f8881b1042510ca1680a307de19f4a5d858f0202030cafd8a3481933b8c77386e91dc9028e4b2827b2a7a582a037c03b04f601bc036989e80df513ca50406d8b1a63ca034c9b507b22fc433e8ac280cf000c12a825b056d003e033800f038a057c0b08579000e) (ReplayFast.packedGroup 6 0x271cb50905082e3423c84a86f702e105be7af8f511ec23d646f88f4f1eaa1bdc0b74171a06a425480f90591c4241d40b7c2c1015a0f94ae096f282d30a140b48f650686411a0b4c34506a23d4a007c12d054e02d40f4815d014a0124007991702d2001c0b79011209a659c1608af500462efa003c0030092003c003803702e105be02480a502ba02d409681e9322e05a4bb1873f03ce003c0038017006e513c80283d70cd60f949d894a906fa5f7c18d823f03561754693878b108604fc1bc81bf286a0b0a0b4cf510d7a40920aec793025a02d412a823d0092003c01b815d32be0a9c0cb40a5825a001c02195c7014904d630e86532c450296052812d02d21904021800712a255ac05a8049001e00dc0b7874f0e9a1e2c1358199026a5a14cd69a6a833301240078007006e1cdc3be877b2f4a23241eb8707209904d60d381a5026a06640a488bd027e04bc464982b29cd06660d381a50986049cbaa88c9027d04d639f813482df04b40b4816f0e6e63f20b7c12d000e25440b480a502de03fc0218049001e005ca2785932faa12cc3c5874d321e54bc23285812d521e6c24784930a8d05be05a8049006e1d3c13540a5825a05a40218007016a0124007823f014a03fc8a389570291029605280b5025a08fc320873f000e2544ab58049001e005c01b86e71192195c1d38593034a5cac77f8121026b04d43cc4169816a04b40b4823d000e55ac024800f006e05bc0b8c77f119205c20b7c00f02de00dcbda876282d304b4ab58169025a02d412a8049001e00dccaf82a70746065e1eb83e120de40a480a8fff20e2087c6ac4169816a003c01b816902df0f5c1f0903d20ea0d14826416987464e72096c0b502d20e8c3a7812d001e51ec4674169806e001c02480b532be04b4136803d02d2000c0b782b682e31e2c09f416fabae247c1434169ab8e14ba0abc2872682202209ac24d286a2592096c157016a04d409683a3139617420aec3a3016904b60968909123e27020abd95f0006012415b41358d7215a2068c5db037a2ba40118b68816b003c00380d10e7e02d42ed819700462974d1b8ae4816b034405a8049006e24bc06880b5009200dcca08125af2e63f400497a281a3657c05a8049001e001c01b8125026a032406380d106c5052ea908286824b04d49df82a70006049406340d18296008c1758af500460bac53095eb01a1052e3a180f3157d04d6a2781990ec60e541cc858315822ab49208abe824b414c82a8e112022413ccd48c82816b001c1c3800f016a031e09280c7026a008c0a0cabf34122ab209aca592dfa29ba092d44f01e6050c2c4812514b25bf44a78b12824b050c0118a8b0c5503cea2780d101e618ac0118b3481e7163406f8a5916220f1c2b640df804628a460840d195f6008c5e740b58f160e1c0078007289e5fa405280c905de0bfc52c8a9907ba2f3a052c78b000e003c09f40938b5a287a024d95f00920c4c18786248093001c007995f01260294156800305ca00dca278049064a090c12281a70baa04b42b4813f322e1d34468863f29fa65cc5178fc7016a41b2024c0930b62657c05285ad055a0c3406f804909ee05a43c48171034e15a2024c0930b5a657c05285b1061a037c1568049214a05a40b887888093024c2d68007001e657c05285b1061a037c01b80d105ca0124092905281bf1d6450f40498b8601244da80c70bca21ac41180d514fa19843568ab90a662aea06ac0232afa2972063d44f08cd0126a27804907b2176c1cc85d50c5602d401180c68093170c2f2886110d619b441190db0baa012435680de81a303fc15682a30006422c80d8e1d1fda02b40689083023e60846af40d1861a03fc00184f702d2424c3c486ef150226d42b09054814b0294007995f055a0a8c0018037289e422c80d8e1d1fda401c056862300660864325952b0fba1f949e087f1338e241c42a8ee5212652743bf908320e20b44079866903f609dc28c83d2814b024ccaf82ad0546000c007800701a2069c0528313061a25fc09f80c9006e250c7fd86f50e9e030e7f58f5f06a6423a052c0930baa069c068995f055a001ca2780c3014a3eb4187825b145e41447f4834d1eb9030e0078007289e024c2ea81a732be03442d682ad000600dc061830f04b604fc484812d0ad2165c09a99170b02676417d846503be3d8c828834d1fd1030e0078007289e024c2ea81a732be03442d682ad006e03543a787910eb2157c1b6858133b21194061878b03bd03460498141034e03420a0d95f055a003c00380370e9e09a406acffb0191034604985b132be0ab400380d1025a157c06a879106d2097419240d5801e657c15682a304220e8c19a83e107ae255c80a8fff1fca3b7c70a82d327650346caf830d0626024c156800305ca003c0038037027e03242ea80d1016a06ec3bf80d4816b1ab41f1878d2b322184435866d1046037c01190db0169037ed2d839e81a3657c15680370dea59ba064c5db032e008c4fd40c7a89e2c741f1980f162502d6a268a668127657c068831301261d64003830d0f221d3c1c382ad00060b940078037027e05040d280b50efe1df4540836906e2037c0638593195632a43748cac818f0c3418982ad00060b942da8581018e03244bc811f14b60356b378dd50dd2074c7f640c9827613dc0d98123268e235a063c0030192)) (q (ReplayFast.packedGroup 6 0x676c00f8003077e001c1c381a1027e425c84886f7018d06ce0038f7b322e3ee20d0c01f28960eba0ccc1ab003e60f400f8007035605bc001859713121d9489c82550e7a065e05c85c10d460636aeb828682df007ca31401d877e0c34003830f05460ab41088003032e05bc7138199031a181c69883a303161d1400e416f877e0ab41868197061e0a8c1088003000e513c2ff861b345e06cc0b7857507821b6431f94fd0341065e00385bf032e1e120b7c0070c3617ec1df800302de1e143c3818b003a650ca1f94e70c7e58ccaa381a08367001c1d1833e82df0f0c00f8007035653e42ff9a2f0c3617ec1df800307c2083c0d9878302de16ec0dd8597293206f431f9615014506f6a7898af27c258520ddc1ab00060efc003944f0342633c262988b09ee0b9c072911b0dd2447a0d0c007289e20cc2a581a0836706ac003861b0bf6513c3c0972b29ce1704baa84e509b60c44ce68045034328bc24f91d5222620c475c4199877e0ab4186801f032e06ac003830f054608440018e27031a181c698824307460f843a2875d30ba15e437180a2832f001c0d2819b033a0f8426883691211063600b83a7000e23eca2781ab2e56539c2e084e509b6673423a8a2f093e47548898eb9141620c20c5c00707ae41da0c4c00720b50606001873c82e365bc91b86e90dee48ea0b7c6711d8105a61b4835e82bb24d41574139a41230ec907412d95862fc208ac1a930c606ba079c69b0d89038e079800701c6041e156883681e70fd4003801f075e0da407182ad0a21038e1fa831e80e7001c84b40498432402a00fc01f000e66ec0399961003f01cc02480e3003e1d441d29797001219040f6800331fe69049df838731fa181c106873f000e425c848907f302e40dc6b180772015038e039801f07560e943a8810701e61b9c00180e30092166c00b8007289e04b41f092d926ee24fc48f925302721e0c39693590ed65d8cb82874502fe045430d8543088e3fcc805815d1a4a3b0473383311d9105766c086708273001c2688073003e0eac1d2810701e61b9c096878107c2247c49f92530336166c024800726ee000c0bf81a7022a4f8477f975519f2216464c8ccb191a342c3148830825b01cc3a883a5075601242cd8007025a547c1eb412d83ea092a08ac1a7033624fc083815501e6000c0718073003e0eac2cd832f0db2622c2c095471b7903ce00f804901c60eac19280f3020e000c15b80e300e6007c3a883a5075601240bf811510ae247c929893f228e13aa08ac0490b36001c9bb4107803e0eaccaf40f3800e1342071c59b002e038c482801f074a0eacbb180073021038e039801f0092166c00b986b02fe054c1d5995f00060e941eb83e100e61d44024859b000e4ddc0dd8a5b25ca092c37a92e6803f001c955801700e618cc47780e3003e166c0a983e101c6001c2a9890a81c7166c00380e300e6556c00b88ed28b21b6c38288df009203ccc7f9995050e1cf2079c59b2ab6005c00380730c6619bc1d388ed0e0a237c07983bf27960632079c073009225c44d3873c81c701cc02480e301e60efc14187ed12e24ccc2ea832111ba1cf2079c0e3000e166c955801700e618cc47792d90319038e039804931fe001c19f407380e6001c1d5994e81c33b1c37b8ec081bf4bdc37b92f480f700d4056999909524db2039c00715c20124caf80e100f6037c19b8ca3214e37142ff8607020e01242cd80730b02563434640df80f60384003835e80f7038400389ad1606001c570804900f605ec00380e115c2166c1e095d50b3605ec00389ad01c22b841e0858101e6051c0a281a5034e005c071893f120636f406f86ba81c7001c07140f3800e26b40708ae10b36005c0a980e387c20f5c4fc40e1800e038c07081450301038e003994e81c3001c570859b002e1d747d48637191622b2024c59b000e0eb402480e10ebe52bc0c582591f71038602483ad030a001c07086b700920eb42cd999d086e3dea070c59b000e261407180e1075a012400387391ef5038e2cd800713110386001804915da005c047831b000e0eb42cd80e10272009415b827d0c325354d2140e180920eb42cd818880930eb400b8007034e05140a3893101c2038ccfe9483295e2e548d08431000e513c48f85f12ad2012435840e381c2005c1d68931034a069c003859b172a63743b089850d0664bc48f87450be21cdc9b9873c81c3001c2cd8989002e0eb44988145000e166c99f99fd290652bc5ca91a10e164ff40a38431173a450c0d38017289e247c3a285f10e6e55a446d82832fae12242a090a481bf1a04a4c401d8f0a1dac3c3869d2a3e50fcc0f801c816b18fc3a2400581c2001407140399d3e47349054037862a0efc00380f1000e0efc18a8019082607bc2ea81af033e103200cd065204e0a6c709400f8baa1302003c00f000e100418a83bf006e0064158956b131e2454c5380388033001c20084030031003e00384010806001c2008315077e25cc15881690512045400740a582821724b1288610cda079406f8bce8113008c1cb80f3289e57ac3a194351625012600b944f09d204a2003d95f000d003e0448e62800f0574052812d016a0844024803700060a9c007800702de684c0b8835120a64154826861f0dee384480882c10d2202b444196f3209e1fe43f887a50ffa1ad418484990946) (q (ReplayFast.packedGroup 6 0x15634880ad00f6000403386a90e7a001c0f58313023e046407f80c50f661eec3f887a501a200cc31486b500aa3cf464793910dea3d247a196770c9e4f44aa9972a80ab1a440208313061a001ca0896d110ba035497491891a1a5ba446896eb00aa0dbc1bd96ab1171035608f80072daa45bc8be80e30dea18fc0a0918281a33be4a08885d223e5b5485640c58002019c354800703d603fc06280331fe501ee00080670d521cf408f8119000e07ac07f94db093e034401a807b1c6603140568f0e80f7019c354800703d6105c07f90210f6e20ac215885b0f761e94313944f0d2201ec35a85cd1af257ac450942d0bbe0f8c49f8ad281a3001c00080670d5207ac39e91d322123cd434880331c661ecc3f8941110ba4be4b6a9174807f007cc7881bc800303540038a3f1f5200fc068800300024efc9e6861b206e425c848907f0d221bdc9c940d580ce001c810400180ce001c8108a3f000e000481b40d1aefe028a000ca3f04aa03441088fa9000e0a34001814b01aa05c400080df0dee000c03940df8dce0afc1468003015a001ca2793110d22588c37c87f30fe24c0407f81031e86138c2a4938308da037a000c2bf051a000c056800707120c0c09a93112c461fd43fb87a10f7207e400080c0826b1bdc84b40d582960afc1468003015a28fc12a80d104223ea4003944f01aa4c449da864b1e8e059413c93430bea4c6409f8499026a127c08d84e30a86111c333887110aa4f04401815a82cb1fd43f887a10ffa056e0fd8389060d04fe0ad8307027e20020adc389202e5cea09ac003077e3ea451f8007289e12649d196a10132026c3999307136a0e5c3cf40d582960afc1468a3f04aa034411f82111f52001c06a96230fea1fe43f887a10f4a1ff4183838903f617cc09a969c829708fc003900a826b1a4414a849909464e8cb508447260245f42b7922881ab3ea4003823f01aa487c97a813522e904fe43a973a81ab0a543488627272503460338007240a46ec1468003056e4acc01f8fa9255a1bdc06893cd277e17ec94d8883057e5bac8b040d1a566187437b8691042208fc8b0864b0ade1abc223849927464742064c0072a063812063c255327d02261a8920480cf0344033951f265e15f40ad80c9032d019e09f80d10296019c0bc80c7077e0354011874302ca059c0444165803e29ba06ac0070f0a007c2e48023000e1d9c3b988a1114650b441198e3136a177c5349a0701a9052e033802301a205e406382a3000e513c1ec8b1315fa0bcc1e39216827f019c01180d1000e513c09f8b0916260f14195963524b104fe0688067003e031c09f8023054e001cb1a87850b6216fc0d5813b2e8a1724a3a88a1113a50b440398e310f2298a09fc5c900462994579991e814b02ac0cc406780ce04fc06880c7077e001c00f81690f0e5af40b280a514b1050623993c880cf031c1df944f003e019a09fc0c7077e513c09f8141003e2b020a0c13f018e0efc315413f81a204fc0a080072ff61d9c3c24141827e059c06880c7077e001c60894550f0e068c52c413f818e0efc09f801f157d04fe00f85c506ae05e406382a3077e26d4556839f0e8627f427b851f0a0e296401d961f1579034606383bf003e03440a587c10282031c1df801f01a2052c0b487c102f20f0c09f80070b1a069460899dd065622ec52c99550f1a066c0649508834b007c06383bf01a2052cad281698f822fd45f38aa30b0a57a20a5c0c7077e05e41e1801f01a204fc1518023029608a4cd98a6315422aa42e495a113da13dc28389652c3e2a9a0a5c0c7077e05e41e1801f01a204fc137944f0712052c0b48c2906560edc4088be1103651da0b4c26f0786007c0a5890f289e2ad456d8d790656582444b414b87120f0ca3083c333660e2406383bf02f2007c068813f04de2acc19585c9076e2f6c4098811101e2594a16881b112e177ca6595fb15922a0c4b0878c827f513c1ec8bf1136a1c1c09682993461034606382a7000e03440b4891f027e06cc7bd85ff029504fe06382a701a2001c1b484d081a3007c06382a705460074a7c81a506de0e8c1b490430bda105400f8179018e0a8c1df8007027e296c06886f9206d069606382a7000e111419f4169800e05a47dc417182e24c5498886ed2461068601a885b271e03020ccc0330ca102de05b89bc82f3031c1538007003e05e4aeb82870c1a247c459417982f24d0400d8197818e0a9c0c5c007132e4e1c2684179818e000c1518017000e223c39740c98336069c0cb40c7b2be031c48f98a6818f246c06383ff0c1e14ba063ccbb131a25ca051c0070e69007600f83bf000e00740639427014651ec1d7833e814700740639427003e001c06487510146665c28840a3803a03240638751284e111c00180070146425c7118ff30a2241fc1b584a930f23422064c01d018e509c2cb80070191028e00e80c7284e165c00380a3019305e43b040a3803a031c22f9427000e1d442fc84cf000e0074063942709b900763458007003a5262037c14921f20114421401d818e069c0d2801d0132066200ec91f000e031cd03801f2bae069c2cb8003077e0a1c00e873d00de63f44a881490e6e04bca7880a312c257da051c0a307c2062a063c597003e0efc00381bb0eca0e1c0d080c92122358c11b80c6837b001c3ae41bb8006001c00f94630d0e) (ReplayFast.packedGroup 6 0x679490f914123ea02b49c68411009a04ac224407b80f20ab4001838700ce001c1088257018200c4014807b233667948a080c5271901ee0338007021a01dc895918322ea02b4ac240778006019c003807b23a601dc8ec407b80520afc03d40318006000403380071b2e352c6d48d8b33d60afc018999a8183095c0f380790c820ab40008067000e03046cb8d4b1b52362c6ec8691057e00c430e86f7333615bc24c842e81830ab400380c1206d031600380672336000c3db87b30f421fc406880d533320cac5b791f48183095c03380070182460c07191d88183043403c8067000e187437b80c12256332466680ad0d22037403487b30f761fc43d296f30d6a470c24e84ab0ed260245b7889722a20ecc3e440c18052079cacd8447173502be050995f00aa0ab40018023070e013c0008067000e34947338ec71cf2394c348821d015e095c0708ec10c3a192c03b856f0d5e4f6c75940afb2be015415680071cf2000469280a11ca608740018ec7009e008c03c8387277e1d4475980771d810286027802332be015403c823d024901ee05696f333361fdccf287b901b901e615680030002019c00391e31bbe3b2c91e931b015a03743d987f1167e588c9a18f4b231660fc98e4055b2be000c011804f0002001c84c90971ac63fcc268862932c2645c1ab836b0c66402c52b90908047657c011403f851a48f2011c0072d16000c0c4804f00ce001c156803f00f214d405080c100f6008c02a8343235a02b406e87b30fe2588c9a191512aee49f202ac07b055a000c03380071f1e5ffc06240238466000c0508067000e01541a18f8f00463b4202ac067000e46b479080238d22015401196b280f3013c0c4803f00f218dcc8b4079855a000c0008067000e3f5c8f18ddf247a3b2c98d816b015a037411987b70f661eb43f88ff52c464d0c7a5918b2aee4c7201fc2ad00060004033800700f23f5c8f18ddf247a3b2c98b931b068602b406e86f724fe1ecc01f87f123165bcc46882c125d501e6cb280070a6a01e403dc001000e02bc6a5407980f60ab406082350006028430e810d00f103060038fa1068647d2050c0070c0101e603d82ad00ce001c05083431f1e01e47d040a180f60ab40338007235a47d403cc69100f2037a03dc00700f63f3a03cc0ad005203043db87ad093212a403c82ad0006000400380c504d64efc0504079800e04940f3810702d6028403c84470261041e5088fc4809f657c02740c9800e040c7d0828d0191040e033800723760d441a783451f1e42fc4c791ac809f019c00390210002001c0278d62818b3e847ea80e31efd013e062873f000e013c0838003000e425c71190372016038e34880dd274a5a3a027c003000e013c156810301c6388a081c0c5000e4acc1a883451faa49eca3d813306ea4d143c2404f818a1cfc02740e3815a001c07196f30fee1ee406e903681c7001c81b80c5000e0b0407188d120ed038e0039656818b0004033800732be000c06282ad1ac6408484b8e23206e02b406e87b30fe25bcc59f962305823ba4805879d20ed037e06e86f730990376056865481ab39e491b9217015a0b44b7940d1809a07e40ff82bf24610316caf80030e7e00040338007132e3fcc8108511212e51ec711836b06d2402cc3c83f920ed02be00080071b820d0c6db40a1800e4a6c1a1926280f7001c956834324e901a6056802926c6666202ac0af01b9010618b87ec807f18743488235057e192ccc788552e750086033800702f90006000801f800e388a006c067000e42bc0c0400180ce000402a804100060adc01f825b02de019c020800300020adc01f825b0042015400f87530742062c006809c807f0004003803f067d007600e988a807f008439c80012f9e001cb45402180ce01040018001056e008402a806904b600fa034c001009f001c41b4041800e0004033835a804301540008067000e008485781eb04be1c7419387ed0639008602a800100ce0efc00182b704be008438883248043019c0018001056e097c02a804f00a20084020847301410086033800300020adc03d87290dce013ca07825f05ca001c01091dd217e478489591d30d1e21f410a91bb14661d442e54021800e000c24f84c3077e513c0108b5317962f741ca80688043000c00380d1004202b434880c481a34be416a9174818b189c01a938480f7019c0018001056e097c1df80550649013e033800300020adc12f83bf00aa001c19286e70e52031485d80d100f647848ea804f2255034603380071e1e3be479e8f491e0602b431484a310f623d203dc0670006000415b83bf04be015419287290dce001c03d8105211101ee056800700f6444c985803326c6504203dc691094601ec88f8629309a26ba062c00300ce001c8ee93191e8e4c1c03dc2db282213343fc88170dad015603d8003000e015484b407b80f600040338007215e07ac140825f0e3a0c7a03dc07b0002001c06282911fe5031603d80550002019c0038003056e25fc88d931102324c1c3118f47018a4c64b6a91850432671c13240c5a676504203dc0550002019c00391dd06b6000a02ac00100ce001c354873d03d6046408f831300f6015485f8f0f23aa18a452a84a3135e1eec3d2999123c25b548958219042a47648dd863508e6193cce240558002019c354873d000e047c02a84a32111))))) (q (q (q (ReplayFast.packedGroup 6 0x19c5fc851317f65664435882332fe2ee21b8d44f01210db61b4944b161a0da4a27944b032602443b4837114d2638c435882306d90dc6a1599d716490db6cbf8af886d3513c0c9809106da0da21b5c36b03250da60c99867012217240c983692ace161460d436986d2064a1b6c3c9032a1da42cf948b01f6203cd16944086d70c0c1798a1c86d30bcc5e04329aaaa03bc20380a0832700dca27809106b630ca09ec93f2aaa541c07784068123024460e40d7829e0e441e585cd07b260bcbf898690d5a169c2d481931032206c40e80fb1076510c53a98750ede572406b8559027a12bc3db994a812300dc61a8369164e06540488a4928462f5a048c037186a0da45938195079252b4565859b18b617343a189fd2ada2ff419483a52db202444794369806e30d404483d906d20bcc5eb4369806e30d4a258bfd078a62dc40d94431af2316a191c03706450d961cb817086c70d8ca278b2686c72c94050895d16190d861b0944f18ad0d8660c87690bae31521afc6610a3a62c2125c07b035208ac125435da84e028215fc5d5057d0d6ec8580a0863f00dc18f4359883a07fa1a8c0371185054e2cd8152869f00dc1d7434dac0e5b1a1a5c6030d950d2600b80130016575c12b406f825e01ba1a3c03707c10d161868288868716c42df81ae868304ec050433fa6be036219bc4f5258d04e67638f470202376a000c00102710cce0008c4c836300040d840198002006208ac0010229081600082048663000487b4039800200e215ac00105690cbe0008d6c8657000465b432780021d6a190c001114d0c5e00086e4862b00048e0430b800223c2184c00111a90c1e000841285d7000447b42e980025fe2173c0010b650b6e000891085b3000448042d7800268a2167c0010c290b16000861284eb000413a42c380025e62160c00125810afe0008962857b000456842bb80023a9a15cc001118d0a2e000828a856f000440a42b3800215c2158c00125c50ab600095f0854f00044d442a38002637a065c00101950a7600082ce85370004c77429980023b7214bc00116810a560008fba85230004405428980020ae2142c0012a590a0e0009a2a85030004ce5427b80024312139c00112cd09c600082bc84df0004c36426580025f4a130c0012b850976000961284af00041c7424d8002391a125c001214108f60008e9e846b00048b4423380024afa114c0011d31087e0009162843b000474d421580023ca2109c0012505083e00092ba841b00049664207800246f2101c001240d07fe000905e83fb000496441fb800245920fcc001259507d600092d283e7000490741f180024b6a0f7c0011d4507b600092e083d7000479641df8002419a0ebc00121dd036600080d883ab00047f141d380023d5a0e4c00119a507160008cf08383000495e41bf800241720dec001194106ee0008ce4835f00040d741ad800206b20d9c001259d06ae000920a8353000489841a7800248220d2c00122cd068e0008e9c8343000468e41978002384a0c5c00121e106260008efc83030004813417d8002355a0bcc001250905c6000904a82df0004736416b800236720b4c0011e5505960008de882b700048e2414b800246fa0a0c0011e0d04fe0009190826b00046c94131800234d2095c00123ed04960008f10820f0004752410380024b5a078c00125b9038e000916a81c300046e440df8002484201bc03700ed03761fb99f117e10356000906081a30004b3640c980021cc2062c0010bdd030600080f0815f0004c4240a38c4608649fa40a1800206a2044c0010ab901ee000966b2416084c879407980023ff203bc00120d500ce019952a80e702cc0e193d280d300048324067800226da02ac00104e20ba48c888692419013e00096668093005c14940419826614c606403f8002418a018c00120d1008e00096ac80430004d11401f978a2f3c54e8bbb330e2f8200ec7ef0f31003601e9886800f0aec16240038a2e14541ec400180ce00040018001077e001c1ff800c800f00041df8e0b000e24744b882b1062e00743878282800f001c00e80210001007600083bf0082248a003c01f00020efc03380070146253400e803f23c5007600f8001077e001c08180c9051a0222006c0a30752248a001c867001900060038e230f26000c0278067000e00c40f58001003a4262000c007009e4264003907f000e019c3c9803103d6008c31384a90002569c05690208003001c00180670f2600c40f59389000200a4011813b08a2113c02490bf235a47641a0875123750126254938d0f6e1ecc41587f110b6253cccc4001800e000c0338793006207ac011804f0002365c63f8ddf1aee4e2400e86291b6e67ac1a088311b8208443a887531bb2287c02440318002001c6b1800732be0ab4a2b995f055a008c001813b009e019c0039099204240dc9c4801d015a01a4824907f267a068422783b530b5008e3c9807280070004033800732be000c02a82ad014202bc0118ddb23ba48dc8c280dd057e087402687b70f661e843f885f703f9008e05780a1009e008ccaf805500f20ab40018067000e01ec9df979731fa00c401387390182043403b912b22ea1d440569585230501decaf800300aa0ab405080af009e008c03d93bf006201e4bcb802731fa1ce40608387043a1d4403b40c180ce075c003919b1f42) (ReplayFast.packedGroup 6 0x620a070c42b105e1ec4cad8211063d012e0178165047a093402582250a9e0d3416e81ef0efe08a205fc13704960bbc01c87170e5601a411d817d01c20b0c10680f1020e038c0f680bf2d8d092e01c824b040f081c01c423b80724e6c0108039047604dc18f89490e460bba103c253063d0426084810f02c9070e1918038826b12040484039803221a4064828d06125c34184809110d2070c01c902b040e114409a4309851a0f44299853d2fed070e146871b10d20c841e897f70ae6260425d85250d2e4ee403b87550f12048405881c3281a03f2146c8690192382c1468869019225340d8428d861221a41e997f6826b06841468134840f0874146820687a71c643e5430985de21a418443d1802200648a3897701810f1e298809083e705f401f845103fd06ae086819682df08743f0823c827f06ac0d4813f03e6224c0b740e181e2038411280e2858704dc16143bd82d209ce228821484971c9c03b412784e218e40e7400d801a0a5204ec12709660042037c5ad035d003613982e9014200f4125834f037a003436e944b013a0204037809f016604bccec96ca80df0ba40de80a1024e119423c806f0b010eee490828911ca0322148d8eb0a5d09ce090824b01422484139424b85220b64064423584e24dbc06441218242451c008407b80f6092c11a437b81aa07fc225803e85df11fc1774355802e0c6a132c4510121021e0cd83df2aa25504481855718ed00762cd83fb0b01004600e835504ca27cc0438011144a280c07d885f31c6513c5154265b04a021e4b2801d00220d5404385c904ca27cc4fa9735071260a4a3a4265810e5cd42e4801d00221b54a128a24839f09c4bde80c8810f0d542ca89ff003a28ac0a88011079a0e24b9a83ea8077021c048402b855e130a00ec01d12ca00441cb807702e21d3c0188798803b005c00e80110b2a166c99f83a5037a05c4c87839504ea2834adc8264803b1e645a6813b28560072008c3dd0112513c008802b34a60f6a008c03b07ba02241e3944f07b617240e785d506aa0f441fc83bb02b20f4ccec98af0a420dec2aa86e3077a00421e9c3db080a694a1ddc35507a2513c1ed896533ba0f541bd41cf87f20f4c1f084f7289e0f6c0e784fb08820eea1f0c0a1289e0f6c09d973512721e621aac35508460f821aad44f07c211242278a350f3204ec2e6874306a9113ea27844f12ca17643cc44498892259442398e288931124227c1550b36086c1748186889324fc0668799027605140a3801712064eb454398f9143228c442485a5011220fcb4b8a3687c30224a25944f145617241f08bf108922594a8f9735144a0f0ca5b983888932fc41f08a2b296e66c21acc3df02660cf485393452eba4ef4aa0426581221e64527826506b11116a49893c887710ec0484437826e1afa1f5c9132b5a0faa21ac5910121108e1ab803a884313dc28781948813054421a43e5a69202420e7c40907c60f4c28f83e48027076c004801300b6073a20fc8e9253903e613886b312d2019c07c4419aef20c1c2c040418b72098201bc0370081007e01b801e81bb00dc06e4085806e02120aec03702b9039601b80e4825b00dc0964417806e129220ac03711b1104e01b89a0807700dc01d43f3806e0fca069c03701a5104601b89b8881300dc3cf402b806e00aa202c037115d100e01b94d0880300dcbf443ff806e5e721ebc03707ad0fee01b92d887f300dc45a431d806e0c72192c03706490fd601b8c3887df00dc58b43e7806e2fca1f2c037187d0f8e01b8c3c87c300dc51343dd806e28b21edc03714810f4e01b8a3a87a300dc4fb43c7806e290a1e0c03718810efe01b8c0e877700dc51e43b7806e310a1dac03718210ece01b8abe876300dc62343af806e2da21d5c03715750ea601b8ac0874300dc5af439f806e2f9a1cec03718190e3e01b8c12871b00dc5df438b806e2f2a1c0c037179d0dfe01b8bd086fb00dc5e9437b806e286a1bcc03715310dde01b8b1c86e700dc58d4371806e2c2a1b6c03715ed0dae01b8c4886d300dc60a4353806e2fda15fc137057d0c2670580c8860f165c21842eb8e324e2a12ec1db2f921e6ca0241379c160c1c175813704ba622a175ce0b018a0c1c17585550e760c22175ce0b03a65f3c062425d860e382c1758137835a04dc12e42eb860e005c9f0804500ee1d3c175811480631d0c01841d3806207541a981d2860f175416bc2d7060e0b5c0508021004624544bd891d12ea093cc8d94132bad0c1ebfb872100ed0b5e00c82d7060d0ccec73871d05df0ccc04841cd85de1b440e6856327f1025e04b809086c311fc048409b81360242194c48b032b55840484193851203240a9c63d0d85024604481530326307c04883c717b102460c98153289e02440ca8bf10712518462e4195832a054ca258b28832b00dc0448153183e064ca2783c9012267744da81950b921f446968bd930f62d0c5b88a4b341a4b640df415382a60db41b48193161a0ca45578067289e2f0460b840901210ca61b48153161a0dac2ca893f01222f0460d80cd00ce161460b964710be20fcb00832906c10dae4c5815382a60dc21b1c6df1279054e0c9815306da0f142e489ed06d61f6a0a9c36906c6005c0c9836d02a6513ccc3809082a70dc40338153158a2b242c288ba86db0db45f48193289e02441b68369160a)) (q (ReplayFast.packedGroup 6 0xf0c042944f07b226d42c683910ad907ae038944b289e0f64038951f136a163404281eb17e20cdcc18886b10461e545e44337810a01c4a8f89b517e2513ccc383d882eb0e440a7806b05fa05d2158c0912e3e0a7a042c36b06d201c40da808507ee5df45f882b132c224da0f5c01f00e301c40f5833717e251541b44337866e0cfc99f83a50697025414a4345887613ba19fd44f03d60f6403885c9136a589442f80fb06fa5e4c1b4433780e207ac1be833710be03ecac48368866f513c1ec807126620daa07fc0ff34310cce07f8544864b03fcc8842dd81fe0b72191c0ff0a8d03d607f80f481ef03fc07b431d81fe45da18cc0ff064904a607f831c802304a400841238246004211fc23f002108f611e8010811b0234008409981320042040c0810021025e04b8010862f14dc00843138a5a004208ec11d0021046e08d8010823f047c008408b81160042186c30d002101fe03f801081d703ac008407d80fa0042073c0e70021046608c8010803f007c00840f98d7e03e2131c1db04c50c461d6893086133cc41b042cf8b8e2212162c2cf05890b76223854885a7111c21842c3888e10b2048c48301210a9e23d8090853f11f404842918a420242146c52701210a0e235809084cb11b4048424b884e024211fc533012108f62948090811b0234048423b88ca024211cc461012108ce22e80908133026404842278cf2024210ac4250121083e2148090841b1a14048420788e60242102c469012107f623b809083f711c40484081810202420fcc43f012107b621e809082bb165c0484071a89e01c44da83d903d60e5ccd983cf02b901c6038807683d72c544da88cd00ed060e0c19233046267520ebc68b0121070e048853b0021062669c820a812b025400840dda1c20cfa038c3fd07b201c41c383f707122fc40ac80dd0022683414a40dd819e2f8c2c287432f222f22038c3d900e20e940b8407187ee2fc406e815100e268c20aec59f1791056e8198d61021a387a087cd510632043c706404b88fe02440ad815d0096368a0aec44b08a636820adc47f012248846d2844d243504fe28384fd07c504b608f8251063903b6044831e81d33aac6908eb508fe0992072d51b0511031e71b8de305923892010c34707ae0a1c0eb8233045202a43118198803f0224a2580a1289e019c0c480ed02b607645088609003e047408c97a700420c341a7942708fe024427c8d5b06a2107a010c9210041007e0508189003e2484173401f801a02840c4815b00ce07a400f81ed123e494a00fc15b03b2028402180e907860624304806701da512c09d944f01fe04b41c393270f3a031c09484f70a82111ca4c877f02ba070c09f98b901ca0bcc00f413f827e07e20e1c08531721e341da9a59076505761ec815d031b0ec41d495eb071d05760ae813f919205ac79c813e82bb0bcc00f8a9f2bd62f1a096c00d02b602840cd81af03b21824c7a804301d2062407680cd289604ec2e1944f00ce07ac3af94070efe1504094823f09f215040488a11025a0f640ae9445210a4a7437891fa82bb15041ff81fb25dd04b6638812d0bbe26fc42f88611e7220fc336815d3476007a0aec2f3038e140c208415b8312019c0ae82a700ce06240ae944b01420c340ad81dd0c120d3c929860d123e0aca0add44b00ce06240ae830d014203640ad979f0c124c841a7829082bb5fdc0ae41898336028403398b3031a5fdc0c483b901b106260c481c3031a0c7c9b0857901422474129824f0ec506360c481c3014206340ec8043054208120c6c18903860c340fe819b289e0d0c9b0818d0f0606240e1857f0af262cc05082b726d2019c3a593e1040e048c23d9042840f047c19b41fd8312070c0cd830d289662cc1a7829683f70f640e5c3b70da20dfa0c6c1890386066c0e598b30142019c3bf82fb03f65a3451180d88313066c0e593610afe0adc27a877f031206340fdc0a103b2010c10289a5054106360cd81cb056e4d842bf84f50efe019c37080a10af262cc633818d01b107e64da844507b1062615b93610afe13bc0c4812083db247cc358153068907ae12c868b28b9070ea2780672e9a00320cbc23502410626050803d02360c420bbc59b0f9e5f2c207416f82ee0aa20b4c5990121001e00382391c62089c6b9416584120dbc1ba852e82bb248406c415b8c061844145834b06261b0a0a0c843012104b61ec89b517e2168c09640e383ce0452070c1d90baa0b6418b40bf856e1302025d21908a24882017d553035d00a60148869005d00a60cb8029050500e607f8322805f008c014c137007200a40178723066500be09b8039038600bc4ba82ee805f13dc01c82e503c200a4354804b053e1fec443817d047609340268137043a00bc07f811d02ca02fc11e816f08a2089403a87a927825b1437f404b807205f411d80290096057409b803905de03840e1811d0779038631e8091064603fc08e8533042a05a40c4969b133e185c0a082d503d5012e0be80290c7a08ec09b81010022012c10382ef01c20244299899f00f2038c17082d302b5038e08087e7007d038609b81f2817f057401c404b9e7200a60be823b026e092c01c806905de02fc03b81f3009608740fd81fd06460894026802901fe04743f3834d042a0b740fc877f041d012e19180ff023a012c215882f0f6203840b48189044a) (q (ReplayFast.packedGroup 6 0x1aa403e944f003a00dc036858f00d6007c14a8371029a60c442f8865320e03ec44485a92e2206dc0448071071a146417140cf80d601f4014830d019209c4bdc806b005201f4186827101921a6c01b8167069201442ea83a304da1a24cdf4051a89e014400e406d80d601b400e80bd8ba6033a036c1d702ba03e405e873f065a01ac00f806d006e0e7c22b8b0081f301ac00f803716222f144f083b481a750340b140bda86a00da03ec175006e06a41d0406ba89e007410f83b5289e0074035839d006e1634bc0886314ea06ec05e83a080d705d401b858d01f260c443587c703760e8417b812900d601f40f2811709ee04dc09283bb036101f601b858d01f260c443587c703760e8417b812900d6059c18e807d0a3662b46d180710a46034a07cc5dd006e16340dd83a100d6059c109831d0a366434431886b10ca20d43e3888901f20e341c982ed077e25a40388319057a368a07cd90d10d61f1c0668acd315a01c417280f8857b1b9c180866106be0b745be8700842706ec1d0803703ca2b3406b41e5819a0f9406941bb83ca022415e83a303760e742ea821303360bc4a844213837600dc0448071289e0074995886314ea0af41d183710142053409d8b4703ae084a178c19b2aa20d64aa441bb811201c418181bb006d0af6a27808900e200dc00e806d12960e7a011c25300450a56a278217843e00720f2c03703ca085c03883030377513c0dd4217842e079410fc1a9006d085ea40801c83cb513c00e993b10c219b401b81e50769084e0ae83b529de222a036d44f00da00dc1ab8412837766c400e41a9b3660544cd8418789160d120a7c5cd2a99033e21a814e806f061c01b8595003901be3938318806f00dc028c5dd035201b4050813b037500de0c380cf002e166c0ac83a5006e066c49f821b00a2085c14a814513ba23e404d82f900de160201bc187019e00dc1d2829483d7005c13a4037802e019401b809b321a146c43587c703d607dc0d48037161e565c5e141f7810609d20f5c037321a21ac3e38863106a146c0f581a9006e2c44acb8bc483d7162c205841d0e7e116c32e828e83870c6400641bf8e560c62067c187019e4cfc2ee81a900da2fb401b993b10c2510c3a180eb811219fc03840cf830e17740d4806d019e4cfc580806717d5033e0c380eb027606a401b80cf34a906ee5a68bec81d717740c381a9006e01b407580cf176906a61ad83b4830f0284a27801d02762d34559415182a205d6a27801c82a305441e1951f02a2007c1788a970cf62f120a8c175289e054400e4175806e05b618180d682a3022403882f315ea297c54b40eb8b365382073c6bf00e101f62e49a60806f00dc174834a806f00dc050813b0b2a00745a6859500da4cfc5f640378142051c09d80170b2a00741da807d0052039c1ce80372a2e101c0b481f9138a0ac2073c0a1027601f41da82b70b2a00742ea826104ea2714aa9812309821afc075841b00e257f41df4037814204ec00e98b909ee00dc073812280fb0ed42ca801d00fa025c13a9517073903be0b48097030d035e044807080db0e2400e806d01ae007c0778ab331c621ac41196a5178903be00e94610796569454b40d7803a035c7b5946081af00745598c37162101b600e806d01ae3daca30801c81af007403685c916220f340a88171037e01dcbf78757057a022401f86e900e101b600f951f07865184a5e80670f1900761c7899b02da2d9c06b8bef071201b455a83ad0b3606ec61489dd0b9a087c589893f2a3e055410d99fd22860c4400e809b01de0be2036c089071e035c0368bee81af05b45b383a3071e035c1b28ab481af035c1c7808900e20c0cbbe8b13178e5f84a1183ed0b4216a440d944314a61dca0b6c0d7071e06a455a839b02da2c4cd1c8bc682db066c06b838f03522ad41cd806b05fa05d45f781610112554403880cd0386207440f81eb14ea1f14612816d32f210ec09d815d33ce06b20e1c0d7071e06a455a839b05fa0fc20bac0d7071e06a455a8bc707360f2c3ca81f706ce05d20d4c38f01ae0bf410881c3162624fcbbe96ef17de2f1c0fb8089063206a20e1c0d7071e084c40c80fb05fa08440448bc7063210e40e18bee843f0e3c529840884270e3c1098b132fc2035cc0e838e8427035c1c7951f2efa0f0cc708bee83d7035c40e881f14ea1f140b68117027613fca848c2283870e94a89419188760a9a06bc0d7003e2c4c0c88ab5029a279c1c7419196ce266c1c7859b03222fbc1d29563042e01f404b8c2904ea0e5461182c3083a084a0c8c38f003e2c4c1e6835716ce0d0c5e3834703ee670410f40d7803e0e3c0c88bef03860c3404480d7156a0eb41a3826e838706445f7838f0052025455a808901ad06461d18191156a0d941c741918746166c04a956280db01b403880d706062f1c29f881d14ea135c61440d7a89e035a0a7c1c30bd5035e038806d03d60e44614858901ae04eca648a75103a64545e340d780e201b40f58c290b1226644ce814f0322542461180d7178d053e1c8814f305e2f1a0f5c06d003e513c58941b5808a0b4a036c06d003e3daccd9406d80e20c0c28f83631ed601c428f830306c60f141c8814f00da04ec0cd950907960f0cbb1932b10ca22245e18b450d9e1e22042c15d08760242038c071036a02141fb8076810b01c40f583df17e2) (ReplayFast.packedGroup 6 0x38413840878026018c072826501c20a3401396cd0c7e451c3958510802703941418233040a038404380270bfe18fc1078013013a030a07bc72b01e1030e2af852f318632a42c0409daf9e030a009c0e5010e009c31f85fb021e001c031826501c2004c138809d0e564f1c3738ff31c46425c509900a8027066c2fd86e704e2027438b872b025e04e4060820b02ca004a060c0c11ca63b246f782e130290306509961d2311009e072828d078e1b9c087800700c60a0c13280e1086609c4004800b004e1c5c187872b01ee0304097952b0fca2154933813d0c46199c3249318827b187433396c70c8e082c8c4408780c6021c0338322825f3be46bb81011c7d021e0728291050608cc10280e1022217fc301863f041e04bc0b08581348a16b4043412f825e04f40ad829702ae16020adc55731d2052419c41578336630c0d6412f8b5a23fc2c087630036630c19d855e822311d4050410f89725e2405040939c46358c0808ee8800f018c072828304ca0384108811100c60394141823304ca0814070810f01c20394102826504660a0c04980e101ca099414180070422018c119820500e20c04097810c81270844049872b000e043463d812f99aa32c41188c78812708440494113b18606f42c0411190ae06fc0c1410f84220c643958093845a0434681888118fd018e072823d047e0a0c1198265040a038400f80a127c2018c049830d01925abc09040938ec6024c0d785b9021b6524be4406381c2039413282830212047411f80a127c2011400f8233040a043406c876300c616b4c61858080c70774160806302ae56441a3410d81ca028411f97888213099c00640e581c20284022810901b2039425b82c2821706d405041098c76044a082c5bf0f0503d66468c7f0202323a072c0a1008a0b4c2fe82c1050d03067608f4302023762000c0c100021bec37981f081770c6c05d40e1808e284203ec3470d42058c4559545074e4dd202dc07f0021011e070804729f20282023c05b0c86011c03e93bf03b2284416982750136450c127801480b74efc0238643061a2844169805a81a32a0ccac8ae8809300f44b640438086650cb4196bd0f11010ea2780e501a24cbc0b0857f0af2007c00b8dc5269a22940228043007a0b1406480d90632012409a82ef00ce0c92024c0170c6203d434a864f00921d2ca2d40f58c6219dc1d3878881cb4cbc0b08dc52cb20072068d32f02be04bca8f801f32861f5c07b40a783b2029c06c40c1800206cc37881f481630cc418a86ef01a1000e03880030a16078a04ec30f03d209c203ec2d302d101ce0f68227026901be38984e305b901b60bd829680d71b9c18c405d83ae0aaa02dc097047e004202cc0710a3a145c084805900b6042c082806b0dd61bbc02e8ebb021e39ca02ec05d0632383202ec21100da39c4103820d04b239bc064805d1c5101b61088039048a0a9412f8e4b1cc21934b5f406b820a07ba02dc4f700e2042402c851700b637b40888f1b063200e4128821104be3bdc7a086f50c463d1441882a51289016e038810900b21bcc37586ef00b63d1c79f8f1904be01ba02dc0710dde1bcc27b851d0212016428b805b0632027202dc21100b63c5c1038259041a3c540648eed00bb03cc684405b842201c401c824504a20a9412f89451dea37ac78082d510d901660d08105026101462ca80418142011408a402583da024200cc6e700710056028806d00d600340be819700b600540ad802500b240c47fb8c9b0032079c0f48121051202cc373804115aa1c9481796b505be40a402e828d281a03da02ecc9b2c5a10bc25b852300e65b3202cc06b0dce043470e8e09059601dc39296b51c350146012805100d9009600a815b00b6065c0be80591e7206ac0124059801a05f400a815b00e2016464d81971192513c020806d0242075c192940d01c1016608686ed1c390096060806b0049014638f8ad48083003402d8ad50eaa1d641354025a01a3fdc48c8e0c802b016c0cb800d00da048414580e50c7a1c244d581e705522b54020815d0efe01442718015004a006c03e4025a14e1c2419e80250e7602c4577968c802b429c00a805d00b20cd4c0283828083048438484e306660b742f480e100825032072c1212d7a0a2202dc06d02422b5402d84e30e265244072405b801a065c120817d02b601b456a805b0e3e01c407a8180822712e421740f5821a1bc470d405b8242016c0068197048205f403682890032232405981e903ce01c407b8523051a10bc0d5902a80fb583c07a406d81aa01f40368113002103160e981330189059e0ae82a682a3193c460410f84be0c6207cc0990021033e04b933e816f174c21a85ea80fb344c6a8987f002101b6087801080d708440064051850a007201bc43b047a0a7a00ec037289e007201bc051073200da00ec01d014204ec035801f006e085c1b88a8b07690146035807d00a2022c00b807f063601b40d7405180a20b04036c07d289e007401b806d0b1e170c2f1886b104617540ba90db02a2647a028d44f003a00dc02885d5035205d2028c07d0052033c0f380f900d60c34144803702ce02dc4a88051033a4f4a028c01700a201f41d180252e465ec4be740b780d601f4014830d01f20a2406781e700a20e8c00b81ad04ae02dcb91417580fa513c00e806d006e0e748fc83b481f3)))) (q (q (ReplayFast.packedGroup 6 0x50c596961928963002001c0d70012145c28f83e306061474001843b00120f8cb9285cd0e8633ec600401baf26007200ac93f075a020c047821b028a027a009d5a100390046a218d790039003e07c800c8017002421d816901de025c0a382b08013008c05380090022002c00d851d00b20ca402f400b80460024008800f00ee1dfc009802b00d65b5412d8023001200442ea8027014200f4021829b056e098416080d9098216e43df86c1060e002cb5482390b01004e011800900261b04145800f014200f4185826100a6015c2dc8418801f005400780a0802b008c00a800901c20bba007c0150012003c0ae8085004a01c2007c011001200e40208067001e122cb6640418012010201cc0110a3a002401c8041808a0b4c31d9595016100e600a800900220c2407481011ab5008e00a8009026e0dec0118011003204a40048137002a0bbc1288245002a12640ea803f00f261540ff4027810607aa00dc00901a9005600a875700ed005600d8015002201ac00d801503ae041401c8010802b005400484b30021005600d8051004e02d41908051003618c401380890baa0024008807d03360054194851d0081009e00480b90192011c01340b98172004400480ca817300242ea80b909820144154801b0022081c01cc51d01fd006e01c801b0072014401c800901e202fc073937f081a1f2a028c5d50012014201cc0090072041406c80b912b5029e00480d3014d0416004801104a604a401540bf817e039a05ac631016903fe004810302f21d2c15c40dd83f204d2038c6e701b9010637380408037006c03840f78dce0c9207ac6e72dbd03ce373832280071b9c00140598dce0162078c43700e10396373812681c71b9c0e740df8dce064a069c2bf00e1030e373815281831b9c12340bf85d601c205ac6e701e502ce373841481631b9c17d40af8dce0fca053c4d300e1027637390e081271b9cbfb40898dce26aa043c6e708050206373840080fb1b9c4be40738dce66fa037c6e72f75018e373978480bb1b9c25a40498dce5e7a01dc6e72a3500e638e8070802b5b340084009a89e00e400380110012005c0248281055e003401d80148093028400b800904c201740fe804880bb0044004829100ba019cb668d4d1da60404703403b80760c2a02ec5d50072001c14082c12f720784064805d002200e4003834304c2028400b800905220f1c18c878902ba0374024807280bb0044033800905220f1c18c805f068e01740fc803b02c5017e00880672d99017600b801106160a62004c01100ba017c00b800903ee070a004c05f0baa004402e801704ea09842dc82c1001205dc16e405f80be1754050803d0229017e008805f0126017402f826100220b74271810480bf00e413085b90baa0b041a18067000e004402e82dd0916131c02f806f09c21e24031800d01c608d2031c2af068e0c64c2782010746034c3aa826880bf0a64008405d8072001c35f82808073004401180390e461cacd2f8023025a00a2011c0a105b60b9a008c011062e0984011827f014e00a408f830b00fe0032011c261033a16e41a180a10baa008c15a800d05160b6418d807f00bd008e0088007023e008c0f9823e80b700fc0c086f103bd008e011805b00ba0764006826105b2028412c85b9033a0c6c02fc1210c5e503202ec011000e0abc140405b8022008c0038317047e01741868261050218c40a888c10c0e016c082405d8baa008c13085b90b7e0ad2011c011062e008c02e80c90baa09fc195897d04e101764a3802880470174008831700460c7a02ec011062e08fc31889a301e6230412980ae80a30a24332801280570384015404f80f205f4110822502e21d5c01f4041809e3ce4193402f81be03c437d81028027027426140118baa00bc008805100260c3412f8028802700440208089063e02242ea80a1056e004c260405b8eae1d2c1594051856e014402080890baa13040508029002501460208011011201c42ea911504c2028415b819f09825ee40588012808302242ea804104c20adcaa984c10c76092c18380510246061c0408f79061501462dc940d06a901062ea8041091653dc260863b02150106013808905f6042a013c5d5017d006e38c801b32090046145800d0022016c185401b826e0272009c00712b618ec00f80130baa03841a182c104c216e415a830d036a0ca400d812301fa0574a06401b86520d0c00f8071040e07ec11c808106161e241a3959103b63fec49680d50a0e24a2009c5d500a1002ec8780fe800f513c072800700160a44088400b800e009c0318323096e0394087800b01c209c40208318800f038408782710026001c03180e5050608cc13282050bf6006c373828d010e1c5c187872b01ee5b34097813901ea03041059409021a082402f96b88037038408785fd01b2494c072821500c60c8c070810f04e20c6400d800b8166002c2aa80b480170384087863f01b2009c05a86070e6e0174143800b033e10ccb95878880bb004c31f802700c603840878271063201743bf80d901ca0a0c11983472a8a01f414380b38c1a02d203ec1dd01ca0a0c1198265040a002c059827d1a4e01f42aa829280bb038408780d903ba18fc03180e5050608cc132820505ea002c0598d2701ea01f2020c05d0081006e11980d9017213d49a0800b003601740a480a0813b) (q (ReplayFast.packedGroup 6 0x51c177810f0196058c04e81108053000c06a401381c2609a008c0770096513c3ab87590022004c043808900b20ec43a1804d260a00a431d806101e2056c984404d810e01341c3803500e20194a1883a880531d0c0448059010e4bc420e819106fe04341db4013802200a4009806700f60eca033c01100ae1724cb48077289e0eb43ab80110026038402685c9107601ec1d780b3026e01c4033841b00c20b3c1e0407185d200d2033c2e906c1004e02b8013017100a602b893d10c219b40a880570b1a03840384011803e01dca278757070e019c0088089016e02e43a194a30082025c014807f000e007c05b80890e86528c1a080413172025c09f8085017d01fe00f80b701721d0ca518341008262e404b84f706c10046033801f00ee513c3ac838701c2173c0088373076201fc050813b1a920ecc1d68097075e00dc1e08157070101fe034812301410046070806700ee513c3ac875700961d0c03d801109ee020c1db843b010a064402e80970132023408a8d07069e044cc02855e8023007c03d83770e86173c070838700221f34420807f07522a34a3c8143029a16240b985a5109e019441e84ad08360dfc01b8105076d01fe00f8377051e0d4c4fe801c80f71d0c070805f2b321de44304067a89e019a03cd0f904aa0312022c04502c5019e03380b9076201d603e80e10b1601c62ce801c80cf1d0c0338089008e004a033c58701c210740a7876900390186034863b02160172028c045007a0d82026c09300d100ee0bf817b1aba0cbc9f1803a80971d3c03b403b8486062201ac00901ad00b602498ea800b007404980350c46012c115802d014a03a403381ef0346041c003821d03a21f743ef93c10f7a1ffc164824d0efe00ec11484cb059a00141e48304805b012c0748051005a046c773802d00a2012c01a822b0c46046c0498de1033202a49a0402d81260144003936f005a09cc9b78130805b024c02580e9006a08ac028800726de018411e803b0262188c5cf802d0fc61ebc07b8075009a3792030c65d1a763cccce18ded04466082028c06701a900d603380d5009603a40b78fef0d3605040b78fe700c2012c049816f00a23f6401a8e0680a305bc028811b1da501860288093054a0034045807f012a046c34d814100ca012c0b7803b04920c4c1318fe71da6024c0b782a51fe61dfc13782bb059a00941bf837906da381c05084a73225014602580e9012605bc152865d00a201c4003806102425244084407180a205bc34d80671ab611440a0910280a31a6c32e805102820d82028c04b012605bc152865d000e08f40288071007635ec03c8d291ae234546b28035806a4edc9f540798cba347c03c8ef91bc63bac03d86171de501ee163877f1de101e686e87a90f564f043da93eb018d01c607491051aea3bdc71d8035046e5b8a028c09302de0a9403c404b81260a94025816f1fb9012e04982a51c1a024c34d82a50cba014402580510c4605bc04982a50cba001c0384079801a099c00f96ae80e335740b5902b0406088c0cc40518c4605bc04982a500ce197403880ab03320844028822f012e04ac1a7815d0392069c03d823b329101c604982a500ce049408d81a680cf01e4033807101260a9434d81410405012e0a0804a813b0214058407180e201a2033c07900e213dc04e8067014604e44958f192ffa39ca051c0030cba106c27b844b06c2019c04c80ec80cf027432e841b09ee112c1b0862100ce01c40b2816705423b0c71c96d51c9a08640e887e510aa028a0b3c09d00e201e4310844b02ca39ca04ec44b0c4201e40338093054a059404e8e7482cb000c25080352b01027632e841b09ee112c037809d0876059a0a0c63b01a503dec00819880bb18ec02e80f10329035e079800708760502053c43b01e5010e0cd80430359023e0478595014d016e02d80d6805f00bc06b4009801203dc06b40f581ae002407a40018002035a079c0d7001203ca0b1c0090585006600c80d682c30024158406b80d6035a072c0d7001203920afc42101ad056e0e580d681c7035c00480e281bf002406f80d6827f002409f80d682af073406b40c381ae0024061405580aa035a060c0c101ad054e004841682a30024d2d40b38166035a058c0b101ad02be05780d6827b313c06b409d813a035a049c0090126035a09cc80501ad04debac80d6825f002468d412d8372035a043c009010e035a040c08101ad04a667b80d6824f14e406b412380125e2208ac009142101ce004807301ad044613d80d6821f0024c48406f81ae0024037410d9b0a035a082d7eb01ad018e06b800900c5017602e80d68093002402480d68203366c06b40ffac02035a07ccb4501ad03c606b80092d8103beafd80d6807700ec06b40e98de2035a073c2ff01ad038635680d681a700249f480d68197002421940c980122b4a05fc00907e902e6004878c816f00241f740b580122cb2053c0091549027e00483e6811f0024600408980120f8a041c4fd01ad01f628780d680f31bec06b40718dea035a033c6ef01ad017e28980d680b3145c06b40578a3e035a029c6ff01ad014633080d6808f146406b404180120eaa01cc50701ad00ae17980d6804f1c0c06b402580120e2a011c00905ad000e06b851d02ba035c00485170a3e147427b80b707c60c0c3c6801d037a000c56985890cc6) (ReplayFast.packedGroup 5 0x208c02983ed0d9e0f0c3c485b10085005602e8190801f009c00780190b36006c0aa893f00d6649ccfe80af1466094400a9413005a036200dc019001e006c0128595003a00e4ac48376804b000c01e801c8037000c00c8595003a00dc1bf4019a89e00940018027001e01ac00481d7003200ec12d815d0ec61cfc0c685c7003a03843b4801b0edd00960018025001f513c001801d006e0dfc01f83a90006028409d83b10b36007c1bb802705ca00740708769006201a460383b70246003a01fc041003900f63e9944301dd006e00d88a0804f000c006801d289e00e41bf80e1002e015401f81e901de01a444b889f02de030c078883f11121a6414e80cd01fe0edc0af8045007a1d8c32e82410762009c3a181c6808b011400e403f803a513c01c800d007e01162cd83a9008357ac1d8403f802e0394b3c80e2807b000c070802d00d100ee00481d7006900e6001801d006f03843b49907027900a601480268063000c06d81008053006c446400f856e08f401b83450232003a012c05901a9008600480a6803750b409e40118122001c09a400b911203e2001c00b00060e5c00b81708007000c008944f0191000e00d800b0b2a008c0b680b9000600c403b818101aa1d2c0358009013600d200dc0110b2a04bc05c801f016a028409d8743003a1da44fe8c07019e023a008c0a102762d3405c400b814204ec005809f0022006c02081530042174c00e82ad17410086010801f016e5dec044401b802204ec0108595028e022405c98b909ee011c0ae80970aee0582005c021003601042ca8159011202e4050813b317213dc0238039001602fa00dc01d004200a400d801f016e0534a988313017e049c01240298052022400d804701a9006e01080bd0112172400f80b72c4a217c07d801b004900a6010801f016e02242e484f7003a22440124021a89e00843a180b88043022401085850171008604480570b92179c430944328ea0072002c005007d005e03b875900ee008c01480170eae513c0de800901e600d421d8581014200f4c6140178052008c03b80170096028415b87570eb201141d6828f001a06f408e8147028a0ba42ca801f000e20b40268407017609f4150803b0041013606e844301e9011603b80290eb2028400f804b037a575ca7c8045001a0e8caee807902425c1407e404580ee004401180290eb2513c05081bd0276007c1868a1f003a047c011830d05ca13dc02780d1317257ac5424029802200a405080770eae1d640268051008a0dea028c0230142575c0de812f070e003c02882e5061a630c0a4825d069e04cc1c2801d07861dfc3b483e90d4e0442026c0a105d2))) (q (ReplayFast.packedGroup 4 0x4ca3f80628013000c0078007000a038403480190046016403e805f01060574004805d166204b456b801700210026001800f00fa0574041805f00b2001c002801905de064404b8b31025a2b5a003c003000a0384034800700fa017c041815d002a2f7a003c003002e000400280e100d2008c0bc81a703660a94157814b0346062c056822f0066188c3ee81990fe209dc13c80ef0d26002c44f4001801e00141728017000e0004017877f04dd001e00280d5001e000c01580e700fa017c0eb8b54800b003c00180e100d20014069869901e2001c01080f309ea0334004815d02da13dc011800d006a019400b87630e7e045cab280ea801b001c00481d700d60032003c00309ee001c32e801b05ca007200dc01b003e02040c0401f8006001c32e84f703ae007c00ec1290039007e0078003003613dc070802b01422f8409d87a68037000c003865d01c213dc00d82e50051006e0068003000e01d40eb4011812e15dc008400780060384034800501e2008c003801b03e6047c02d401b80060384034800501a6005c0ae891f0ec5001600180e100d218e431880170ec6057400d85fd0046007c186800501bd007e0118007001a047c0f9401b8006038403486310c7200240ae80170ec50066001800f01c2007c0b68059003a03bc44f88a31112) (q (ReplayFast.packedGroup 2 0x1a400380730d321a6c31880f10002001402480190012016403e805f0106057c0eb8b31025a2b5c00b8097030a063cc75835d00d900260e281a701820a8a003c00300020014070806900de008c00380090206069c152800b05de2dfc0a582a3034a1dfc16881c08017000c007800901c201a4000841b0c76) (ReplayFast.packedGroup 1 0xa2780030046038403480050002001c318807301e21a6400480170016040c0d381790e960abc15c400b8006017c041815f17bd0026001800f01c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35023 : (runProg 6 (evenMask 217) (s35023,get4 s35023 0) p35023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1303 := (m.lowC 24 1 [25, 26, 28, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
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
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6333 := (m.poolC false [17, 53] [40] 0 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6399 := (m.poolC false [18, 63] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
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
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h62 h64 h70 h78 h80 h87 h90 h93 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R (R Z7313 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z970,Z4780,Z7649,Z970⟩,⟨Z1664,Z5682,Z1664,Z1664⟩,⟨(R u113 Z2509 113),(R Z6913 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z174,Z3817,(R (R Z7383 u16 16) u80 80),Z174⟩,⟨(R (R Z1090 u87 87) u93 93),Z4945,(R Z7733 u30 30),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1887,(R (R (R Z6038 u16 16) u70 70) u80 80),Z1887,Z1887⟩,⟨(R u124 Z2668 124),(R Z6987 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z4216,(R Z7467 u64 64),Z354⟩,⟨Z1220,(R Z5247 u93 93),(R Z7836 u64 64),Z1220⟩,⟨Z2054,Z6682,Z2054,Z2054⟩,⟨(R Z2865 u64 64),Z7090,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z607,Z4496,Z7559,Z607⟩,⟨(R Z1410 u123 123),(R (R Z5425 u87 87) u106 106),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R (R (R u107 Z2241 107) u111 111) u123 123),(R Z6797 u30 30),(R (R (R u107 Z2241 107) u111 111) u123 123),(R (R (R u107 Z2241 107) u111 111) u123 123)⟩,⟨(R u127 Z3252 127),Z7215,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R (R Z7331 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z997,(R Z4821 u87 87),Z7673,Z997⟩,⟨Z1755,(R (R Z5726 u93 93) u106 106),Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3878,(R Z7402 u30 30),Z190⟩,⟨Z1122,(R Z4991 u93 93),Z7756,Z1122⟩,⟨Z1956,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R (R Z7005 u30 30) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4274,(R Z7488 u64 64),(R (R Z400 u70 70) u80 80)⟩,⟨(R Z1250 u87 87),Z5277,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2076,(R Z6725 u70 70),Z2076,Z2076⟩,⟨Z2881,(R Z7127 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u109 Z657 109),(R Z4538 u93 93),Z7580,(R u109 Z657 109)⟩,⟨Z1447,Z5474,Z1447,Z1447⟩,⟨(R u45 Z2301 45),Z6822,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3322,(R Z7237 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R (R Z7347 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1019,Z4863,Z7689,Z1019⟩,⟨(R u107 Z1827 107),(R Z5768 u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z6947 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4034,Z7423,(R Z268 u14 14)⟩,⟨Z1150,Z5016,(R Z7772 u30 30),Z1150⟩,⟨(R Z1991 u70 70),Z6342,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2779,(R (R Z7030 u64 64) u70 70),Z2779,Z2779⟩⟩,⟨⟨Z474,Z4331,(R Z7511 u64 64),Z474⟩,⟨(R u26 Z1309 26),Z5317,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2096,Z6752,Z2096,Z2096⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7164,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z761,(R Z4600 u106 106),(R Z7600 u30 30),Z761⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R Z5533 u87 87) u93 93),(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z6847 u64 64),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨Z3390,Z7274,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R (R (R Z7364 u16 16) u30 30) u80 80),(R u65 Z130 65)⟩,⟨Z1035,(R Z4923 u87 87),Z7716,Z1035⟩,⟨Z1867,Z5818,Z1867,Z1867⟩,⟨Z2647,(R Z6966 u70 70),Z2647,Z2647⟩⟩,⟨⟨Z324,Z4092,(R Z7444 u30 30),Z324⟩,⟨Z1167,Z5193,(R (R Z7795 u30 30) u64 64),Z1167⟩,⟨Z2029,Z6526,Z2029,Z2029⟩,⟨(R u127 Z2827 127),(R (R Z7062 u16 16) u80 80),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4394 u87 87),(R Z7530 u64 64),(R u107 Z557 107)⟩,⟨Z1381,(R Z5364 u93 93),Z1381,Z1381⟩,⟨Z2180,(R (R Z6776 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z7184 u16 16) u80 80),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨Z883,Z4736,(R Z7631 u64 64),Z883⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5572 u87 87) u106 106),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2457 u16 16),(R (R (R Z6885 u16 16) u70 70) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3491,(R (R Z7297 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R Z7317 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z984 u87 87),Z4789,(R Z7654 u30 30),(R Z984 u87 87)⟩,⟨(R Z1674 u80 80),Z5698,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2513 113),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3829,(R (R (R Z7387 u16 16) u64 64) u80 80),Z178⟩,⟨Z1095,Z4954,(R Z7739 u30 30),Z1095⟩,⟨(R u45 Z1892 45),(R Z6082 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2672 124),(R (R Z6991 u64 64) u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z360,(R Z4232 u106 106),(R Z7473 u64 64),Z360⟩,⟨Z1224,Z5253,Z7840,Z1224⟩,⟨Z2058,(R Z6697 u64 64),Z2058,Z2058⟩,⟨Z2869,Z7101,Z2869,Z2869⟩⟩,⟨⟨(R Z614 u80 80),(R Z4516 u93 93),(R Z7565 u64 64),(R Z614 u80 80)⟩,⟨(R u26 Z1414 26),(R Z5448 u106 106),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2246 43),Z6803,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u127 (R (R Z3263 u111 111) u123 123) 127),Z7222,(R u127 (R (R Z3263 u111 111) u123 123) 127),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R Z7335 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z1001,(R Z4843 u106 106),(R Z7677 u64 64),Z1001⟩,⟨Z1773,(R (R Z5738 u93 93) u106 106),Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R Z6934 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3984,Z7407,Z194⟩,⟨Z1128,(R Z4996 u106 106),Z7760,Z1128⟩,⟨Z1962,(R (R Z6274 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2734,(R (R Z7015 u64 64) u70 70),Z2734,Z2734⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z4286,Z7499,(R (R Z405 u70 70) u80 80)⟩,⟨Z1254,Z5281,Z1254,Z1254⟩,⟨Z2082,Z6733,Z2082,Z2082⟩,⟨Z2885,(R Z7138 u30 30),Z2885,Z2885⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4558,Z7584,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u124 Z1457 124),Z5483,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2311 45),(R Z6828 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3351,Z7246,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R (R (R Z7352 u16 16) u64 64) u80 80),Z88⟩,⟨Z1023,Z4871,Z7693,Z1023⟩,⟨Z1841,(R Z5775 u106 106),Z1841,Z1841⟩,⟨(R u49 Z2576 49),(R Z6952 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4060,Z7429,(R Z272 u14 14)⟩,⟨Z1154,(R Z5023 u106 106),(R Z7777 u30 30),Z1154⟩,⟨(R Z1995 u70 70),(R Z6397 u64 64),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2784 u126 126),(R (R Z7035 u64 64) u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4348 u106 106),Z7516,(R (R Z509 u90 90) u106 106)⟩,⟨(R u26 Z1316 26),(R Z5321 u106 106),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2100,Z6762,Z2100,Z2100⟩,⟨(R u43 Z3019 43),(R Z7171 u64 64),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z4628 u106 106),Z7607,(R (R Z773 u80 80) u111 111)⟩,⟨Z1575,(R (R Z5538 u87 87) u93 93),Z1575,Z1575⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6855 u30 30) u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3401,Z7281,Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z157,Z3763,(R (R (R Z7368 u16 16) u30 30) u80 80),Z157⟩,⟨Z1039,Z4928,Z7720,Z1039⟩,⟨Z1874,Z5828,Z1874,Z1874⟩,⟨(R Z2652 u60 60),(R Z6971 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z331,Z4102,Z7450,Z331⟩,⟨Z1205,(R Z5202 u106 106),(R Z7816 u64 64),Z1205⟩,⟨Z2038,Z6550,Z2038,Z2038⟩,⟨Z2841,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z573,(R Z4406 u87 87),(R Z7534 u30 30),Z573⟩,⟨Z1387,(R Z5376 u106 106),Z1387,Z1387⟩,⟨(R u43 Z2216 43),Z6782,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z7190,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z922,(R Z4745 u106 106),Z7636,Z922⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5654 u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2478,(R (R Z6892 u30 30) u70 70),Z2478,Z2478⟩,⟨Z3500,(R (R Z7301 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7322 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z989,Z4803,(R (R Z7659 u30 30) u64 64),Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5711 u93 93) u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3861,(R (R (R Z7391 u16 16) u64 64) u80 80),Z182⟩,⟨Z1101,(R Z4960 u106 106),Z7744,Z1101⟩,⟨(R u109 Z1930 109),(R (R Z6170 u16 16) u80 80),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z6996 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z369,Z4240,Z7477,Z369⟩,⟨Z1241,(R (R Z5262 u93 93) u106 106),(R Z7845 u64 64),Z1241⟩,⟨Z2062,(R Z6714 u70 70),Z2062,Z2062⟩,⟨Z2873,(R Z7109 u30 30),Z2873,Z2873⟩⟩,⟨⟨Z618,(R Z4524 u93 93),(R Z7569 u30 30),Z618⟩,⟨Z1419,(R Z5459 u93 93),Z1419,Z1419⟩,⟨(R u107 Z2273 107),Z6808,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u127 Z3298 127),Z7227,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R Z7339 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z1005,(R Z4852 u93 93),(R Z7681 u64 64),Z1005⟩,⟨(R Z1781 u106 106),Z5754,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2549 113),(R Z6938 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4004,Z7412,(R u65 Z231 65)⟩,⟨Z1136,(R Z5005 u93 93),Z7764,Z1136⟩,⟨Z1970,Z6302,Z1970,Z1970⟩,⟨Z2750,(R Z7020 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z437 65),Z4298,(R Z7503 u30 30),(R u65 Z437 65)⟩,⟨Z1270,Z5293,Z1270,Z1270⟩,⟨Z2087,Z6737,Z2087,Z2087⟩,⟨Z2891,Z7152,Z2891,Z2891⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4566 u106 106),Z7590,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1477,(R Z5495 u106 106),Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z6835,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7251,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R (R Z7356 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1027,Z4879,(R Z7701 u30 30),Z1027⟩,⟨Z1853,Z5791,Z1853,Z1853⟩,⟨(R u113 Z2604 113),(R Z6957 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z309,(R Z4068 u87 87),Z7434,Z309⟩,⟨Z1159,(R Z5030 u106 106),(R Z7783 u30 30),Z1159⟩,⟨Z2018,Z6454,Z2018,Z2018⟩,⟨Z2797,(R Z7052 u64 64),Z2797,Z2797⟩⟩,⟨⟨(R u43 Z531 43),(R Z4374 u87 87),(R Z7521 u64 64),(R u43 Z531 43)⟩,⟨(R u26 Z1323 26),(R Z5330 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6767 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z3093 124),(R (R Z7176 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,Z7614,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1583,(R Z5546 u87 87),Z1583,Z1583⟩,⟨(R u109 Z2357 109),Z6869,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,Z7287,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z161,Z3793,(R (R Z7373 u16 16) u80 80),Z161⟩,⟨Z1044,Z4932,Z7724,Z1044⟩,⟨Z1878,(R Z5954 u70 70),Z1878,Z1878⟩,⟨Z2660,(R Z6977 u70 70),Z2660,Z2660⟩⟩,⟨⟨Z344,Z4190,(R Z7455 u30 30),Z344⟩,⟨Z1209,Z5217,Z7821,Z1209⟩,⟨(R Z2046 u111 111),(R Z6578 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2847,Z7074,Z2847,Z2847⟩⟩,⟨⟨(R Z588 u16 16),Z4474,Z7547,(R Z588 u16 16)⟩,⟨Z1392,Z5386,Z1392,Z1392⟩,⟨(R u43 Z2224 43),Z6786,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R u62 (R Z3180 u30 30) 62) u64 64),Z7195,(R (R u62 (R Z3180 u30 30) 62) u64 64),(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4770 u87 87),Z7640,(R Z933 u90 90)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5659 u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R (R Z6901 u16 16) u70 70) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,⟨Z3517,(R (R Z7305 u16 16) u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7327 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z993,(R (R Z4815 u87 87) u93 93),Z7667,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5718 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2521 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3874,(R (R (R Z7397 u16 16) u64 64) u80 80),Z186⟩,⟨Z1108,(R Z4969 u87 87),Z7752,Z1108⟩,⟨Z1943,(R (R Z6242 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2713 113),(R (R Z7001 u30 30) u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z385,(R Z4260 u87 87),Z7484,Z385⟩,⟨Z1246,Z5270,(R Z7850 u64 64),Z1246⟩,⟨Z2066,(R Z6720 u70 70),Z2066,Z2066⟩,⟨Z2877,Z7114,Z2877,Z2877⟩⟩,⟨⟨(R u45 Z638 45),(R Z4533 u93 93),Z7576,(R u45 Z638 45)⟩,⟨(R u26 Z1427 26),(R Z5467 u106 106),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2277 107),Z6818,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3309 124),Z7233,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R (R Z7343 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1009,Z4859,Z7685,Z1009⟩,⟨Z1807,Z5761,Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z6942 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4016,Z7417,(R u65 Z239 65)⟩,⟨(R Z1145 u70 70),Z5012,(R Z7768 u64 64),(R Z1145 u70 70)⟩,⟨Z1981,Z6326,Z1981,Z1981⟩,⟨Z2770,(R (R Z7026 u64 64) u70 70),Z2770,Z2770⟩⟩,⟨⟨Z455,(R Z4326 u93 93),Z7507,Z455⟩,⟨(R (R Z1303 u90 90) u93 93),Z5303,(R (R Z1303 u90 90) u93 93),(R (R Z1303 u90 90) u93 93)⟩,⟨Z2092,Z6742,Z2092,Z2092⟩,⟨(R u113 Z2928 113),Z7159,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4574,Z7595,(R Z747 u16 16)⟩,⟨(R Z1488 u30 30),(R Z5523 u87 87),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3378,(R Z7256 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R (R Z7360 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1031,(R Z4890 u106 106),(R Z7711 u64 64),Z1031⟩,⟨Z1862,Z5798,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6961 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,(R Z4080 u93 93),Z7439,Z318⟩,⟨Z1163,Z5038,(R Z7787 u30 30),Z1163⟩,⟨Z2023,Z6482,Z2023,Z2023⟩,⟨(R Z2812 u63 63),(R (R Z7057 u16 16) u80 80),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4382 u87 87),Z7526,(R u107 Z548 107)⟩,⟨Z1361,(R Z5352 u93 93),Z1361,Z1361⟩,⟨Z2175,(R (R Z6771 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3097 124),(R (R Z7180 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4676 u106 106),(R Z7626 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,(R Z5555 u87 87),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6877 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3465,(R (R Z7293 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z166,Z3800,(R (R Z7377 u16 16) u80 80),Z166⟩,⟨Z1065,Z4940,Z7728,Z1065⟩,⟨Z1882,Z5982,Z1882,Z1882⟩,⟨Z2664,(R (R Z6981 u64 64) u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z350 u87 87),Z4208,(R Z7459 u30 30),(R Z350 u87 87)⟩,⟨Z1215,(R Z5226 u87 87),(R Z7831 u64 64),Z1215⟩,⟨Z2050,(R Z6650 u64 64),Z2050,Z2050⟩,⟨Z2856,(R Z7081 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z593,Z4488,Z7554,Z593⟩,⟨Z1400,Z5408,Z1400,Z1400⟩,⟨(R u107 Z2230 107),Z6793,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z7200,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨Z957,Z4775,Z7644,Z957⟩,⟨Z1656,Z5672,Z1656,Z1656⟩,⟨(R u49 Z2505 49),(R Z6906 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3525,(R (R Z7309 u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,(R (R Z7314 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z971,Z4784,Z7650,Z971⟩,⟨Z1666,Z5688,Z1666,Z1666⟩,⟨(R u113 Z2510 113),(R Z6915 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z175,Z3825,(R (R Z7384 u16 16) u80 80),Z175⟩,⟨(R Z1091 u87 87),(R Z4946 u106 106),(R Z7734 u30 30),(R Z1091 u87 87)⟩,⟨Z1888,(R Z6042 u70 70),Z1888,Z1888⟩,⟨(R u124 Z2669 124),(R Z6988 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z356,Z4220,Z7468,Z356⟩,⟨Z1221,Z5248,Z7837,Z1221⟩,⟨Z2055,(R Z6686 u64 64),Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R Z7094 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z611,(R Z4513 u93 93),(R Z7560 u64 64),Z611⟩,⟨(R Z1411 u123 123),(R Z5426 u87 87),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2242,Z6798,Z2242,Z2242⟩,⟨(R u127 (R (R Z3258 u111 111) u123 123) 127),Z7216,(R u127 (R (R Z3258 u111 111) u123 123) 127),(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7332 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z998,(R Z4822 u87 87),Z7674,Z998⟩,⟨Z1756,(R Z5727 u93 93),Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3879,Z7403,Z191⟩,⟨Z1123,Z4992,Z7757,Z1123⟩,⟨Z1959,(R (R Z6262 u16 16) u80 80),Z1959,Z1959⟩,⟨(R u113 Z2725 113),(R (R Z7006 u30 30) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z4276,Z7490,(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1251 u87 87),Z5278,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2078,(R Z6729 u70 70),Z2078,Z2078⟩,⟨Z2882,Z7131,Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),(R Z4540 u93 93),Z7581,(R u109 Z659 109)⟩,⟨(R u124 Z1448 124),(R Z5475 u106 106),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2305 45),Z6823,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3325,Z7238,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R (R Z7348 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1020,Z4864,Z7690,Z1020⟩,⟨(R u107 Z1828 107),Z5769,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z6948 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u14 14),Z4036,Z7424,(R Z269 u14 14)⟩,⟨Z1151,Z5017,(R Z7774 u30 30),Z1151⟩,⟨(R Z1992 u70 70),(R Z6346 u64 64),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2781 u126 126),(R Z7031 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u26 Z475 26),Z4332,Z7512,(R u26 Z475 26)⟩,⟨(R u26 Z1310 26),Z5318,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2097,Z6753,Z2097,Z2097⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7166 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨Z764,Z4604,(R Z7601 u30 30),Z764⟩,⟨Z1572,(R (R Z5534 u87 87) u93 93),Z1572,Z1572⟩,⟨Z2329,(R Z6849 u30 30),Z2329,Z2329⟩,⟨Z3392,Z7276,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z139,Z3760,(R (R (R Z7365 u16 16) u30 30) u80 80),Z139⟩,⟨Z1036,Z4925,(R Z7717 u64 64),Z1036⟩,⟨Z1869,Z5819,Z1869,Z1869⟩,⟨(R Z2649 u60 60),(R Z6967 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z325,Z4096,Z7447,Z325⟩,⟨Z1168,(R Z5194 u87 87),(R (R Z7796 u30 30) u64 64),Z1168⟩,⟨Z2032,(R Z6530 u64 64),Z2032,Z2032⟩,⟨(R u127 Z2830 127),(R (R Z7063 u16 16) u80 80),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4400 u87 87) u106 106),(R Z7531 u30 30),(R u107 Z558 107)⟩,⟨Z1382,(R Z5366 u93 93),Z1382,Z1382⟩,⟨(R u43 Z2212 43),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7185 u16 16) u80 80),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4737 u87 87),(R Z7632 u64 64),(R u26 Z894 26)⟩,⟨Z1625,(R (R Z5573 u87 87) u106 106),Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6886 u70 70),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3495,(R (R (R Z7298 u16 16) u30 30) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R Z985 u87 87),(R Z4793 u106 106),(R Z7655 u30 30),(R Z985 u87 87)⟩,⟨(R Z1675 u80 80),(R Z5708 u93 93),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2514 113),(R (R (R Z6919 u16 16) u70 70) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z179,Z3830,(R (R Z7388 u16 16) u80 80),Z179⟩,⟨Z1096,(R Z4955 u93 93),(R (R Z7740 u30 30) u64 64),Z1096⟩,⟨(R u109 Z1918 109),(R Z6086 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),(R (R Z6992 u30 30) u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z363,Z4234,Z7474,Z363⟩,⟨Z1238,(R Z5258 u93 93),(R Z7841 u64 64),Z1238⟩,⟨Z2059,(R Z6698 u64 64),Z2059,Z2059⟩,⟨Z2870,Z7102,Z2870,Z2870⟩⟩,⟨⟨Z615,(R Z4518 u93 93),(R Z7566 u64 64),Z615⟩,⟨(R u26 Z1415 26),Z5449,(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u43 Z2247 43),(R Z6805 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z7223,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7336 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z1002,Z4844,Z7678,Z1002⟩,⟨(R Z1778 u106 106),(R (R Z5739 u93 93) u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2530 49),(R Z6935 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3994 u87 87),Z7408,(R u1 Z195 1)⟩,⟨Z1130,Z4997,Z7761,Z1130⟩,⟨Z1963,(R (R Z6278 u16 16) u80 80),Z1963,Z1963⟩,⟨(R u62 Z2736 62),(R Z7016 u70 70),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u106 106),(R Z7500 u64 64),(R u1 Z414 1)⟩,⟨(R u26 Z1255 26),(R Z5286 u106 106),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨Z2886,(R Z7140 u30 30),Z2886,Z2886⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4560,Z7586,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u124 Z1458 124),(R Z5488 u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2312 45),Z6829,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3352,(R Z7247 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,(R (R (R Z7353 u16 16) u30 30) u80 80),(R u1 Z89 1)⟩,⟨Z1024,Z4872,Z7695,Z1024⟩,⟨Z1849,Z5779,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R Z6954 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4062,Z7430,(R Z273 u14 14)⟩,⟨Z1155,Z5024,(R Z7779 u30 30),Z1155⟩,⟨Z1996,(R Z6398 u64 64),Z1996,Z1996⟩,⟨(R Z2785 u126 126),(R (R Z7036 u64 64) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z512,Z4350,Z7517,Z512⟩,⟨(R u26 Z1317 26),Z5322,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2101,(R Z6763 u64 64),Z2101,Z2101⟩,⟨(R u124 Z3089 124),(R Z7172 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4632,Z7608,(R (R Z774 u80 80) u111 111)⟩,⟨Z1577,(R Z5543 u87 87),Z1577,Z1577⟩,⟨(R u45 Z2334 45),Z6858,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3432,Z7283,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3764,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z158⟩,⟨Z1040,Z4929,Z7721,Z1040⟩,⟨Z1875,(R Z5838 u106 106),Z1875,Z1875⟩,⟨(R Z2653 u60 60),(R Z6972 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z333,Z4104,Z7451,Z333⟩,⟨Z1206,Z5203,(R Z7817 u64 64),Z1206⟩,⟨Z2041,Z6554,Z2041,Z2041⟩,⟨Z2843,Z7068,Z2843,Z2843⟩⟩,⟨⟨Z579,(R Z4408 u87 87),(R (R Z7538 u30 30) u64 64),Z579⟩,⟨Z1388,Z5377,Z1388,Z1388⟩,⟨(R u43 Z2218 43),Z6783,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7191,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩,⟨⟨(R Z930 u90 90),Z4746,Z7637,(R Z930 u90 90)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5655 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z6896 u70 70),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,⟨Z3501,(R (R Z7302 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R (R Z7323 u16 16) u30 30) u80 80),(R u65 Z24 65)⟩,⟨Z990,(R Z4807 u106 106),Z7664,Z990⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5712 u93 93),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),(R (R (R (R Z6923 u16 16) u30 30) u70 70) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z183,Z3866,(R (R Z7392 u16 16) u80 80),Z183⟩,⟨Z1102,Z4961,Z7748,Z1102⟩,⟨(R u109 Z1931 109),Z6174,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R Z6997 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z372,Z4254,(R Z7478 u64 64),Z372⟩,⟨Z1243,(R Z5263 u93 93),Z7846,Z1243⟩,⟨Z2063,(R (R (R Z6715 u16 16) u70 70) u80 80),Z2063,Z2063⟩,⟨Z2874,Z7110,Z2874,Z2874⟩⟩,⟨⟨(R u45 Z633 45),(R Z4526 u93 93),Z7570,(R u45 Z633 45)⟩,⟨Z1421,Z5464,Z1421,Z1421⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6809 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u127 Z3299 127),Z7228,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3652,(R (R Z7340 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1006,(R (R Z4853 u93 93) u106 106),Z7682,Z1006⟩,⟨(R Z1782 u106 106),(R Z5755 u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2550 113),(R Z6939 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4008 u93 93),Z7413,(R u65 Z232 65)⟩,⟨Z1139,(R (R Z5006 u93 93) u106 106),(R Z7765 u64 64),Z1139⟩,⟨Z1972,Z6306,Z1972,Z1972⟩,⟨(R u62 Z2754 62),(R (R Z7021 u64 64) u70 70),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4314 u87 87),Z7504,(R u65 Z440 65)⟩,⟨Z1296,Z5294,Z1296,Z1296⟩,⟨Z2088,Z6738,Z2088,Z2088⟩,⟨Z2892,Z7155,Z2892,Z2892⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4568 u106 106),Z7591,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1483,Z5499,Z1483,Z1483⟩,⟨(R u109 Z2317 109),Z6836,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3372,Z7253,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3715,(R (R Z7357 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1028,Z4884,(R Z7703 u30 30),Z1028⟩,⟨Z1856,Z5792,Z1856,Z1856⟩,⟨(R u113 Z2605 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z310,Z4074,(R Z7435 u30 30),Z310⟩,⟨Z1160,Z5031,(R Z7784 u30 30),Z1160⟩,⟨Z2020,(R Z6458 u30 30),Z2020,Z2020⟩,⟨(R Z2809 u63 63),(R (R Z7053 u16 16) u80 80),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4376 u87 87),(R Z7522 u30 30),(R u107 Z542 107)⟩,⟨(R u26 Z1327 26),(R Z5332 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6768 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3094 124),(R (R Z7177 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4673 u106 106),(R Z7617 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1584,(R Z5547 u87 87),Z1584,Z1584⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6873 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3462,Z7288,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z162,Z3794,(R (R Z7374 u16 16) u80 80),Z162⟩,⟨Z1045,Z4933,Z7725,Z1045⟩,⟨Z1879,Z5962,Z1879,Z1879⟩,⟨Z2661,(R Z6978 u70 70),Z2661,Z2661⟩⟩,⟨⟨(R Z347 u87 87),Z4192,(R Z7456 u30 30),(R Z347 u87 87)⟩,⟨Z1210,(R Z5223 u87 87),(R Z7822 u64 64),Z1210⟩,⟨(R Z2047 u111 111),(R Z6626 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2850,Z7075,Z2850,Z2850⟩⟩,⟨⟨Z589,Z4476,Z7549,Z589⟩,⟨Z1394,(R Z5391 u106 106),Z1394,Z1394⟩,⟨(R u43 Z2225 43),Z6788,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u62 (R Z3181 u30 30) 62) u64 64),Z7196,(R (R u62 (R Z3181 u30 30) 62) u64 64),(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z934 u90 90),Z4772,Z7641,(R Z934 u90 90)⟩,⟨Z1652,Z5664,Z1652,Z1652⟩,⟨(R u49 Z2490 49),(R Z6902 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3519,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R (R Z7328 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z994,(R Z4816 u87 87),Z7668,Z994⟩,⟨Z1731,(R (R Z5719 u93 93) u106 106),Z1731,Z1731⟩,⟨Z2522,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3875,Z7399,Z187⟩,⟨Z1111,(R Z4972 u87 87),(R Z7753 u64 64),Z1111⟩,⟨Z1949,(R (R Z6246 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u113 Z2714 113),(R (R Z7002 u30 30) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z386,Z4266,(R Z7485 u64 64),Z386⟩,⟨Z1247,(R Z5271 u106 106),(R Z7851 u64 64),Z1247⟩,⟨Z2067,(R Z6721 u70 70),Z2067,Z2067⟩,⟨Z2878,Z7115,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4534 u93 93),(R Z7577 u64 64),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1430,Z5468,Z1430,Z1430⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6819,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3317,Z7234,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R (R Z7344 u16 16) u30 30) u80 80),(R u1 Z45 1)⟩,⟨Z1016,Z4860,(R Z7686 u64 64),Z1016⟩,⟨(R u107 Z1815 107),(R Z5762 u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6943 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4026 u106 106),Z7419,(R Z244 u70 70)⟩,⟨(R Z1146 u70 70),Z5013,(R Z7769 u30 30),(R Z1146 u70 70)⟩,⟨Z1983,Z6330,Z1983,Z1983⟩,⟨Z2772,(R Z7027 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z459,(R Z4328 u93 93),Z7508,Z459⟩,⟨(R Z1304 u90 90),(R Z5313 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2093,Z6745,Z2093,Z2093⟩,⟨(R u113 Z2937 113),Z7160,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4576,(R Z7596 u64 64),(R Z748 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5526 u87 87) u106 106),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3380,(R Z7257 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨Z1032,Z4894,Z7712,Z1032⟩,⟨Z1863,(R Z5802 u106 106),Z1863,Z1863⟩,⟨(R Z2626 u123 123),(R (R Z6962 u30 30) u70 70),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨Z320,Z4082,Z7440,Z320⟩,⟨Z1164,(R Z5042 u106 106),(R Z7788 u30 30),Z1164⟩,⟨Z2025,Z6494,Z2025,Z2025⟩,⟨(R u127 Z2815 127),(R (R Z7058 u16 16) u80 80),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4384 u87 87),Z7527,(R u107 Z551 107)⟩,⟨Z1362,Z5353,Z1362,Z1362⟩,⟨Z2176,(R (R Z6773 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u124 Z3098 124),(R (R Z7181 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4680 u106 106),Z7628,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 Z1605 127),(R (R Z5560 u87 87) u106 106),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6880 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3467,(R (R Z7294 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z167,Z3810,(R (R Z7379 u16 16) u80 80),Z167⟩,⟨Z1067,(R Z4941 u93 93),(R Z7729 u64 64),Z1067⟩,⟨Z1884,Z6010,Z1884,Z1884⟩,⟨(R u124 Z2665 124),(R Z6982 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4210 u93 93),(R (R Z7460 u30 30) u64 64),(R Z351 u87 87)⟩,⟨Z1217,(R (R Z5229 u87 87) u106 106),Z7833,Z1217⟩,⟨Z2051,Z6658,Z2051,Z2051⟩,⟨Z2859,Z7085,Z2859,Z2859⟩⟩,⟨⟨Z594,(R Z4490 u106 106),Z7555,Z594⟩,⟨Z1403,(R (R Z5420 u87 87) u93 93),Z1403,Z1403⟩,⟨(R u107 Z2232 107),Z6794,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 Z3239 127),(R Z7201 u64 64),(R u127 Z3239 127),(R u127 Z3239 127)⟩⟩,⟨⟨Z958,Z4777,Z7646,Z958⟩,⟨Z1658,(R Z5674 u106 106),Z1658,Z1658⟩,⟨(R u113 Z2506 113),(R Z6907 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,(R (R Z7310 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R (R Z7315 u16 16) u80 80),(R u1 Z8 1)⟩,⟨Z982,(R Z4785 u87 87),(R Z7651 u64 64),Z982⟩,⟨Z1669,(R Z5693 u106 106),Z1669,Z1669⟩,⟨(R u113 Z2511 113),(R (R Z6916 u64 64) u70 70),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z176,Z3826,(R (R Z7385 u16 16) u80 80),Z176⟩,⟨(R Z1093 u93 93),Z4947,(R Z7735 u30 30),(R Z1093 u93 93)⟩,⟨Z1889,(R (R Z6066 u30 30) u70 70),Z1889,Z1889⟩,⟨Z2670,(R Z6989 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z357,Z4228,Z7471,Z357⟩,⟨Z1222,Z5249,Z7838,Z1222⟩,⟨Z2056,Z6690,Z2056,Z2056⟩,⟨Z2867,Z7097,Z2867,Z2867⟩⟩,⟨⟨(R Z612 u80 80),(R Z4514 u93 93),(R Z7563 u64 64),(R Z612 u80 80)⟩,⟨(R Z1412 u123 123),(R Z5427 u87 87),(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u43 Z2243 43),Z6801,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u127 (R (R Z3260 u111 111) u123 123) 127),Z7217,(R u127 (R (R Z3260 u111 111) u123 123) 127),(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R Z7333 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z999,(R Z4838 u93 93),Z7675,Z999⟩,⟨Z1769,(R Z5733 u93 93),Z1769,Z1769⟩,⟨(R u49 Z2527 49),(R Z6932 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3881,Z7405,Z192⟩,⟨Z1125,Z4994,(R Z7758 u64 64),Z1125⟩,⟨Z1960,(R (R Z6266 u16 16) u80 80),Z1960,Z1960⟩,⟨(R u113 Z2726 113),(R (R (R Z7008 u30 30) u64 64) u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z402 u70 70),Z4280,Z7491,(R Z402 u70 70)⟩,⟨(R Z1252 u87 87),(R Z5279 u106 106),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2079,(R (R Z6730 u64 64) u70 70),Z2079,Z2079⟩,⟨Z2883,Z7133,Z2883,Z2883⟩⟩,⟨⟨(R u78 Z703 78),Z4554,Z7582,(R u78 Z703 78)⟩,⟨(R u124 Z1449 124),Z5476,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2309 45),Z6824,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3328,Z7242,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R Z7349 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1021,Z4868,Z7691,Z1021⟩,⟨Z1833,Z5770,Z1833,Z1833⟩,⟨Z2574,(R Z6949 u70 70),Z2574,Z2574⟩⟩,⟨⟨Z270,Z4054,(R Z7425 u30 30),Z270⟩,⟨Z1152,Z5021,(R (R Z7775 u30 30) u64 64),Z1152⟩,⟨(R Z1993 u70 70),Z6358,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2782 u126 126),(R Z7032 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),Z4340,(R Z7513 u30 30),(R u78 Z486 78)⟩,⟨(R u26 Z1311 26),Z5319,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2098,Z6754,Z2098,Z2098⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),Z7167,(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨Z767,Z4608,(R Z7602 u30 30),Z767⟩,⟨Z1573,(R (R (R Z5536 u87 87) u93 93) u106 106),Z1573,Z1573⟩,⟨(R u45 Z2330 45),(R Z6850 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3395,(R Z7277 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R (R Z7366 u16 16) u30 30) u80 80),Z141⟩,⟨Z1037,(R Z4926 u93 93),Z7718,Z1037⟩,⟨Z1870,(R Z5823 u106 106),Z1870,Z1870⟩,⟨(R Z2650 u60 60),(R Z6969 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z328,(R Z4098 u106 106),Z7448,Z328⟩,⟨Z1201,(R Z5197 u93 93),(R Z7811 u64 64),Z1201⟩,⟨Z2034,(R Z6534 u30 30),Z2034,Z2034⟩,⟨(R Z2836 u87 87),(R (R Z7064 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z559,(R Z4402 u87 87),(R Z7532 u30 30),Z559⟩,⟨Z1383,(R (R Z5367 u93 93) u106 106),Z1383,Z1383⟩,⟨(R u43 Z2213 43),Z6779,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R Z7186 u16 16) u80 80),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨Z906,(R Z4740 u93 93),Z7633,Z906⟩,⟨Z1630,(R Z5577 u87 87),Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6887 u70 70),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3496,(R (R Z7299 u16 16) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R (R Z7320 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z986,Z4794,(R Z7656 u30 30),Z986⟩,⟨(R Z1676 u80 80),(R Z5709 u93 93),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2515 113),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z3831,(R (R Z7389 u16 16) u80 80),Z180⟩,⟨Z1098,Z4956,Z7742,Z1098⟩,⟨(R u109 Z1924 109),(R (R Z6098 u64 64) u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,(R Z6994 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z365,Z4236,Z7475,Z365⟩,⟨Z1239,(R Z5259 u93 93),(R Z7842 u64 64),Z1239⟩,⟨Z2060,(R Z6706 u64 64),Z2060,Z2060⟩,⟨Z2871,Z7104,Z2871,Z2871⟩⟩,⟨⟨(R Z616 u80 80),(R Z4520 u93 93),Z7567,(R Z616 u80 80)⟩,⟨(R u26 Z1416 26),(R Z5454 u93 93),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2249 43),Z6806,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z7225,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R (R Z7337 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z1003,(R Z4849 u93 93),Z7679,Z1003⟩,⟨(R Z1779 u106 106),(R Z5743 u93 93),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2531 49),(R Z6936 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3996 u87 87),(R Z7410 u64 64),(R u1 Z200 1)⟩,⟨Z1132,(R Z5002 u93 93),(R Z7762 u64 64),Z1132⟩,⟨Z1964,(R (R Z6282 u16 16) u80 80),Z1964,Z1964⟩,⟨(R u62 Z2748 62),(R Z7017 u70 70),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z429,Z4294,Z7501,Z429⟩,⟨(R u26 Z1257 26),Z5287,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2084,Z6735,Z2084,Z2084⟩,⟨Z2887,(R Z7142 u30 30),Z2887,Z2887⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4562,(R Z7587 u64 64),(R (R u78 Z720 78) u80 80)⟩,⟨(R u124 Z1459 124),Z5489,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2314 109),Z6832,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z7248 u30 30),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R (R Z7354 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1025,Z4876,(R Z7696 u64 64),Z1025⟩,⟨Z1850,Z5789,Z1850,Z1850⟩,⟨(R u49 Z2588 49),(R Z6955 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4064,Z7432,Z300⟩,⟨Z1156,Z5025,(R (R Z7781 u30 30) u64 64),Z1156⟩,⟨Z2006,(R Z6399 u64 64),Z2006,Z2006⟩,⟨(R Z2786 u126 126),Z7043,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4352,Z7519,(R u43 Z519 43)⟩,⟨(R u26 Z1321 26),Z5323,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6764 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3090 124),(R (R Z7173 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4636,(R Z7611 u64 64),(R (R Z775 u80 80) u111 111)⟩,⟨Z1578,(R Z5544 u87 87),Z1578,Z1578⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6862 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3433,Z7284,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3765,(R (R Z7371 u16 16) u80 80),Z159⟩,⟨Z1041,Z4930,(R Z7722 u64 64),Z1041⟩,⟨Z1876,Z5843,Z1876,Z1876⟩,⟨(R Z2654 u60 60),(R (R Z6973 u30 30) u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z335,Z4106,(R Z7452 u64 64),Z335⟩,⟨Z1207,Z5212,Z7819,Z1207⟩,⟨(R Z2043 u111 111),Z6558,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2844,Z7070,Z2844,Z2844⟩⟩,⟨⟨(R Z586 u16 16),(R Z4470 u93 93),Z7541,(R Z586 u16 16)⟩,⟨Z1389,Z5378,Z1389,Z1389⟩,⟨(R u43 Z2222 43),(R Z6784 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7192,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩,⟨⟨(R Z931 u90 90),Z4747,Z7638,(R Z931 u90 90)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5657 u93 93) u106 106),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z6898 u70 70),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3505,(R (R Z7303 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7324 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z991,Z4808,Z7665,Z991⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5713 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z184,Z3868,(R (R Z7393 u16 16) u80 80),Z184⟩,⟨Z1105,(R Z4967 u87 87),Z7749,Z1105⟩,⟨(R u109 Z1936 109),(R (R Z6234 u16 16) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2708 113),(R Z6999 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4256,Z7480,(R Z377 u16 16)⟩,⟨Z1244,(R Z5264 u93 93),(R Z7847 u64 64),Z1244⟩,⟨Z2064,(R Z6716 u70 70),Z2064,Z2064⟩,⟨Z2875,Z7111,Z2875,Z2875⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4530 u93 93) u106 106),Z7571,(R u45 Z634 45)⟩,⟨(R u26 Z1424 26),Z5465,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2275 107),Z6810,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z3307 124),Z7231,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R (R Z7341 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1007,(R Z4854 u93 93),Z7683,Z1007⟩,⟨Z1784,Z5756,Z1784,Z1784⟩,⟨(R u113 Z2551 113),(R Z6940 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4010,(R Z7414 u30 30),(R u65 Z233 65)⟩,⟨(R Z1142 u70 70),(R Z5007 u93 93),Z7766,(R Z1142 u70 70)⟩,⟨Z1975,Z6310,Z1975,Z1975⟩,⟨Z2757,(R Z7022 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z446 65),(R Z4316 u87 87),Z7505,(R u65 Z446 65)⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5298 u106 106),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2090,(R Z6739 u30 30),Z2090,Z2090⟩,⟨Z2893,(R Z7157 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z724,Z4570,Z7592,Z724⟩,⟨Z1484,(R (R Z5521 u87 87) u93 93),Z1484,Z1484⟩,⟨(R u109 Z2322 109),Z6837,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3373,Z7254,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R (R Z7358 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1029,Z4885,(R (R Z7704 u30 30) u64 64),Z1029⟩,⟨Z1859,(R Z5796 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2613 113),(R Z6959 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z315,Z4076,Z7437,Z315⟩,⟨Z1161,Z5032,(R Z7785 u30 30),Z1161⟩,⟨Z2021,Z6474,Z2021,Z2021⟩,⟨Z2810,(R (R Z7054 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4378 u87 87) u93 93),Z7524,(R u107 Z545 107)⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5335 u87 87),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6769 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3095 124),(R (R Z7178 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4674 u106 106),(R Z7622 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,(R Z5551 u87 87),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6875,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3463,(R Z7289 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3795,(R (R Z7375 u16 16) u80 80),Z164⟩,⟨Z1046,Z4937,(R Z7726 u64 64),Z1046⟩,⟨Z1880,(R (R Z5966 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u124 Z2662 124),(R Z6979 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z348,(R Z4200 u87 87),(R Z7457 u30 30),Z348⟩,⟨Z1211,(R (R Z5224 u87 87) u93 93),(R Z7826 u64 64),Z1211⟩,⟨(R Z2048 u111 111),Z6630,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2852,Z7077,Z2852,Z2852⟩⟩,⟨⟨(R Z590 u16 16),Z4480,(R Z7551 u64 64),(R Z590 u16 16)⟩,⟨Z1397,(R Z5397 u106 106),Z1397,Z1397⟩,⟨(R u107 Z2226 107),Z6790,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R u62 (R Z3182 u30 30) 62) u64 64),Z7198,(R (R u62 (R Z3182 u30 30) 62) u64 64),(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩⟩,⟨⟨Z936,(R Z4773 u93 93),(R Z7642 u64 64),Z936⟩,⟨Z1653,(R Z5666 u106 106),Z1653,Z1653⟩,⟨(R u49 Z2491 49),(R Z6904 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,(R (R Z7307 u16 16) u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7329 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z995,(R Z4817 u87 87),Z7669,Z995⟩,⟨Z1742,(R Z5720 u93 93),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3876,Z7400,Z188⟩,⟨Z1114,(R (R Z4973 u87 87) u106 106),Z7754,Z1114⟩,⟨Z1953,(R (R Z6250 u16 16) u80 80),Z1953,Z1953⟩,⟨(R u113 Z2718 113),(R (R Z7003 u30 30) u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z389,Z4268,Z7486,Z389⟩,⟨(R Z1248 u87 87),Z5272,(R Z7852 u64 64),(R Z1248 u87 87)⟩,⟨Z2068,(R (R Z6722 u30 30) u70 70),Z2068,Z2068⟩,⟨Z2879,Z7118,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4535 u93 93),Z7578,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1445,Z5469,Z1445,Z1445⟩,⟨(R u45 Z2299 45),(R Z6820 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,Z7235,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R (R Z7345 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1017,Z4861,(R Z7687 u64 64),Z1017⟩,⟨(R u107 Z1818 107),Z5763,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6944 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z251,(R Z4028 u106 106),Z7421,Z251⟩,⟨(R Z1147 u70 70),Z5014,(R Z7770 u30 30),(R Z1147 u70 70)⟩,⟨Z1986,Z6333,Z1986,Z1986⟩,⟨Z2773,(R Z7028 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z463,Z4329,Z7509,Z463⟩,⟨(R (R Z1305 u90 90) u93 93),Z5315,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2094,Z6746,Z2094,Z2094⟩,⟨(R Z2942 u123 123),(R Z7162 u64 64),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z749 u16 16),Z4590,(R Z7598 u30 30),(R Z749 u16 16)⟩,⟨(R Z1490 u30 30),(R Z5527 u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2326 109),Z6844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3382,(R Z7263 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R (R (R Z7362 u16 16) u30 30) u80 80),(R u65 Z127 65)⟩,⟨Z1033,Z4921,Z7713,Z1033⟩,⟨Z1864,(R Z5803 u106 106),Z1864,Z1864⟩,⟨Z2628,(R Z6963 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z321,Z4084,Z7442,Z321⟩,⟨Z1165,(R Z5043 u106 106),(R (R Z7790 u30 30) u64 64),Z1165⟩,⟨Z2026,Z6510,Z2026,Z2026⟩,⟨(R u127 Z2818 127),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4388 u87 87),Z7528,(R u107 Z554 107)⟩,⟨Z1366,Z5358,Z1366,Z1366⟩,⟨Z2177,(R (R Z6774 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z7182 u16 16) u80 80),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4694,(R Z7629 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u127 Z1608 127),(R Z5561 u87 87),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2435,(R Z6882 u64 64),Z2435,Z2435⟩,⟨Z3488,(R (R Z7295 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z172,Z3813,(R (R Z7381 u16 16) u80 80),Z172⟩,⟨Z1078,Z4942,(R Z7731 u64 64),Z1078⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨Z2666,(R Z6985 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R Z352 u87 87),(R Z4212 u93 93),Z7463,(R Z352 u87 87)⟩,⟨Z1218,(R Z5230 u87 87),Z7834,Z1218⟩,⟨Z2052,Z6674,Z2052,Z2052⟩,⟨(R Z2861 u64 64),(R Z7086 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z599,(R Z4492 u106 106),(R Z7556 u64 64),Z599⟩,⟨(R Z1408 u123 123),(R Z5421 u87 87),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u107 Z2234 107),Z6795,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u127 Z3241 127),Z7205,(R u127 Z3241 127),(R u127 Z3241 127)⟩⟩,⟨⟨Z959,(R Z4778 u106 106),Z7647,Z959⟩,⟨Z1660,Z5675,Z1660,Z1660⟩,⟨(R u113 Z2507 113),(R Z6910 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,(R (R (R Z7311 u16 16) u30 30) u80 80),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7316 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z983 u87 87),(R Z4788 u93 93),(R Z7653 u30 30),(R Z983 u87 87)⟩,⟨(R Z1672 u80 80),(R Z5694 u106 106),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2512 113),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z177,Z3827,(R (R Z7386 u16 16) u80 80),Z177⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4952 u87 87),(R Z7737 u30 30),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1890,(R Z6078 u70 70),Z1890,Z1890⟩,⟨(R u124 Z2671 124),(R Z6990 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z359,(R Z4230 u106 106),Z7472,Z359⟩,⟨Z1223,(R Z5252 u106 106),(R Z7839 u64 64),Z1223⟩,⟨Z2057,Z6694,Z2057,Z2057⟩,⟨Z2868,(R Z7098 u30 30),Z2868,Z2868⟩⟩,⟨⟨(R Z613 u80 80),(R Z4515 u93 93),Z7564,(R Z613 u80 80)⟩,⟨Z1413,Z5444,Z1413,Z1413⟩,⟨(R u43 Z2244 43),Z6802,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u127 (R (R Z3262 u111 111) u123 123) 127),Z7220,(R u127 (R (R Z3262 u111 111) u123 123) 127),(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R (R Z7334 u16 16) u30 30) u80 80),Z35⟩,⟨Z1000,Z4839,Z7676,Z1000⟩,⟨Z1770,(R Z5734 u93 93),Z1770,Z1770⟩,⟨(R u49 Z2528 49),(R Z6933 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3976,Z7406,Z193⟩,⟨Z1126,Z4995,Z7759,Z1126⟩,⟨Z1961,(R (R Z6270 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2731,(R Z7012 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z4284,Z7496,(R (R Z403 u70 70) u80 80)⟩,⟨Z1253,Z5280,Z1253,Z1253⟩,⟨Z2081,(R (R Z6732 u16 16) u80 80),Z2081,Z2081⟩,⟨Z2884,Z7134,Z2884,Z2884⟩⟩,⟨⟨(R u78 Z716 78),Z4556,Z7583,(R u78 Z716 78)⟩,⟨Z1456,Z5481,Z1456,Z1456⟩,⟨(R u45 Z2310 45),Z6825,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3337,Z7244,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3688,(R (R Z7351 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1022,Z4869,Z7692,Z1022⟩,⟨Z1837,(R Z5774 u106 106),Z1837,Z1837⟩,⟨Z2575,(R (R Z6950 u30 30) u70 70),Z2575,Z2575⟩⟩,⟨⟨(R Z271 u14 14),Z4056,Z7428,(R Z271 u14 14)⟩,⟨Z1153,Z5022,(R Z7776 u30 30),Z1153⟩,⟨(R Z1994 u70 70),Z6382,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2783,(R (R Z7033 u64 64) u70 70),Z2783,Z2783⟩⟩,⟨⟨(R u78 Z496 78),(R Z4346 u106 106),Z7514,(R u78 Z496 78)⟩,⟨(R u26 Z1315 26),Z5320,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2099,Z6760,Z2099,Z2099⟩,⟨(R u43 Z3015 43),(R Z7169 u64 64),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4626 u106 106),(R (R Z7604 u30 30) u64 64),(R (R Z772 u80 80) u111 111)⟩,⟨Z1574,(R (R Z5537 u87 87) u93 93),Z1574,Z1574⟩,⟨(R u45 Z2331 45),(R Z6851 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3399,Z7279,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z151,Z3762,(R (R (R Z7367 u16 16) u30 30) u80 80),Z151⟩,⟨Z1038,Z4927,Z7719,Z1038⟩,⟨Z1873,(R Z5824 u106 106),Z1873,Z1873⟩,⟨Z2651,(R (R Z6970 u64 64) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z330,(R Z4100 u106 106),Z7449,Z330⟩,⟨Z1204,Z5198,(R Z7814 u64 64),Z1204⟩,⟨Z2035,Z6546,Z2035,Z2035⟩,⟨Z2840,(R (R Z7065 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z565,(R Z4404 u87 87),(R Z7533 u30 30),Z565⟩,⟨Z1385,(R Z5368 u93 93),Z1385,Z1385⟩,⟨(R u43 Z2214 43),Z6781,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3105,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z921,Z4743,Z7635,Z921⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5653 u93 93),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6890 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3498,(R (R Z7300 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R Z7321 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z988 u87 87),Z4795,(R Z7657 u30 30),(R Z988 u87 87)⟩,⟨(R Z1677 u80 80),(R Z5710 u93 93),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2516 113),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3854,(R (R Z7390 u16 16) u80 80),Z181⟩,⟨Z1099,Z4957,Z7743,Z1099⟩,⟨(R u109 Z1925 109),(R Z6166 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z6995 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,Z4238,Z7476,Z366⟩,⟨Z1240,(R Z5260 u93 93),Z7843,Z1240⟩,⟨Z2061,(R Z6710 u64 64),Z2061,Z2061⟩,⟨Z2872,(R Z7106 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R Z617 u80 80),(R Z4522 u93 93),Z7568,(R Z617 u80 80)⟩,⟨Z1418,(R (R Z5458 u93 93) u106 106),Z1418,Z1418⟩,⟨(R u43 Z2251 43),Z6807,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7226 u64 64),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R (R Z7338 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z1004,(R Z4850 u93 93),Z7680,Z1004⟩,⟨Z1780,Z5753,Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R (R Z6937 u30 30) u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4002,Z7411,(R u1 Z206 1)⟩,⟨Z1134,(R Z5003 u93 93),Z7763,Z1134⟩,⟨Z1968,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1968,Z1968⟩,⟨(R u62 Z2749 62),(R Z7019 u70 70),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4296,Z7502,(R u65 Z434 65)⟩,⟨(R u26 Z1258 26),(R Z5292 u106 106),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2085,Z6736,Z2085,Z2085⟩,⟨Z2888,Z7147,Z2888,Z2888⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4564,(R Z7588 u30 30),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R Z1460 u90 90),(R Z5494 u106 106),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 Z2315 109),Z6834,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z7250,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3712,(R (R Z7355 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1026,Z4878,(R Z7697 u30 30),Z1026⟩,⟨Z1852,(R Z5790 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2602 113),(R Z6956 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,(R Z4066 u87 87),(R Z7433 u64 64),Z308⟩,⟨Z1158,Z5029,(R Z7782 u30 30),Z1158⟩,⟨Z2017,Z6450,Z2017,Z2017⟩,⟨Z2787,Z7049,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z522 43),Z4356,Z7520,(R u43 Z522 43)⟩,⟨(R u26 Z1322 26),(R (R Z5329 u87 87) u93 93),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6766 u16 16) u80 80),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z3091 124),(R (R Z7175 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z776 u111 111),(R Z4652 u106 106),Z7613,(R Z776 u111 111)⟩,⟨Z1580,(R (R Z5545 u87 87) u106 106),Z1580,Z1580⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6868 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3434,(R Z7286 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3773,(R (R Z7372 u16 16) u80 80),Z160⟩,⟨Z1042,(R Z4931 u106 106),Z7723,Z1042⟩,⟨Z1877,(R Z5853 u106 106),Z1877,Z1877⟩,⟨(R u124 Z2659 124),(R Z6975 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z341,Z4108,(R Z7453 u30 30),Z341⟩,⟨Z1208,(R Z5216 u106 106),Z7820,Z1208⟩,⟨(R Z2044 u111 111),Z6562,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2846,Z7072,Z2846,Z2846⟩⟩,⟨⟨(R Z587 u16 16),(R Z4472 u93 93),(R Z7545 u64 64),(R Z587 u16 16)⟩,⟨Z1391,Z5382,Z1391,Z1391⟩,⟨(R u43 Z2223 43),Z6785,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7193 u30 30),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z932,Z4768,Z7639,Z932⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5658 u93 93),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z6900 u64 64) u70 70),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,⟨Z3506,(R (R Z7304 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R (R Z7325 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z992,(R Z4814 u87 87),(R Z7666 u64 64),Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5717 u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2520 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z185,Z3873,(R (R (R Z7394 u16 16) u64 64) u80 80),Z185⟩,⟨Z1107,(R (R Z4968 u87 87) u93 93),Z7750,Z1107⟩,⟨Z1939,(R (R Z6238 u16 16) u80 80),Z1939,Z1939⟩,⟨(R u113 Z2712 113),(R (R Z7000 u64 64) u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4258 u87 87),(R Z7482 u64 64),(R Z378 u16 16)⟩,⟨Z1245,Z5269,(R Z7848 u64 64),Z1245⟩,⟨Z2065,(R Z6719 u70 70),Z2065,Z2065⟩,⟨Z2876,Z7113,Z2876,Z2876⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4532 u93 93) u106 106),Z7574,(R u45 Z637 45)⟩,⟨(R u26 Z1425 26),Z5466,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6817 u64 64),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3308 124),Z7232,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,(R (R (R Z7342 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z1008,(R Z4855 u93 93),(R Z7684 u64 64),Z1008⟩,⟨(R u43 Z1789 43),Z5757,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),(R Z6941 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4012,Z7415,(R u65 Z237 65)⟩,⟨(R Z1144 u70 70),(R Z5008 u93 93),(R Z7767 u64 64),(R Z1144 u70 70)⟩,⟨Z1980,(R Z6314 u30 30),Z1980,Z1980⟩,⟨Z2764,(R Z7025 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z449 65),Z4322,Z7506,(R u65 Z449 65)⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5299 u106 106),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2091,Z6740,Z2091,Z2091⟩,⟨(R u113 Z2924 113),Z7158,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4572,Z7593,(R Z746 u16 16)⟩,⟨(R Z1487 u30 30),(R Z5522 u87 87),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2323 109),(R Z6838 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,Z7255,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R (R Z7359 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1030,(R Z4889 u106 106),Z7706,Z1030⟩,⟨Z1861,Z5797,Z1861,Z1861⟩,⟨(R u113 Z2614 113),(R Z6960 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,(R Z4078 u93 93),Z7438,Z317⟩,⟨Z1162,Z5037,(R (R Z7786 u30 30) u64 64),Z1162⟩,⟨Z2022,Z6478,Z2022,Z2022⟩,⟨(R Z2811 u63 63),(R (R Z7056 u16 16) u80 80),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4380 u87 87) u93 93),Z7525,(R u107 Z547 107)⟩,⟨Z1360,(R Z5336 u87 87),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3096 124),(R (R (R Z7179 u16 16) u30 30) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4675 u106 106),Z7625,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,(R Z5554 u87 87),Z1589,Z1589⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6876,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3464,(R Z7292 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z165,Z3799,(R (R (R Z7376 u16 16) u64 64) u80 80),Z165⟩,⟨Z1063,(R Z4938 u87 87),Z7727,Z1063⟩,⟨Z1881,Z5970,Z1881,Z1881⟩,⟨(R u124 Z2663 124),(R Z6980 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z349 u87 87),Z4206,(R Z7458 u30 30),(R Z349 u87 87)⟩,⟨Z1213,(R Z5225 u87 87),(R Z7829 u64 64),Z1213⟩,⟨Z2049,Z6638,Z2049,Z2049⟩,⟨Z2853,Z7079,Z2853,Z2853⟩⟩,⟨⟨(R Z591 u16 16),Z4486,Z7552,(R Z591 u16 16)⟩,⟨Z1398,(R Z5404 u106 106),Z1398,Z1398⟩,⟨(R u107 Z2228 107),(R Z6792 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 (R Z3183 u30 30) 62),Z7199,(R u62 (R Z3183 u30 30) 62),(R u62 (R Z3183 u30 30) 62)⟩⟩,⟨⟨Z941,Z4774,(R Z7643 u30 30),Z941⟩,⟨Z1655,Z5667,Z1655,Z1655⟩,⟨(R u49 Z2495 49),(R Z6905 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3524,(R (R Z7308 u16 16) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7330 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z996,(R (R Z4820 u87 87) u106 106),(R Z7672 u64 64),Z996⟩,⟨Z1754,(R Z5721 u93 93),Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3877,Z7401,Z189⟩,⟨(R Z1121 u30 30),(R Z4974 u87 87),Z7755,(R Z1121 u30 30)⟩,⟨Z1955,(R (R Z6254 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R (R Z7004 u30 30) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z398,(R Z4272 u93 93),(R Z7487 u64 64),Z398⟩,⟨(R Z1249 u87 87),Z5273,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2069,(R Z6724 u70 70),Z2069,Z2069⟩,⟨Z2880,Z7123,Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4536 u93 93),(R Z7579 u30 30),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u124 Z1446 124),Z5473,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2300 45),Z6821,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3321,Z7236,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R (R Z7346 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1018,(R Z4862 u106 106),(R Z7688 u30 30),Z1018⟩,⟨(R u107 Z1819 107),Z5764,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z6945 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z4032,(R Z7422 u64 64),Z263⟩,⟨Z1149,(R Z5015 u106 106),(R Z7771 u30 30),Z1149⟩,⟨Z1990,Z6334,Z1990,Z1990⟩,⟨Z2776,(R Z7029 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R u26 Z469 26),Z4330,Z7510,(R u26 Z469 26)⟩,⟨(R Z1306 u93 93),(R Z5316 u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2095,Z6751,Z2095,Z2095⟩,⟨Z2946,Z7163,Z2946,Z2946⟩⟩,⟨⟨Z750,Z4592,(R Z7599 u30 30),Z750⟩,⟨(R u78 Z1559 78),(R (R Z5532 u87 87) u93 93),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2327 109),Z6846,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3388,Z7266,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R (R (R Z7363 u16 16) u30 30) u80 80),(R u65 Z128 65)⟩,⟨Z1034,Z4922,Z7714,Z1034⟩,⟨Z1866,Z5807,Z1866,Z1866⟩,⟨Z2641,(R Z6964 u70 70),Z2641,Z2641⟩⟩,⟨⟨Z323,Z4088,(R Z7443 u64 64),Z323⟩,⟨Z1166,Z5047,(R Z7791 u30 30),Z1166⟩,⟨Z2028,Z6514,Z2028,Z2028⟩,⟨(R u127 Z2821 127),(R (R Z7060 u16 16) u80 80),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4392 u87 87),Z7529,(R u107 Z556 107)⟩,⟨Z1371,(R Z5363 u93 93),Z1371,Z1371⟩,⟨Z2178,(R (R Z6775 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 (R Z3100 u123 123) 124),(R (R Z7183 u16 16) u80 80),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4696,Z7630,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 Z1617 127),(R Z5567 u87 87),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R Z2456 u64 64),(R Z6883 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3489,(R (R Z7296 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z173,Z3816,(R (R (R Z7382 u16 16) u64 64) u80 80),Z173⟩,⟨(R (R Z1089 u87 87) u93 93),Z4944,(R Z7732 u64 64),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1886,(R Z6026 u64 64),Z1886,Z1886⟩,⟨Z2667,(R Z6986 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z353,Z4214,Z7464,Z353⟩,⟨Z1219,(R Z5231 u87 87),Z7835,Z1219⟩,⟨Z2053,Z6678,Z2053,Z2053⟩,⟨(R Z2864 u64 64),Z7089,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z605,Z4494,Z7558,Z605⟩,⟨(R Z1409 u123 123),(R Z5423 u87 87),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u107 Z2239 107),Z6796,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 Z3246 127),(R Z7214 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z960,Z4779,Z7648,Z960⟩,⟨Z1662,(R Z5681 u106 106),Z1662,Z1662⟩,⟨(R u113 Z2508 113),(R Z6912 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3546,(R (R Z7312 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35023 ok35023)
