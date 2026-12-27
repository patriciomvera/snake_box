import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s39695 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 1044926383753330726) (lf 57349)) (node (lf 10478164980977407000588) (lf 123158389325864) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819325087) (lf 900822184887795740) (lf 12819325087) (lf 12819325087)) (node (lf 680011) (lf 130852622024787) (lf 680011) (lf 680011))) (node (node (lf 79791760605869320014209028) (lf 3195179) (lf 8707655926492527198244) (lf 79791760605869320014209028)) (node (lf 2751782949) (lf 954876383787122766) (lf 2751782949) (lf 2751782949)) (node (lf 44535120437257) (lf 810742494416699432) (lf 44535120437257) (lf 44535120437257)) (node (lf 942147) (lf 1099000917779185732) (lf 942147) (lf 942147))) (node (node (lf 113809185431687) (lf 3440993) (lf 8707800048277673082928) (lf 113809185431687)) (node (lf 16040583345) (lf 7379562399781945344016) (lf 16040583345) (lf 16040583345)) (node (lf 8707800064226900869260) (lf 7822347323339725979692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638233288) (lf 9002677717688710758412) (lf 15638233288) (lf 15638233288))) (node (node (lf 29139004497941) (lf 878300893584719896) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154597) (lf 7084387477402337886232) (lf 16443154597) (lf 16443154597)) (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 7852433461) (lf 1153049057485979662) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1204363) (lf 3178765) (lf 936845490254381104) (lf 1204363)) (node (lf 106113677910169) (lf 864790088998453300) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953460897) (lf 1008918473160097820) (lf 12953460897) (lf 12953460897)) (node (lf 1728667) (lf 1004417077119418404) (lf 1728667) (lf 1728667))) (node (node (lf 5033287691) (lf 3359035) (lf 1153035864822644772) (lf 5033287691)) (node (lf 7046766601) (lf 7526956208386795044880) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 1144013269854748712) (lf 128106595131529) (lf 128106595131529)) (node (lf 1597603) (lf 6493920521460625080328) (lf 1597603) (lf 1597603))) (node (node (lf 26939175854089) (lf 3408241) (lf 9003074055346641010738) (lf 26939175854089)) (node (lf 1071961176731336846) (lf 83565568294936) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8191291231262545068174) (lf 9371810779537410097204) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 7010501415318493364236) (lf 1941613) (lf 1941613))) (node (node (lf 954862087250813074) (lf 98966985670684) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 434201) (lf 9371846792941266337816) (lf 434201) (lf 434201)) (node (lf 9002984002601856041108) (lf 1004417075240370184) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023655) (lf 6567779561946705330196) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630814725) (lf 3391763) (lf 936856485370658884) (lf 4630814725)) (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 6862963501421172195358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810645) (lf 950363986388828202) (lf 1810645) (lf 1810645))) (node (node (lf 42333143965709) (lf 3293509) (lf 9002803834970951778346) (lf 42333143965709)) (node (lf 59926672416811) (lf 711647908646338576) (lf 59926672416811) (lf 59926672416811)) (node (lf 15772262603) (lf 954873077803057192) (lf 15772262603) (lf 15772262603)) (node (lf 16443613413) (lf 7674593206973476683784) (lf 16443613413) (lf 16443613413))) (node (node (lf 88520417992841) (lf 3219847) (lf 1153055658179723332) (lf 88520417992841)) (node (lf 105564995944592) (lf 7379409281792660979736) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 8265006138411358617658) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 8707655913298387664908) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237127) (lf 810734797835231262) (lf 1237127) (lf 1237127)) (node (lf 12550824091) (lf 918821190502694940) (lf 12550824091) (lf 12550824091)) (node (lf 1777815) (lf 140751649472524) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 7010564470111323176980) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9597689991) (lf 3440927) (lf 140753461575790) (lf 9597689991)) (node (lf 125906229436549) (lf 1008911876090232867) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 7600896314765679738910) (lf 1630279) (lf 1630279)) (node (lf 141302345474209) (lf 1004410480854859824) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 918813498284261508) (lf 3539279) (lf 1153051258388316202) (lf 918813498284261508)) (node (lf 97318390243469) (lf 7527046280379342618640) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9371756731943835041836) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 8560226073697495678984) (lf 16040911047) (lf 16040911047))) (node (node (lf 6493974569610265067656) (lf 878304191582781456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3557187605) (lf 6641602569237720039448) (lf 3557187605) (lf 3557187605)) (node (lf 123709085556937) (lf 8265042170506912530496) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726385) (lf 1153035863212032012) (lf 7315726385) (lf 7315726385))) (node (node (lf 972865490711134344) (lf 98960543219752) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244511) (lf 837764092583575580) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510288969) (lf 1004399483859370004) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 1153052356423565332) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 90119) (lf 3252619) (lf 140748629737510) (lf 90119)) (node (lf 10551960965571011592206) (lf 878300894926897196) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200551866527) (lf 1144016568389681180) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 17181179987) (lf 614427) (lf 614427))) (node (node (lf 84122371432581) (lf 3326251) (lf 7231925407792333471780) (lf 84122371432581)) (node (lf 2751782921) (lf 1144030864524427348) (lf 2751782921) (lf 2751782921)) (node (lf 99135164195684672269221896) (lf 918828887084204072) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990885) (lf 1099008065611399276) (lf 1990885) (lf 1990885))) (node (node (lf 10671480971) (lf 3539297) (lf 8707908134668730171440) (lf 10671480971)) (node (lf 16040419495) (lf 8265006115321614434320) (lf 16040419495) (lf 16040419495)) (node (lf 1695823) (lf 7084387492795500675124) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 765699906978791436) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801187861) (lf 864774695835664408) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259559) (lf 7822257240352062128152) (lf 12819259559) (lf 12819259559)) (node (lf 102762974726248130400632900) (lf 8265096220299510841420) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 765699907515662356) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1597587) (lf 3326221) (lf 1098975076840013872) (lf 1597587)) (node (lf 123708011454623) (lf 927840490224205876) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231053472) (lf 1008922871206674460) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9224371956932425629850) (lf 1062972118612672548) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 13624254603) (lf 3350935) (lf 9003083054849314373668) (lf 13624254603)) (node (lf 10994736881380184383522) (lf 9371630615761105649680) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 7969930299079227113608) (lf 927843783054671912) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258181) (lf 765699906710355976) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398541) (lf 3506545) (lf 8560226103384309628990) (lf 44533509398541)) (node (lf 3288703017) (lf 864774695634042904) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 7822338320538517733428) (lf 1712209) (lf 1712209)) (node (lf 13429720636300764741676) (lf 1153011673955860492) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 2080579607) (lf 107215269134364) (lf 2080579607) (lf 2080579607)) (node (lf 335897) (lf 7822347312344609701912) (lf 335897) (lf 335897)) (node (lf 729111) (lf 950340894631034892) (lf 729111) (lf 729111)) (node (lf 1693418338862825560) (lf 1153011674492731412) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 13221568645) (lf 3293461) (lf 140750643003460) (lf 13221568645)) (node (lf 1400995) (lf 1144016570873266234) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 9371720695450234617886) (lf 125907840344261) (lf 125907840344261)) (node (lf 1040479) (lf 1004417077522071594) (lf 1040479) (lf 1040479))) (node (node (lf 80999653353768227677749252) (lf 3424585) (lf 9002812842170206535722) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8264852992934283558928) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 1144026463994478632) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 7010555456314998652936) (lf 16443547813) (lf 16443547813))) (node (node (lf 114909770817679) (lf 3408255) (lf 1153051260938453072) (lf 114909770817679)) (node (lf 11289920815357093109794) (lf 8264852997332330070040) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 5436448785) (lf 8265042167208377647162) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452495) (lf 8707664920497642422284) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 864780749256523806) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 1144001175226662940) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827015) (lf 950352989393338382) (lf 1827015) (lf 1827015)) (node (lf 2105595) (lf 1153019371074240532) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 8560036937906308562980) (lf 11208351879)) (node (lf 1026919682161262724) (lf 1144019866924613667) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912860231) (lf 7527136360068471586846) (lf 6912860231) (lf 6912860231)) (node (lf 9445746397716005191888) (lf 1098994319367241776) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 918828891648401540) (lf 3424597) (lf 8707664940288851722288) (lf 918828891648401540)) (node (lf 15906218149) (lf 7084360451406527102992) (lf 15906218149) (lf 15906218149)) (node (lf 112713566560397) (lf 8264979109117012951084) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 1153035862943596552) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7674638256168252850312) (lf 918841536031588368) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 7527046284777389129752) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322191048) (lf 8265060184905422045248) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1657385143260282928) (lf 1153052355886694412) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 3959660571) (lf 102259078152232) (lf 3959660571) (lf 3959660571)) (node (lf 1432179870104240158) (lf 954857684640038940) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 5973286937) (lf 116009483894820) (lf 5973286937) (lf 5973286937)) (node (lf 115457101795695841518534718) (lf 792723705108496420) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 936842191719497770) (lf 1106053)) (node (lf 88521357615247) (lf 954870334929666092) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325151) (lf 954868679756480540) (lf 17114325151) (lf 17114325151)) (node (lf 1810643) (lf 1004396186398179364) (lf 1810643) (lf 1810643))) (node (node (lf 7379382255801213173892) (lf 3162419) (lf 8781451909986754379812) (lf 7379382255801213173892)) (node (lf 26940786647049) (lf 684626310076760080) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614661) (lf 1144008871808172072) (lf 114912455614661) (lf 114912455614661)) (node (lf 1990887) (lf 140753864646772) (lf 1990887) (lf 1990887))) (node (node (lf 113810124955783) (lf 3309923) (lf 8781713125362212110384) (lf 113810124955783)) (node (lf 12819161231) (lf 9371846788543219826704) (lf 12819161231) (lf 12819161231)) (node (lf 100948774286038799349235726) (lf 7822257255745224917044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 1044923083876270092) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235091) (lf 927848735823216664) (lf 117108257235091) (lf 117108257235091)) (node (lf 135251876954262) (lf 7527136356769936703512) (lf 135251876954262) (lf 135251876954262)) (node (lf 119311307415701) (lf 9371954912317672259668) (lf 119311307415701) (lf 119311307415701)) (node (lf 1103514964915290292) (lf 936836693356052500) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 1062947379332612146) (lf 1409359877)) (node (lf 123708011454609) (lf 1008905283517022260) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630403) (lf 837756396002148382) (lf 1630403) (lf 1630403)) (node (lf 6510321693) (lf 140751649669156) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476885643) (lf 3473729) (lf 1153018272770555942) (lf 11476885643)) (node (lf 11611234443) (lf 810727101253779472) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 900825483422728232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315693605) (lf 1098966279136378888) (lf 7315693605) (lf 7315693605))) (node (node (lf 82209907429028706310520840) (lf 3342709) (lf 9003074061943710777406) (lf 82209907429028706310520840)) (node (lf 35737416572945) (lf 954846689523630104) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 9371873829932193398836) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 7231889365801174908940) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893331) (lf 113262784528412) (lf 10268893331) (lf 10268893331)) (node (lf 11584834533905444192282) (lf 9371900836136794882072) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 974919) (lf 950352989259120652) (lf 974919) (lf 974919)) (node (lf 8255332411) (lf 8707628896098669903892) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 11074183301) (lf 3375389) (lf 1062977066146562152) (lf 11074183301)) (node (lf 24741763391493) (lf 900825483422752832) (lf 24741763391493) (lf 24741763391493)) (node (lf 125908377247941) (lf 7527082316872943042590) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089183) (lf 1071979318270083114) (lf 2089183) (lf 2089183))) (node (node (lf 81000834017453136196747268) (lf 3391821) (lf 9002866885365735079978) (lf 81000834017453136196747268)) (node (lf 11879686315) (lf 837748699420753936) (lf 11879686315) (lf 11879686315)) (node (lf 44535388872717) (lf 1008922871206674472) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944167) (lf 1153018270757289992) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697043081) (lf 3539327) (lf 1153051262549065832) (lf 114908697043081)) (node (lf 12148170899) (lf 837753097467265048) (lf 12148170899) (lf 12148170899)) (node (lf 6510223377) (lf 7822347331036307374138) (lf 6510223377) (lf 6510223377)) (node (lf 1144045712696983758) (lf 9002866868873060663308) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88520954912905) (lf 954870333990141982) (lf 88520954912905) (lf 88520954912905)) (node (lf 1532085) (lf 105557411561500) (lf 1532085) (lf 1532085)) (node (lf 1630359) (lf 1044957718626762766) (lf 1630359) (lf 1630359)) (node (lf 2105589) (lf 8560226080294565445652) (lf 2105589) (lf 2105589)))) (node (node (node (lf 40133852274697) (lf 3309861) (lf 7010528450110397169700) (lf 40133852274697)) (node (lf 1324114368224616482) (lf 918844288233209928) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15503843527) (lf 9371810767442782191646) (lf 15503843527) (lf 15503843527)) (node (lf 9445746397715736690848) (lf 1062972119552196658) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 43432789794827) (lf 3424599) (lf 7674701315354766327856) (lf 43432789794827)) (node (lf 11879669927) (lf 7822230214356251344912) (lf 11879669927) (lf 11879669927)) (node (lf 121510062301325) (lf 7600923344060025405484) (lf 121510062301325) (lf 121510062301325)) (node (lf 860201) (lf 720657313635139596) (lf 860201) (lf 860201))) (node (node (lf 10134659219) (lf 1144021517400522768) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 9371720692151699734552) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 9371873836529263165504) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 111830139851395719213236274) (lf 1044923084010487822) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12550660251) (lf 109962102112296) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117051) (lf 864790088797028380) (lf 140200686117051) (lf 140200686117051)) (node (lf 14564368537) (lf 122606956314666) (lf 14564368537) (lf 14564368537)) (node (lf 9445881518900173848766) (lf 936838893184614436) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 140748898172970) (lf 1597573)) (node (lf 8191210140627843104910) (lf 837768491234181172) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575601) (lf 954873077803057180) (lf 12953575601) (lf 12953575601)) (node (lf 1827019) (lf 1004400584444756004) (lf 1827019) (lf 1827019))) (node (node (lf 900803498022609028) (lf 3309875) (lf 1153025969217847332) (lf 900803498022609028)) (node (lf 57727112224777) (lf 6641512492847125954576) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 918833285130780712) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925315) (lf 7674476113383164837896) (lf 1925315) (lf 1925315))) (node (node (lf 1187857) (lf 3309933) (lf 1153055656837546032) (lf 1187857)) (node (lf 855780697633505422) (lf 8265069165716397735952) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967751) (lf 7527136372163099492404) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 140748226920460) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136316053) (lf 1143997876692082712) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362510361) (lf 9371810764144247308312) (lf 4362510361) (lf 4362510361)) (node (lf 134704470204565) (lf 950352988990685192) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1098966279941685268) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 1044939577892864062) (lf 2483134469)) (node (lf 1008911880453079184) (lf 864793393975787578) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042054213) (lf 954849988058611742) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101305045) (lf 140752454991910) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559947) (lf 3178821) (lf 6567833617236861780010) (lf 15944059559947)) (node (lf 8633913990596238000266) (lf 918813493921284112) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5167996939) (lf 1008911876090232872) (lf 5167996939) (lf 5167996939)) (node (lf 15906709733) (lf 7674584199774221926408) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 3424633) (lf 8560226106682844512324) (lf 79724190736521)) (node (lf 11215908654132547092496) (lf 6346391613663047041048) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510223439) (lf 7379562422871689527354) (lf 6510223439) (lf 6510223439)) (node (lf 1067481769849749676) (lf 6567833600744187363340) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546515) (lf 123158389325852) (lf 10671546515) (lf 10671546515)) (node (lf 11585104749883086422042) (lf 810734797835190300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777875) (lf 1004407179904008204) (lf 1777875) (lf 1777875)) (node (lf 2056379) (lf 7010555462912068419604) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1105927) (lf 3490077) (lf 1071986464424575084) (lf 1105927)) (node (lf 88255274414894044227608610) (lf 927847087293972544) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7822338331541218279556) (lf 9371756724247253647390) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12986944728738600517712) (lf 1004400585250062384) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112709673787525) (lf 3359055) (lf 1153035865225297962) (lf 112709673787525)) (node (lf 11611234445) (lf 1008885487810969616) (lf 11611234445) (lf 11611234445)) (node (lf 100344237589254090412032012) (lf 7084360466799689891884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040927463) (lf 8707718961494147710984) (lf 16040927463) (lf 16040927463))) (node (node (lf 97317584773257) (lf 107212047712272) (lf 1153055660864077932) (lf 97317584773257)) (node (lf 16308920467) (lf 927825091356852248) (lf 16308920467) (lf 16308920467)) (node (lf 114912858316945) (lf 9371954898024021098554) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449944145) (lf 8707745985290935238668) (lf 7449944145) (lf 7449944145))) (node (node (lf 720660063086346376) (lf 94568939094056) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581229) (lf 116553870016540) (lf 1581229) (lf 1581229)) (node (lf 6510288981) (lf 950349691261059092) (lf 6510288981) (lf 6510288981)) (node (lf 2007261) (lf 9003056024455457079316) (lf 2007261) (lf 2007261)))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 6567833613938326896676) (lf 79791760533807327459983364)) (node (lf 1368199) (lf 954875282128011340) (lf 1368199) (lf 1368199)) (node (lf 1646665) (lf 7822347315643144585246) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 1004417078864248894) (lf 827459) (lf 827459))) (node (node (lf 87420906365067) (lf 3539291) (lf 1153025970023153712) (lf 87420906365067)) (node (lf 12819243175) (lf 7527109330774125920272) (lf 12819243175) (lf 12819243175)) (node (lf 130305886822541) (lf 7822320301741961707564) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638249700) (lf 6567707499954620760076) (lf 15638249700) (lf 15638249700))) (node (node (lf 12013756563) (lf 774702701744513048) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 7600869289869380583448) (lf 99517816152213) (lf 99517816152213)) (node (lf 679955) (lf 7600977402648716738632) (lf 679955) (lf 679955)) (node (lf 9224480056519836713138) (lf 6567779558648170446862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1279038238836817932) (lf 113262784528424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575583) (lf 954862082686615580) (lf 12953575583) (lf 12953575583)) (node (lf 1008925627771322520) (lf 127557510103144) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304358772929) (lf 1098968479770247204) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 1062940782262845478) (lf 90117)) (node (lf 1279072873654419468) (lf 139646432772131) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 17114325179) (lf 918836583665713180) (lf 17114325179) (lf 17114325179)) (node (lf 1007699) (lf 130852622024799) (lf 1007699) (lf 1007699))) (node (node (lf 84122371432583) (lf 3244331) (lf 9002803831672416895012) (lf 84122371432583)) (node (lf 22542605918217) (lf 1008919579315667022) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 837764092583575592) (lf 57729259970569) (lf 57729259970569)) (node (lf 106994141370981130044981282) (lf 140752455237700) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10671497359) (lf 3473761) (lf 8781587024572645507120) (lf 10671497359)) (node (lf 16040468623) (lf 7527136352371890192400) (lf 16040468623) (lf 16040468623)) (node (lf 8707854109071898132620) (lf 8265096202707324796972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1153002877862707212) (lf 7449976939) (lf 7449976939))) (node (node (lf 46731190542357) (lf 878304192119652376) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154581) (lf 7379535382582227583000) (lf 16443154581) (lf 16443154581)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 13724904574675183108148) (lf 1153051256509267982) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335435) (lf 3195149) (lf 1044931881311469616) (lf 1335435)) (node (lf 123705863954585) (lf 878307492533633076) (lf 123705863954585) (lf 123705863954585)) (node (lf 17248559281) (lf 1144026463994478620) (lf 17248559281) (lf 17248559281)) (node (lf 2056395) (lf 1044951123033391140) (lf 2056395) (lf 2056395))) (node (node (lf 9597722763) (lf 3391803) (lf 1153049058962374692) (lf 9597722763)) (node (lf 1400875) (lf 7600743184681767469072) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 864793387331960872) (lf 128107132035209) (lf 128107132035209)) (node (lf 8929278100447367282850) (lf 7674512142180183867400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361898505) (lf 3441009) (lf 1153051258925187122) (lf 44531361898505)) (node (lf 1071961176328683662) (lf 774702701744455704) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125297806) (lf 7600959377255090946100) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742797) (lf 7674584201973245181964) (lf 7315742797) (lf 7315742797))) (node (node (lf 954862087049461892) (lf 107214463729692) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362412057) (lf 7600977376260437671960) (lf 4362412057) (lf 4362412057)) (node (lf 9003002017000365523092) (lf 1044951121154342920) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974965) (lf 7010501419716539875348) (lf 974965) (lf 974965)))) (node (node (node (lf 9463472261) (lf 3178773) (lf 1044942876427747396) (lf 9463472261)) (node (lf 417827) (lf 954865386523361338) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 7084324430306089467934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810637) (lf 1004407181917274154) (lf 1810637) (lf 1810637))) (node (node (lf 42334217707533) (lf 3342661) (lf 1153018273038991402) (lf 42334217707533)) (node (lf 24741897609229) (lf 6641539514444890226704) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1008916274136809512) (lf 13758980235) (lf 13758980235)) (node (lf 15906676933) (lf 6494019600652427411464) (lf 15906676933) (lf 15906676933))) (node (node (lf 97316511015049) (lf 3416479) (lf 8707908152260916215888) (lf 97316511015049)) (node (lf 1466419) (lf 7526983234382605828120) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 9371810782835944980538) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203773485263) (lf 9002803818478277361676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1253401) (lf 810734798842003486) (lf 1253401) (lf 1253401)) (node (lf 16845856947) (lf 927828389891653660) (lf 16845856947) (lf 16845856947)) (node (lf 1728711) (lf 140752454778892) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 7674647256766074994708) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10134560903) (lf 3473695) (lf 140753864228980) (lf 10134560903)) (node (lf 810742502000967812) (lf 1008911880586788928) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5302198343) (lf 7822257243650597011486) (lf 5302198343) (lf 5302198343)) (node (lf 141302345441489) (lf 1004417077924724784) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7527046280383705464964) (lf 3342673) (lf 1153055656434892842) (lf 7527046280383705464964)) (node (lf 11879686285) (lf 7822194185559232315408) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323595) (lf 7084387488397454164012) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 8707800026287440527368) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674566190327676371080) (lf 864780748316999696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171315) (lf 6862963498122637312024) (lf 7852171315) (lf 7852171315)) (node (lf 114912724066449) (lf 9371846814931498893376) (lf 114912724066449) (lf 114912724066449)) (node (lf 7315529777) (lf 1153049057351761932) (lf 7315529777) (lf 7315529777))) (node (node (lf 972865490711117960) (lf 107214463729704) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823350956091) (lf 864785690750451740) (lf 69823350956091) (lf 69823350956091)) (node (lf 794713) (lf 1062965520469164052) (lf 794713) (lf 794713)) (node (lf 14093884496544902398014) (lf 1153055654958497812) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 155655) (lf 3285391) (lf 792727003643379754) (lf 155655)) (node (lf 10551960982613777399830) (lf 878304193461829676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 900825483422728220) (lf 1564831) (lf 1564831)) (node (lf 1007643) (lf 17181696160) (lf 1007643) (lf 1007643))) (node (node (lf 110511187370117) (lf 3178801) (lf 7674647265562168016932) (lf 110511187370117)) (node (lf 7046766631) (lf 1144030866671910996) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527523827993837576) (lf 927836086473162792) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1876163) (lf 1099008066416705644) (lf 1876163) (lf 1876163))) (node (node (lf 113810124955787) (lf 3195235) (lf 8781695110963702595632) (lf 113810124955787)) (node (lf 12819193999) (lf 9371810759746200797200) (lf 12819193999) (lf 12819193999)) (node (lf 44535523139599) (lf 7379535397975390371892) (lf 44535523139599) (lf 44535523139599)) (node (lf 7181262891) (lf 792721504743063564) (lf 7181262891) (lf 7181262891))) (node (node (lf 83418980840614172431630340) (lf 878307490654584856) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465551376534) (lf 8264979098121896673304) (lf 104465551376534) (lf 104465551376534)) (node (lf 102762089264516544363790356) (lf 9371900864724097204300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 792721505279934484) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 140749300826160) (lf 7158066364012550996100)) (node (lf 106113677861009) (lf 927848737702264884) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 1144030862041055260) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 1071979317867429924) (lf 1810525) (lf 1810525))) (node (node (lf 10403045515) (lf 3375425) (lf 1153055656032239652) (lf 10403045515)) (node (lf 10994736873683535806474) (lf 711647907975233552) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560226109437932765320) (lf 954865381221548072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047258149) (lf 792721504474628104) (lf 7047258149) (lf 7047258149))) (node (node (lf 44533509398537) (lf 3391859) (lf 8781587032269226901566) (lf 44533509398537)) (node (lf 35737416605713) (lf 900803493189877784) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 9371864822732938641460) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 6494019602851450667020) (lf 15906726093) (lf 15906726093))) (node (node (lf 1677910023) (lf 109964249595932) (lf 1677910023) (lf 1677910023)) (node (lf 1405158271601672216) (lf 8265069170114444247064) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 680007) (lf 122606285062156) (lf 680007) (lf 680007)) (node (lf 2056315) (lf 6494019607249497178132) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 1044949473497514064) (lf 10000375941)) (node (lf 1466531) (lf 1144021520219095098) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 6862999530218191224862) (lf 112713432342661) (lf 112713432342661)) (node (lf 778271) (lf 1044951123436044330) (lf 778271) (lf 778271))) (node (node (lf 81000833945388945089052676) (lf 3457353) (lf 1153019372550635562) (lf 81000833945388945089052676)) (node (lf 59926672416805) (lf 9371657637358869921808) (lf 59926672416805) (lf 59926672416805)) (node (lf 8634004080183119200394) (lf 954876376337989672) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15369543845) (lf 7231916385199915925512) (lf 15369543845) (lf 15369543845))) (node (node (lf 114910844559503) (lf 3441023) (lf 1153052360450097232) (lf 114910844559503)) (node (lf 11289920812058490978322) (lf 9371657641756916432920) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510223433) (lf 9371846811632964010042) (lf 6510223433) (lf 6510223433)) (node (lf 17114718439) (lf 9002812825677532119052) (lf 17114718439) (lf 17114718439))) (node (node (lf 88520954929301) (lf 878307491057238046) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953542837) (lf 94560953106460) (lf 12953542837) (lf 12953542837)) (node (lf 2023647) (lf 1004396184921784334) (lf 2023647) (lf 2023647)) (node (lf 2056437) (lf 8707718968091217477652) (lf 2056437) (lf 2056437)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 1153012775078117412) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 7600923336363444011038) (lf 13893181639) (lf 13893181639)) (node (lf 8302034753247350751392) (lf 1099000916437008432) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1171471) (lf 3473749) (lf 9002812845468741419056) (lf 1171471)) (node (lf 130303739076749) (lf 7379508356586416799760) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 9371783753541599313964) (lf 130305886871693) (lf 130305886871693)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 1008895936393117712) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 7600833261072361553944) (lf 3557072917) (lf 3557072917)) (node (lf 941365585509941392) (lf 9371864829330008408128) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1657385142991847472) (lf 1153055654421626892) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3959676955) (lf 107214866432040) (lf 3959676955) (lf 3959676955)) (node (lf 1432213955031851038) (lf 1008900880973791260) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 729113) (lf 122606553661476) (lf 729113) (lf 729113)) (node (lf 9445881521099734106334) (lf 801730904363253796) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1044928582776586282) (lf 1138821)) (node (lf 105014166282395) (lf 1144021519279570988) (lf 105014166282395) (lf 105014166282395)) (node (lf 1581121) (lf 1008911876090232860) (lf 1581121) (lf 1581121)) (node (lf 1810635) (lf 950356289404665892) (lf 1810635) (lf 1810635))) (node (node (lf 900799099506311300) (lf 3195187) (lf 9002812838871671652388) (lf 900799099506311300)) (node (lf 57727649128485) (lf 5829855753602429288464) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 837768490630152232) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 140753864745076) (lf 1892547) (lf 1892547))) (node (node (lf 13892706439) (lf 3342691) (lf 9003074054247129382960) (lf 13892706439)) (node (lf 16040583335) (lf 7600977371862391160848) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929465358) (lf 8264979113515059462196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1062937482385784844) (lf 15906726059) (lf 15906726059))) (node (node (lf 117110136283283) (lf 954870333587488792) (lf 117110136283283) (lf 117110136283283)) (node (lf 135252682260630) (lf 7600923333064909127704) (lf 135252682260630) (lf 135252682260630)) (node (lf 134705007206597) (lf 122606285029384) (lf 134705007206597) (lf 134705007206597)) (node (lf 974963) (lf 1044923084413141012) (lf 974963) (lf 974963)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 1098976176351641650) (lf 2483101701)) (node (lf 864779649745617040) (lf 1008913530995081268) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663171) (lf 864777994169024542) (lf 1663171) (lf 1663171)) (node (lf 6241820749) (lf 140752454975524) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624500363) (lf 3506497) (lf 9002812839971183280166) (lf 13624500363)) (node (lf 15772000427) (lf 837748699420655632) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 918839882200645672) (lf 1663051) (lf 1663051)) (node (lf 7852564549) (lf 140748226887688) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605750796) (lf 3252619) (lf 1153051259730493502) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 1008889885857382424) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 8265096207105371308084) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 8707628891700623392780) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671562903) (lf 116559171977244) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 9371954879332323426328) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 581655) (lf 1004396184787566604) (lf 581655) (lf 581655)) (node (lf 2089211) (lf 9002776801278559600660) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 1071984265401319528) (lf 13221666949)) (node (lf 55528357437477) (lf 900827140743299136) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289221) (lf 7600869293167915466782) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826975) (lf 1098994318964588586) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017453136398098436) (lf 3457357) (lf 1153025969620500522) (lf 81000834017453136398098436)) (node (lf 11611234469) (lf 864770297587630096) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162573) (lf 1144030862041055272) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047274535) (lf 7674647250169005228040) (lf 7047274535) (lf 7047274535))) (node (node (lf 97317584773261) (lf 878285499884830736) (lf 1153052362060709992) (lf 97317584773261)) (node (lf 16308936883) (lf 864774695634141208) (lf 16308936883) (lf 16308936883)) (node (lf 101553310987325458780586000) (lf 9371873833230728282170) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449976937) (lf 1153025967607234572) (lf 7449976937) (lf 7449976937))) (node (node (lf 119307817394325) (lf 1008913529518686238) (lf 119307817394325) (lf 119307817394325)) (node (lf 1532077) (lf 109955994943516) (lf 1532077) (lf 1532077)) (node (lf 2023575) (lf 1062972117136277518) (lf 2023575) (lf 2023575)) (node (lf 2105581) (lf 8781587009179482718228) (lf 2105581) (lf 2105581)))) (node (node (node (lf 40134926016521) (lf 3326245) (lf 8707628904894762926116) (lf 40134926016521)) (node (lf 10847144904496058220550) (lf 954873085252239432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 7822320294045380313118) (lf 13893165191) (lf 13893165191)) (node (lf 843877) (lf 1098994319501459506) (lf 843877) (lf 843877))) (node (node (lf 43432789794823) (lf 3359067) (lf 8560145030894435418160) (lf 43432789794823)) (node (lf 12819243179) (lf 8264952072126085890064) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323533) (lf 7822284272944942678060) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047028777) (lf 6051198665889813790732) (lf 7047028777) (lf 7047028777))) (node (node (lf 10403094675) (lf 107212584484888) (lf 10403094675) (lf 10403094675)) (node (lf 12148170917) (lf 6862999526919656341528) (lf 12148170917) (lf 12148170917)) (node (lf 696403) (lf 8265096213702441074752) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 1071944681774759950) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627475) (lf 109964249595944) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 900818886352863260) (lf 1581247) (lf 1581247)) (node (lf 15101272265) (lf 116010289201200) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 1044925284241702948) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 801737501433020464) (lf 1138823)) (node (lf 8191210140627843072142) (lf 878304193998700596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 1144024264971190300) (lf 12953575585) (lf 12953575585)) (node (lf 2056415) (lf 950363985986175012) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3211577) (lf 1153029267752779812) (lf 1006739467)) (node (lf 3288670217) (lf 6862873421732043227152) (lf 3288670217) (lf 3288670217)) (node (lf 128107132035269) (lf 927840484519739432) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925283) (lf 8707493781512778776584) (lf 1925283) (lf 1925283))) (node (node (lf 9346855575561) (lf 3342701) (lf 8707718984583891894322) (lf 9346855575561)) (node (lf 1071961176731369638) (lf 9371900831738748370960) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 131405666967695) (lf 7600923348458071916596) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846250155) (lf 6272631652368769122316) (lf 16846250155) (lf 16846250155))) (node (node (lf 117110136283269) (lf 1144021517937393688) (lf 117110136283269) (lf 117110136283269)) (node (lf 532533) (lf 7527172385566955733016) (lf 532533) (lf 532533)) (node (lf 9003002018649834406084) (lf 1004399483054063624) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023667) (lf 140748226986004) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 1071961175657136190) (lf 4630618117)) (node (lf 1008911880453030032) (lf 878307492936286266) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 46734143692805) (lf 1008893184392364062) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101305037) (lf 950356289807319082) (lf 15101305037) (lf 15101305037))) (node (node (lf 24740957888523) (lf 3195205) (lf 7010555475006696325162) (lf 24740957888523)) (node (lf 1417261) (lf 927820693310242832) (lf 1417261) (lf 1417261)) (node (lf 7181295691) (lf 1144019866924613672) (lf 7181295691) (lf 7181295691)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992845) (lf 3449251) (lf 1153035866970128452) (lf 88520417992845)) (node (lf 12953460909) (lf 6641539518842936737816) (lf 12953460909) (lf 12953460909)) (node (lf 53331750412305) (lf 7527136375461634375738) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 7010555458514021908492) (lf 1957999) (lf 1957999))) (node (node (lf 1237139) (lf 139648916504604) (lf 1237139) (lf 1237139)) (node (lf 12819325107) (lf 837756396002066460) (lf 12819325107) (lf 12819325107)) (node (lf 1827033) (lf 1071933684510777356) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 8707655917696434176020) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1006706695) (lf 3522845) (lf 1099008062188847212) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 927848738507571264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 7084387480700872769566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457348696) (lf 950363986791481392) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 112711552868493) (lf 3440975) (lf 9003056036550084984874) (lf 112711552868493)) (node (lf 15906218155) (lf 1143993478645350416) (lf 15906218155) (lf 15906218155)) (node (lf 100344827885064449117683724) (lf 7527082324569524437036) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577798375) (lf 1153025967338799112) (lf 16577798375) (lf 16577798375))) (node (node (lf 114909770817673) (lf 810737552788455440) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061900174174208146) (lf 954846689523728408) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085573321) (lf 7527172407557188288576) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449944113) (lf 1153029266142167052) (lf 7449944113) (lf 7449944113))) (node (node (lf 7969714099905612644488) (lf 94562496643112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482925) (lf 123151745089564) (lf 1482925) (lf 1482925)) (node (lf 5973385289) (lf 1004392886789505044) (lf 5973385289) (lf 5973385289)) (node (lf 1941725) (lf 1153049057888632852) (lf 1941725) (lf 1941725)))) (node (node (node (lf 79791760605864921497911300) (lf 3260711) (lf 7010555471708161441828) (lf 79791760605864921497911300)) (node (lf 1892519) (lf 954875284275494988) (lf 1892519) (lf 1892519)) (node (lf 44535120453701) (lf 9371873817837565493278) (lf 44535120453701) (lf 44535120453701)) (node (lf 876647) (lf 1062972120357503038) (lf 876647) (lf 876647))) (node (node (lf 9731956875) (lf 3318163) (lf 8707746005082144538672) (lf 9731956875)) (node (lf 11879637135) (lf 7600896307069098344464) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629901) (lf 8265042159511796252716) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108541542600) (lf 7010429357724455305228) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7748434236364146507923) (lf 774702703288090648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322573477) (lf 7822230218754297856024) (lf 134702322573477) (lf 134702322573477)) (node (lf 1745107) (lf 7822338331533634011208) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 1153011674090078222) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 116561319460904) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 1008905279020367900) (lf 17114341567) (lf 17114341567)) (node (lf 761931) (lf 127558315409512) (lf 761931) (lf 761931)) (node (lf 17248821441) (lf 140748495519780) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 1071947981517602854) (lf 155653)) (node (lf 1302559) (lf 139646432993320) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 927843783054671900) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 130856850292846) (lf 679963) (lf 679963))) (node (node (lf 110510650499207) (lf 3260715) (lf 1153018272636338212) (lf 110510650499207)) (node (lf 57727112241189) (lf 1008922875703066708) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 864785690750451752) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892581) (lf 1071984262045827155) (lf 1892581) (lf 1892581))) (node (node (lf 113810124972175) (lf 3490145) (lf 9002947953457562779696) (lf 113810124972175)) (node (lf 12819194023) (lf 7600923328666862616592) (lf 12819194023) (lf 12819194023)) (node (lf 8707854107422429315212) (lf 9371900847131911159852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 738678309214519308) (lf 7315742763) (lf 7315742763))) (node (node (lf 46732801155093) (lf 864774695634100248) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322458773) (lf 7527109335172172431384) (lf 134702322458773) (lf 134702322458773)) (node (lf 51132995510293) (lf 7822347340931912024140) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662549) (lf 1153052356020912142) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1597579) (lf 3244301) (lf 1062946279820984368) (lf 1597579)) (node (lf 106113677910161) (lf 918833290969448500) (lf 106113677910161) (lf 106113677910161)) (node (lf 17248559265) (lf 954876376337989660) (lf 17248559265) (lf 17248559265)) (node (lf 1663131) (lf 1044957720103157796) (lf 1663131) (lf 1663131))) (node (node (lf 10403029131) (lf 3506491) (lf 9003074047650059616292) (lf 10403029131)) (node (lf 32438613270539) (lf 7822104113566684741648) (lf 32438613270539) (lf 32438613270539)) (node (lf 128107668906121) (lf 900822184887795752) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876069) (lf 1153002877594271752) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3457393) (lf 9003083062545895768114) (lf 26939175837705)) (node (lf 1450033) (lf 810731499300290584) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 7822320306140008218676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742765) (lf 8707601870102859120652) (lf 7315742765) (lf 7315742765))) (node (node (lf 954862087250813060) (lf 107214866432028) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 532521) (lf 7822338305145354944536) (lf 532521) (lf 532521)) (node (lf 729159) (lf 140752454746120) (lf 729159) (lf 729159)) (node (lf 974953) (lf 8707601874500905631764) (lf 974953) (lf 974953)))) (node (node (node (lf 10000343173) (lf 3227925) (lf 1062957274937262148) (lf 10000343173)) (node (lf 1351843) (lf 954870335869190202) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 7822194193255813709854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 794719) (lf 950367284923760682) (lf 794719) (lf 794719))) (node (node (lf 24740957888517) (lf 3375433) (lf 7010564482205951082538) (lf 24740957888517)) (node (lf 59926403964965) (lf 6862900443329807499280) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 1144024264971190312) (lf 15772278987) (lf 15772278987)) (node (lf 15906676901) (lf 7674611221371986198536) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059465) (lf 3359103) (lf 8781695128555888640080) (lf 114908697059465)) (node (lf 32439150206995) (lf 7600770210677578252312) (lf 32439150206995) (lf 32439150206995)) (node (lf 6510223437) (lf 7600959380553625829434) (lf 6510223437) (lf 6510223437)) (node (lf 17114718443) (lf 1153018271025725452) (lf 17114718443) (lf 17114718443))) (node (node (lf 1677910025) (lf 878300893987373086) (lf 1677910025) (lf 1677910025)) (node (lf 12550758555) (lf 954849988058529820) (lf 12550758555) (lf 12550758555)) (node (lf 2023635) (lf 122606285078542) (lf 2023635) (lf 2023635)) (node (lf 17249034485) (lf 8707664924895688933396) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 11208302727) (lf 3490079) (lf 6494001601647080685604) (lf 11208302727)) (node (lf 1026919682631049378) (lf 1008911876090257472) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6912811079) (lf 9371783745845017919518) (lf 6912811079) (lf 6912811079)) (node (lf 141302345441441) (lf 1044957720908464176) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 918828891648401546) (lf 3375445) (lf 7010564485504485965872) (lf 918828891648401546)) (node (lf 15906250925) (lf 9371720687753653223440) (lf 15906250925) (lf 15906250925)) (node (lf 114912724082829) (lf 7527109346167288709164) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 8781587002582412951560) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674638247921714299016) (lf 878307490117713936) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 7084324427007554584600) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 7600977398250670227520) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657385143260479568) (lf 9003074034455920082956) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1269787) (lf 102258474024995) (lf 1269787) (lf 1269787)) (node (lf 69823350956063) (lf 918828887084204060) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510288921) (lf 140751649538068) (lf 6510288921) (lf 6510288921)) (node (lf 14093884496544365527102) (lf 747687708834709540) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 155659) (lf 3293443) (lf 801734202898137130) (lf 155659)) (node (lf 10551960982613777399822) (lf 864785697394393132) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2089151) (lf 918839882200645660) (lf 2089151) (lf 2089151)) (node (lf 104576584825608356753915930) (lf 1004393987374891044) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 110511187435657) (lf 3211569) (lf 8560090981101837107236) (lf 110511187435657)) (node (lf 57727112241161) (lf 1144037461594194016) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 954857684640038952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876131) (lf 140753327874156) (lf 1876131) (lf 1876131))) (node (node (lf 13892706443) (lf 3228003) (lf 9003056039848619868208) (lf 13892706443)) (node (lf 16040583339) (lf 7822320286348798918672) (lf 16040583339) (lf 16040583339)) (node (lf 61028331806735) (lf 7527109350565335220276) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 801728703997820940) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 900827138058944536) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135252682358950) (lf 9371783742546483036184) (lf 135252682358950) (lf 135252682358950)) (node (lf 102762974726248130400632852) (lf 8265096221399022469198) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 801728704534691860) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1089541) (lf 3211535) (lf 936846589766008882) (lf 1089541)) (node (lf 123705863905425) (lf 954862087988478004) (lf 123705863905425) (lf 123705863905425)) (node (lf 614467) (lf 774706000279437342) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 1098994318561935396) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476787339) (lf 3408193) (lf 7010555472807673069606) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 79167521783824) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262138234951729288) (lf 1008908577555300392) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852630117) (lf 936836692550746120) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035244958226898321416) (lf 3277173) (lf 8707908142365311565886) (lf 10035244958226898321416)) (node (lf 4362477613) (lf 918817891967795224) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 7822347327737772490804) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726061) (lf 6567806579146423091212) (lf 15906726061) (lf 15906726061))) (node (node (lf 2080563219) (lf 112161125400604) (lf 2080563219) (lf 2080563219)) (node (lf 1531963) (lf 9371873814539030609944) (lf 1531963) (lf 1531963)) (node (lf 679959) (lf 950349690724188172) (lf 679959) (lf 679959)) (node (lf 8523833459) (lf 6567806583544469602324) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 1071971071261786192) (lf 11074117765)) (node (lf 1351717) (lf 900825483422728227) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 7084360459103108497438) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843423) (lf 1062965521945559082) (lf 1843423) (lf 1843423))) (node (node (lf 81000834017446539126980612) (lf 3162443) (lf 8560145027595900534826) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 774698303698042896) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 1008919572671741992) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 7674638242969750470664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417976457) (lf 3473791) (lf 1153055658985029712) (lf 88520417976457)) (node (lf 92487031319405306755432466) (lf 774702701744554008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750363153) (lf 7822338323837052616762) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 1153019370537369612) (lf 16040911055) (lf 16040911055))) (node (node (lf 84122774184073) (lf 900827138461597726) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581243) (lf 98959536488476) (lf 1581243) (lf 1581243)) (node (lf 1826967) (lf 1004399483456716814) (lf 1826967) (lf 1826967)) (node (lf 2056429) (lf 1153025968144105492) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1122313) (lf 3227941) (lf 6494019616045590200356) (lf 1122313)) (node (lf 1368103) (lf 1144019866924638272) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7822284265248361283614) (lf 15503794375) (lf 15503794375)) (node (lf 9445746397716005191840) (lf 140751649767472) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 17043571204107) (lf 3539285) (lf 1153019372953288752) (lf 17043571204107)) (node (lf 15906218125) (lf 7527082309176361648144) (lf 15906218125) (lf 15906218125)) (node (lf 130306155323589) (lf 7379562415175108132908) (lf 130306155323589) (lf 130306155323589)) (node (lf 860261) (lf 1153055654153191432) (lf 860261) (lf 860261))) (node (node (lf 3422724115) (lf 1008913528579162128) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 7822194189957278826520) (lf 7852171301) (lf 7852171301)) (node (lf 1008921229322190992) (lf 7822347334334842257472) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1657384043480219696) (lf 738678309348737038) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10671579283) (lf 105564055535656) (lf 10671579283) (lf 10671579283)) (node (lf 12953575611) (lf 1144008871808172060) (lf 12953575611) (lf 12953575611)) (node (lf 15101272277) (lf 122606687879206) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099733975230) (lf 855774099891798052) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1062942981286101034) (lf 1204357)) (node (lf 8191075032088930599054) (lf 837768490630152227) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592305) (lf 1144019866924613660) (lf 4362592305) (lf 4362592305)) (node (lf 2056413) (lf 1004399484933111844) (lf 2056413) (lf 2056413))) (node (node (lf 900803497552822404) (lf 3227955) (lf 1153019372147982372) (lf 900803497552822404)) (node (lf 2751766537) (lf 684626310882066448) (lf 2751766537) (lf 2751766537)) (node (lf 110514274869385) (lf 864790088797028392) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892515) (lf 720652915320127496) (lf 1892515) (lf 1892515))) (node (node (lf 13892837519) (lf 3178861) (lf 1153051258790969392) (lf 13892837519)) (node (lf 16040386703) (lf 8265060158517142978576) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929432590) (lf 9371783757939645825076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 1071944681640542220) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516071190661) (lf 1008913529116033048) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107989973884518550) (lf 7822284261949826400280) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 121510330671253) (lf 950349690455752712) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040503) (lf 1062937482922655764) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 140749435043890) (lf 4630585349)) (node (lf 1008894837821472912) (lf 1144013272338382900) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1613893) (lf 900806791724859422) (lf 1613893) (lf 1613893)) (node (lf 6241820701) (lf 950352991003951142) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 1153049059096592422) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 864770297587531792) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 927847081589604392) (lf 5302231115) (lf 5302231115)) (node (lf 7852564517) (lf 6567779555349635563528) (lf 7852564517) (lf 7852564517))) (node (node (lf 10035389090457605750792) (lf 3375481) (lf 1153052359242137662) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 1143997876691763224) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9371900851529957670964) (lf 5436465225) (lf 5436465225)) (node (lf 130307497500845) (lf 9002776796880513089548) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10268893319) (lf 116561319460892) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751532957909018) (lf 86864103194652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974871) (lf 1004399483322499084) (lf 974871) (lf 974871)) (node (lf 2056435) (lf 1153014973027663892) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3440925) (lf 1099005863165591656) (lf 13221798021)) (node (lf 55528894308389) (lf 918839888039215168) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311429) (lf 7822230222052832739358) (lf 125907840311429) (lf 125907840311429)) (node (lf 1843297) (lf 140751649718314) (lf 1843297) (lf 1843297))) (node (node (lf 112709673787531) (lf 3490125) (lf 8707746001783609655338) (lf 112709673787531)) (node (lf 95119232770189) (lf 918813493921382416) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551661581) (lf 1144037459110920232) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449927719) (lf 9002812823478508863496) (lf 7449927719) (lf 7449927719))) (node (node (lf 114909770817677) (lf 107212047613968) (lf 1153055660595642472) (lf 114909770817677)) (node (lf 12550824083) (lf 900803493189976088) (lf 12550824083) (lf 12550824083)) (node (lf 114912858317001) (lf 8265096210403906191418) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449976913) (lf 7674728317161321299980) (lf 7449976913) (lf 7449976913))) (node (node (lf 119307280490633) (lf 1144021518340046878) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953493677) (lf 112155286634524) (lf 12953493677) (lf 12953493677)) (node (lf 9076798002143725928598) (lf 140752454795278) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2105565) (lf 9002947938064399990804) (lf 2105565) (lf 2105565)))) (node (node (node (lf 40134926082057) (lf 3162407) (lf 9002776810074652622884) (lf 40134926082057)) (node (lf 10847144904496058220550) (lf 1008916280780783688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503777927) (lf 9371846796239801221150) (lf 15503777927) (lf 15503777927)) (node (lf 876645) (lf 1099000916571226162) (lf 876645) (lf 876645))) (node (node (lf 9961376916589078724614) (lf 3391835) (lf 8707718983484380266544) (lf 9961376916589078724614)) (node (lf 11879669903) (lf 9371756716550672252944) (lf 11879669903) (lf 11879669903)) (node (lf 130306960629957) (lf 8265006130714777223212) (lf 130306960629957) (lf 130306960629957)) (node (lf 7047028777) (lf 6272559594774731063308) (lf 7047028777) (lf 7047028777))) (node (node (lf 12013707411) (lf 878288798956634136) (lf 12013707411) (lf 12013707411)) (node (lf 12148170901) (lf 7084360455804573614104) (lf 12148170901) (lf 12148170901)) (node (lf 680003) (lf 9371900858127027437632) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 1098966279539032078) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 112163272884264) (lf 12550627467) (lf 12550627467)) (node (lf 12953575583) (lf 918833285130780700) (lf 12953575583) (lf 12953575583)) (node (lf 15101272217) (lf 122607358967856) (lf 15101272217) (lf 15101272217)) (node (lf 17249067233) (lf 1062939682751217700) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204359) (lf 3293449) (lf 855780696961564720) (lf 1204359)) (node (lf 8191210140077751713934) (lf 864790088797028387) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559295) (lf 927853678659469340) (lf 17248559295) (lf 17248559295)) (node (lf 1728715) (lf 1004407181514620964) (lf 1728715) (lf 1728715))) (node (node (lf 2885787659) (lf 3277113) (lf 8560226089090658467876) (lf 2885787659)) (node (lf 7046832169) (lf 7084234350616960499728) (lf 7046832169) (lf 7046832169)) (node (lf 114912455598217) (lf 954862082686615592) (lf 114912455598217) (lf 114912455598217)) (node (lf 1990851) (lf 1152998479547695112) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854093) (lf 3285391) (lf 1153025970157371442) (lf 26939175854093)) (node (lf 1071953479747289230) (lf 9371954874934276915216) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532717199) (lf 7822284277342989189172) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772246187) (lf 6493992581253686394892) (lf 15772246187) (lf 15772246187))) (node (node (lf 810731505810817156) (lf 107212987154460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557105689) (lf 7600959361861928157208) (lf 3557105689) (lf 3557105689)) (node (lf 8117540287063797563540) (lf 1004407179635572744) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 6272631656766815633428) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 1098982773421408318) (lf 2483200005)) (node (lf 303139) (lf 900827140340645946) (lf 303139) (lf 303139)) (node (lf 55531042086981) (lf 1144001175226744862) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843421) (lf 1004399485335765034) (lf 1843421) (lf 1843421))) (node (node (lf 15944059559941) (lf 3227973) (lf 7231916403891613597738) (lf 15944059559941)) (node (lf 26941055131685) (lf 1008885487810871312) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291179273090748661770) (lf 918844280247222312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241477) (lf 8707601867903835865096) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 3506553) (lf 1153049061109858372) (lf 97316511015053)) (node (lf 11879686289) (lf 6862900447727854010392) (lf 11879686289) (lf 11879686289)) (node (lf 5436465169) (lf 7600923351756606799930) (lf 5436465169) (lf 5436465169)) (node (lf 8523735147) (lf 7231916387398939181068) (lf 8523735147) (lf 8523735147))) (node (node (lf 10671546503) (lf 139651063988252) (lf 10671546503) (lf 10671546503)) (node (lf 12819325099) (lf 864777994168942620) (lf 12819325099) (lf 12819325099)) (node (lf 1777863) (lf 1098994316951322636) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 9002803822876323872788) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3359007) (lf 140753327358060) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 954868685058244672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 7379535385880762466334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1585320401457348688) (lf 1004407182319927344) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 112711552835717) (lf 3457359) (lf 1153049059365027882) (lf 112711552835717)) (node (lf 130303739125901) (lf 6862963493724590800912) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 7822230229749414133804) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257863) (lf 7674728314962298044424) (lf 15638257863) (lf 15638257863))) (node (node (lf 114910844559497) (lf 878300893047848976) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 1008889885857480728) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 7600959383852160712768) (lf 114912858284177) (lf 114912858284177)) (node (lf 7449747505) (lf 8707800028486463782924) (lf 7449747505) (lf 7449747505))) (node (node (lf 972865490711134356) (lf 107213926793256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105565599989932) (lf 139646432772124) (lf 105565599989932) (lf 105565599989932)) (node (lf 729173) (lf 950352989795991572) (lf 729173) (lf 729173)) (node (lf 1153058959936815324) (lf 9003074038853966594068) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 79791760605869319544422404) (lf 3326247) (lf 7674638258362913259556) (lf 79791760605869319544422404)) (node (lf 15503515783) (lf 1008918479804039244) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 8265096195010743402526) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 140751649882174) (lf 942183) (lf 942183))) (node (node (lf 87420906365063) (lf 3375457) (lf 1153029268558086192) (lf 87420906365063)) (node (lf 16040468647) (lf 8264979093723850162192) (lf 16040468647) (lf 16040468647)) (node (lf 8707854109071898132676) (lf 7822338316140471222316) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541542600) (lf 8707529812508821061644) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 810731499300347928) (lf 1220629) (lf 1220629)) (node (lf 134702322573461) (lf 8264952076524132401176) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728707) (lf 7822347338732888768584) (lf 1728707) (lf 1728707)) (node (lf 7852679253) (lf 9002812826777043746830) (lf 7852679253) (lf 7852679253))) (node (node (lf 1279072873654468628) (lf 123151745089571) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 140200686117023) (lf 1144013269854748700) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007709) (lf 129756533358700) (lf 1007709) (lf 1007709)) (node (lf 141304291655872) (lf 765703206855852070) (lf 141304291655872) (lf 141304291655872)))))) (node (node (node (node (node (lf 548869) (lf 3227907) (lf 1098969579281874982) (lf 548869)) (node (lf 34636696838159) (lf 139651063988264) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114325179) (lf 954865381221548060) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 134155385176180) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3309867) (lf 7010564478907416199204) (lf 110511187370119)) (node (lf 3288670247) (lf 1008922877850550356) (lf 3288670247) (lf 3288670247)) (node (lf 99135754527527676485877828) (lf 900814488306286632) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925349) (lf 140753059438696) (lf 1925349) (lf 1925349))) (node (node (lf 13892722831) (lf 3514795) (lf 1153035865627951152) (lf 13892722831)) (node (lf 11476983951) (lf 7822284257551779889168) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898083468) (lf 9371954890327439704108) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960523) (lf 747685508469276684) (lf 7449960523) (lf 7449960523))) (node (node (lf 46731190509573) (lf 864780748853870616) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 7600896311467144855576) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 64327135043605) (lf 8265069198701746569292) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 738678309751390228) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1071953479075741744) (lf 1335443)) (node (lf 123705863954577) (lf 918841538447507508) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197630113) (lf 1144027563506122780) (lf 141300197630113) (lf 141300197630113)) (node (lf 2056347) (lf 1062965521542905892) (lf 2056347) (lf 2056347))) (node (node (lf 11476770955) (lf 3162431) (lf 1153051257985663012) (lf 11476770955)) (node (lf 10994520700901422022666) (lf 8264825971336519286800) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262142083443769540) (lf 918836583665713192) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315726437) (lf 738678308946083848) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3482023) (lf 1153055656971763762) (lf 44531361882121)) (node (lf 26941055115281) (lf 837753097467166744) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 9371846808334429126708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315497005) (lf 9002749775282748817420) (lf 7315497005) (lf 7315497005))) (node (node (lf 1237015) (lf 105564055535644) (lf 1237015) (lf 1237015)) (node (lf 532505) (lf 9371864807339775852568) (lf 532505) (lf 532505)) (node (lf 974937) (lf 1004380791624548364) (lf 974937) (lf 974937)) (node (lf 958569) (lf 9002749779680795328532) (lf 958569) (lf 958569)))) (node (node (node (lf 11074084997) (lf 3277077) (lf 1098986071956291652) (lf 11074084997)) (node (lf 1368227) (lf 1008913531397734458) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 8264916051025648255006) (lf 117111747322053) (lf 117111747322053)) (node (lf 778319) (lf 950373881993625642) (lf 778319) (lf 778319))) (node (node (lf 42334217805837) (lf 3408201) (lf 8707664936990316838954) (lf 42334217805837)) (node (lf 59926403964941) (lf 7084261372214724771856) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893197963) (lf 954875276826345512) (lf 13893197963) (lf 13893197963)) (node (lf 16443547845) (lf 6567833598545164107784) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773263) (lf 3383707) (lf 1153049061915164752) (lf 97317584773263)) (node (lf 11289668610479358230546) (lf 7822131139562495524888) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750395921) (lf 7822320309438543102010) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943823) (lf 7010564465713276665868) (lf 16040943823) (lf 16040943823))) (node (node (lf 1677893641) (lf 878304192522305566) (lf 1677893641) (lf 1677893641)) (node (lf 16845856939) (lf 1008893184392282140) (lf 16845856939) (lf 16845856939)) (node (lf 1728663) (lf 1004392886386851854) (lf 1728663) (lf 1728663)) (node (lf 17249034477) (lf 9002812830075578630164) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 13355786375) (lf 3522847) (lf 6567788577942053109796) (lf 13355786375)) (node (lf 1026915284114751620) (lf 1008913531800387648) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528711) (lf 7379562407478526738462) (lf 4899528711) (lf 4899528711)) (node (lf 141302345375905) (lf 1062972119417978928) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 918828891447050372) (lf 3391829) (lf 7674647272159237783600) (lf 918828891447050372)) (node (lf 11611185293) (lf 6862999522521609830416) (lf 11611185293) (lf 11611185293)) (node (lf 130305886871749) (lf 7822257251347178405932) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 9002947931467330224136) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252850316) (lf 900827137522073616) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 7379472332187444281368) (lf 64324987412517) (lf 64324987412517)) (node (lf 123709085524113) (lf 7822338327135587500096) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577299093589848621104) (lf 1153051256375050252) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2080612379) (lf 102265520603176) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705567) (lf 927836086473162780) (lf 69823216705567) (lf 69823216705567)) (node (lf 729161) (lf 140752454844436) (lf 729161) (lf 729161)) (node (lf 14093884494345342271550) (lf 765702107344224292) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 882798996190953514) (lf 77978150488493595035746308)) (node (lf 10551960982613777367054) (lf 878307491996762156) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 927847081589604380) (lf 17114325151) (lf 17114325151)) (node (lf 1827037) (lf 950352990869733412) (lf 1827037) (lf 1827037))) (node (node (lf 684626317392527492) (lf 3244337) (lf 8707664933691781955620) (lf 684626317392527492)) (node (lf 3288670245) (lf 1144037463741677664) (lf 3288670245) (lf 3288670245)) (node (lf 99135754527527676485861384) (lf 1008900880973791272) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1925351) (lf 140753461166163) (lf 1925351) (lf 1925351))) (node (node (lf 10671480967) (lf 3260771) (lf 1153049059767681072) (lf 10671480967)) (node (lf 16040419471) (lf 8265042144118633463824) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465414) (lf 7600896326860307644468) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 882793497290637324) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190675) (lf 918841536568459288) (lf 99516071190675) (lf 99516071190675)) (node (lf 135252682358934) (lf 7379562404179991855128) (lf 135252682358934) (lf 135252682358934)) (node (lf 102762974708232082422267924) (lf 9371900865823608832078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134705544077493) (lf 855771900063236116) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 872488965) (lf 3244303) (lf 1044932980823097394) (lf 872488965)) (node (lf 123708011454617) (lf 954870335466537012) (lf 123708011454617) (lf 123708011454617)) (node (lf 1614019) (lf 810734797835272222) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 1099000915631702052) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624270987) (lf 3440961) (lf 8560081975002093977638) (lf 13624270987)) (node (lf 10994736881380117200906) (lf 774698303697944592) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 1144016568389681192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315693637) (lf 1044923083607834632) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 1153049060707205182) (lf 10035389073414974177288)) (node (lf 3288702993) (lf 927825091356753944) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 8265069185507607035956) (lf 5436465229) (lf 5436465229)) (node (lf 130307900154029) (lf 7010528436916257636364) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2080563207) (lf 112163272884252) (lf 2080563207) (lf 2080563207)) (node (lf 34638576115755) (lf 8265096191712208519192) (lf 34638576115755) (lf 34638576115755)) (node (lf 778263) (lf 1004392886252634124) (lf 778263) (lf 778263)) (node (lf 8523833403) (lf 7010528441314304147476) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 140751448309840) (lf 13221601413)) (node (lf 29140078370853) (lf 900825489529700416) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 7379508364282998194206) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827023) (lf 1071972721200316458) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017453136398098442) (lf 3293515) (lf 8707718980185845383210) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 810727101253877776) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 1144027563506122792) (lf 59928820162629) (lf 59928820162629)) (node (lf 1892455) (lf 8707655911099364409352) (lf 1892455) (lf 1892455))) (node (node (lf 97316510998665) (lf 3506559) (lf 9003074085033454960744) (lf 97316510998665)) (node (lf 12550840499) (lf 810731499300388888) (lf 12550840499) (lf 12550840499)) (node (lf 5436416017) (lf 9371864826031473524794) (lf 5436416017) (lf 5436416017)) (node (lf 17114718415) (lf 8707718963693170966540) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954929289) (lf 918841536971112478) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840493) (lf 102258474024988) (lf 12550840493) (lf 12550840493)) (node (lf 2023623) (lf 1004407180038225934) (lf 2023623) (lf 2023623)) (node (lf 17248985325) (lf 1153029266679037972) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 22541666230281) (lf 3260709) (lf 6567806592340562624548) (lf 22541666230281)) (node (lf 1324080283297005574) (lf 1144021520621748288) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13490512007) (lf 8265006123018195828766) (lf 13490512007) (lf 13490512007)) (node (lf 9445746397716005126304) (lf 140752455073840) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 43432789811215) (lf 3359063) (lf 7231979457584931782704) (lf 43432789811215)) (node (lf 8707655931444491223180) (lf 7600869285471334072336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724033677) (lf 7527136367765052981292) (lf 114912724033677) (lf 114912724033677)) (node (lf 860233) (lf 720654015100207116) (lf 860233) (lf 860233))) (node (node (lf 82814444134824463330082835) (lf 1144003925214478352) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171285) (lf 8264916047727113371672) (lf 7852171285) (lf 7852171285)) (node (lf 1008921229322158224) (lf 8265069192104676802624) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7852679219) (lf 765699907113009166) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 107215269134376) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405471) (lf 837768490630152220) (lf 106115691405471) (lf 106115691405471)) (node (lf 14564368585) (lf 116009886548010) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 882795697656070180) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1098971778305130538) (lf 1335429)) (node (lf 8191210140627843104918) (lf 837768497676632116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926223028272) (lf 918844280247222300) (lf 175926223028272) (lf 175926223028272)) (node (lf 1810587) (lf 950357388916310052) (lf 1810587) (lf 1810587))) (node (node (lf 900803498022609030) (lf 3277107) (lf 8707718976887310499876) (lf 900803498022609030)) (node (lf 7046766629) (lf 6346364587667236257808) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035271) (lf 900818886352863272) (lf 128107132035271) (lf 128107132035271)) (node (lf 1990891) (lf 6051162634893771505672) (lf 1990891) (lf 1990891))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 1153052358302613552) (lf 7600770206283894702214)) (node (lf 16040583311) (lf 9371864802941729341456) (lf 16040583311) (lf 16040583311)) (node (lf 100949364644899552838074382) (lf 7379562419573154644020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943819) (lf 1098966279404814348) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235077) (lf 1143997876691820568) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362510377) (lf 8265006119719660945432) (lf 4362510377) (lf 4362510377)) (node (lf 134705007206549) (lf 1004392885984198664) (lf 134705007206549) (lf 134705007206549)) (node (lf 974951) (lf 1071944682177413140) (lf 974951) (lf 974951)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 936853186835775550) (lf 1409392645)) (node (lf 1008911880453079192) (lf 1144021519816441908) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 46734412161093) (lf 927828389891735582) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241755165) (lf 1004399485067329574) (lf 6241755165) (lf 6241755165))) (node (node (lf 1155085) (lf 3547567) (lf 1153051258119880742) (lf 1155085)) (node (lf 15772115115) (lf 900799095143366672) (lf 15772115115) (lf 15772115115)) (node (lf 7181279307) (lf 954868679756480552) (lf 7181279307) (lf 7181279307)) (node (lf 6778560549) (lf 7010501413119470108680) (lf 6778560549) (lf 6778560549))) (node (node (lf 10035389090457605734408) (lf 3408249) (lf 1153055657777070142) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 711652306692849688) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 9371954894725486215220) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906480301) (lf 1153014972490792972) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253527) (lf 123156241842204) (lf 1253527) (lf 1253527)) (node (lf 11585104751532957843482) (lf 774706000279355420) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 103367511432038938879508502) (lf 950363984375562252) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056427) (lf 6567833605142233874452) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7231862348606289805445) (lf 3473693) (lf 140753058922600) (lf 7231862348606289805445)) (node (lf 88253503491431971867082756) (lf 918841539252813888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172896167502018) (lf 8264952079822667284510) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 140752455024682) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 112711552835723) (lf 3539277) (lf 1153029268155433002) (lf 112711552835723)) (node (lf 130303739125925) (lf 954842291477217296) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 6862999537914772619308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 6912794663) (lf 7674701293364533772296) (lf 6912794663) (lf 6912794663))) (node (node (lf 114910844559501) (lf 878288798419763216) (lf 1153052362329145452) (lf 114910844559501)) (node (lf 16308986035) (lf 918817891967893528) (lf 16308986035) (lf 16308986035)) (node (lf 123709085573325) (lf 9371900854828492554298) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449976881) (lf 8560172032700990390284) (lf 7449976881) (lf 7449976881))) (node (node (lf 119307817394313) (lf 94560953106467) (lf 119307817394313) (lf 119307817394313)) (node (lf 1581237) (lf 113254932480028) (lf 1581237) (lf 1581237)) (node (lf 1777753) (lf 122606285127700) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 1153035863748902932) (lf 2007277) (lf 2007277)))) (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 1153014974101405732) (lf 79790579942186610048679940)) (node (lf 1324114368157466630) (lf 1144024269602144328) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8486430125394151096454) (lf 7822338308443889827870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 942181) (lf 140752455090226) (lf 942181) (lf 942181))) (node (node (lf 9961593089371192508422) (lf 3490139) (lf 9002866888664269963312) (lf 9961593089371192508422)) (node (lf 16040468651) (lf 7084387473004291375120) (lf 16040468651) (lf 16040468651)) (node (lf 121509793800333) (lf 9371810775139363586092) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108541542600) (lf 6493920523659648335884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013723795) (lf 107212584583192) (lf 12013723795) (lf 12013723795)) (node (lf 16443154611) (lf 7379508360984463310872) (lf 16443154611) (lf 16443154611)) (node (lf 942163) (lf 9371954901322555981888) (lf 942163) (lf 942163)) (node (lf 16846315699) (lf 140748226936846) (lf 16846315699) (lf 16846315699))) (node (node (lf 837756402512576650) (lf 113260637044776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114341567) (lf 927840484519739420) (lf 17114341567) (lf 17114341567)) (node (lf 14564270233) (lf 122608298491966) (lf 14564270233) (lf 14564270233)) (node (lf 17249067201) (lf 1071946882005975076) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 882802294725836848) (lf 1597575)) (node (lf 88521357598865) (lf 864790095440904244) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691323553) (lf 954875276826345500) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056403) (lf 1004410480049553444) (lf 2056403) (lf 2056403))) (node (node (lf 2885804043) (lf 3309881) (lf 9002947946860493013028) (lf 2885804043)) (node (lf 57727649128457) (lf 7379382255796850196496) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668906181) (lf 1008905279020367912) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990819) (lf 7674485120582419595272) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898509) (lf 3375473) (lf 9002947954557074407474) (lf 44531361898509)) (node (lf 1071961176731369614) (lf 711652306021744664) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125297862) (lf 8265006135112823734324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 6567779557548658819084) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 13086556188) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 434217) (lf 7822320290746845429784) (lf 434217) (lf 434217)) (node (lf 9003002018649834406036) (lf 950373879711924232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089207) (lf 6493992585651732906004) (lf 2089207) (lf 2089207)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 140750240350270) (lf 4630683653)) (node (lf 319523) (lf 918841538850160698) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 6641602572536254922782) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832804045) (lf 950357389318963242) (lf 14832804045) (lf 14832804045))) (node (node (lf 24740957921293) (lf 3260741) (lf 8707655929791062081578) (lf 24740957921293)) (node (lf 26941055131661) (lf 1143993478645252112) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893214411) (lf 927851479636181032) (lf 13893214411) (lf 13893214411)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697059469) (lf 3187075) (lf 1153051260133146692) (lf 114908697059469)) (node (lf 12953460881) (lf 7084261376612771282968) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 7822284280641524072506) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523735143) (lf 8560081960708442816524) (lf 8523735143) (lf 8523735143))) (node (node (lf 1302679) (lf 107212987236382) (lf 1302679) (lf 1302679)) (node (lf 12550824107) (lf 900806791724777500) (lf 12550824107) (lf 12550824107)) (node (lf 2023641) (lf 140746884276236) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 1153018271562596372) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 1099009161700474990) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 954870336271843392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8412670172895966150788) (lf 7527109338470707314718) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1585320401457315920) (lf 950367285326413872) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 774698310208405636) (lf 3490127) (lf 9003074050948594499626) (lf 774698310208405636)) (node (lf 11879686309) (lf 7084324422609508073488) (lf 11879686309) (lf 11879686309)) (node (lf 100344827939109294114897932) (lf 8264952087519248678956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257831) (lf 1153029265873731592) (lf 15638257831) (lf 15638257831))) (node (node (lf 114910844690577) (lf 837759150552727568) (lf 114910844690577) (lf 114910844690577)) (node (lf 3557187621) (lf 1143997876691861528) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573265) (lf 7822320312737077985344) (lf 123709085573265) (lf 123709085573265)) (node (lf 7315726417) (lf 9002947933666353479692) (lf 7315726417) (lf 7315726417))) (node (node (lf 972861642219094152) (lf 98959536488483) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 810742494416699420) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 950356288330924052) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 1153051256911921172) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869320014209030) (lf 3162411) (lf 8560081973902582349860) (lf 79791760605869320014209030)) (node (lf 26940786663461) (lf 1144026468625399884) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 9371900839435329765406) (lf 57729796874309) (lf 57729796874309)) (node (lf 876611) (lf 140752455188542) (lf 876611) (lf 876611))) (node (node (lf 9731956871) (lf 3408225) (lf 8560226095687728234544) (lf 9731956871)) (node (lf 12819243151) (lf 9371783738148436525072) (lf 12819243151) (lf 12819243151)) (node (lf 8117504253868195217548) (lf 9371864818334892130348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15638249672) (lf 8781316788803793485836) (lf 15638249672) (lf 15638249672))) (node (node (lf 46731190509587) (lf 810731500307120152) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148056213) (lf 9371756720948718764056) (lf 12148056213) (lf 12148056213)) (node (lf 1990867) (lf 9371873840927309676616) (lf 1990867) (lf 1990867)) (node (lf 7852564565) (lf 8560226076996030562318) (lf 7852564565) (lf 7852564565))) (node (node (lf 1279072873654468620) (lf 123151745310760) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1564859) (lf 864793387331960860) (lf 1564859) (lf 1564859)) (node (lf 761883) (lf 129757338665068) (lf 761883) (lf 761883)) (node (lf 3162371) (lf 792724804620124198) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6341b68eb8a453063475c86b10d6a1adc7718ee71dba1dd4217916ea44f1b7c0c68eb9047a097c35286f8a44b21a40c68eb9007208f41d7922504be19dc1a45225a4423b8436f818d1d720d9c77392238d761be2910c869031a3ae401c86ab22ba0a4c76682e51dc61d4c17e8ee49263014c38b4813902624c290fc1f503e600aa90ec24110ea21fc139921b80120aaa411c941104548663848ee4a42f1ffc0075215823a0ce2909c23f06914846401800ea41f08fc138826f0daa017c772830f1d3d480e4998916a3d7039c8eac7db0f9a457a8dfc42f08bf13e422f46d188561acc2c384448a0f0914028837f04d513d62f7859e89cf13d42738628831b1b447668245031a0aec283826704ca004c0268e99057e0b347628ee30e260f4415c4ae1927e2242497c6230a05203e407892e925b10bc22f48438db21bea400c42b088a1e0c45f8703923a24b20c6cae11dce09140c6804d05ce47520c6ce9923d6472476e8ae11dce1acc8df837f1d4600dc21585870e060dcc769920d088a05b43688ecd24062004421888b0316063406083a9074e0ce2901d1bf06fe3a8c1b98ed302da2b84773876f04861c0c901520d82da1dbc12188b91002480e448834aa3d746fc1bf8ea306e63b4c0b68ae11dce1dbc121870305a60ba47628ee30e0a02741558883101222541a551bf8da23b348df91eaa3eb091402682e704c547ae5708ee7240a3b74359842b048a099413482d305ce0ba401680511d8a3a647718ea30482027438284d50b0e0aac222887f127e22e28dec94111192b863648245237a47aa381cae10e063b9c8dec2e924051c0e1ae82450a0e09a40288ea3009a3a640168ae10576481476e842b23ea1acc16982e91d8a3b8c381809d09aa0aac8f091bc95c30d7412282650d8a2b828e0c2452381482e8f78ee2a413200443f82aa9237204c48d5207927e21d28fac2411d8a0b4c1218ed3048247d47625205848a01543658268a3f31ab426a872895c33b8c1ae86d11d9a091413286bf23f11c0e771835d0da23b3412287030e0a3b9476282d32392098c76e804d1d32140418784d515c1480e36886c91dc63b343b091651dc2480636c86f8a3ff202443c51bf8d7e1b148df8ee0a3fb0efc76251fb8e0a0aa2387c70f0e2218a28fcc7611dc147de43a893f111509f6351802b04fa1a8c01587a103820e4a8fac35d048a47d43438689077e0d6c01082b8a3eb0d748f9c24504d6004c00a83bf06b61a5c15c51e3877e478a8f7c7d31dd1474e04e82bf054d1b468e9835d0da1477e43b91d9928222028e9d1df23b2477c8f986d123de474a8f9c24123e147be36891f1075e47ba368c2df23923b7412282650da2098a8e9c2df23da3b9c12291d3009a475613386bf23a947be1b98ed2a3a73a648e982df23923b748f683731d463b9c2c386b3007e10ac769816d23de22444008843117206340c584451d5a031c1d483a7084232128f8c2f11d8947be0b683469017202c44b51dfa3be3b9c8f6c6c905be09148f5c38104c947a68f08820a3cf10bc02a86cb08b5479621780550d9611728f1c7130571477e76091df23a9212611f8270901f203c42451df85be477c76982450d7e0dcc13251e1927e21fa8efc23f23a63a8c16f816d0ede0d2c44888011172472476e842b0d6600fc2c384430f4e11e437f8ee0a3bb21dc8edc9411125476617c8ed6a3af054c75651d58f4e3b828e9c37f00a20b7c122826b0a0f1afc3648ee10f4e3b9a280c5070c26140248cc72901a22464413c8fb104d474641291cf926622f28e6c77506b51b460288ea3009a3a64016842b0d4a1afc36286c91dc23b8c77384d50b0e111445c88bd1002202443a89170da23b1438282c70e511b4617b82f505e23b9474f8ec10da2017c8e5c23f04ed472612280550d96099a8e3c93310d94716358803d04bd1c7638e80b30571470e0ba8775077e0d6a8e0c6c90eea0d6c00a826aa37f1d8477151bd904222e4068818908892436404890d0d052b8674c83251d3e059408e8ae0a37718e42f6866aa373090402f8272a36f251c42e51b58d7a1bda8d9c6c30fb946c63ba837b0f2112c602e84b0a35f1bbc3788c349197249c46551ad8c9a17cc2b3866aa3571bbc5a047018dde313a37fc7010d0a1bfa8d4c64d0af617b42ea51858c9a155c25f8520893f193c8c24493893e124c2ea4e5f9cc2397c2ea4db79b6e36e42ea51a78e2a1d428d2c7c30f821a8a8d1d173043a46860f7802a89631b4c13a44ab896216f42554717885e1664363845e8e2b1c5c38a8628a33f17dc0ef519d8bee07828cdc8ff2333250c47351978c6a162c8cac1fb232723a449d8854a32318c40fd8659231f214c4a188fea31b131c293518b8e82237e4a7850f102b205446f5189845e2ef22d7c5b50b5e1f8a8c3c64f08d612fc2aa8520a30b11ac292518388d619342ad8520a3031efc3f7517f8c9a158431d8668a2fb12fc27e517b8c9607ac3d7820d22f31f8c4328907129d45de38e862883c7078c2e081d8a2eb0f1405882b8a2e706e40f6821ca2e31aec37b472b8e561cc4351516f8e5a1ccc351516d83e2085a8b5c6450bb218b432d5169842e07b40ce51678c5e151c26c51659dca3b8c3ab8ecca2c719142a885e50cbd458631786450a8e179432b515f814a02a4314515d847a096a8adc04b01c1) (ReplayFast.packedGroup 6 0xa9c1628ee3057a3b3400382f91d820c0477286d50e120bfc74f805f05863a6412982bb01d23b4c11e87d71dce1dbc4028683122622a443e8276900b367c6d0842b1dba13e402791ea8e2f001c0c68eb905e60c14766827f1d810a9e003818d1d7208f438b893311060a9c766827f1d820c4c18892588e2f063475c823d10f21c5c17c82ff06023b0474f8ee500be1b5413b4717800e16560c688091d71139e176924a800f03a4769818d1d7208f40038ec105f20c1418983111d9a3b147728e9f057a2014441893310da139a22fc0e91da6063475c825906ce3b9c11e825b08be4592003c18d1d7208f42ca8ec5000e3b8c3588705058a09cc49988830556000c004825b248209ba139c23d10da21e412d800104dd001e0748ed3031a3ae400387170b2a3b140c68eb904b209cc4348e9f127e0c5c90e40078b2a3b140748ed3031a3ae411e82bd1d9a0bfc1808e9f1dca1c2436a91b910ea21dc49f894110d2242c43f87d71dce1ad43b7825d000e1a0a43fc0e91da6063475c871786ce19d63eb8ee68b2b063475c824905e60c347668ee50daa212443a893f10d2165416482cb1d323b8c1de867e8b2b03a4769818d1d72139e12c83671dce1f5c8b24259831a3ae411e825704b200b4020803d00721ac435a8edd1d463a647718ee709f21c5a074c6751d82139c92e88c10b2a21a449f887f10ea063475c80e91d9a0a3c11e920f04e209bc762867b243519d633a8ed709ce4974460859510d224fc43f818d1d7208f418283130622496476248c181d2478c766467581d23b3420a84e7049619d4762830706123a7c4608e99237b19fc8b248c189ce49740c68eb901d23b3414791bc8cff1c4c05382dd057119d60748ecd082a139c92e818d1d720a3c11e8d9f1b420af42ca886910d624fc4a0887f113622341d583390232475c18a8e9f013e04741558e990cea19fc3828ee305da039426684f91dba23048ea80de9183139c92e859510e223ec460818d1d7203a4766828f005a012c751844503062f2a8ebd1ef22c946f6164811d0b2a0ce48de886a89cf139c8fe51d38daa494a273c3bb1dae03a4766818d1d720af420a83ad051e08f46cf8da107860f04273859510d221ac49f894110fe22348e991fb06723a64771811924120bb407244e781d23b340c68eb9057a0a3c11e835d06d60db47518ee72456139c12d8869127e21fc8fd922e89cf063475c8d9f1b42139a2cac18d1d7203a4766828f24164992213c0b10c510a9e1809219031a3ae411e82ff24cd03a62ca842724863a64153818d1d72367c6d083bf07860f0476282c523ad0396072801301d1109e2138595054e0d3c931926999b20e946405263a4c63ba2273c6b70d623b74771805309ce1c5a932c18d1d7208f412c82570d6a48ac7735263831a3ae41b6925ea4c310840a98340a417063475c823d06ee0dd47738ea30d6a00f412e44279d5a109c77445958b2a482a928c6b923e31b7c37c4595a4a2063475c86b10e424974153824b047a0a0476082fb1d3e47c41788ec50e0a027c1558883126621b412f91c5005a01047518edd02ea0dd41be835b03460f743bb859508461f728f8c18d1d720b148f85251a4c23b84931818d1d721ac492e823d04b221a449f887510fe4944762870524c9499e92b8e9ea4cb063475c823d0556002404f826f1d3e0bec7605263831a3ae4153824b058a0b3c7628e99014e0ae4343868f0df149863d38ee924bf1f44773525d831a3ae41b5836d1d460df4773525b86ea077a1bec24b06f949667728e9f100b1c2492b42a7854e3b041688ec505f22012153c2d11d8a0aec0c68eb90502201417f8e9f013e017c139835d06d60db47518ee70eea0a9a139c05f047a496413986730cf609649239256a4b308f443a8877127e2504434888104b219d492b48058576063475c823d05ca0b8c77188051d310df60ba837d2399495e04f82aaa4ab18e42cf5253847a0a041385251831a3ae41788ec10502483a927c67b04ed493621584d50889475e771920923aa475c072524b809647aa924c62922be13a40735247a3c221a2922c8fb1181490e0c68eb9058647f2920d20710d1482627584fb0c512016382809d2412201291fc175247b012c0ce523b89d218a291cc7050e5148de36d86a2a46b11bc01552218856161c22151d9813e4882153c1750496063475c823d06b60eb41df826f1d8a21dc8ec82a6a467063475c86b524663b9a8f1c24b031a3ae415d82c9057a0b2c74c8ec51dc6029c8f15233831a3ae4358922f8fae3b8a915c18d1d7200b4020803d1dba3a8c2cc81750345117e360818d1d7200b4020803d00723b747518e99085e166422f521d9dca1b54384921c8193026c08e80c8a44b063475c82bb057a0ae47625221847a0af41534805813a063475c8039047a21a440282ab0cea1c148ae8ee305ca20261478ecc900b220c404889524423b04440880510ee21a40c68eb90072489477186b105024572914c6dd0df148960c68eb9047a48948ae867304e148960c692251d71489e2f785d4a44b09fc1728ecca44321a40c68eb900723b5c12392211dc21b7c9128ed3244e48a49158edd245e3b8c918c6b90df148be215818d1d7200e448a88b90e0a13548fc84411dce11e48b8522b86ba063475c922b1dce0dac7518175245b014c2cc81a2a457)) (q (ReplayFast.packedGroup 6 0x1f8a473c63d11cd4ace06081fe91cf321447392b1874e2d3276bc6170c1e3b5a473cbcb11ce323a93fc79f0fe5239e3229295036e49fc61681e7120224ec46488ff1286239c2f1862b0c8619046448c8d0ae64abc0be81dd03c617dc0368c870a7e10dc24787a70b114abe322880925294ab6046919ca4ff185c307927ea557466449b52a98112020c01552a78bee0772451c94311454a963a292a291df251c47785b6a5471e643ce86a2a54317c42cf48b5916e22d294fc94d253b249c46e529b8f661fb294cc18107ae320294bc0c11e254a562f186310cb54a4e3fd928ca523194c204916ca51f1fd4946c63d0cd94a2e0cc859e90fb0f9c0f5887c8caf17842a58656a51304148c352878dbe1bea942c071000d4a0e8af802aa50316c4246527f8816085a93ec18103f9243e44e8683123a243a93dc071039149e635f8264a4ef07740f0804524e916562ca8944a4df194c93752758ca60fd49398061043549ce32983f51dba09dc0f6802aa4e317842a68658a4df0fbc8b6526d820e461a6cfc6311b3d49ae081823aa2cb22ac4598947120e21744829165041549562bd9254a4cf367c0d489090416219e45b8866a4cb0ffc1c752638c761594335484f9276213a8c5c463096a462a372c6e51289497e329925d880a45b292cc65308bf101422f52538ca20ff410b86270fd93b8e771885ca49f1ef43dd86a2a497012c0ce802101cd490e2bf87bb0ef149060828520a45f15ec917523388c21752917c63f0b3d48ae2bd859ea44b111c2cd521d8c0e143a90dc4b30a09486605b81fea41f15ec2cd520b920e24128fec70d068947ee0f481fca3df2014426467583ce06a433a820a813306a44854097812e004404c51eb8ca210443f651e390ba251c8eec8ab082d476636c91d78d721bea8dec7f323771cec3b551658b52196a401c34f10053ba63a2874b0d453b9e20687ec9dcb060c43cc57310f13b363248ecc9dc7251c47e487d8c9221f276ec65307ea3b5e0df82169d9b196c47e894710fb21744a2887c9d8b07bc07c82149d8323f475cc94712893a8e08d81fa912306244484e9f88023a6632981bf22d9368613d83949b3f179432d491388d612ba485c64b07c207ac10548e991fe45aa460c48f1137239c4a188c6912f24ec474489386ee0e3a448c635110315cc2ec858d233645aa43fc8e71286213243ec20b0b6a1f8a43dc4030fd921e62c688e9127621540fe48758db21faa436c1b703b9219648388649013463c0fe48059286214a401c4070ced1c5e482890712791b964a388aa8cef06dc3cf838e8ceb07f442e8595928e214222fc1b322d90aa632691ba84ef07bc10b425b8082096a139c63f088e1672138c6e70dca175212fc7bf04a71e7c3f6418d8d2e1a6c0bc835a800f03a4769818d1d7208f46cf8da104a63b34138800705760af416582c91d8a3b8c74c82490e2619fc0539175078e482412c8ea3007a0d940b6825f24660974434893f11220d343b7867484bf094c2ca42598096039a003d26304aa046413882531d9a001c76b818d1d720a3c20a825910d221ac49f8941114e226c1f483ab040a070c7568ee9084a08ca12ac25504a63b3400384151dad095613882531d9a03a4769818d1d7208f412f8e9f04aa3b0418a83071dca3b1438482a9110225044468339052609da12ac27f0672223c499825504e5097e1298ecd031a3ae411e825f1d8209fc02f833923ee09ba12fc0e91da6063475c8ee908be24cc12f836724bd117e13882531d9a063475c8883111e476419c8ec505260c2413bcee124a2459212fc27104a63b340748ed3031a3ae411e886d112a09641498ee10dbe488c77386b50ede097c002834c84e3094c766818d1d720a3c1298ecd000e3b5c0748ed3075e3b1413883071d3e09dc74c811d031a3ae401c82c902ca08f422f825b0d623b8c16d8acc88bf094c76680071dae03a476983af1d8a09c41838e9f04ee3a6408e809b031a3ae401c82c906123b944368933104a03348b2875b099a1c4c16d8ee1068b1ae439c4277800e3b5c0748ed3075e3b14138830904920eb412991bc84e3001c76b80e91da60ebc7628249075a094c766818d1d7208f4760827f04ee3a7c1878ee50daa09c443a893f10d20d1474c867f1dc61ac4165845e868b063475c827f01d23b4c11e82c90072096412d83670d6248bc773427784a63b340c68eb91d8209fc0748ed3000e3b5c1d78ec5075a08f4075805f064209bc38c887510ee24fc4a08869100609dc12c83450ce63a6401c809b04b619e400746738492029c16c82b884ef09240c68eb9059248940538e9884a7001c76b80e91da6063475c823d0e2e3b9c1b386b50ede094c1d78ec505ea0bc417b8e9f1d823b9402f86d504ee21d443b893f128221a4449834b000a0a0412e425381d23b4c38b8ee70ede063475c8367047a19cc76282531d820bec4028e9f013e0abc4418933112a0d22129c6731d8a03a476987171dce1dbc0c68eb906ce08f41a48897123a21ec44286771d3e0c0c77287090daa094a33bc09f00be493c157467381d23b4c38b8ee70ede063475c8367047a0bd417882f71d3e3b04772805f0daa0d248ee827684ab19dc339823d10f2225413882550691201617882fd24323b1238bc7d11dd10a9e09e80de84a709dc00482ae800f063475c87171d8a) (q (ReplayFast.packedGroup 6 0x2b7c19a8f3f19e203bc96d8ced22fe33bc31b8c8f106e250c42992b2a5b701cc96d4f3f83b22b7c19a83410ab6155c37f8cef01ca030479f52f59886338c0f4863124fe33dc979c7b31dcf19443cf8ee6a4ff178c3d783e71d99115622a8cf724fe33d43fa92eaa4ff115467b87b30ca6076432286310bc61bc49728adf0aa20cd432d8905120e24a43b5873b081e49fa972c1b3043e4b92920c65308d6157492052e58ca6103c972518b8ca6462a978c7b304a54bb637a8073086e123a973c5f10911094e329840f04a5462e208821688ab06cc3298c8b19c607643ca92ed25e218f437885f5044619ac294918b15be0cd422a8945128e247c3b5874119e2156c67685e700e64b4222ac7af0c92194c3f187e107be1d0422a821aa317088c32985f50cd614a43d78649259a4b9c2af856519da1f8c678918b19dd4bc63ef87fca5df0364015458b8ae6162a976c7950366194c6458ce303b24bac67a86310de24bb456f83410aa20cd4736910f220e1bfc24b85f70946175476887a1052a1be435f9084a5db1ebc32481b3043e4b9c3f18945128e23f432b92ad19d94bae329863d0bea088c33652e98a8e3d82973c1b3043e194c1ef92e58206086a226c59b1922113439c52e380e604da970c80511594b7e48f876aa5bb1bc488752db991a04d496cc8c9127620e296bc43722794b5631a8c88a5a7118c24652d1918a20d42468135026e118423180eb018233c48c28ceea59f4a6441a47ff8c6e1ffa966c22d23594b2e21b8486a59306240fe52c78c861904677843719e521e60c48878901b003c47d880ca58b18c40f392678c96499a244c78d09114a862bd8641254133fe0608cfea5870a8475f48218ca22082960c8ff1286214c0ff52bf811a06dc8ce52bd836e175295dc1b703b54ae62e881daa56b201441b52b18dfe415a41fc8b7107d4a664a388d8a517457c93ec04301bd4896912876a96cb0ea45b2445f8c9a088c22f52259d72247a90ec60b0bfa07f2645cc8b22f30e940ec516d8ae617740c487810c6a1632648c57b2449323e0608531026509ce2bd8272991b1bd42f3807308c614dc2464c8b87a23364642c39f03b1320e3b58925924e2492640c6430fb92d36226859a89eb15ec320878d09e9239e20081bf03e2194c8b6926b043912262bd86412515115608a8cf083b311540ec8489045e2d341eb83a11901122664284550c9a239c641848919221e7c3fa87b31dcd32260c181fc985b15ec945425f8c9a100c3fa825e97971ebc4edc3e710fb19248bc44898f2a19241f187af0fc625144a388ab08aa076420b83a7169a08b4244445583b2115420d887d13b6324243ecbcb1912320c22a81d9191e178c322863103d2196c47e88ff128e250c43e8853185a07f41109299169932261e68454990f194c0df81f104392b3603889dd8dde12324ecc1e924f9275e2e885cf071d1ffe06081fa8b3f12fc3144455991e19146428bcb252a240449d88c911fe250c42986310ffe32443cf86510bc61ecc4738c8307ba07a48fd81ff02fa10343f987ed0fa21f4c3ea89d707c230b43a78c8b0a7211545a681830b3e32342dc85ef0b46321c21a84630dde121a22ac74b0e8a06fc05b879f0ca207644ec89dd043e19dc1c98acd06a609e418a80c10d46468c10e8c8908aa189428249d78e76241448388b311fa251c46c88a110ba19140ec8417074e0cdc5a68acd043e19dc3a78c2d0686322c48583b50a7216cc90e48e791ce32123ffcc8f0c8a32145e5929511fa251c4a287ff07c6320c473c3d1073632023ffc7950fc60e6c3d787fe83b32f2c4738c8303d2275c32681d925260f5c2eb85ed190232341c6c1890c6a1e0443c438b8716174c1c649d793ae2f2a940d2810f5145e68bc820a93b71e7c4ed49d783b2323c2f186450c62196c47e894711ce320c4eb8c2d10fa324494dc79f07ee276a92ec1b70be207724edc6510fee4a6a43ec7af10f9275e0ec81e90bc61914318865b11fe250c42989d7169a4a640fe49d783b206fc1eb81fd190205f40c481dd0be23232473c3cd03b1167e0be818303023234640857b0f1a167a46fc6ef0ed52086201825e83b332149588821185a192c0ec864d11ce17d43358c85251e32441f288df159a0d0419b901d07fe275c64148df8f2a14a48d685650abe321c6448c8b08c612d43a088df0fcd20860ec864d0bea06dc642925d1906208456689d78c9a4a3c64886490f2a0f8c3d783370fc61b9637284169043321464181d911ce19348d68c870dfe1bbc9478c9107c6102c81c41d9990a076495847ff99060f446404489866e2b320eccbcb191e19146429295120a241c45988ff1286214c47e894710ba18c495a8c2d03ce0764566839b190207fc1e88c8307c2083408e841683b304640f381b70c8a321494a8901127623244828907116623fc4a1885311fa251c42e86310bc6275c4ed92b903fa07fc05b803703b20774036808d0be2321c646818902fe32041e88c8307c2242c10684170b6606bc075809b064a003c0b387ff0a5224fc2448821086e033295cc645252a23fc4a188530c624ade0be81fca56b2f2c32981b724ba320c322929511fe250c429863123f605f447e8947128a4ad410d8103121222dc41f8acd01d606dc64281d903ba01b42fb8c870a9a0cdc09a52b587be103c64887950f5e) (ReplayFast.packedGroup 6 0x4002679c5f119e511362bd844c90f318d443c5169837e49ca8b2c1bf24e919d632586749dcb18d477249478c8a4592400c6b31001250e1b1920c9283194c8d1493f8ae6465a49dc645232124e63299168926707ac93f492b8bb649e2493c33325b922063168880923b0f9c8bd49118c8a49c212dc6b704b5241e322929491f708fc92b48f98d5e4932258c37523850a3614684b091ef08f48e248f584464622106c64b041909be11f826e8cbf191432f434b84860d2a1a4c24306910d36121834c868f090c1a342ab84820aaa156c24105590abe12082ae888310ac22044438856110a21fc42b087d111621584448b1f15cc2c745118c8e14422c6c5730b1916262b985888cbb191432e47e38c921f8a104c64b0411083e325820e8fcb19243f247e18c921f823f4c6490fd1145e32385168a2b191c28a450f8c8e143a289c6470a25097611e825c84af08f412b48cf920e233a41ec907107921664838858900f24cc40348459266211240dc933103523ce4a092109177250445d486b928221aa469c92711a520ee493883a8b6f24ec2db48e3927624e23b8c9430ee121064a1884082df250c0b748d192862342466c947119922864a388a0915322a447148c39152230a408c8fb102120c647d8830903b23ec40e489d923a2272423c91d108d12f649f84bc91e324fc90b48a7927e229a415c93f10551dc649587708d072444341460d91f21832467c8f70c192336479860c908323d430645b791e216da25ec8cd0979204646784bc82df21040b7400f9022003a403c807001d4ace3ca89db8f5e07ac4ed52938da609d611f82748caf191432b420b8c96082a948c5e50cb3191432c528f80420d6a648c5ef0c7e32423f3c6490fcd2d363208b4c90eb194443a52638c9a498a13bc65304ed4a36328928ea39b193494946d1807e1b428d8c6c92361470612591cc86f70dec8e051818ca246028c6c64f231909ae122826a84d309141344457885e115a22ec42f08b91de62bf8778a2eb09248ba417b8b0205ea132c24504c9099e122826684c70914131466f8c9a19ba336c64d0cd919ae326866a8cd3193433445a38af6168a2cec57b0b3916862bd85a0899710cc2654459885e1162769c0a522b5116e217845a8a43193c29046718c9a19c223bc43108ed0ae612482b88a47193c291451f8c9e147a292c64f0a49149e32785268fe719443f947eb8ca21faa3f7c6510fdd33be0748ed286b7092c1ad421b8ca6086a10ac6530429085e32982168433194c10c47ed8ca21fb23f8c6510fe1321e2f98cee8803100464352438f32490a33fc2490cfd1c76124871ca2ff17cc8bf51738ca645ca93cc54325d948a60839184a40706fc205821d8ca60872236c46d0ba9400610486090a213cfe25f85028dd309ec3744ecd8086023a762c40f1dad367e3e7850099ef1a4437c4b4d8af61e245a648758f3a21d267ac64f08d61752679c1dd03c206449544cf18ca63b12677c64d0c7615843354ced866a1daa45ed2031179235648388d499c7079c0fe4cd9836e077a43dc6510f7e21ea44dc89b090d03f63228d9e81f303e407e802a991712ac25486bb2451310e0d992908cb7191432d4b658446077256fc63b0aae13f2507c301221d283632581a90415251631a818323f52416129823291bb14cc96948d98a961daa464c24524f109568bc8254916f1edc3da86a2912b24ec464485d921247ec42dc8b710b5214e326928c8b3724cc44a44978c621ebc0f483e709133b3422ac5a90b4e21f212ac1d916ca322c67181e903b21154621864b10a6095467a863d0de217d43fa8cf70f5e0f9c3ca87e3128a25244a689471286249c47a88dd092e2b7c19a917b10fa03ac07785a90b5a33c41cf8cd9091233cc31a860d0966460c67680730a9e4b4224bc5f50c9a08b4966866b19da14a42af856519e233bc3a084631e7d095622a8c431916338c0f481d90caa18c493f8cf70ca21bc40db879f04aa08e456f83410aa20cd481090231be61bfc24b85f70ba909566458ce303d21154621863124fe33dc0ec85e30c96196c48289070de21e7c0db892911fa251c46c87b30ca2283450781190b3633c429c921b0ed61d94390840d0fe61d2c3a2885d19da17dc04690012566143c25984b519de158c27e82552392112414886f921394ace23085d50afe0a6c14786a31b461afc6ca50018c22190c2ea8cef08c23cfe25a850e90bb322c67181e908aa310c318927f19ee166c678853903b21bc42f1864b0cb6241448389290f66486c3b287210f3e240449d88c911fa251c46c885d08f2118c79f86ff091a143c21a92c7096612d48008cef237a055427e521b8f3e194439d840d0fe546f63b2850f0e42486a800c1d90de21e7c328829b0512408c3b590010e760be43f9459b9916338c0f48455188618c493f8cf70f3e06dc328859b0bee0234235855d095e175425486bd0c3a1be43a4851e8b37322c67181e908aa310c318927f19ee07642f188530c96196c48289070f3e240449d88c9125223f44a3885d0f662834676854b1e7e10d4963859b19e610dc6778559097e1f4c27e459b8f3e06dc328857b0be216742cd85d5091206448e6840d13ad3cfe37886510c96121c24785b304160f7c14d91bc90a711546218c8b19c607a40ec92f519ea193431e86f10bea19b4334822d0a52)))) (q (q (ReplayFast.packedGroup 6 0x1fe41fe535d87f2494e081821a87fb0ff433685bf0b82494a1fec6170c2a0ff49ae83fd0fd950960c08f9aa8470fe410d46718be6159c33854218dde349aa0fc1831f3550763779056a837079c50654198aca19baa0bc0c10c6e07fa1fdc3fb0fe14f26319843727914d7e231935ea82350447a182c3218150568e38824a82717043365411857a0b2479a540f80a25036364826aa813178ca04535f80e24d7aa05c5fd0cb550262ee85eb175d501e319858c8dbb1b7436d85d49183150446053098c661374984858c85d71b14175826aa80b10dc2c554038be619b2a00c5510cb94fce31893e78bc64ec2671c63119c54f6631893f3120d466e0f481fe97971e540d481e717952d9e0f4838c834b466c8b641a1834a00540d0497ba6661a8a4bcc547018224ea44fc115230d0f2e31a93f322d503b69f38be3079608a40768c45253634145b681a903ce1e545e583cd19cd21fe009809081db2f8c1e5822904624f9c3fd887f0bba1e549ed897912f62a5c59c81e727b22d9c0c4818702fe0f345b187af17960f9c48e81af0fc603b4406894b113e238c3d486f107552d9e2ee86350b1a23b48cc885b126e07ec3d480c10dde2da48bf8b66a7b31e04a00487fa53608a41188b7115ca312443f87811d470f5c6704ae38f4e3d8a43fc1a903ce177c0c1863510fe163447288ed236e216c751820887974f9c5f193d928062db468186310cb623f44808eb9112a4a6c68287950796339c24b87af188a1f8411283f5037e1cec3a08ae31a02154408a821d0c4a149c230846b159a33e21e5cb6d07960e8466e540397c64f9c9ed8b6f22d623fc8cc916d28030f5c5b0400f9186003a9ffc04d01bd4ff625f81150a4d4fee45c8440a7f3060c31a8808a7ef463c07e53f5830618d407e93f391fe20146714809901203f29f8d33f0a293b360328ecca7df10cc31453ed80e604d29f5c909107e04d29f4c62d0cb14f9e5f18b2307420f5c5ef53e58ba608729f1c27900554f86026826aa7bf1d3c3f9537581de4dd428953dd81de08229edc3a903b14d9e0f59366a7b34f645b685e51a054f662ef85d916dd4f5e37881d8a7ab230c4394749a1fa161c7df47438e921d0c35153d3a456483c3ee819708b71b0c22d53c18fd61fb439d83df278214529e8c1ef021608529e7c6ef0bce1e5432484b508c61d0428788db253a4f0c4a686030fc14f360f3820aa79711dc2ea53c98b124c2426f53c791aa253a9e2c58925574aac3d4533191b6252c99853c3912a16dc24681a727514f06470886704194efe2db894aa77b21448db929926f74dec10453bba2be037a791c36d1e454ee6647875709b94ede3638456a4cb0d3c93253b5898614129d9cce32763463c32d53af836a024a9d6c0a301bd4eae3df87f2a75301b40f053a7836e07829d2c46b0a3d4e8e39588b70fb948be31f922f0b3a1dec21a9272a743181c26e539f91c62254939539d896a23329cdc04f08b14e662e981dca72f1894281539588c6495a9c9c62d0bb214fc21b9302a6174c2c2c6539188ba1b0c281538f843a0426084810f005512de25c84b70d054e360b08505064a1c843b6538b8a2a4e26090876a86af0d5c3bc53878b7a17440ef5385823208e28ddc0eb024246ec29353838d9624b29c0c5d303c14dfe94e8902a6fb06cc0f0537b8b6614429bcc52d24ad4dde3a085150a2616cc9bac60904114dce3868738a6e31fd4978536f900a07ea9b6d29d129a1f9a460c4370c6623042c5536b81de24729b4c73b0fc14d9e1f38a0ca6cb013c22d536388ea46a29b0c50f253e1f829afc1a901de07244279000a6bb174c10b535b837e4d5a9acc46301de4d64800487f90fe16329acc89509194d5e2058216a6ab06fc3cf840f071d4d4e2f4877b0b4610d43d3848ea6a3188c282534f809202429a6c0b70a094d2e3cf840f0fe54d26075821ca68f234c42b51eb8f6647aa9a2c06101214d0e3ca933ca68310443df87eca67f4a74431533d8e821f8299dc0490086140299cc40b07154cde02580dea66b130435153338f360d4c3bc53318a1e4cbe30387e081c7457c071532d8fea4bca8c8c5ed23214cae3ca87e0a65307c410e53278042067297dc1bb25f5400643088db20014c962c387a8a6471ebc38ac7950fc5147638a851d09954c862358520a63f012422c52818dde4a0298ec4c10c514c6e05180e6a633041c2914d9f9922111c6cf5317820e05a298ac1a903ce0822989d19b0b114c463e68628a61f18c432d81e711fa46dc104530d9d82196a985d19911fe196a26bc4370b16135c984c8d311d54c1e316878125d94c160758512a607162c8cc88ff0cb1226e31984371136162a40ac50f0eca205449449dd88c62772980c1b900554bfe3128526a5fb1bbc82552fb86a205ea97cc6c708b54bde25f851ea5eb182428852ed8cb2466c2c652dd837205ea96dc3df04391a0e4068682a4f31fd493c52d18f3e1fb2963c6bd08b54a563a9850e90ff21fc0e45291814e039a939d2730f5149fe02a86cb04d549e63cf92758f661fb2939c5b1090d49c63d987eaa4af12d4287524d8c624a4290bc05308b546f68de80cca423040c200520d897e14828e2c7410a1d470e35e8456a37b201c4124be384aa2f8a8d1c045009216728cbc1c100ce17528c8c6390cd146260df8940a2f7191c8de50018c8e) (q (ReplayFast.packedGroup 6 0x104c30c85cb0c9a1734329860f17ca224c1e887d3047208dc973838f06e60dd4a858d971c4a056ca6985031bc22bfc70f83e507c6317a449c5cb0b9a224a5f2d4f108263974a7a83db0fa639ec1668be52a8139e602d954910e12f9673d86190c1e056c73c850304aa134c5f254f1882653d408c81592a7a53fc01c841306ba369414a805b2a3601dc40c886b29e2097416786b51d1a1f5c749551b8c9a194ca8d5549903a01daa7fce33082619342e686530b7653faaa3c68f0e7155160ac84132a8319342e686530b765504a7e5543859e39eaaa0c5cb0b9a54fe1ba838eaa7b104ca89553b851e0762a9cc4130ca219343fe8e0a9c6f54e42e585cd1c6e0bc46f882c31bd60dcc1c755399c161f4c6ff82c705e637c2a88d5110631365e6cb8e15052a366a6cbc29b051e365aa99c29d1d0d52f61478e1ca7c70504a7a4e6b8b92173413c80ff00d5398e11c814d03bd3986a998df485630ac49f14e5f98da10dc6334e1f9c3e0a3c73184d11b69387e6d784d11c4137862e485cb0b9a16ec70f828f1cbd2bfe2dd85cd0c9a194c11b81df0c1e186457f815b029a52f420a860f0b7648ac3288e6b1bc239847318db50b0e13446c54aff8ca2193432982391bea0cc456583e115fd38de2e585cd072538367068e15050238da706c287051e3832a9bd5171bed54d644a92d2aa670a1c6f655318c9a194c11b552f808a024aa96c1c300ed54ae08d94f780b601da61bc64f0ca219343298ccd186e32a4a7b8cceaa5353d46fb55278c5a24caa91c3050721542e32886532a1619443299523186654961f38cbaaa47194432983e107c630f2a90c14103bd547e2e585cd06220e42a8ed1ff1091546e0e18236aa0f0174a83551985f20e42a8bc64d0ca6056411c5515813e0aaa13ac05d04e9544e328864d0ff953ce3278653014653caa88c6e30ea1543e43492071091543638482aaa9e704e4a79550b994630c4a84c3e5195d541e36a8274aa0b1cbc35155038c9a194c11b8deaaa03079c31881faa9ff0dfca7ec1df046d53ee2f1865ea7d317649f454f9a5821972a7bc49717ad53d63268653047153ce0308116a9e300e412b5247a48e0aaa732c5f50cd938967128e65052e3852712c28f053a38928e8c3f92852529c04740cb807611048e880caa9df00cc8ae54ed80724572a75c07b29d3230c40f54e7813a0aaaa14c3f9285153962fa822d24c5538e23185330a21538653d8a790055537e2fa822f03b950a61129428a9bb045420054db86d60d8483c54d986d60d848474d798a8a14e42a58d78a9af3e6c1b58ffa839b3f5c1b590a080c7018c0e694b2a9ab114427e54d389421af4024845ca9a316348c987fea793176c9e454cf8bc214cc32c40ab82e602ac01554cd8bc2197aa65cb8f19222e42a64c5a50b661964771820aa73f179c377939ea98f14e43a094c50fc2169c2d8865926fe143aa62c94d129e4a74905850f0b4a1962909c76f24250b5e38986c505ae1ce2a61c6f10dde330aa60d059204e1d8482942d585aa013407354bf8dde26aaa5ec14d02b613fa496c6410c8624b2a5dc6f1198152e63788bd2a96f1bbc64b54b588f21102a59c045012952c619f80e499cb004400e819e95bb2b745f080c119c952be3778a74a95b074404754aba956152c2a28a70a95729d429a8a82a5db176497654a9907e2422a53c221042d52960608136a947155c33454a1845e4732a4fc6c904c92be6a4f80c7017e2be2a4fcab30186300aa4ec04d04c5526e8af9336a93343b41b1836106be44647df940f210946ce32087892366483aa4bc1e910f1525683a90a50582420aa49cf27214a0b34841549186ce3f8aa47d0851e520b34853548d86be3feaa45c35f20ed44ce38e871922ea18a2869d0d321f20af416082bf213244cc1758f52a9130b147ca5487a7ee2762a42d0ed212a0b2c8915483a906521416282c31e91521684782c71e3d520e863906f059e3cb285cd0b9290643a415e908ea9070b041629078a90300840d150b9a18e42e4165906ea8ff457ca2680de9f4351fc849836f1f4151fe1b6836b1f8d51f6a3e8f1f057a3ce2a3ec2c3057e41e2a3dca09134602fc4ae54799e5a42e4164906ea8ef1b1413254758096068aa39c637018e0802a38c6390bda19b2101cce9017e2bf20fcc1f90bfe080aa37c5e30cb551b628985fb0cb151ae3178658a8d318bc2a28658a8cf013c05180e0a8cb01442d1546380a201542ce54618c6207faa2fc863253a218432580ef08c616dc3008510a8bb181c28753c7896a1d0426e93c70fc1516690794592455516e915920f02ea5166029819ca8af1ecc31454558ade09cc2b644c7898e00aaa29c5250a461744a28c625043909ce2f78272a89f1c44265544d8096013c2ce544b8dde454a07cd43501f24686a1a821b043206f48d05449a5461fc2a23c0fb288b03fc01542eb809a0baa927d24f254b1fb495287eea887179432d535d844a4d72a20c62309f950fe0f88218a87b17042e884aca877158c255410188e604042905439859641c2a1bc6970f2150d60f681b9042d4c2e316930aa8674f5422052dd83da4b72a18c7370a0950be16482cf1f7550b628d856ca85717741c653018e821f9a94ac1bd260147162a084b508c6471226bc541096a4a5426b542982060862a0cc63b2831509e2af866e87fb) (ReplayFast.packedGroup 6 0x1ebc3a09360a9cf1ecc3f692a50b7e46caa6fc5f30ab619aaa5ec1bf0816086aa56c1070e9e1492a53c55f0cd616f42e085210c4a0852a02c6332809528e34a824704921a6c3a8831aa9431bc43778b5495f310d471b4add95f22b72460c5db11814c1e2f193069137176c44d52ed857e539a909c04529591dc61b192128af318b4976416f8af205ba2bbc5770ee120462168810897b10b425e540f8db248c29f1c63b29454f1e0d994a685ab029c16a5303808e098a8c5c1bf2315096e11e825a91f300ec47c44b1849612c295ec5d90c5a4c0a28ec1b30a390ece2f683b2a4df17d4a5043fd84520ff2933c385281d2d362f78b4ca4cb1ebc1f18714a44f06dca6f51bf8e8251743f24ee583120f2a6ebc3b5114a228c43289491bad131e8f1820c88e714942918473098d3b8e32b854b120624943b64ecd845e51c228ec22124dd12562bd922688ef14cc231850e815f18a4057851c80cf019c24a84769d1707c432987b90c8618a2740c21f0366078467892a89ccf12d4a714e638f5e531a730c7fb28e1383621784310d261a2c2f78e0c9ca31a4c34586f89c93093ca474e3d9ce238a41b38e8a9c7314bc9e34adf885e10cc56f4e378bda18e49074e2b886610c42af8e25820e1482710c42f086618ec2b284fc9c3f10bc21886930d1617cc2b38e0d8df2129a702c5631b8d37de7d0835f1f4d37d6377898c9bdb10bc21885f70959375e0f58dd587ce374e3f18dd18b6a082a6e7c6510afa10c46e6c79f2579372e3dc86289b8f10bc218808d0bee12a26e2c62d25824fa26dcc1bf072536de7c683671f0d36d652b843714bd367653f8a77086e2a2a26bc4630c6e17a421b81830b16226c472929909ad0ece31c859c87630ecc30583b09b37177c7724d978bea4a32244c1e70911364e32e8ee3041931062fe860b24cd30de09094f697cb013c36191be860b1c7c351428d860a172c2e69264847f08fc1464aff829e3b321d1c15101bd0c4e12482b90d3200aa188c01701cd0c16188841306ba0e8c6c981c31b4e0dfc1c18199060a38746208aff1b6e04646fb814d027636746dc8dce860b0c442098d931b4e0dd41bf8be5060a365c7128deb051e37d2182c653082617342e583111b26369c1ba839106260c14a8f8be503320e0c1bf81c307b60d7432681d91b6608e40a6811902aa366c6e38e2b186e38826cdcdb71b6a366c6e68db9806638e26dac2bd1b9639447248c378a1a30da6d9cdb31bd5364e1d1831108260d7430785bb074a36d41b9837706ea48aca988df70712375c6f58ded007a36dc12e8869240e09bc02e805f1b2653cc6e24db78d4a1adc35a86b11d023a2c02791be9b6b0e941d1831108260f6c2e5864d0b9a194c11b8db5009a37dc5f28391060a07641338df51be21b141608dfe9b6b104c3268653046e37dc3268653046e172c2e68be507220c140ec95031b6737d415e8df095ff52f457f4dab8d7e3126026826695ff387472e829515fe36721d1c3110826172c2e683df071e0dd4a858da7074631226d3c64d0b9a194c2dd8e6303b931263288c4907ca0f845c64c498ca2194c59e83e316953106209952895ff104ca9b48939bd637fc1658df48b9338742e485cb0b9a16ecaa18db686f3395c1618dc28623224c1888dab1b4e0de46e682cd1ba61f4c6ea43799b4e36ac62083111126104c32685cd0ca616ec1bc8db315fe1f4c20a8e67059e38541bf8dd1189136ce72e82cd1cf61f4c73f43799b664f8c1bc94f09b4f36ac62083111126104c32685cd0ca616ec6d38db5082a36e46d9837f046e3746a9082389b57310444984130c9a194c6d595191b4d36ae62084130c9a194ca8c8c410622224c209864d0ca636acaa282389b5738f47068dc698830c444498dc51b5638dc6fa8415057e37dc1858df08623224c6208dd11b8a36ac6fb82ff1c0a0c447304e0586160c5c1888df11c0a37b438486d529ce54744414dd1882619343298dd11c3e54660a382389c3f374462088930826387c6e74dd19126104ca8c8dcd1ba20f6c3268653046e548ca9d8dc69ba337341ed8dd1053a0762a8cc4130c9a194ca8c81410471546620983db0c9a173432985bb046e077c1bf951886f30de4a8f55199b2e0762620c3db07a23102624c4132a6131063288653188231241f08cea98830f941f18c409c7b0b0c1798dca9bc31dbc1a64db39b6637846e38e15057e0c2c7084de185920b0c6e6830b1c7936ce6d38db51b5e0af41858db29b4b0a4c16481d8912754e41ed85cb0b9a224ca9e8de11b4a39bc6e181d91cf20b24a8c8e329cf339bc6e182bf1cad3696a9c84132a2e54e420994f5082654e4449953d1c1a37841ae864d0b9a194c2dd8119046e070c0ef83831b863a4c7198da50d6a00e471cce7904b93836a7a815929e20de45f24de19126104c7068de105f238cc1408e389bc319342e686530b760dfc6f04e0d9126104ca8d864d0ca608e411b95231c1a365c36f83891c4a02348b88386aa470f6c2e685bb06fe53f40ef551baa6639baa8cc3732a4553fe0f58a0ca9fb1afc92d4e258c9a194c71254f18c9a173432985bb29f9496e02382669c4b074411b4e1f8c9a173432985bb046e545c92d8be49bc308dca8b81de97cb172c2e695189127104c4498db9082a36d4a8b9540912753c44498e7f15ff10547374893a9e2))) (q (ReplayFast.packedGroup 6 0x1e9c6a4c7d1207935163d983e11a92351c8b595a10f3e240c39d8d45194a2494a5654b9a97218f48d69618ac771e3492a5639880e58de94685bf24e958d60c38682ac671e141ab563187a654caa5cd4b9074e58be1d28b5ca97352e4b16c3a72c5152e61e883a72c3252e4b14562b87362c92b14c39b074a2d3ab13c0eb230d52e6a5c8909116a0e945a883e12c4b0f6cb11d533082d52e62f1890722d6196c598862f0f1a324459654ad8de20ccc3b5497b8f6625ecad041c188d652b2042c085038252e2b10c74f1849587e68691871a1d58763c28c40ac371e34648497b8e8a1d2c3c68b4d12f535161ef83e10fe61d3c6a25619874a0e9c5aa53c599720e7c68f447b8bba15cc3d493c5126a24f4477920b08f61962b0bc7a90f2a5702b0ac101243d584eb0785a2ac2323fc4028ce2ac1f05f4671560d8096067a470c8e110ce0822b05c06d25a558261d48cb6a41b15649064e258ab212fc2308e24ac0f0ea45e85605abf22e42b01cca307522e026a2c54b0a7235126bec54b0a7235f2b00c94b2bff238c3d455fd8e2645d2afdc45309fd57e61d48cb2a5c3105c97081fe8b2b16548fd55f780660972afac3e52be71b94932540ba8161c529c8d39109fd57c62fd81fea73713bc9cd55ef8aca0aa2af6c637018e07faaf5c1eb1bad57a61d28cae8f1f1e3caf3c4510b45579625f85590a05578e45a8416abc305f443655df8656105a0b3c32502cd4ac637792b0abbb546c81155db817e07faaecc73b2b61575e1d28b5eab97113c8d1944d28c6015a9cac3a51641478e8f1820a8a5714ac9ca53a1874a0e9c5ab4c419dd2568243ec5e307ca1e540d493a1188223f4ae5887ca877111c046943aabab1bc43778cbcaba70cdc07784c6aba3155c33555cf8ace0aa2ae6c4511c6d54be13c952eab9717fc32d552981de54a254fca9f0a7a153c5ce4a9f953e14d455144cb8aca132aae4c5190ba9571e3a795a0a7571e7c9d555c5a0563acc1488ffaa77b03bc25a93bd03fd570e1f283ff207d232e2a088ca90f317743c081e710f152ee37794baab8334841cf8cbaab7f345c1cf8cb0ab7b1bc43778cb0ab7710dcadd48cb8c6610dc37788caab771774319858888df06d423755b98b66082a236c7a108d956de6c892e71a6d56d6327846b0afe1e6c2ea55b3a346077aad8c79f2b5f100c9d555ad8d86115a465c5e7119556ae2f38633086e16243d38486ab53131495153c58bba4f12ad3c79503d60f9c3d787151292252c45188e30f520d8c1da52cb8a824b2a820d0411729235e2a480c311ae470a939c5f30ab619a2465c58911d64664465893724e5410621b9040a4ab17b492a55a58be611ac2ad84a8a46b10c491a48d7826620fc46b42b3898a1d1c159871eab47188cad0c79f081a1fca489c6eb12250436235810ca3871524061872709b9410682091c320954cfe325933e8b5716ac420559f8f3e1faa99fc4b501de14c499f82090b565676420885eab37157c08055999226345aacbc0eb230556562af82a8ab271e7c93855919a124acc690558f896a4632ac6c78b0f0e3ba2ac5c789245556269598d76ab0f12d494c88cd2b0b16ac92b5583ab0635041f28d58ab070f841f38d76ab030e845cb4fd99f7a3f743b08fd8aaff1a2c34986f6aafb1b7437b557b8dfe412aabcc3df264555de1c9838b0f360d6a552cb5b00e62a92abac6ff20854e0e02a9382aae710dc5c45571896a46344a4556f80a209a2ab6c7270ed955ae25186fea62f157498b556980a25542ab3c17506b555963d0879b22dd558e2f6925525f20ecaab0c727092b0cbc0618f4088df11bc24a555f8e3a18a226fc7130571136e26d85fb09bd557675c8714aab71bc4a5b52c789364b1a58dccd3066a2c6a968c3a916c131262df85c1071d132e2af84ca87ef1fe41fb92d085c31b241708c48aab30e2c1c981bb06b5555e1af8fc48b7716ec31446c18d821b0c2d155558bba179c6c055538a5a51aaaa8c6c504d5553e083849eaa9b1b24134554b8f2a54ea089c64f08d61252086c10d0a4a044c01543f187e24602aa4c5e30c5e1e04989554587ce4c8a158c32105620c7aaa1c0ef27814c4e29f843726261962aa0c5230a4e11ac2b854378d0e50da226c5ef089954f68d181daaa7706a44ed55398dde4f0a489c5f30ab6244aa9bc3330656076299fc4b501de082499f8510aa670ccc19681d8a74346dc75c95329243247c4908eb911a21f8c2fe93a0a3531e8423891a8aa670f9438a860b141954c68db8eb9041a182c38a552983d60f8426348d591aa24a293ac7f524e9548e25a846329e1548615c868704d5547e218857d0ba91da63938768aa3b19442bd86410f66457aa8dc2fd05f21fcaa5cc0ff04f252e2a4ac2f305e20e4a8a7d495221b443416582bd21bd443688982c52181436e886914f0582436a86acf430b0e3bda85ed0bd059a0afc86a50bda1f60b1c85e417b836205eaa8cc5b90b8e07729ccc5bf273101ae0da806aaa1751dc13286c90fb9540e77e8ef305963bdaa7bc24b048e0e42a79c5c50afe0d6c1c850ef8b0e43ba95cc5bd257152e6237806a9bdb02347288dec963315242a2852f163146362b98633108102064d989b5005501fe37794b8800301fc0008080821b04348c6543f880a50faa09c2190436185ca095321820e157499054f18f2a) (q (ReplayFast.packedGroup 6 0x1fcc8c3873b17262d4c29c86f10ed641061949678902b15e43f5966902ce57bc5cb8815173233961e8849717012056266878d29961bbc2f389851312190c5cb86310cb623fc402854b102a179c318865b1202225447188ff100a23f48db858303ce082c10694c90b6a06bc0d6848d090e1ea421a80350d66168c222817d1172540404d88f0902b1ecc3c693330f3e261c4c5864307be20522bcc7eb0c8659a40b38579235a159493182a90b7a33940d090412c12060c1d08f910a6a48a468d50418742345a672c3d102ce59a42bc87eb0c8646b4a0c87f50aca0aa4a0381a92cde060c0d486ef0dfe3e4c67294b31d5e01d4b2c497b830616322bcc1670af2598a2fcc0b703f115e62bc81a902ce0f44ac481672cd2596c2bcc97b0af259a40b3879f08f217e432881e70dfe1bbc6fc9041197235cc03a81831d5e3e4c8cb94b2a08318c407e83a911fe32dc4028c8892f7059c3f596692cc659c43d9878d26661e7c32180fd258a0ea447f83df13da27bc40288158fe62054774493b874234722bcc1672cd225ecb3987eb2082158cb04857903820ea465a4579830624ec3788cb90a721e9c2bc493b83060f7c3d9879f0fe617ac0f396710a7224ec95e904b016e10d4a078500a083079c6b093f91abd25eeb3487eb02ce25ec648878d2cc925ee6b080fd074223fc68b88050f1a293c52987b30c8656843a5874526661a8c40ac4512c251fae0b3897b0c7a46b48e28b91171e150437787eb173220545c9855f0552410240ac6ef0a8212d423187412a4620545c087272c0b0f4c5f147eb8c7a46b45c786ef0a821ecc3fa928d28e219bc2df8b950abe1fac4658b930e761dec25a84630fba1c8440a51c582ce58140b3897b0c7a46b499694070352192c1d485eb0dfe47142a086ef0abe412a8e2ccbb196a1e548e25407875232c24bdd40712f6059cb348b971732125cb1f8b8092f7501c0b38b97172225ec5ca8b5302ce178cb3486370cb623fc8cc916d16ea059c2f196690c6e196c48189250a8a1bc4b24d6672cf125ee0b3940716a61904b348b970bc62e4431b865b1202225447188ff100a23f48db81e70f3e25ec5c7853f0dea592410594c90b6a121c24687a9086a0a6cb3d877b0b4605f40fd567b8c6e135477156498f662e5c1ef87f30dfe59224bdc987131625ecb32567987b62f8ab3bd15f01cd5626ac48d40acb7580c1d484971975501ea0381672cb658fe1e89664a80f059ca0387b30dde59c423c86ff2b8e35e2a03c1672cd20e843d996772ce659c41ef85eb03ce03f447f8903233224941d4879f196632dc3f985450306501c39d893b257a1e9cb1f5677acee299c5318d6112f6347ab3bc79f0f664b141ef87f32cea598c1d489ef13da25eab3ac6ff19621bc4b245673a58a59c61d48cb8a38b15048e28741096a118c46d93610c0616da8f3d22b0b4617bc8f3566f9aea4acc69f566d8a9615146ad566b91460edab34c1672cad599e194956caccb598c5a9839f16e9598e1d0966187523252b2fc0152cbb1a241ad565b83520ea4b2cccbb2566328ab2bd607165158c601986b104b957760ba95b980a2068aa5bc43714f945c6036848c90eb21d48eb91710fb947de196841699870b3c8124cbd8fea50625ebc54b0cbd100e8fb826e82cf32f466183a502ce100c23c86ff036e1bbc82b87fd0c7a17d433581e102ba58c481144038f7211e41cd86ff036e1e7c4018403072652dc81c84152bb9059e65e8bd7074a330c0b395b90dde06dc1cd84790dfe415c3fe863d29ca17d433581e10a52157c0ae815120463c443e99051059a09541ed8c9319323284a918c9aab7311e437f8d972b7232b2a84c3e12a11059e65e83a517ae59540b38cc2acab1954b28c4792c9f1bfc3fe941c82cf18c448388ff100a0e6cb278903124a1ecc3cf96512caa1bbc483890111c6179c0f388fd236e082c2da87a9041a03ac2d98909116a225447f88050c624f640b385870a52121ab2ac3df082a1fcc39d96538dde2362b28c4790dfe32acadcc6ef2b71593e973925d2c9b324cb25c17d23f54be62ce92f92455059e0ff8417016e059a5ebccbd08f21bfc1d28cc32c962f5c32a839b00fe2f3482b88030ff9592e1d28cc3197a592c5ebcbdb0c7a53942fa8d970cd62f74294855f17aa4f3c5eb564b874a32f423c86ff0caa01fc5e7905707c255cc3fe56498e9e35e2b23c3e107ca3022b20c64301b61cdcaf2562580a2098a9efc3df27bd330e65e84790dfe330c1d383a516be52841f290392c4a0ffc5a85625a4ca58b44a883db116a588a661ccbd08f2330c3fa92b0998758b41e88cc303ce0e941d38b5116ba0f8431889472c4956e61f09573881a40e2a5cd573170935e62b48d792095330e1d283a7164132f6661863d297217d4335855f0a5246b46cb94e52c82079c1d28cc5197e32f43ca83e50e821f9c4a6894f253a2194adc9256ac8b3acc7fd82832011590e1e98254a817178ca054cc3a9724afc66152b78bee065cae54d45a56e48aa661cd4507a2330ab20c3a517a5502e45588b31d72482ca05563f89aa1d92b1ec1b70be20782b0cc24b048e0e5281ec6410af61ee43e883c12476483a661d4b9257e330c6a2c39b074a325a661d4b925ce35141d28ca5198640f424b8cc4a07b306ca938c189a8b4b9c6a287b30dfe1e7c20690390fda) (ReplayFast.packedGroup 6 0x20c0ea85290ab205746b792d3118a231c44a92992332248c3a2817d031e162c95484350986141439087370eda0ca45f1474588c61bd49cc9651036e190c3d9840d2b4219dc1c9873b0dc60c243a283530ed645ec351872b06521b2c1778be28107539465c8a6314ce11e406d80d502a2053c09c8be32552020c194818f25f616f487f86250a6a14846b7416382d203fc03681b725ce0f2c2f384790876190ca72816702c618c432d8901112a1bfcb28879f29ee1e4c0ea85290ab2057437792d32046410465a41d581124e4421986250986020c95481d525f51e4e318865b11fe20140f3921882c705a407f808900da10ec97383cb0bce11e4321816718222f4431686f50a96195c480889525a6123460784610ab21faa07fc169036e0f2c21d8167274e26140f185bd29ee063c0ca879301fe058c1e58169087653940b38a67036e2614a7b944702c25254035802b098602d43139651102b1034a8d839282c75394533881481ff539453381e3032a063c0db898529ee4b9c23c864301fe058c9c884c3288903fea728a6703c606540c781b7130a53dc9d385bd01fd1e4e3c9816903c605f41e585e708f5322e3778ee294a3179c3218d6d0dde118c243843522f61cec3a089891ae903fe06a802b01fe01aa526d66b1291230631893b12a011e4e0b481e3032a063c0be81b7130a53dc9d385bd08764b9c1e585e70c8653940b38c13182218b4377854b0cae23f447f890325324664492858b086a1e4c2ac8c0f08c623048bd873b0e8230544c4c7b32b4123064d4881581aa04fc015806b84f201aa3c9cc130a9611e437f8bd11dc20a541bf909c8b1b4aac2c643cb8f260f2a2bcc5391ab90f2e0b385791abe05a421d94e51ac2190c60583cb02fa05fc0c381e319621bfc04486f1118221b42de88149183294452684cd023215640a2815d02a235747b890231e22026c07983292379205682585391aba1fae25f9391027214821e5c3cb1ac1020e9d3886d0112020c0c7802b098603549c8457982d24b9c21d81670af2158cadf457982d217c421d8579011a32442238c8a8af305a49738988887705a40b3864b0af220543f585e7087635a46b3863d0bea365c33585731ad614a42af87951aca118c3a09539266110ee3f5881502d2059c21d863d0bea365c33585290abe32f437793cf1ada4e9c436806d02fa230265ecd75197635c443686f508c605f444d443b8fd620542bc81670876347c6b9878111951fae40a816902ce192c65e863d0bea365c8d6866b1ac6356c6af855f1aba302c0f387eaa09b171c0da92828fd718cc65886f12b7e32c43a085290fd6247cb2447ebab0e1ebc3f5481582ce05a42bc904d102a47161cf8cb2902b059c0b48579209a17c48e288150552157c2949229073e4f3c65a522982d248a40b392e72b8111c623885d4a45305a40b38579209a365c40a51c582d2059c32092e7197a46b4adf504d8be219049738d1f1a32365c8d682a91a42345c294855f279e346a2bcd04d0caa32f421d816902ce15e48e28d67181a06960d2916aa38b059c0b48655087632f482685792a92465e1cf8cb68af3178c68c8d1d0a7e18bc9c984370cb205f44808895192a1bd42bc848ea09b059c0b48655197a59542f881b70af6178c328879f0baa1184377904d181a18c432d89010a9640da826c5e30a7e18bc32c8901206f22542f893a9091935e63a0936d24ad339636e86f8997b10ec3c9898982ce56fa40ac39f197111ee31893b2887711ecb28843a88f710ec0b4816708f620524c2c5bf270120566b492e71ae610dc23c881503c632e404486f508b255d240acd6925ce35cc21b8479032a116437795748af301b40f1447b8af218c421d85e70cb6240444a81e70f66194423c816925ce059c32581b70f3e205403686ff130a359caea966d091a123c6fc84610b6616c42ea847b03aa161c7c9498588f21bfc2f3853f0dde12346bc93df299120560b486310bce196c47f88052c1e078a2bcc43b02d2059c973857903c601b42f384792cda1bbc606946b120222542478437182115e60be8c0d2726304221dc169257e15e421d81671ac2358c24b87eb87a234e22bcc5790f274afc0b4457982ce1ecc2bc8cb10de21bfcab945798f3e35841ef96750fe512ee3a08c0e8877059c0b492bf181510e63d4836f03f905a60b3966507a205a2103c3ff1b4105a62bc81670fd6190c21c91ad171e1bbc1038b990f2a20545ca85dd17020f9c3d78715129622541f392630b7a159448e80eb230a2e4c29a874125a640dc826806d060205a221cc1670af2081c5cc966919ca2e5a103c7eb197a59a40b38579102a2e542ee8635172e196c480889511c623fc40287b30fd6190c1038b8f0dde152c21c85b30b6a121c3d4858719c510e65cb854b0dde177431a865b11fa46dc3cf8903124a240444a88ff100a4a642b989851312079c325820b04120f7c3f9873b0e9e1d945c9872108c603c4079847711de121c25984bb0f2e1e4c21a84390876141434180b702fe5402103c57902ce1facb348815172a177431a8b970cb623f48db879f25321ecc0f38563232e081c10680eb230e2e4c29c840d206d081e2d983df040e1fcc39d874f172614e428a51978fd615e40b39669102a2e542ee8635172e196c47e91b70f3e240c49287b303ce082c10483df01d6))))) (q (q (q (ReplayFast.packedGroup 6 0x872586c6c10b4648ac27c85ef26c90c162be857f0c3a187c1824aa5954a503c03a806f16192a965528b9e88bb1af422e55158e0a5452b50c4cf09021102b4fc2bb0e715a760ab80e4ad370d941b48ff8855b027438282aca36b12848da56999de2203c786569785ca0d02b4ac0df014a0852b49c01b0026024a1a5c76f069520c607b8831110d5a46140825cad1f40fc20c902aa25744ac81d866722695a36313821c8acf159c2f98668a46b08b473244a98bee48d4015808709513a060d981e11d0205160a281ed04295a2e08a823b29795a261178e6483ab4a648db81e703a917fe2af85fea75f07749d781e2ad0f0b9c6d55239858a48e2407c16d0b0e1dbc0c5880f0f0548a60c59229088920062c3876f10015a161b5835f1f915a0e3938440ad031d6c3b091569af314bc6bc567f82e607dab3ec8fd2cf71d04b085675836e08ac956560f900a23fc32e47eb8bc61faa6c9c1e71b2546b611391acabdf1694a54d4a9026519f6af7960e84eb481c57082750cfa0d2aa74c6a909060004a7484408e2f178c37786570e2e1ea2b39c1e103ba018402280aaacdf011c35f8268acd316042bd81a2a6231f6c9885667acce443c3ac9106accf1d743ad9146acc71a7400c835b0346596e9cc838ea84706cc1109422aa7b17c40cb953caadf06cc9ae4385870a55bab2cc05b005e046c03d56558d5208fc22088bb10ed59468b6818911da216c0fc5649815e4f92b1fc5a90b6612320e2c5e90b6607142464c2d8be230b2ae5c5ef2b95585e14388488e371c6c15c5613a9f63b049325611a5323ae4289560f9fd20a747f955ef851e0a5c81153cb9ff23e1c2c38fee8bf709c49e54167a53246dc0b345a58c5e151c32e450f923e24a494c920b0cba197c2fd85a50a1d4b3e323862f2739323e9678c8eabcf19043d987dcabc73f8c1b590aaa94f05cc0ce53b98826020a97ac79f0fe5144e28a85130b624cba2ffc105294e089c30986170a42174410a45178a7637e447e85ff25e9083e107820d0b6616d4304860b0a2e4a7c3f448e1896a14c407786370182079c10488e110be218c468883b277157560d982230435568e00a8013077e0b4c15c869706b51a9e01786a709aa56262418440aaeb0464998854f1ac1467611081b7233a022c8b255738c62196aab6c17d038e4d4aaaac60127854a5e07292968ceb060c33a554983d60f84106553187ca54c222ac1eb0f5e115432f5539aa720f9c1f08d70aa7334f41f28d529bf34a648db8df8aa030cc49f6416390c6058c94e85a50a294bd632e865f0bf64bd2a53c227294d05ee0f9817a8b1317642c443578f360d5aa71c5e32aa950162ed9404a787179c9e1522f8bce48ba9e7c52f279d4e2e29e938aa377048c8dd54d18c6a5342a3fc57b28fd4f4e32093d2a9330d74a4c545f8a6e517a26bc52f09ad1d9e39d8766800f025c003471f89821c7aa66c3350de604d609a848d01d64da623085b126d2149a6eac1eb1d7246dc3d78dd4a9670f943a08dd0a5eb16a447045ff8bfe1972470c0ef11c2144a820c0ef0a764bd432e83df11fa1fcc8db92990e764102a36d5e3121151162a694cca5eb14ec32e92f511f937468db8eb90fca1f9c3058dd0a8871cec931540f95ae01c4660540787760e4a9fcd40d2bce09aa9f7c433085e14129efc74f24c546fe3f385b1237d4ece15a80b4a763461c181843a8af3152c2bc53a9a4162194a2185ff14194bd694c91b701de083c10685b325e94e963cf840d2c3231029c6c3a716fd4e063bd9616838315740e0537b81d6538a505c73714154dde2be93eea6eb154432f536d960214ec6ae53318a96154458053078a0a140425f856ea5f741dc85382c71e514afe2a6853316094af6345869d0f210d562bf879082f70d540bd52ab873e328a941d2e7160d4a06043919ea4c7041c2ac9233897e148a914c847117d16263168588a43301b40ef459f8c9e167a825c4530b391a0e0779376897312e43415041996a14ec9ba4df981de37e281bc32f2ad91da619787689dc301c49404df9a6ea32d62d9851494a30cbc3b649238e9e10ee25f855527490fee20392a487971e7c1fd41d5896a059e077937a82c7218c8db929d11fa51b207fc44909f9020e0b381690876539404193c502c6248c0ea806d01060f2c2f384790876059c37f86ef0a9632d465e8631034a195c07f88fd1202240c2ac9299112a24945284cb59a3a45ac07f89010ab222549698d1a82c707540a88162924715ec0b480830796179c23c843b29ca059c0db86ff0dde32d44918167197b0e7c5e84cb58dde11e437f81b70af6179c5f889238a9618c432c96511bf624043cf892283ab059c21d816929ca020c0ea93c48fd718c4b0886588f27152c98341d582ce0f2c37784790dfe020c2f3843b0c8605a4a7281b702c614a42ac87eb0c621964b288dfb1d5e37e447e890112061e7c94c8895124a248c3c98cb503c605f446080b714a206940ea4cb582960a6c81149238bce17c491990368fd7058c294808302d2059cb1e8793073e2fc23c9ccb7192a4c1c3a2c17d03c507560b083251a36347431693e911fe240c8cc89250b161dac21a873b0e824e34ad18d2082c70f2c37784790dfe03fe2a5904a810705a421d92e70796179c23c864329ca059c07f806d02c6299c5318d73182632e431a86f50dfe) (ReplayFast.packedGroup 6 0x49146f89723052e016423c82c505323aa435887210e4e1d7c2209011093a411202cc14f0086024c02c806525263ff26f8c6b1058a0b2c80582cf1e120a6475483c306ba129443892450dfe0b1414c8ea90d62093439084790942128cb969011099e1102252c14f00860974b4882971ffa404c0328aff036e024c25281dc8e071f2c3ec93ba87871c8416282cb20160b3c78482991d521c0c1e1814f008637c4b9382bb01ca037c7b784f722be1f2480c4f6f858a0b3c78482bb0596402c14c8ea9029e039402180df09861c8447dc64309f90f0ea44814f008637c4b93824d057623ecb9480e501be133427784f10042457cb9686d1128640341e1970c91f7053c0218df12e4e0aec07280df09e21f2c8af470385960b1480582cf1e120a64754814f008637c439097270576039406f80210346067431f85f122be1c0c27787cb241d1c0e16282cf1e120a64754804305760b2c805814f0e42037c07284c32da65a4a14cc2c5059e3c24165900b0d621c8412682bb00da00cc14c972d052a23ecb998f8900963dbc80896a109024914381887101ca037c12e802109860db40d184fd0b2e405a7b7c04b02ae037c01081a32c7a067247dc24d052a1c8414c972d00660b141678f090596402c358835d2c6221c492296a12022055c7b7844111f611e437f90129edf0aec498c4cd01c91c0e08c813d02ae3dbc808805b29d65a8214cc721058a0a64b9a8703038e5222381c7212e4e0b141678f0905325cd402780331be21ac4b9d825d10d221bc38191f1202e0e0c49851f195c2070c8f88375201a5cdc2c1819f02d60d2ab9bc76f0f0547c60e1819d02d605d41a5900c85330a6414190131ffa1af48f85735858a0b3c784804f00660b2c80586b10e420aecb9c8f892e6e5cec12e8871103a5cd403b573b9be25c9c1ae893106da5ca2498c04f1262166427b84e9034605cc3e58628ae730b141678f090596402c358973906ba5ccab9cc04f00660aec12e8871103a5cd403b97378232013c07293ad09de3dbc0919010ae6b016c7b782a781460a9ab99c17d00da078c1b59731838e0a545a7572f8f4e5c8ab4ec4cd2d395cb68228feeae570aeca4f407d9186207c03e568391765a0ab94d017058a416ab93cdef058a37f2822d045058a403aa44d4891f115c962c39048ae47404c1629050ae43161c4a188f8ae3f030c56b571da0a2120c822571b85765c66028837f04c55c5e83187a720ad5c56b8a8f09057a3c12b8ac2c9057e3f9ab89c7a720255c4615d80e4ae1f0f0c1b9970d8eee0d6ab85c381281957c6af882cd058e402aaf8d015057e409241bcf0b1e260b04784416781de079c05f832b026620d441b8167100a57c2b84c22d010517ee13c85faae0f089cb7d570582122502b81d1c90b4153e610f96fa99930e946644dd187ca3742431c63103d202fca7c451390ce2544431929d01de1d0428945af9292217c3d785af12155c0635b844327ab4f5412d56ed837e5bfc69b96ed1a3e0fd410d80eb2df604545798d2f0e8214f4b08891f19da327ab76c4132dfe1ff469b8e9f1a260f8c205903e8bf305f42fc5465adda501202ac05528c95bfe20781bf04365bf43cf831507254076211901cadfb462c313934aadf7040ca5e56f9847608e40d993288a2b118c29b8514ad4f5a9c9f453338c5a4c323f1c1e723c6105c2da88ab115a3ae4402921d0fc54cbe3da933288ef4cbc23b56f78c6202fcb7ac32b2da95bce0c1858a82d308dc0b452c587ca4b12b78c63123f55bbe02d81ab03915bb647292990a554fde9fb8ce292f718d44bd53098c124c22a29c1150e76514aa68c1830bbe5342b75c1e7282d5ba6021809100360382b73c635030607eab72c7fb0cdd5b8e11491cca6a74d4c0be81c90f4e0712b70c1e9282d5b7e3208628adbb07c40d9821f042d5b6e403882f01ed5b660d9840526515b5e036919ea5c70c9c97141458366087c678814525515b56a54865ca77b079c060853127795aa60ea8850907b20f445955898c4a185c2b1844b01b213faa33c4ef28cd33960d996a889331afc67243858d920e120f0c5d509320782647c24b048e0e2a47dc6a92b1119ee90391e1237219ec47d4511896a323c28856d38c7e111c27e56d1882204543f986230c4e149c2e8821cad9f2ce41eb96ce884f1c743898427057133b63788cecad9f0e8461f56cd82360722b65c35f2241491e38296b7013a491ab64c24b04920f22b63c57f06b55b16a998be32d870ca41978ad2ad83230c40f80789b9b19446e655f7abee3fa2836c2c720d957de80582c31e15502e35a95f6a09b091c124831c836306c482646dba816105a249c6db09261bfab5fc0e50c86457ab00c7952c025512b5ec17507da0d6a964c63525915aee29e8df89887087c62156b985be4c0ab5bc6b1059e53b23d2c5e70a6e22543d292d2a4af4a6475c92570b621f82b5ac7950e2d574631d95d0ad670f7c38a4b078b7e59ca56bd6ad160e0f5c56b56b18f5e375e0f583e71bad5abe04b8ea495e306044044ad795e20e7c56b56ad874a2b5a98ed31d0d455aae2ab9232ad53088c2fa95d52ce6085ab53d61111f94c362f1930d24c9115622a8dd511f94f969f287f2ad4b203444356a387fe0f947a951dd87ca37448ee546ba3464be2a07c1bf24d54b3e296946b259e23f2935c21724d6)) (q (ReplayFast.packedGroup 6 0x37ac6f487551fee1b642158819105a03dc07a8509040a1a0627b967f1f0e071c018807689ef18a43d991a688571d547fb8813075a027c02d8deb1bd209042158ffb0f921f4431484f700623e1c1ba8feb075e0c047f644f79ff2016c1ae84f71f0e0dd4b3f81731fd608143b780f50f0620bc2c1881b2a5a067a27bc05b02fa071c1c3807702f2205c0fb882b040a03d2215c6790d5a3fe41bb83831fd63e1c0b6803111e50d1e07187551fed001604f805b0e0a0d1c7fc842b087e3fdc0718005102e478415740e38512038a002c00500ee01ec0e383c31f0e3f941ba87711fd500161ae800500623e1c1ba8de11fd510fe04f850d10620aba215c09f0e0a202c44282ae878711e42428ff30d7a4a1a1a3c09f00b60d74120837707063fac7c3816d00620d1c44182ae868f166c403868106990b8602c84a5058e0a94782800f1fde013c6f58de90576039406f84f71d510a9600784a5058e0aec6f88f0f009a5c2c8238dab0f4e410a13ac04d2e160dfc170423f82ae13bc072416b8ebe3fc2071c2fd1fc901f6027923b01c500fe02780e507ba037c27b87b922bd003e01f806d047e129416382c100b20aec21f8fe91e0a3fcc0078f8703c6071c03e8fe505f63db40b58ff102ae0f0a0b5c05b006a1abc24096a102465b0203ec16b1f0e071c1638f0505823fa401a86af086a10ac02e828904ea3fc4240807d2d4109d67c381c71bd637a415d815704ea3fac1528ff927961b4c1b78b7a854b039427284f10f961c0c31480150782470213ac28902da0d8413a416b9f0e0b1c78282c11fd200d4357842b05760d7440783770d763fac0b6816b11725a847f8815701ca13342208479250e3f94144827584820174137887723b623cc152834682d705ac7b682fb1fca0a2413a480f858e3c141608fe9086a0aec9e5880f086a4f2c1ae8f87038e0b1c78282c11fd200d415d88bf1186211c40f818b00163ab44a186d29d5b0f5c74acb9500f30e945ad400f80b210fc252803f05760b047f482c71e0a012c1538f6d00b6003c6f58de91d2a039406f80a900f213c4754d15f0f923fea03cc05b006a1abc21a87211fe213f424081232d4218fc461819f103e070c03c4e95806a1abc08c81571fe21204b5088c3103e01e41d4807a928704640ab807909023fc2407c0350d5e5a84222969d1fe105ae120809f00b623c2007c0350d5e10ac120802102d6037c09e81571eda3fc404f805b001e5a8221fc03f047e1294163843f1e22203c1bf91f4901f0aec026970b20aa00d403684351f26078c0e3836f0b0e203c817837316f624c632085a2901f1abc407443f807e00d435784a5058e0aec35f8507087e3bc446481c706ba0e041b996991e2d10fe15d8daa807f08fc25282c705820aec21f803f1d2a36ac757403f857653f402390231e225c2cb5c814f20aa0dfc1b98f93007e40ba21fc0591d4e016415d84a505823fa41638f05029e0f0e45d834085c3039406f84f10042068c0ce82998be2483a11fc23f08fe120c23c84a5058e0b0402c83c31fd23c1417082bb1d4e010c14c43c3847e120c25282c107865cac3d3843e8da7168c31f80e4887f40a4b5c8eb0878708fc2418479094a0b1c16082bb07021e9c8148eb11e2e011c1e1403f8b0e00fc35782bb128624c422242e1829e055c756423f894a0b1c1608059057608fc7f48f0b009a5c2c7f3423f857610fc11f804d23ea0b841bf8ea91ede3dd457f8ffd0da6017c3d38f99007e3e248e54aff829e019457f8093036e4a9a754c43f047e0b84803843f047e0b847838ea91ff93c1e21f823f05c20bf43d3875320bd08fe252843f0d5e0b1c15d900d2e56098cb5c8f1700a23a547788f091172481c11f8f0705fa1d4c78a500d87021e9c78b4f758f4e3dd221fc059087e3f9417e87531fed22ee2118ffa887f016421f8ea91d4d10fe21f86d300b212941638f050d5e0aec0a78f6f1eda0394266805f088222e490391ca887f1b4c02c84a5058e3c1435782bb005a00d401f8ea71f0e053c07280df275a13340108f6d051646e443b88bb087e160c3d381a307063fe2803c7a71d613ff63d390069fcf1e9c8144f898d5e5a0c43b4f6f8086053c9d64ea9890600d439396548d4f071c5a744a59d52403c35784a508f201647f382bb0d4e5cac4649713202d3c2601f92208d4f1a9c1bf803f1f113aa602c8fe71be30aec8e44b5582da09d2353c37f07023dbc7c444a580b23f9c15d91c9201e129480986bf119236ac1338f0900a20e0426a8f89202e37c436844a580b23f9c15d9719094a3aa402c8fe7057647248078483006a2d547c48ffd1e121a9c6f8949f202e3e2475481e3038e0dbc5bb4df1870237c480b4ffda392403c357804d05c2098c7b7d017244237c61b9894320192d562528ea900b23f9c39082bb2be2402c41b804d2d0e47241319013201e0dfc241829f1f12078c0e38b54894b01647f382bb008e5c2c80b94fd2e250f0e0a78299ad26037a02cc2cb058a402c1678f0905323aa40a780430e420aec1e18059008200f48228f890706037cb94972f09425a4a02cc2cb058a402c1678f0905323aa40a780430e420aec07280df0986016480996930942128c47d40598e420f0c16280591f120e0c3d3972880b30f0c1ae82c505323aa41678f090596402c358872102fa12944348871240e) (q (ReplayFast.packedGroup 6 0x415c1138971012302440388eea9eab29dc37785e704d614d44de863d2afe10bc00c8433004a1f4c3e88e371516410c1c68a3707b6037c1538505162e15ac6ce8f54a08710bc1138e211b3a410a910d22114ee1bbc3e489bd085e006401492eb13361f2c71b8a8b033e060c7ed52218e82198c11387c920c13a163e491528cc749944a68925253a252c44a87410f2a191c1d3922108c614d43778f6f22a6451474289530cc6199c9e1522187c6259c19b95f2a3ff414c7b8874123e303bc4b851efa14e3d9c16190e0a3b71ecc1a351b9857e3c62823c2c51cad36ee2088103063d27be2be84310be2373237ec6410b39025604a89651b7627bc8ed809512ca27bc13586fd14ce178c29d90470cb2240444a8c8d14a641162be84311b6b17dc6e646fd8dfa02548dc89648dfb02546dd8964812b36d453390452e0e272c04a8e1f14a50256b84898b13de0064349868b003e11e437a80750dfa02543fa8eeaa08b36d45338a6f2e0e1e544e597092a76262a6dac26b1b6a14e48238a6f0f2a1ebc2f1865911fa3ae499e4db593de09ac8228db4a3b70ea44c55045875253e44c54db593de1bc429c86510bc60eb42be84311396020c8df865f1bda2404529889508c6121c6e685f11b6a1ecc82251cb8766499c71b51bf8caa08da8dcc63d0f661fd46dd83ad0ca2469e1298346a31b194431e87b30fea4bac1a34dbb84d614f453787af0e824cac4a7920b1b7653ec5334dbb84d629bc3a087af2656252c44a894d253a24947b78a5312921a6434987510232191c00c8025135207a482f8a5701c212d406086371b76210282fc42f003210cc012863b0ac2415627f84fd0e6e037a7b7c53d0bce1bbc2318f6ea08f18c44d4450f8a1e1daa822c643068d40be0f48631249a02fc9604fa18bb24c4a6fbcdf706c63e82808c33f0a193f1e808907b20e20afc7904ecd83d607a44ce480b81de202a541c3f9278d217e25a81eb0c8e18cc8c68a8110be4d9c4b844d7937a2a2c26b8a76950306a499f4a5b92e2371c53b4a41896a463453949f98f5e1d043f249918f722642135c26b14b60e944fc4a2b82fa26c62f8859c9323194c0f8937684d70f3413583d7145509ae520842f003200a41ae826b1502264454187fb1d992646320842f074226442f8859d136205f47d3c1e90c624aba135c0290d3a0d741ad826a9bef3e841b08df684d70d742c192bd0f020064014868b1362068c0c48fc706be0f641358fa6a02f0894b7d4ecd87663b340ce5013900a5baa46ec5e111b9404680882c9058642ea808cf3b057a3cba807d4a90cb140360f29348a00f0e7c1d08b5e9ffb19049074fef8c7619a27f6c15501c92c5e06380bf162d3f9e0638dc49fcb18f43344fe38f3e1ff27c9c70525d93e262a888629eeb2144a0b4f6fa7164b4a49fc1e90bd210dc0608183127d3b063d787151d8251ba7b6c74120c13a8e29c8cff8e825a9a45cc8b92dc52b965728cff17d90a9e1538ea290eb1ecc43a4ea3a65a2fb45b4932d17c649bc5b883a11d450a9e9ed82a69e1f118c29a874128ba4caa777c77b0fb92da62098254854f3bbc59182a704a920ae3d785af2566247440288a3108206b40d791fb076e0284385c1870ceb1c2c33a42a79dde2c8c3fd83f316d22a5c4158b39054e06fc11f83d72dc650d4a388b61034216fc5b681890f023f8c8e0838e96d30fcc19f8231085120ae10287fb1dde18f408c8b690cde46444154b699dde2c8c08c83f30ff63db45b480e501823d4c1f38f0e9edb1e542ab8b6b01de2474787c3cd16c51e1e3c3932e9e0f1ebcaf54eefa4de07641d28be29d631bbc8294eaf8306204a756c7af0dc93aa60c08ce29d4f461caa046d38da616926f8c053258d20563cf88149bc306cc10f925e9b57196c2d4890a928714f44a148e19d724a643a0853d237d1446077833711c216cc288494387ca083a2d5c741265653c42d5894892730f8caf9492d866e105c1ef8ce4841f1d0428980ef041d22fe3a796fc8dcb1b943f248bb868254cc78548b98b824d72442c1a911c120c6231874101de4fc49ee4605a8be16dc30293dc905b5aa43ff482b8466104c07648138bd249ea407c63b2d11202e0608eee900f14dc9ac4783a8c650323b8c3df24f11dbe08c92968e07079c6cd46d3a31e505a340d177079119d6b5282aa8a1b0fcc21444a58702527a227d1ef039110fe34887a106b60e3a215c78d2bcd082610488fd0b5219621e1c05308b10d1e012802903ee4dda170c6910df90abe2f7920f2456113c49c42a784525b3a152c231284d08fe1148e9e827b527c02a826281c718d433a40598c6e4ef2018c3630695003e27792c6800b016425282a505823fa445d800500b2129416382a51e0a003c7f782c11fd20aec0278deb1bd21c14153803f07ba3db408c814f02ae0eb43dc8ea71fe2016c21f8ff701c600c407a87d51ff503d6027924880633db41d6805b013e07cc157888323fe206c1378fe5078601ec0008031038606747c3400580b2129416382a51e0a003c7f782c11fd20aec11f8ff105c200143af8ff2800b08fc7f88119029e3a9c09e8f6d009e00141a38deb1bd21af449680f51d52039a07ac04f0d7a24b40a78ea7027a3db402d83ad013e04646f58de909d20354215881f106603dc07a85090a1a08147fb86d90d0110ae1d6809f00b6) (ReplayFast.packedGroup 6 0x24226bc6671fa502660f480190b0600a4482819f01020eb413586990d261fec3d5875109ae16142f9917f2dc6263c04c89ce8b0b55fc2c28183133637d48d345859fb63f84377874114ed135e1d687ab0032160c014819f0b0a12d429785ab0dfa135c4cd47ab8c7a19341fe91da8dfb18f432683ad0be6387cb7183470dfa1eac3d9885f1335024600c85830052067c2c2864d075a25cc31e87fb012226bc4a285f31c3e5b8c4aa8ecd133a0d1c3d58a80928b10bcabf89ab297e4b5a048c9730032007c8bf957f135652fc29a91470aca02444aa4585885e18cc31a89af0ff645fcabf94bf1fb6161489e4905a4de02023b8c90501024a6c3b88a8725ce28cc1cf8a008ee326e4040826b151e1ebc9a18949233245b43b84905810226541d0877187ae28ca2d5c6470f5e16aa37ed1db13a90e362f7828d8c8210bc00c8029051a167204cc9af179629fa04ac7fd1ed90206040809504d615f4218838d0ee21bf429c809912e617dc6e6961313790266135809501020e343b886fd0a72178c32f961311fa240c4de91b7124a02644ce87b32696238639d94ad133d1bf648388ff100a1bf44a28631120e240c492930d1bda266c29c87b32b421ceca5689768dfb18c4986857d08621bf44708db51515238637e83a713251bf631881e9120e23fc40281fd02fa10bc37e4771812a02041c68e1f04d626e40f48771150e38342b18a7d096a18dc47089ef1301238604a826b0c8e1a643498751151e1ff43d792650e82252474788408ee326e40f486470ae618d43b88a8f0f5e49941d38949132a210470284b514f91dc63b885f713011dc61d38dcf13291b9610f81b325590e36040809504d61b943b888e103d20e344b685f3120a373c1d38952920b191c4b8905f0f5e4994ab88968871b0e3419b83a7127226548228a8e871b23840f485dd071a0e9c19b89390be627cc4cd928d0fea1ecc48249f38032009419b8a7301c224e41d6918d1c4224f451b822301820f6c45d48e19372255429e83ad074e25cc8c689bd07c623843a0891f13e51dc637280950ee226d44dc842f1c6e1e344d1c39b13451dc63728081012a07a44fa8ad7150e0cdc49c8a8b14e629ec31b80c10ee24b82539c5f3085e10c42b084a79ca2129a4fac081012a1b9413580190bde10bc320859d0052483c3c6819d13ea373c5478e210fa24baa4fac3e3073657cc19b895c927b2a3c82f8cc88dcb020404a826b085e24f44fa89070c6223fc40291fb02fa1b9437ec5ef0df91b960f48631120e23fc40281ff261a2b5c1d386e493eb26d42f785392c2626f421780190afa00a421886410b3a483c3c68dcd033924f604a808104d618b449e8955261a26f43d9879f04d614e4316865d12062494820899d26961cec4f9cced133d24f6316857d086207a4483930d11fe20144a281ff0dca254c6da89708dcb02dc2be84310a76218c06082550dca33246da898e8dcb10bc21986432861198e3d783e30e821b92146ce85241d0206135809501021904217828d0be24b9c907877b0cc6178c29c893d13e61bbc4f7961314ed27ce3d4839b0f2a27bc51b493d926a24f475c920b24ca241c4f789bc8cc7020414686632afe52bc4f79220851b02543318081051a26061d38994851b09ac2f185390cbe23fc402828d02fa0e9cb788972851b0e9c320842f0b461e341cd89808103198c0408095051a1ecc90d94ab0ad2538cabf826b085e00640148025003e27cc377913914e614aca7093e912062494a5689f48a5751a49bf852a94e752dc54349f3a95629d453993e912062494a5689f29917451c37786f113e50a36a55856904d610bc34c86930ea21ff48a5913b0e823672040c6632afe09ac34c8693051a29cc37780810ea21ff48d38a8a810302543318643051a2a1c6be8c8b0ca629cc37783ad085e00642198029004a007c3ef87b320aa4ddc04081e5120e18c447f8903100a24940ff8dbb2699322e54383ad13a20f8422a8a8b0ca2476a146c643012a198c1d6826b051a29d429c93e911fa3ae49328a770ca21ecc1a393e911fa3ae49328a770ca2190c3d9937703ca26ac6e280b727de1f4c129428d8cc60254a71826b191648ec31685330cb223f44818925051a415475c926504d614cc32183ad085e10cc3778dbb0a0a13f40aa96fa9b771a6401287210e6e3b8c3b282b9064a0cb439d8dbb14254156321842f003210cc012856f20a90a3604a866304d648ec29994e30cb223f475c92650c860eb4219857d005200941cd89a3137a07dc1469456a477198c4dc4f7f81de3dfa645c0950cc6322a910c6990d2609ac54787510ffa469e3a091529917322c1d28a00991718d40f4864304d614cc6e280b727de1c8439b95331915410e10f92528cc7198c32683ad20853d56217801900523d52821c63d0f661fd48d34f55876638dc742c78d0339290620595d48cc71a6434987512afe02541d6826b0052009452081f71c421d043318f55074e1934219857d1bea18f474286289eab08b4b848eb11399388676689d507c20e9cae9899b2e1225c2520c0950d321a4c3a8864d2afe09ac219857d0c7a488431481e51eaa1ebc93287410cc625241138eb120c2191c21787d30fa2388471b8a4114e13d5632684330c7a15f4135957f0d321a4c3a892210c52079400c801f14ee1bbc7aa92eb1336)))) (q (q (ReplayFast.packedGroup 6 0x20b6102882d22fe387c3b88a7f12e214a4288482daafe512c53b47ab8f2a0f944a19301129e21943d583ff22691eae3ca82050ffa199c4d7858503ca082c50685b31af21dc44c6896729ca29c227bc4d7079602041f8820504d61a643498a6704be29bc3a8874109ee199c2c28a530ee3387c25382328b0b11e429a86ef2afe451227bc4f714a655fca2544f793520064012917f1c3e295c070896501823da226bc3cb01020fc4102826b0caa178c8df84d70ffa14e432f88ff233213dc4d4880313de288c8b68a5e89ef135c2f1826b01020f2c32a87fd0a72197c481892509ee2384ad844f787e20f2c32a820509ae178c13591bf0ffa14e432f8903124a02041f895b1100627bc39d94ad13c621e44fd44d789ae0f2c040882104d614e432a83f1040a08e48df86930d1629bc27b815f094e1be464544f78d261a2c37c8927140d135e1e5865507e2081411c91bf0bc609ac29c865f11fa4a6475c94b31e1e37b45294477817e04ca1e5c3cd0101075637883290ed5020604083cb14961e544ba81d507e209ac3fd8a470bc614e43a0865f0a2e23f44b092991d7211dc51e8ded13890f2e0ea87f712e90756040895707e20814040826b004a007c0ea817d079628f4abf85e70a6a1bbc26b8585022e2584077935f09ee3dc22c2c2310b09135e04083cb147a09ac29a81d502fa0fc452387eb13490f2e04089a503aa05f41f8808104d6079c1e5917f1c3e28fc4b0853110590f2e1f881d502fa02041358a470a721faa0eac08107e2081413584d7148e178c29c89a52ae623f48db92990ee207543d5886d1c0a25840b186830e760f2c525486d84e629144d28983046a060c2b18fd68f571dc404084d7148e09ac29c8a3d2afe1bbc8a3856f045627120eac5e3134a55cc47f880511fa14e451f81d512c208ac4c18ea913391dc6040869904d61a4c94d8a4b0ea23db226bc08109ae26922c2ca3d2afe507227bc22f1305135e012802907e208140fb8081085e0ecc522864d04d610cc2be86930c7a49bc3d584f713061dc452543f190da02044c78983134a16145238f55148a060c00c8029033e09ac1f8937114961a6434987510e823e5c11384d70a7a25824c7c58510da263c4ca83d1074228ca4c7c3f103e226ba436c3f110da117c1f8886d24b216141f8886d086615f410f89b912da3a2c3158a7d150e0304b2883d1146521b61f881b30b0a194c0408a470bea547c3cf863d04d6020452587410d321a4c3a885f50446271c4c7886c938f06cc1119356931f263c51e957f1d61236e46d894b1e1d263e8d68c8712c23b4c4c78f148b0b0fc4040826b0bc616144e3851d036608844e68a3d134a18c494d8a4b07ea37b410d896101d614ecb3e8658939b271c28e85e3010209acab7942307f2258407593c7134a185c0f286310cb623f447f9299100a399c51f81ff016e02fc50593ee938f02041e689c593060ea44f549bf884a3a7a4d1c183261526761eb8a1a8b0b16141f849778366410a2c2c58512eb02044abca3b074a27aa2c2c62b0b091f9e11d8e9e8c5719044c8458593221f9c135862b12ae16141e889a28b0b255c2c28a7b0a5a0f4c5088401242203acb7b96ac8b0b241c47f919922da161448388ff233245b4296840107a203ac1e9921128f62824b7a895c92af178c52b89a914be554c47f919922da0f4451147e7886615f4745458587a2289a1f8c58504d60fc44e985390102271c4ab882113aa1d043ca85e3133a18c432c88fd12063ae449287e70ed610541e689ca8b0b16144ba83a9137d16161f88081138e16141e687fc92af1bc44df45858102271c94d89cb0736200c4e243f187e2272c1d289be87e30fc442f89d087e30fc42c1899d04d6006434c80290d2649bc3fd929b033e45fc3a8858487e3273c4ce826b0102271c1f889f3139a387c4ab80c10032009407085830d3200a4349926f253625d40cf875112ed27cea32818324de25d21f8c73b07e21d044ea43f18ff20fc24d7c64d086615f431e8dca841f14f4107420d83ce0832289c53d0a2526ae00290249327030c7ae44d789ae3f824c7c9a5018228fa4bbc1831dfd25a6046919e92a7178429549458c5e12d4a6292570fc223f42d38658920b5be4a1f48dd82fa486223bc74108ed1dc60c187411fc10826908823682c718c40f3853b01de058c6fc82088dfb15cc2ec92ce812308c4a384081810209ac04886fd0a721dc447e94fa8ee33ae404c929b13791bf613580810122178c0f486310a72196447e88ff1d72201404c86fd11ba276446e8631085e1f1c0fe877102fa190494d85a30f1a28da46ed29b13351f1e3188c888ee34a6c54546fd81024a6c37e826b0102024431885e30a72196447e8eb9013225c443183d91425129e2fb842f0862129a37ec0812cea09ac04080910c62178c29c865911fa3ae404c929b14ee02441358631075a02042f185390cb2240444a86ef11ba1bf432a85690c8655fc115842f0d321a4c3a8833f2ade415c8298dfb20460d1c3ab87c72e391bf6040822b04d6024431885e30a72196447e8eb90132371cabf92fd0456046452d87f7209d02663d7934281231dc41358081012249bc04c86990d261bf43a8890515161fec3ca87412a76418411489d0920b020442fd26f1ea91bf604083ad0f5502667aa899281232414040826b0132) (q (ReplayFast.packedGroup 6 0x2a046cc8a731bba1b542bf857b0d6a54645e58e3b051e322ca698c9d1c8a161c5058e5284db09b45eb45718cce15c25e5ca811b3229cc6ee86d5005a38d40ac84211796322e1368a7697af1e9c7294bcb85fa091c310861f0af6171c36f94d305f65a5c40a8e45060a0be435d8e41043a394c2c38d1d18aa0f9469a46b5950236645398ddd0daa15ec5bd8b4f052e392ca698e450b0e1ad256fc7611c992a065398ddd0daa171c2dc806d052a071c0ef8b4e94ff15ec027845d001e11e453ece470256000253bce5314eb1e9c7254a738daa15ec2c0826f1b6200e40d181a1008a014c0e18d991c8a0a5435b825d10e220744f18dc914e6391436a8db1005a38d4126861d0c22393428282cf09aa336c17d82ee94e71f4c72a46d586da1ad61368e5284df012cb34426d8fa23952016c26d14e600b41ae835f12ea0eec71f402d805a21a49038a730502212413786d500be393c18b8dc8833f15ec2c08045033d116630e857b0c224e4422c402d8d6a00b2539c26d0b8a171c1c946b58d621ad4538ce4d14b71f5c729402dad2200b4019803d1b3237746f7857b0b02067e0e8819e948f15ec2c0960c8b7716e42dd4a3f947e0b2416682bf20e528fe51e8f25057a3cca51ec2c105963c6a519c2c9059a389a513c36d2d95284e6648d6a942328447ad913b09a644fa508ca11229213447b34a11899e13547b04a0d812a08e2505c6bb0f21282648d87288e131c24a8391df055528063cd923693f7435479e49f5ae2a57da4f9c4371eb111de197847687f71efc1fd4801806a53a222ac3691001096e1f084548083010412d49e3805e54aa4d1c5d913452756020970093a7177cb7949d18d6248e24e7c62f1f4125d62c08974927b1adc49e49cd858254524e3c13f28cd25ee2ef897a938b1acc784495986e6568a3e0c7c112b126be7158080934b0b6cafe499d95be02024cdc5e71dc10ac682682b084fb323c13e46838a7a1a0a2c6c5dd0b19235e19788d6932b191cac3498f8a5e548a4c6c5f127a5260e31f93f88ed315243b449818a9240da4bac5c729e5259e2f08bd692b31e6cb1942078f42081a4abd62d2cc924f602084448a2b1f8494f85148a1f14e428748f78a8e57ba470d16f2aca229e13d8392913b010c9d643578f820d5a436c2cf058642fa1d1c043014e0e8a416c4a52e05096e35b943304b5202e40594152d6d202e01c84d3023e03320bcc377078205e48e047ab85960b34782479786ca0da485547718c7e412a3a4c74922310a2e3b88281050e0a2c83f47718ee20a3c14b90ae8ee3419414e9068803f0924a1a86d70626007c08791a08e2752447d446d78492004c01280ad23411a6613282630d0e174600982b88b0b50d413f444ba23e0d847ea43e99e020d8c77c41bd8d6253ba0d5c1ab07d206f21f5c53b10c50fa605682b90e261a3c34382f5061e1be4190d4c106421d5c3ad9050864340943a99022837b0fe4a1a81ab0e3a194c10c821b0c2e188431381ef2bfa45d42e881bd22661a1c347852706260c8419f842328260fa4072804f008613f42b786f928790fa6211871d0ba2149c1f4856d09ed0fa6281856f089614120d5c1ab061e52f213fc1bf2aed06ae16883d505b60b4c15d82050d320fe4a1a81ab04fe0fa43d58ff687d30dac4058f9684ff3e2c7f4836506e2406c2c29028835706ac8138f8b1fd2409447b8869240e474a0d5c4130ee2380c700903b20b23fdc7cb88f704fe21a44379207114e2274b0b826f07d20fac1d587970dae06ac3d787e10bd64efa3b8c7ab0ee2202e3ab8f948f571d5c7fa47718daa09fc01e950f04ad1a668028fff0eae400a2c2ce9f238113de830904f0eaa417226bc68919ed0fc63188d9287971d3cb68426b8e9e06cc20881152da208742e792fe83f7026c07991bc822f068c01581b519e502f631a80bd030e07ea04ac63d0cde3f942fa82328103020404a929b09ee135c1f8826b0106045c53389652bb2145a08bc081012a4a6c27b83f109ae020c13581172b621cec28b89b90b0a260208bc08104d625b44aa85e30a7255cc48189252b621ceca568958812b13dc26b83f1040a09ac34c80250d26007c3a8809508261ff404181171eee3db48f840958d321a4c3a884f709ae09ac1e5809514dd13de26b826b0d321a4c31e84f70ea21dc43d589a9137a1fec7b647ab81020fc4102826b004a007c3d5926f14de1d04041811712ca03bc7b947ab803200a47aa819f079a29bc4c58a5f0e82060c7cb477187e209ac3b88413137a020c4a189548ee30fc420986990d261d4432a8081040a09ac00c8025003e020c08b87710be6417c33580e10a521eac4b8880b12791eae3a083e507fe44aa3b8c413010655fc8ff86ef14ee250c4b344f789ae58e404044d781020fc41e584d709ee208410287f5137208dc2c2c80313de28cc43c8a8689ef1a64349875109ee135c1e5808107e209ac2c28741151e26f43b885290cce1eac8bf8e1f14fe14444b847ab87e20814135842f004a007cabf8a770dde44f43d5811712e203bc7c047abae1215947aa8d9c8ee309ac1f880810796135c27b86990d261d442c28741151e26f4102801900521dc4abf8a770a6a1bbc3d597091eaa266c0cf8a8b03063f423d5c3f1040a09ac012801f022e3dfc4b84585840a1eac54789bd105a199c2c2877114ed) (ReplayFast.packedGroup 6 0x4c62311c6230c2a5352310c1bf0439187e3dd87bd1dd25122308c8a1077115fe2a5956c8afb0ebca4545718bda5162267c0db0a0512be0f4942a89470d8484a445d831206045ca445780264c9a221c2450d9647941a7c46d0d450d2e1cf8bda860b061460842f987522f32149c7f92d110a4635e86bb241d0a261b5908684db18c4a434093802a024a133c631122109761118e6484af06cc1118216847b159c119419f8c4e462a0b6c1bf0206087206ec5812d8d028e2058ce480f7127498f405d80ba0a4c1488da280bb365414f8e2280830a2c0ec403d97c61094718402d9f2647a406640098af600047078009191653f4b3794d305ce0ba41c0837f06e639146d88e4d1ca63774b908e3e801336640008e0f0b8e16e403d8ddd03be071c0208e4b00ba00b46d8804d05ce00f4004970b16ee0dbc729402d80ba010472580011c1e00b471d80a324fe0ba456f40a3805a38ec6cc812500ba010472580011c1e01ec6ee81c70b72171c0ef829b0b8639142568801090613545bb8e4d06de296a02ec0411c960004707838117ad01066cc80011c1e01ec6ee81c70b72171c0ef802d1c760a6c122861d0afe15f42bd86110d7e01046d8805d0dbe2d6c35180a30702394c2c38e45270647948e4849b0e5e140a051cdb10002383c30e8611119248141748e450a0a393426a8b5680f715ec2c0805106fe068a02ece3500ba00bc0168e3b024a0a6c0e38077102e01ec0518e3f06c22d52051c57f0b0217142e3940706b501ee0168e3b05360004707835d06e62d5471f404180025a1c707403d8af6170c2dc84ad095e13bc9c140338af61604adc402d8002383c16f80011c1e1294729802d0002383c0288e5304ce1afc53a402d805a37742e385b903be00b46cc81c70002383c30f861d0af6170c2e291c91c8a161c5ad82891c6a0bec17e951b1c9e149c5d88741175100b60008e0f05be0004707925b29fa1b2453b400b82ba054417740098af6028a000cdef000200241719260801300246cc82951b6200e400086b50daa00b471a85c50b8e0bec6e4805b0136002c4f181c71bba0dd417c838e801708f440b881910d60974a0586791ca623c41bb83831c7e05b46ee400980021ad40168e35048e188430f861d0afa15ec2c085c50b8e019400482971c960beca6980b51c8a205417c802b1c8208741c7804506ee0d3c6ee8e530b0e49447228db10c3a15ec3088e4d0a0a13546a68d8b07ce31da004c001005a38d417e8db1048e18742bd86111bde0564210819f1bba002472586df29a65a5c1828e450a0a393435d84d500f6331a004c02d1c6a000417e8e4f0ea65a5c72640019bde38ec14786d5005a38d42bd8001001201940cf8043029a377401e803305760b2c0728e4d099a2f9472286b704ba21c4922800b088100ce0a6802d1c6a010c032828f0af600cc1368e4b29a607640498e4505da128c0208e4d099e391a019c02d1c6a0194021814d001711e40494009800238ec14786d50af6366400580091c9600cc051c47909061214722939b1c8d00ce01986d5051e095c438881d005a38d43ad800d1c9e0c546e4400b806615ec15d82cb1c9a2f940058e451c8e1adc240825d10e2491440e8441001a13346e4813b01c900266cc8033051e1b540168e35048e15f42c0825710e2491440e8009001a372403480a30056012c6ee80dd038e29f206ec57d0b02091c03480a30056012c6ee86df0016393435889c7062a391418284430d7601ee2c38e52801b016c090807a8013366401986d5051e095c438881d005a38d42bd847900123774523804b0386117472284811c8e002c72687571c9e0c5461b8dc88013366401986d5051e095c438881d005a38d435a82470b8e16e40be81c703be29fc72284811c8e00240908dc9062a393c00587571c99002e17684f31fd900262408e4702aa15f42bd858100ee2b5c54b805b086e0f546e48aa10466037408440019c760a3c35a86d5005a38d42bd8db100720b2412b886910e22b84413881d0ae227546cc8125000211e40058e450d7a117422b8053099a377406681c7001201da005c02d1c6a1b7c01c86d504ae21c440e9245104e21bc423886915c21ad400681c700ee002400580cd086e062a006c4791bba0e0c1ba8e531c7e003447c91d71c99003621b80cd001a0d2a000c125000201ec0e3800b1bba0e0c1ba8e53069638fa4eac6df1c7636c4164824d0af6534c0ec8e4505de1ae437d8479094601042688e468ae336c401c86d51c760a3c164825710e2207492288271c96275472a8a81033e37745398e4514e215c436887d11ca515c626684d11c8e056c2b84a719c8a00e4164825710e2491423c8041138a13545384a73805a38d403282470c4218742be8581009200ac53980b49503392c71d8db1059200e4126857b1b3204946d2807700020bbc00484790906033472284cd2b5927567258e3b0d6a27546cc81c71bba0e0c5eb49d5838636c40168e35048e188430e857d0af616040328a8113aa3914024802b016a05049a28ad7093a04a472349d58d5636c401c86d5051e0b2412b8871248a1ad42bd89d5088a11fc723815b15ae03041ed8be89503067c6ee80390daa0a3c164825710e2209c0168e35030603246e48a738eb60c5472746b594e6377435a8def179638ec14786d50af632740c18bcc8d6b))) (q (ReplayFast.packedGroup 6 0x39bc5db4db19e56037c112814d185e0a547614da58afa2edc38e85d1191743d416290ba8ba30b2c6d8457d9cf60b2c72e428988420f340be837d19160be201ec7af08420f3401e817d051217443eb837d05f215f41af8c8ba1720a8c0f483b9114a21640fc82c9059e43a22bec3cd007a17441be87d70f961f641448421083610941ec8c8b291e38c4719909522be15f46e4955e9917386c6d245d1884210942e89085007a0a2421283d907ae37bc32187db0c8206841158c8a8027004ca404def8ba200f41448421084a0f341eb8dfb0fba1ed43db95671bde0d8c84790b9059a19cc78f4defa29e19cca4945d1807a0a24210842507ae0db47498def0ba20b2c1648e0f1c0609bc6de4e0f87b2190c3ed914f1eca381605382588ba337bc21083cd07b20f5c4888e692ace05d434b8e030fb619048a785d10345380e2128e030fb937be21083cd07ae1ed46f7956705962442701c421079a0f643e684271b8e50426fdc425079a0f5c7018e331bf5380e71680dd1c030d8c70b4dfb8f9a0a2401e8421084a0f341ec84271b8e37e67949085057e41da6e3c7cd079a0f646e34def879a0f5c3da87cd2ace289a6e3d1d513c637249044d9d83a201140ce4d9386da0a3c88c428987b2321201ec3d9190a00f46f787d70f961f64210841b079a0f641eb8289007a37bc3eb8421084a37e46c9942f1f512ede06e8bb69b2710942108def0fae00f46fc83e71b2636746e38181017e2a541108ac09bf3540c1b5948e9b3b10843eb84251c91364e11582250b930e7c6fa428985123f1c2e480dd1bf100f66f787af0842106c1e683d907ae02dc01e82891b3a4704010801501be08ac1188225029a32146c98df503d60ed4452885910ca4d9c590946116b9364e127907b05363ada01ec3d9079a37bc3ec87cb084210942098e011b2607645ab828f053600f4719928b1d7d364e70083d707b20f346f787d7084210946fd835f06d6364c59980a701be00548e08fc89b270a8c15e8d929c030f9c1ec822b044a37d41ce8b39049e37ee1ec83cd1bde1f643e587d7084210947188b571f52429c71983610582521483b8df982f2557a6fac3a1166d37be2128dedabc60db41b78fa89bbb1a1c344928f0571375e16482cd212d373e35f85069b9744dc1b1911c9b770d847a342f987b20f3417c8be107ae2fbc210842529322f3c1ce8327164e08ac5594da5851236ec83d8e1d212e0b346d28bcb0e3a029c6e486289b770d7c87282cb22350be620d8bc7084210941eb82f91b753726a4d82252cfd0be66ca82f91b8f0e7c1d08bb504422c826ddc3d707b232145ef4db59b4a425c6d8c2bd219d369616094389b4744b416090cc8d931b249f045c78b8e17141c742899b3a0a247e04d9d86be0d847d14d99a1ee0d8c87242f99772088417c8b249b2b1ebc0f583e72a8a434c4a482a32cd5186e1d08b348c1f183c30d87dc9b270dac7d58cf7858a3eea5e3c3d7253623a45fe4bb782f218a2599cfb11f560b2c7ce48e9873e2f72257c4af166608ac1108421083610941e683d9178e1e044748cdb176e0cbc5554cdb8f5e0f9c7e683612bd523a60e8817d045649bc20d842507b222044748beb157a0f9c73f8e7d226e3b6c3ec87cb0fae499c092949b17952f1e87c83e716ae23a40be88469667108420d84250b060f341ec83d7034212bc1d08b570826160c59980ec96af3efca4c836b06de42141bd911896671ebc59983611bae2c7c112832f15212cce2c181a11f9a0f9c5ab884716652d5e11484af07422c7a474d26f04422f1a2dcc7810bba132c8b69497233223a457e44cb817e5942048d26f079a02448e696e304624a6c1978a9915ce2b0caa58af4812330dc2dc8091079a1fec31e864d0462132c5ab83cd05761f342139714899718f43fd82310cde50642e085b901220f3432682bb19ee1f348ea80e70996005466d870e99ef0f345abc7dd0f6e2d5a679c7271c71322e0728b5a81231f5c3e583cd0ff618f432682bb012250dc64591cd0cde16e42e08a71147e132e326915f057630dc2b284cb01ce18a400a8cdba6ba07da645c3d9054e0f5c1188c37865e0ca4567409187b20a9c3eb863d0f961fec1eb864d0bda0244a3f878316b52f5e5eb82cb059a3a5a5ebcebd05923a6a5e5cf4f05963c825adc325291e0b2c1648f6696af2d5c7fa82bd059240543398f1296af001433987aa8f3b1e74212842320491e7682e842122291d2e3a5879d2b5d2d562a893eb22c52b7e7f8835f20590226115808903c506d60da928095430a5414d907e950318fc9da4a7f8e6e3cfa53ec0bf25c529de31895db2bbe5bdc0f280eb25b522f63df83c88f7b28fc84090bf05863d02394c6af0f7a22f4394485d8c6221748b54a7586be0d8c8554a73877a29c68ba955e906f57c441b480b859e202a52dc1732cfe0f440d14a47948e296c83882c71e41296e16782c51e5d291e7a790970586433a4f1d15f04b127562e29648938f02bc10e4911922243ac1af908292230db41b1907891f33ce41b18f4290df1904ac548478f02220240ec1bf08164e3a400ce37242e49523fcd19328091ef6357803b08811c2634295468507027414182c30e111eee32185028e5f0014789901505863fd236fc63d29bd1b5631f8f3e8d97190c27f46b78102493c3a846b58d8a0ba428346798abe) (q (ReplayFast.packedGroup 6 0xf641e68001145e0e845494a2fa4fe49bc110822b155616e45178ad696af3edc77b83630d923ef258bd2670d6a21666cc82c110b12b967dc8efb05820bac7e54a2f8c8228b62f889d78f06483a42cd11b06c644c2416c2bf058e36643eb90f4807b0f641eb800125360f3442c83d907ae000493f8421083610941e6949f11925c64132947704c647d434c8689002a011c1ad82f9007a07a44eb85c1036e50f44168a2c93af51dc8fa81e913ae098c023949f11925c6493f838f0b7e20b40ef84ad145b28b464e83a916f528b65168b4f16ee1bd486d8fdb0b0e42f47ab4a2d8306366c3d38fda807b09943448263002a0d6c0239719192628b41c785bf03be00f2516cc93036e00f242cd27f0826335c1538ce117be337c0f484970c6230fc11080ed16c2190407e88ff100a07f40be949f0b451ef615e82c1214d1ede15e82c91e6d115622a90848f6b1ef4353c6a7059e41b2353cf1d058a3caa2e8cc8b20f5171e79382bf20e9094659982c11f49023e04782511b5d15f616594d92aad128eb4284a31f5109c6165835f1e91094612882cb06be39c2128c35f1cb1023e0478e29059a3852047c35f059e39c2000c3cd07b20f5c000808f179e0764649825107422d42128d26f044208ac6568c3104a22b42047c001079a0f641eb839f19ae2fbc047926f044208ac6898c4b15ce0946318813383ce02fc36a408f80020e7c1eb83cd007b0ea45b94001a5360f641eb8001007a023c67083291941023e01e8001178e4a6c1ec839f02662d7c0c0808f0462089466a93f7187904ce115808e825709c436e828a811f2b6c19781d8807b00045e38421253610941e683d907ae00f40958643026609441cf8adb017e023c133857d02fa012c0ce926f0442335461e85510fd515f6213835b23821ddc3ee8b0d19a606247cf836d1f79109e213836b06be3eda213d4db1f3d099e010801501bd09460ec908529322d5c1be8d92825704ac099c22b200d04ae072808f162e2b92047cf1d06be0db41b58f391e860df477b403d80022f1c0f4842125360f641eb8ce1194200f462c808f24de08ac69b8af50c6202fc0ff8857100a20ec47f82671a4e04ac0728d2b1e3a151c14a94a4825704ac2a88132825703ac07791871a61023e1eb8001253632841d48b7e807b0884112822916fe2bd42be8d36800310842128001210a00f41eb812b179a023c1188225193e125c617408f807a0f5c1ec84250836000461b808e82570f5c1ec8425083600f40008329011f104c0ec9099050e0a6c1f3906b1d7e30fc13c8221044a03b404b808f24261904ae54001807a0f641eb8001054e2f7c0ec8cdf092e30fc11092d0800300f43d7842108360f5c09587db0fae09442138bcd0b8e30bc1f38001057a396c87b8e5d1b8e2c347dc8c9d17ca43ba000c3d7179a07a41e6867f016e1f5c3ed841b076e000472188a51b8e216458681ff0c6a3272213c28f0256094401e8421084a0a0414a8e6f0f9a1f5c3ed8421083610941ec83d70ba2109c72d8da51d91109e1f384268ba31f6c1eb826f1b8d109e5868be50e9242c47688a2f18aa28b4032814d008622748c4425182561f343ed8421084a0f341ec8251084e0a3c22ad0c305863d12213c28f1cda39bc2134251807a1ebc210841b07ae2f340f485c7185e0f9c7e381bb85460edc45189492a8904ae01e8421084a0f5c09581bb07ce094422a8bcd185e08841128229169e2b3c64f902f0a52151c29d8c991936190c79f4455851e0ebe88a8289859e3d12128c425084200f409581bb07ce0f5c14485d1052a09441d7814d1da10ebe0dd8421084a0f341ec83d701ca133464087b50f6e19cc886845501be00841ad90b9075e430a22ac0150096010c027835b1d8e3a8422a8eca8ba32f3461785c7844208941148b4f159e327c2bec551205d0a261478c2f044a30da0e3c53b193506ee210841b084a0f641eb81bb1902071c14480e504560534925857d05960a3c76c86a71f9515f676497311f71071e6eb82cf21e906ee210841b079a0f643db81bb059217445e580a70e3506ee87a82cf058a0a2433990ba825700f4210841b07b20f5c3ec87cb02560d0c17c81c70afa06ec2e3828f052a396c87a8ec9059e0a246d2c14d2515171e61785c70462125c64f45c7985e07a456780bf0512171c64e863503fe2f5e6ea88508b8f51fc2f685f104690a265e58f3a83771dec1028221044a06ec1478281052a43d48568ec9059e019404780431e75071e1a182f903d21f2c3ec877b08360f341ec83d707ce0ebc0dd828f052a0a240e380b717ae194c210841b0b8e06fc8af838f01be16fc021944d1d8650dc5384bd787522cec9378c5710db18c436ad3e703fd071e1eb877b05f20f9c1ec841b0fb21f2c0dd8289051e071a144c22b044a0ea459d41c787ae0f6420d877b0fb21f2c17c83e7037610842128289038e2b0a144c22107522a640e3c0bf1e8906ee0f48c2f0ca608841128229037e2d3c5678c9f071e366c817853b0a8e16fc64e852919363264a3f86d482570f5c1ec83cd0f961f6401e87af0842106c2128289290a05e48e0801d004200540dd8da507ce071c1478bcd185e0884112822923a22d3c56780df193e2f5c095902e838f10848e08015004210946e4886d1b620b147dd87bd01be08ac112814d1676071c7674dc98e3a) (ReplayFast.packedGroup 6 0x2c945be94bd202e045454c83eb16f11ad694d80ed00020f5c35a8bfd17f617aca5e9017022a2ac45fb853b0cbe23f475c80988d6b00041eb96ed01da07a42dc8001079a18c407e88ff100a07f40ff817d0d6a06ae0d5830729791ad600083d907ae02dcaf8947713e916e60009435079a0f5c13f80010b7116162c285b985f652f22d1c043113a5a52257ca3f0f6909d61fc81b324de03b400083d704360dec13a89a114624d7408a895b07d628a21bdc115010109d6000926f07ae5bb407683d7253606cc000821b04ea1ebc075837b095e218c8ce8795022a2fcc5fb85158e821452257c3d700020dec0d9821b01d6085c30b943526ba04540848aef2a7a33fc56b437b8366086c0d9935d022a0dec577854d233a348a1bdc53b0a664674575427597fa4d7408a8af507d634c2076c3cd07ae00040768c4b04ea344c5f7837b16e618c4a3788ff100a12ba283c1e50c165acc9e344af8366286c50b83f51dba50d410d81e52aee07f40ff806902fa02fc8b4808915cd0dee1eb83cd17de00040768c4b04ea344c318929b1a2a0dec686864328de23fc40285071a22137425781fc8a0f1f1c26ec1e51db90dee1e683d7000203b462582751a262fbc1bd8ae70c6251bc47f88052bda0794a14437b87ae0f345f780c707b200040768c4b04ea344c31891610a8e23fc40288d12bda07e40f2860902fa060c8b384dd1a2210d400286410b46167438e87cb0b7509d65f787fb24de5b8c2f681a116e6507c68840ed87ae0f340008bef04ea2b9c94d8d1501da031c686864305f2344c1bd863128de23fc4028ce3095f05f41398d0b02fa51bc48088952d6a15fc92e8b7286f70f341eb800117de09d457380ed018e343417c8d1307b2190c05b929b1a2a079c68886350bb251bc1bd88ff12021f4c2118805112a57c467187c70e3a05f45b985050f76078cb3a84350a52556c036848f1a150dee68885d90c6a079c3ca946f11fe240440288e319c61f1c0be8b732cea324c0f18d0b0dea415c3d494d32e490be63fd941881db4a6c68a81e705f2344431a81ff10a24a6475c80ed1a2618f43fd82a50ace343c7878d0a81db079c076427583ce02fc13a8d1105f339844368d1284eb079c31a81ff10aa213c0768d130c7a1fec937940316e6342c0d48eae81db18d436a403d8c8249fc4eb400187b20f5c000927f08360f341bd92670a0e00f46248ffc807b0f5c1ec83cd00020dec28382f9084a499c20d803d04ea372c2dc82a7082603b4110822b0fd6339c1f38c4486f716e41ec8275007a0f5c000927f08360f3435a8be106f612bc5f446b58b720f6413a82a7007a0f5c000927f083610941e6841306f603b411586b50fd712bc0c487812ca2220410146b5882603b41108ce719b631121bdc641126216741bd8c488b730f6413a82a7007a0f5c000927f25360f345e38ceb1a0e07a4318942b120e341447f8641100a27648fd8a2b16e109d601e86b5178e0f641eb800124fe10841e6827506f6141c4988b67045616e40c48ad7017e2c5c47c8d928b730f5c1ec83cd000209d45b3822b15ca0884937927f06f6141c4988bc7253616e46ab8d9118fe2b5c0f485e30fd625e42948d8b162e14025b3d29b200d28be5d88b67171909d65e3800108424a6c20d83d907ae09d46cc93030c46312451787d90fae1b243c18da5191528be5e383d907ae000493f8421253616846d28a2f057e36c67db83631f7936960c481811761188e0db862303bd36661ec97190001188e2df838e84eb0f5c1ec83cd00021a642128d9905d61b249f0882d04ea08ac0aa81a12496188c6404d9987ae0f641e680010d3210846cc482d905a3ecc1b090c89b33527cb8c947711f620b61b783631f591ad601e800107b20f5ca4f8b170d6a20b408c83d707b20f3400084211b260be405f91f50d323cb41b188fa9b2730dc2838ae511f60dbc7d88b579f560b3477a48fba1823cd416690de8d6b20b40008421079a0f6435a88fb017e0afc16382f906f62c5c1b7911291f71ad441683d7084a000447c87d705d60dbc7b548f98232000421083cd07b20f5c47c837b15ca0dbc7a182c11ec923e61eb8001084247d41b08f4905823ce235ac82d0232000421083d907ae364c17c80bf145e499c35a827511f20b047a483631ec909d635a927f04ea4ffc07280a911f528be000842107b20f5c5ab82c11b323f1477e83630d9228ba6ccc7d705d60fa26c9c11907ae0f641e68425000210842838ae51e060afc7df4c8b99160afc1638fba99173bdc1608efc962f00041ec83d728ed2b969f082672cb928be7de8f0105820bac7ee4a2da1ee0afc517482d8002106c1e683d907ae28b44168ae5162e0dec61b836f21a12c5e572869906c24312572d7190d323eba416c0010842106c1e683d907ae20b46c98ae50a0e2c5a416c0010842106c1e683d907ae20b41bd8c8b0842106c1b78a2e905b0004210841b07ae20b48fa8dba8a0f141c34495669b270afc1638fb90d6a43d2645c2bf06de43da517d0f71ea20b041759130945b28bc1e68c8b145a08ac5e5c3a1073e2d42516c3d707b20f34000927f15662f2c0f3942b15ae19048e58a2d0469322e110822507422a6a517c3d707b20f3400083e7145e322c11283a119330e7c54a4c8b87ae0f641e6800107ce28bc1f385c8986f37748f94bcb87ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e3c1b78d48974b0f345c44b7d81aa4bba0e0d4fb26ea14e456b81c118492c5e0c08c5494f302fc0fc416396622d1c0b18ba8844b2f1c5be8c7714f208845d28c1f17be36241fa80fd11fa3ae458b8d4d037e08945e58d8b0f5e1e543f0873b0132361408a8a7ba8a2550253cca7b16fa31dc5f08ba514f246746bd8bdf1b12307c58b8d4d17f62b5c2a6886307b233f25fdcb7d2df631da5f0cb7d18ee2c5c6a68bdf1b12307c0df83f5043609b46949017022a0f5456b8d8519fa14ec8174b7d97be36245e58d8b162e353424b8c1e962f2df41e68d668f4b1efc4ea460581de06a432585e900e214dc23190010f4a1812301c603162d2f7e5ef8ba5074e0e846b383d71a512f7e9378bc697974a6c5e3cb7d1acd27560f8865308124d044ea918096fb0e946634b778c7a5b925b3c3bf07152c5e30093609623179c37795fe93f30f9c4fc41db8bea088c0d981da927b18ec2cf445da7aa24f2182c45d060a2ca2575c02128e92b962bd944d2ced2a3e5478a2f0596289a547c35f06c6524a02ec05d1c2529d653a909506da449a546c37121d528fe6ec8e1706d238b2518ce191bb60da47174a2f9e3e41e4166908e85c31a241704a2da0c60dc47cd4a2ba8fa51e22e3c91106be0d8c2e34a299eca0da47a44a07940e421414d8ebe940f0a541478ed093b310c4219851f010106ee1eb81bb17bd275e03a87b491d352e45c1413182623442188c0230621039e323958e8043008400a80e684a309447cf48a586de3fe2449c57b2dbd1fde34f879b00560d643bc47b599be33845ef8cd7092e30fa30dd0c3059643821f5d0770f7a42121a5c18922da03b68c9947280eb0fac1a5807501da07bc00083d70a1a1ed49378b3b0c362a623dac3d700ea06ec286834b01da224c1eb807501da0d2c0f7800118ae2bcc30dc3e7065e5a3a286c33f03de000428641bb81da0d2c3d7807507ae2ee40f583e70376186c192834b01da01d41eb8bb907ce07bc1f990d28c370d2c076807507ae2ee41f381ef00025a3a1a5d29b0695172600e801103450d2e03a80ed03de00041eb83f317fa0fac5bf926f085234dc3188c5903d6241c47f8805067e07fc05f8af483df00041e683d907ae1fec3fb87d3084602240f7834b17fa172469b434b81121fdc1a588e88ba316e40538090869707bc21187d300020f341ec83d7069617269f9863103ce07fc05b95f10d3202421a5c34b03de022421187d30fee10743fd8001079a0f641eb81e7285636442f8925d036e00f49d38191032e55dc2dc809100ca0c4e0538312869707bc04484230fa61fdc3fd87d100020f341ec83d70c361ed431881e70742178c4838a2f11fe201467181ff02fa02dc498927f012107be04487f7083a1fec00083cd03de0d2c47485d10b921ed61d08bb28b9335640f48a8f151a06cc9e385c904362c74b3980bf0be236443c9c1890c6a18468ca916c8ba317441d08b8d07423e2480b8aa88ba30e7c6578f89191e281c0d9821b278e59cc2e485f10bee2b5c58881890f2517260d9925286970e7c61e41ef81121fdc1eb807518b1022621183d7011203b403a85d103d607a45dc40898f921f4c3fd87d10faa00041e683d90696022420e84230f2a1ed40f38bcb03de18c42f1957311fe240440288e319c607fc21c817d06de57c437595191c0e44cc19041ef873e32b2044c1ef0696108c3e987fb07b20f5c4eb85c90f2a07a41cf8c3b1f122b046fa9675011230d425780b7114917262e4839f18760e7c3ca82a303d21ebc3188f89158259d461a86570e2e23f41b186108fd706243f549d7879a0e7c61848a58c62195c38b88ff06de4dba41bc109234107be000841d08461f4c1e683d907ae50d476e827f202e52f40f783070b724ffc41b47eb8f0216321a5c7fb06960e843f5404d809601346fb47eb88461fdc20e87fb0fa21f5400087eb073e2c84a1a81b32ade2a0ca118277021e045404094a3005659cca9e85f70ade2ab41978551220a1e045ec47eb88461f4c20e87d1079a1fac45248f98be200f2452c39f179d1fae3da87ea90b355dc1c9817527311fae1cf8bb48f6b1ebc0f583e70f6a229445188651292374a3dac3b7076a0d0c42c45d18fa610743fd87d100020f641eb80ed00ea1ebc3f58bb917f655141f38949129e228c9d483b7164a0a8c2e88a2d0f4e1ed4a7e8dcf03c51fae03a80ed083a00041eb87eb0ff6224c5798c57065e0f9c80e4893892e3e2456147eb87d603b43d7807507ae1fac24b890711fa23fc75c880526864cacaf68c530e76498c62847eb8ff60f5c5be80ed00ea0f5c62b83e70f5e0f6420e87d32646252445183b7054602242e847b59b4643ca2e8cdb50ba10226131971901111eae2a0843709b51bd644986288b73001435a85b920491ad600290148b730af47fa43eb80ea0f5c1f583a9185d0fae94d80ed07ae552c13ac3a9194104c662a8d35126634ca048c0910f563fd41648f1281233fa46618f0a80eb0fe413a800107ae16e41f5863d0ff6500ca098103012e02445928bf315622f3403a83271d5502461f5863d07b216e400087fb07ae5b8c2e082170c4e542c33785292826045408180eb280609d409885ed07ae06843fd80010c7a500c04880971f163aac0c18aa482632ddc54c8b79169e02fc1938073191a4b6409843eb84ea03b400083d70d6a) (ReplayFast.packedGroup 6 0x143ca7285f5045e0a4c56b866b190e14a42ab89b50cbd143e56684cd026a4a6c58d8b3118561e542878c8718321d1432b450faa76143a58dd29b159a000464380750ff60f5c17c8b7703422b5c2948557065e2c6ca128b9f17521bbc3a0922501312c6e6d28f9a959b133409a8acd07b2340a566c4cd026a01d41cf8cd0936b0cbc05f822f0bea489c9d3817d00da26ce0fc87e5a56a04da3a2c3fd037e0fd4615821b0f5e1e540759707022a2b5c28a8c248cbf30ac60c8c250c921e5437788db08c65554a7846579662552c5e245a7aa8a30aa287cc2904522f120b1cc55073e30e209ac22502c603e409a8c1103170e945ec4135a53604d40c58b310a1e30ac608840b12ee2b5c2a896128a1f04d40c58b3104b70fd40d98221136a26cc10d93c72ce616fc1c982fb07b210a40f78be8831704d461585e503162b5c2a8916311fa240475c88950f5e026461284bf022a461c9b48acd1831062e2f28c2b0f5e062c60883e304b61f944a7920b12ce330c32f425b8e761d049318c248317405c09acc2b178a0f9c0c5856315ae143c6088dd504b622ac29c91f70269158e6ea88fd26ea16a42d389da8a1f59d460c85e12cea306437795a707ae2fe20c5cbc507ce2cc49d48dd5129e23f44fc916312ce309456b926d183104d6612964117d104c65e28b3103524a6c9598c2a81f3058c1128131026a062c28785630cae03e456b8f8904a903e620781b30f3e5864318821f19e2462c10d9435020a020407c92a92b1235f432e88ff100a1d148fd465787b62dea2b1c50f0c622c6a287c50f17c63e24a7c8ad68a1f158c20787b326961cec1358977196e35b456b86f1066a143a2b1c7370c8606cc31886551aea1ebc2b188fd1d72102c3fe93431ada04548c3821d1abe189c77796b48ac718c432b89471abe158c56b4c45a86a042410d4bdf8ef61c5a4a3c6312801158e39b80db2c82158c3dd8d6d0966398a422c0bf06564b820e1c17d12d1062e0b18131026a33040f486310316070c5fd83f187c2251cb1141c38f660fc41ae81b7038607a43188c6d17c63e244838ad711fe240c402892503fe07f4062817d12d2357c377854b108a0f7c97a873b0e9e3112422c9071202225447188fd236e178c31893cd299216d40d684870f521acc91443f183d218c41cb8bfb07c2251c8fb8bde872f465c68e418b82c604c409a8ce107b60e5c15d81b7038607a4318822507c2337409491fb03fe2b5c0be80372c8225a46be865d07e223f404d91b7019a242c41281ad108a0e6c0c54ce1a32e0f6c68e412983d218c41f08947082e33740ff8129023a0fc266ec851100a46dc47f8daa999730e424b8cd2998318c45458b1ba61a0e946694a8b98da2a2624b8d74826b4a6c0b18131026a06cc110956f15ae10e45458a890aa2241c484883f07ea467410d8d8301d6334c58d93ec887308840d986310f5e0fd410d890711fa23fc75c880519b64d0c08a83d91a0104d6112813508722b5c7c485b187b2341221cc135120e240444a88e311fe20142f18631045659d46c186ef0a9610e41eb8d34887307a48fd843902fa16c48b881e2826b1ebc24b85e3120e23f448089091d72225441f8ce126564d0c56b873b18f2154425f843b18e61bbc61c833500e604d2622cd1d1ada0f6c29c8cb703aa2f8a098c131188a0e9cb044c459d2a04c60b18225253618c466e80fd11fe20140988ad719b6311452183d51a0931163188cdd01fa23fc402813115ae336c480889511fa3ae413687af092e311456b85510bca4cac9a183a90e76332c25f843b022a4da4a5d8aa5091a3302673c3a9193904c61368631075a195480b83d7026133863d7849726564d0c39d926318f1311662a83d51889337632a8bb10f5e125c5a39409202e2b5c2a8890711fa240475c889526564d0c39d8ba9097e10ec08a8b9f26d21bbc552848c99b707a4aed4cc781d62502521cd3504da2ec20b1c163180e290c60883d107362fe2661c539183249b46124a4382c60e661e68c0682c7058c1cc8a431a7e29161d28caa9487290c94d8d5694872914521863118ee2b5c2a8865d11fa4a6475c8cc318c6508c8ce81151a8e3c3c6a84cc38c6231dc56b85510cba240447188ff100a079c2f18cab0f2a1bc421c83d71a2131de1f9822b067e10a41ec808919cd30fe19b946d28012c5e00084288733058c1e68b17183e378456b8551080203ac6f0863107a60954b628398983f31b45fdc3a518710e5e62a8397187103ee06a84c303ea03ec9d94be1858a44525efc39b19b92f1e3e989aa962f0f341e88b1716f70e941cd8c9c962f241c481892507a2347458b95b10e761d3c65b8d6d0de214e43b583292c092c5e6ba8795120e240447188ff100a178c0f38631127710e43788cb691cf149c040487d8dde46ea1ccc0bf2da9058e32a8163180e0f344738b311822195411b8bc510fa020c6158ad72b621cec28b962082c7058c5e38399074e34fa1cccbc70caa239c1e88655178e08dc0b181a1127603f447e91b7162e56c41cc8c550352079c041874f15ae4f746964b17927619543fe8b7b258a2c5c7cd4bcb8a7258425e3cbc702c5137600084dd03f92f1e1e68ba5875232aa5bdc3a11a69058e5c48ba50caa239c5ca8655046e2d1c5bd8bb12b621cec3a7808302c62b5a5bdc3ff07ca0f4481f81a116f6)) (q (ReplayFast.packedGroup 6 0xb940b048d988720f7246ac3db04a922e6184888586e612ba431d53311b120c61ed82a68e6b1cd4a82478b8f161cc464047f3876e0afc0ff41678a7a059a204c7f508111fc62ab8f3e8813102418185b08eb73a7c200814704751d363cf840f1b711d1620888bf286a020441b46718f661fca32fd2710e5a4a8a204c4092301174e3f887ef0ba65a322d8d3410812174c99443c9881207c41e445a789ca13c431445698e9e0204774452b8a7a320a129c33706662b620cfc19f04a510e639b8c80820b04149064397996a4c3a11fc5651fdd04d69e88111005501e603c852b072d01e609a839700f2001c11f8ad7066e29141d28939265a334a1f8c1e707c24b8211fc5f529ca08b4b8494f9044a1d1463186370c7a19ac99685290abe31fc2d58c78826b0e5c03c813507e215a456b80c1066e10e447b80eb047e10045fd423f8c6e030448388ff100a466c19b8549121220fc47b80eb036e318c205821d03ca1ffc655817d047d15a6a7c8bfa87e301e41cb813507e214ae1d2839b07a232721f8c3f10872291410283a519950fc61f8880316f50fc652281e70c6e10e41d2839b07e20f6c64e4135872e04d421cc3a519a10e5e2b4863d00f217d4003852b1aea0e5c63682230cd614a41119707297a2b5c0758115196e35b437883350e82584496f4397800e01e42958d750ad210e469f83d1072d03fe25f843b0e8e1d34ada86a30e5603fa21cd70915ae079c3ca89db1baa4dac48e88c510a2247c6b6843901d6155c91991870e76357c377854f271258fa2b4c0071ae604d42958d750bc651a4484883f11fa3ae42a280790ad206cc2d38ad70b6234fc0f8840507a6087432bc65f17c516c66b985e328d223f475c84cd0a8a18c40f493230b561ebc1ef8d6d2656045439d8a7a8b4f37844bb95791a7d15a60038d73026a35d42f194691202238c47f88050c621e546368a8b03ce34fc1e8893b1a3914ae996852a8a6f1024482452b800e35cc09a85e328d223fc46888050c6201e4295826b25ca35b456b84b523862f8c1e996e11a7d14ae0038d73026a178ca3488ff100a01e463681e70cae35cc3d98c6d03ce178ca3488ff100a23f42a28631036e568439d874f1ada14ac4ca8d5f03864872283c73b2d5508f611e94028873505c11243fb83e21ee420296c90c7a26443fa89d507f61cc43ee42a5822a51448c1407980f20a921fec3db2a6505b60df816d02060214ac4894087ab1da446a91c287330f4c15342a5800e58245ca425b822a4612098c54f11b62254044c5eb00e2277203cc3a700f1001e0448131000e096c5e24007879a02246038089026249bc6148007044a151431785e30cb223f475c929b0b4d08a62d2901311fd02261e68089000e04c4152926f253608a46aa8d5715ae251c47f880511fa3ae411280c10c6e141c0ff42a5826202240038225054a2b5c1cc926f08722a1c542822103660fd48ce821b1b02263c08a8d8c87334a6c93780c103d218dc6c892c1128d0a960448229aade04c2044c007044a022456b8745026208a493786d31aa908fe19a813700da01cc8cf8d468453001c112808915ae1d14098822924de1b4c63e4229811208a43a28007044a14c456b4163900a143a044c131045231dc04483d702c502261148131092e49bc115833f07e610a41ec80891a0508a60988007044a49bc94d8d911aae15141148ad710c616c2114d26f2536364411285450c6e08ac19f823f0452360c2f0865911fe201428785b0847f0cfc115926f2cea4a6c6c782251b2215142b48d832042254c3ad957a8453023498b4131854a0f5409883fd185608a40038225047e1fec31e8c07280630644c78671184904c6152839902620a961e68537054919c611483f9022a504a29bc3d50ff618f41149403000e089445c8ad701823c64b748aa51d650a963a282a50a6d14c66ea8f74854b0f5431e87fb000e089431b8531168e19c45d482a524e62b5c060929b17620f9c1f98f532dd22a9476d46718c9612d4297929b17621ebc3a089f912922534420929d2b0914c61ea8007044a19c429883d50c7a1fec0038885159a49cc00088312a9631ca442d29b07aa18f43fd80071b1e49cc6c18001106114c600382250ce22b5c31b853125362212298c5310b5712d42d54885910a31fa338c63d0ff608c433882a5136a290c566d54b18f1290e3d786490c6e12d452193671c125672521c98f18e526d611887fb0ce24a6c9588d829063089456b80c100e23c64b748eb28e8b079c0f48c628cdb55042b6465f81d611da1eac3cd07aa14de5d28b8887ab001c11283d528120f5c29b8b3107422fe229bc1e92536290c24b8537168e51a447f9017100a195ea0b8ad68a6f09b4673450f83d257b21eacbaf07ae34cc1ce8cd0845f03bc23185372781001e1e68acd24de08bc5c48acd0c76001c6438d470bd61bbc3fd82f916ee2b5c294855700e2354482b92d310ea225446d8d56800f08bc5c48c07159a08c41148ad718c6079c0d487fb22fe351c038854f2536355c4188d510aae001a149c0bf1e3108be566926f045e0a4c1ec8be885272b343fd8acd045e0a4c0008c870c7619b433794190bae14a42ab8ad707aa0f645b643d58cae0f540d094251a6a34942878d2c8caf33e46808d050a1f1bbc03883f7aa6a236a149cacd0f660fda117cacd0c76) (q (ReplayFast.packedGroup 6 0xf6c153832d221e051c0a9815f1ec63f948a380c70b7a14d45a191851689102620383a71695101eb8381dba65a076a1fdc78b1985097e8d5905683b70fec0ed8acb12de25c405141db821a0fec03c863504be101c0f481db13aa0f7c1d28c8f187a57541bd8ce483b70f6c0f4810d00f218d42ee85f50c7a0e6c51a8a3718b224b411188ad115e19ac40288950a52505c8fd8d2b02fa1584ae881db2842349cb058d30880f292452580a318c90fee1d395d684bf097c1fd845f07360f4462c43fb8f7218f4086864d082616543fa84070e9658e443d87ef046616fc2e2879913220fec0f884090f4a16c41e98fe50c520c3cb6488bd0e560a9c27291b1095d16561cd83d1271915ae0be85948a0f177437793250915084e1d28ada826b21e403c410d8826084c973839b0e8632ac3a185070736043410992e70c721f1445881e9026a4b345618aed044618dc15486df0a5216ac57741358a0e084c973839b0e861f1431c8a250366088ca9e9563032215ac2ff895b12ba04d4520456b84264b9c3a18507073628943e2856a916317b431c8c4b15ce343411192cd18c6342c9e78d0e8f8b4b9ca7287cf12b6028c56147438a0e0e6c086821325ce0cdc1d2893919251446a9e88648a0f0e6c10992e708263114b848507265a2bd2283c39b04264b9c28887cf0a0e45fc1398c910fea06443e28a35088d144619b8c4503ce0e6c10992e70a220f8420b88ad100a505c9968d2a8a2331141cd810d04264b9c2098d151436285c68687f50e8614446874507988a0cdc0f3839b04264b9c63083e1098e574c20b80eb116224949968d27284234c42a785070ed531861cd810d04264b9c9968d14988b084c973839b188a4cb462c4c458426088c973839b0c7209743fa8a37146a06cc08685ed11ce0772432c1b310c927669e78c608ad7088c15497070ad521962058c44821b084c97385ed0c7215ec32687b913b21f040db8c7d1a021e540868cc1256e4b345a6846d0736256c4ae8ac3088e079c57688650e8e2bba432c3e5260235e44a785b310ca082a660c10d1a02084c4ec92e708260e6c5128cabae12320e1d28ace944b17b45618c4f29ca318c11684a999823142086cd01042631f40db87c125ce17b431c857b0c9a0e6c6828cab256e2d3423684a91a22156c253810d19062892655c3a50736084c9738c9707fe340468283e5042606dc2f686390af61bbc2a78d1108e232ac89791290cce40e2688cd011a0a250c1d2839b04264b9c64d47cf8bda10bc040899d1ffa1f3c9f14d058736084c4ec92e7185d340e3a0876b123e4a6475c8f0e8e8f156c086c6a30e8e0432680c21325ce33fe1cd825f19a533069e78c5293b3117c109c3a7042508f61ed962c842758b44a28213074a0f6c153832d12722d42109c4132c5a084c11e95d6842758b410995d6928b0f44b16423d998208f22cac59524c9084e3fa8cc1042514b6296894488e727642394a3d858a491a353c6a7059a28f267ec13b2759202e04d880a99f3052ca1643c98f7e0f2244ec2d91c0906ee1ec81ba827304e444e42f984620be24e9c63513a530460038c108ee317c43b8400f809e003a678c5e726a52bfe01496629177104c45d499b80862bfa3b7c4cd0edd07862fb81e08b9b153c4cd45118a5e14420d8c5cd036133ae10f8e80821b276408644e784de139a2d7c3e70b5d2cde1d28b3699cf0e6c1d38b3a99c31e849b14cdd971a0f845a54cd3874a3282245c6ef0bce122a617c3a5185d332e1d28b50885749fc8e54213a8e218e42f6857b0c9a1ecc21591b307b61ce49b9870f04261fba661c4110c3d33063fa91910f1a10ac2768e36996b4a545d8437586ea0ddc92a4cab85221bda2fcd17f0ac217e2254d17f0fa23242223c6390af619348bf8447256e15846cf915f095132763338f230fa23d7a2fcc2730bf2367a1e5c79f0795320e31b8c7f87a629ea63ec19102f5116e0be963a83e7159431c857b097e24f4acd81f316fa57ec90f423d8f1a38dcb1d819b0c7a1fd4215823d08b5239e20581b3032e0644b8282792aed11c632787a108e123660a3840088670cdcafa4431886210cc47347438f66567c3cf81b70be246cc973857b19ea1d0c3c288d898f31044a73486f8f661904437961d2455187e30f92a498ef1514b0795ec98e7469434086a298c708b4aca4c55a03640a41b38fe898732b5c36980f882830504a23819703bd30a690285a08ee3065c3b84c07881a5684647856897f702fc4d94bf98a9e4a125ecc2fb22e52ec60f8840517612f16921856897635b249c74bafa34a4c725d4c3150e99236646c898c974b185c0f28d44901318c44044b31886a2cc25cfc54f026d237646e812c971317d40d9822308164d6ca5e8c8f022a0204b394b7b8102511a5b6c7370fe12d1e323939c966312cc27e4b1b828a19aa566c3bd077e0e3a552c0c10ff12a2e0638b148ff31fe40fc4a878c864e8a542c7e519b529ee0f383e513a920d629e84770e82584441a4a458366290e205838f07260d4413c970493bb104c3f347e387ca1f8a39ac7350893140428184492669275642282a6936b155c97b48398a7a176c03995010de654d441c49958b8646124c7c1152db125de08496d892a7079449dc40b281d24160f8840524d5070e0e18ce291ef06cc10f8cf1042a185c0f687dd2552) (ReplayFast.packedGroup 6 0x2b3a2b5c41104d6241c484883f116a23fc40283a50c6206cc53b832b2bb614ec2a681e5043a03ac11ec23d0bee32fa295c3a50a5653e456d452b920e242441f88b511fe201431881b314ee0cacaed95df0a7615340f283df043a03ac08a823d0bee35fa203c0bb00ee0f2c97284070a0f0e9456c44078176090c1e5826b0102104497282bb036601dc209832b080e1e7c33b874d191e290c1a992e70f6647ac4c4807906824e9439d958d062a0c2431a8261043a07943e995db074a453c42b8ccd0f4e14aa203c0bb07961eccad0850717525b621e5c077074a335212fc40b036606540c78a4510ca0424b8285cf03a201aa0dac1b3036a467c036808b198e04b2121c0bb08260f2c48388ff2332102ca7c824304be09ac46a8081080e01e48b68c83120e23fc4028631074a59344c4873b03661e7cb0c8907120624941d283372ca6325c3a681b5233e0c54045894084bf097c2a9c41311a90f2e05d824308260f2c46a8507880e01e403b83f103d250ac216c3a5193d101e20881b30f3e5864135808111ce17c443743f180ee0e6c68943cb80ee341c1ed834d80ee0e6c69b42438826590a11ec0bf11ba07e20edc0bf1515067e072863f28fd059e14886f88177104c03b8167046e02ec0418b3682cf067c0b381db0c620e949868b50833f02ec03b8413033e0cb449d840b03ca189c0ed8907074a23fc4818805124a57b46478b5f2b420f2c39d808116b24e8429c816d29421daa0edc0772c5d067e11e8b6882cf484405dc1670176076c4838909116a067c8fb83e5069a2a4a0cfc16703b601dc318930d08261f7c3fe80bb047608f459c95c316c5059e0cf816704860e9454a834d920e23fc40286311f12576c0f38ce707a22cf2121c1670c62067c11e8b7116722a5c3d995a10f3e1d3c8208b6a82cf067c11e807717662dbc5538b4902ce2eac10bc7b32b8d067e03b84130476067c318890711fe242440288b504860e948fb83df037e085c0f295db1529090e03b8413047608f4b7f8b70833f01dc209823b047a2ecc5b7832d037e2624207819f04360c0c1878bc683b702ec03b823d16de2a9c5a480bf0656079c1f292e12bbe17f420340bb80ee08f420980bb0c62241c98688ff100a076c5b18a9b12a6576a0edc07713b902ee03b8413017504363a08bca81772a9c19b89390fce2e2a03bc3a7021a104c0ed82432e1201e431a81e707e20f9403b80bb054e0cb43c591dd098e4b8439d874101d6031c5c396ab170902ee15d83db00ee076c1f883e50f2a043420982432e1201e431a857303ce192c1cd8b7312fa25fc415407783b6043420982432e1201e41f883e50c6a079c1cd80bb054e0cb403b91dd25c2157c2b28741018e2e8a05dc3a508265c242164077875a076c1f883a507ca1e5412193b9021a01e431a811903ce0e6c32a856b054e0cb48fb91dd0fc6131c8f192e1115622bc3a0818702fe16cc0d780bb018e3ae4471889501ee1c5441788330f5a166c40d88a9069a01dc283855319de056487383bb21e115ae0ed83a50826090cb84839b085b0f3c5a743f1a65a18f4121856b0ace0fc421682a7065a043420981db2e1201e431a811903ce081466e899713322e345d091f7074a478c97088ad115e16cc2da81ad035e031405d880511c6225447991fb103201dc283456b8486076c20997090fea575a1f8c4130736076c121970907a20fc2216c3db0826076c121970907360fc69968b7e8487076c0f3810d07e20f942b58ad70c6a1d2c12182a7065a1e2c26391dd25c203ac39d874115ba5aac57d424387e2076c1d2874b07ca04342b58ad70c6a15cc3ca81e70c960aec56887af0b5e4acc783891d1082201445181ad035e090c050842d23f61c2c1db478b87ca079c3d785af1272201445187f28e970f442b587438736320a2b5c1db07e2043403c863514f60f6c2b583f1066e24e41d285b18736324a2b5c3f103b6043403c863518fd12a631a863704490fc69968213265a12a42b581db021a01e431a8337199203041f895e88ad712a42b585570ac2076c0f3810d00f216c41f083a52ba6333a2d8cd531a9603bc41c8cae8ad715ac08680790c6a12a40ed81e707b627541f095e88ad70cdc08680790c6a12a40ed81e70c7a0e6c68a83e107e2574c4ea80b714fe34c2254c3d119fd097e1d2839b1941076e0ed825f0ad617d42d8863d0e864b34a72822d0cd6157c3a5839b023212a449c832d10611d2e62e89d918bd1d0e1d281db04be2b041d285b103b6097c19b8939186112a62fa866b15864b34a72855f0952313a2d8c3d10736076c12f8c2e8ad7076c12f83a7166d097e31e810d04be17d4111866b00f216c42b591ad135e1d0c1d289f119d51d0e2ff85730a52088c2fa87950c921bbc3a1926512964f0c1d2846313ee33aa3a1c5f5074a279c675456b8b62043412f80790c6a088c2fa81b30e8607742b5896112be028a3a1c5b104be0cdc49c83a513d6279c05145b188be097a2cac5350811097eb8383a704be0e9454a44098dde340a203d55d1155097e12f83371272332a12fc3d1074e0e6c54c833712722dcc1e982a708025374075883516f1076e31e810d03b601e412f85f5259a5394116866b1b2e14a42af8cc929f231d463d86ef08c6578444d425f874e102431e81db0fea159c43a84070736097c59d8b412356)))) (q (q (ReplayFast.packedGroup 6 0x25342fc93431a724874377836f0f510fc60f3803f1a7a14c46b243cf807e01649b58d3a8797070c01f8b7507a62e0495985a92b4e1bc45a942b3aaca0acc35143b1969a0ec41bdc447032209ca135c4c304d633840154351ae122b5a0dcc1b906f60d441ec8cde876311b445b437b87b20a9a0dcc1b906a20d4e01f966086a30e840dc432b8a5e16aa135d5cd2669082eb1f8812837306e4135832b04160f64623434d873e30ea105c51d0366088419880070c6a0fd46478aff233a0f646838cdf19f61e541054331844206cc2f886412a7a0fd49d3821b191e0dec8b2432b83720a9601f93c484d706e45b7803f07b22e5a0dcc2a703722e24937803f189a0e7c61941218dde179c2a787950a2a236c2318409112a048424641c3807e5702087c223036618f4a9e926f007e070c0878223036654f42fa866b0a5200fc28480810e82088cb8394bd10ca03ac4b19611123e33b44f6410f881652f4a1a8115021e020452c970484bf1e543a0825f08c6180a0e1c223007e29ac53781c284bf1e5432486ef11b6118c9e1420b83121e04377858c83730f6401f8b7517322cfc1e98b8103d206e4a158b94837300fcb8383d31702102c0df803f153a1ebc0f4863d03722e3c1528b930132252440294170bf22e420dcc5ed0f2a00fc2f386ef037245cca2c877b0f5224d449b88e31d72201446d87e1282e2e4c39d96ab172106e60758115037107b62f386ef06c61ea20e1c40b03663b5c28841b98a2a2e4a0dac7a1114d00fe1d3803e82831e24b0e41298ca6271a05dc1b903da49aa01fc413017600fc318890711fa23fc48488a1100a22d4094820b2336103433b8343028209540da83e1038506d609480bb036a00fc483825f041623fc402863123f605f40a087b32b421cec1d281b712d2240c49291af10c630d2105c25f02520cac01f89071206249447f88050176082c0f38141036e09ac1d295ed27b2329c0be93df12d232a465285330f66568439d953311bd09ae0a08b6884bf00fc1358907121222d40a0833104be0f84b114331920e23fc402863119b645e2135c3a50416079c0a0832b007e241c47f88050c622b44aed81d882830f6c0a0420b836a0cac1d28c308387105c15f83b082530cac01f8907121222d42098331074a54240e1803f120e23f48db833106560e94a84820d0c6204a49868dd113ca27a43a0826a825302ec0a092e700f20aec198803f03ce241c47e91b706560e94a84820b035a16cc0d3820d1202225447f9199100a18c46578a03140a04a48cd91fb04d62b6c01b817d0a7207ec4b495ab19890cc6195803f0c6206d41d28c3d261a30c2195c3d10281097e0da8076838747dc12a4141807e241c48488b511fe201447e9299236e18c41cd81410386125c09483e1233647ec4859549074a00dc2d981ad19421eccad0873b13c2277c8fb826b26f207ea0e1c39b0386097a135c1e7120e23f48db820b035e06b447f88050c624f640ff8c3f006e026cb6d425f874a324a0e1c39b028202ec0db803f120e240c49288ff100a104c12f826b07ca334cad8873b07a649a41d2832d2ca6070c64b426b920e242445a841307a647dc934425f873605040f3803f120e23fc402863108260f4c93483a52bb6166a121c165047105060da839b185d01de1d28ac0807f09ac01f824307ca079c3ca8649017601dc97383a513fa27fc66885730c6a050465687af1baa4acc48e85af0f16210442881ad035e228c05081ff03fa0edc01b867482830f44135403f807e090c1e583310f6602ec03b84130106050403c863510f2097c19983fd193d097e0f3832b081a06dc03b825f115a20140fe817d074a20544b48cad0dfe530c1f090f2865701dc401842c82831eccad0874f01021e7c0db840d2c3219442bd85f110de37340c8819703a2050440a839304f217ec0158b4d2a3a301c0b2878506550cc603b8506865712447fe425f882e0f840e3c3a5195900fe0e381b500ee104c08c8239017606dc01f87b3081a1e7c40a95a10fda0e4c19b83db0fa60c241d289ab03b100fe03b81c706ba02ecadb8635007e104c121958303ce01dc42283db1a0d090e0da8077074a30ea0e3c03f00ee071c0f3834d0f6656843a7833707e20f8426380ef074a33320e3c077036a0e6c62b403f87a206d403b8413023208e43dc81190826071c3288821066e0f4c12a8341017e37cc45d87d10faa526c01f90291f1624c480f858700f1071e03b81c7066233520e3c0770232104c3fe902b07a60d020dac0bb04860cac0da81c70c624c34a7c823d874a2b420dac23d074a241c48488b5038e20fc47f88050c624c340d989eb13ce102c12f83db2a6e076405f8a77036a1534652423d874a071c318930d0b61071e1e881c71bc21d0a0e3d6d901d6263c0e383a5120e242441f88b511fe20140d9953703b229dc29d854d0479071e1e781b3131e0f4c1d28907121222d447f880503b20e6c0e38a768657090c05d94f906a20d4c1d283d100ee2b64656832b12710d4e1a894f900ee0e6c579832b1272344c4c796d91a5e03ac41a43518aa609ae03b839b085909860c7835125b9090e05d81b30486101c3188907074a23fc402852b25ca09ac20880810ad61e7cb0c859b100619dc521874d15a20d4c3d9951b2336143c9d28989016e2b5413087310e170c24257459b8736) (q (ReplayFast.packedGroup 6 0xcc400380750c6a02fc1a542b38be249fc3c18298846b00f415281b901ae0acc1028235079a2e2c1f383f303de40fa159c03d169200f455381b9054a035c159837b171652f408a8bab16ba0c9c04c87410a7a1bc4912437b87de3a62159c001054b00f415242018ab212fcb0a859e807b035c01e80750ff649bc1d88007034206240008f9a83871c9c7b3417186be3ce201ec1b901ae00f40f38171038612a403c82012e12079c01f810f06f60acc68c832f0e4e0164a0b85491a36215c41d88d3124a52943d5898100da244c68b437b821e079c1a5c1890c21080601f8b7506962e420e1c1c32e12070c15d842b0bda18f40f3864d007e2dd45c887270c6e031c0ff88511baa2e043dc8ae50bda18f4100856723663d9c3eb880084031f443e9945b1eca07ce79283671e91070e2f681e7007e043c0e181f305663464197872700b2505c2a48d1b10ae20ec4698925294a136c4c0806d0dd6120cacc41f383e617b4429810f0576039421583dd0fa21f4c7828f170e5e0d9c1df8f0c83e7043c15d80e50856079c01f81f316061c9caf6885711a608048c88f670a521f5c57c84da84031f443e98f6506da3c920f9c2bb07ba043c072842b065e08042f6857b0c9a00fc3e892551c6e072c0c88197085e32742a4854f0a7a29546ad8d650f822d34236874683870aec102803f04662a745c888530e4e1f4c3b7417182e2079c03c86350c7a00fc0e185f5026a28741598a211446287c05f832f0f2a17740ff885110aa215c8db929911c620ec49286831a3606dc2ab80ff1a2e1bbc2a787a90eda1dac53e83ab0efe1df4392873f121d070e0f3803f28562dd20b8c1c3007e53944c385650bda08fc3e782bb085615ec266863d0c9a0f743e487d10fa607cc92a85712b9a3244a658b9302e255f437785950a6a4274165914283870aec2f68205007e070c26582b3065e00fc50f87cf0bda19341ee87b9033e0dec22f8d171a36153c20444cb840a17b40e182bb085617b4102864d007e0f743dc819f09da141c05f84cb05f30cbc17c45078bda117c3e78963160a0dec58085e70dde14d42ca88db08c62d6c44a84870fa22be2276c7d70fa638dc2768094899702fc2f6864d05761ee40cf845f0f9e18f401f832f099607e44288855236e4a64471868314b21e541bd8d5d0bce1bbc2a787a90ef632743ee44cb82fa49543e8820088bf18f49f187d30fe1070e01f8233153a0cbc0e1440782ea51d201ec1b901ae00fc20385f5007a18f4265866b00f214a4283845f189a31a40c485dd0f02031c1a587272611117e06b81b908be101a087c03f021d141e31e85f5007a132c3358529007e321cae88b89088d117e15d845f07b9132e01f8223045a313456384cb18d9043e05f80c7160500f62fa803f007a0aa4294810f18c6573c283410f807a0aeca38803f0a2203940878ac718d202fc3938ac7065e0aec3e983411e8114462fa803d055214a401f8c872ba2141e0878446898f2c1412f8b00888f31ac12f8c66807b17d415d803f044608b456380bf088e131c01f8c69057617d401e8ac7017e313431c857b0c9a0f743dc91b3033e1c9c7b387d70e7229d41e0870e898f00fc563917f27c6319c635832f0b29111e2fa803d044600fc626803f044608b456389c9139617d432687c9033e32742a7854918ce0dec6344407857600fc59f8b75080e2e54182916d11da216c223803f044e07e405f8a9c880f101c26341c3990e57440e18b8e898f0aec223ce9f07b9101e15d85ed007a089c20383dd232200fc54e80bf0bda15ec31e864d057607c43dc91b3033e18a42238b910e4e3d9c3878738888f45fc9f184e3171e2e4c5ad8594880f00fc1138a9d065e02fc2bd863d0c9a0aec1ee87c90fa207c43149255096605f40fc885711a60fc45c8863723850fc62bd84cd127a532c0e1c595172506e606b81b9038634da1e7c641057607bc7058f1920c61f2ca3f41c3873e33520dcc1c324de06e21e5c7270edd06e65bf81c30762001c1e681b8876300047304351807e02fc0638b0b29ca35aa17cc3411e1508061a08f4483db08840d992768373062431a8b8d22da07a4476834b10b62e9c10082f9017e2aa206bc0d703720e841538cde83730f640dc80d7035200fc1d083d32b21035e0f680d703720d446838cdf079a33a495985a927ae569a1cccafd2a8a2c721a8c3d903db0a9406bc1b9054e0f6415381c3007e0f2c1cc80d7056607b443c835085675c2457441ed83da079c01f970915ee2c0caa287af07ce18dc4a488a3076a55144a4880506c247ea0f6c57b036e17d432681e7007e539439b899d12c62bdc3ca95450f5e0f9c4a4894b1146238c1da81ed07622c0206bc63d03ce00fc06b81351a1234743ca8dd50c6a4dac42881ff1a36505c05b8b6d1a31035e2fa863d03ce081401f82b31a121e546ea936b10a2346ca0b8d190e6e035a159c4070f2a0acc22384c6856706dc1e783f12352079c01f8b4d0ab6044c253879b0a0e505c4288dd5147222dc159450794aa34ec351891d098a565a263c1e7007e356c2988d38888f00fc2f386ef2b4e4aaa203c7370bea18f41028407088e035e3f893e301ae15ec3e487d10b3e59fc95044478f2a00fc69e95391baa3c1c49a885103da17e46ae44078f2a079c01f85130e824dac9ee86832d7616a494e893510a2) (ReplayFast.packedGroup 6 0x82a330c7ad142509ae99183df191e09ac65941ed87522f8c05f8079030607e4428885510ae3ae444b892512f61e9c3d189811976328c0f486350c921ebc04c932303da1f846b283df28a5170e05f8b991702102c2398949100a336c22dc1f90c6a116a239c7af0f2a02643f094531725080e1ed8be30c2e007c03c863508e6060c1a0820288e72e645c08cdb10a252f475c811501322e4a00fc3db0c9a17b4b1d947f06fe066c397801f012109ae1358502854b0a943fd841308e6147e65e8bf088e71fbc152c2a50ff6104cb0384130ff60a9459485f508261fec1528bbd156a269c32687c90faa1fd41e883db182a2ffc5f187830f2a551433389db123a25340d380eb0a2624940ef8195031e11cc39d8769181a461422f85c329350a9615287fb08260ea41e88c330ff60a9420987f507630ec41d48cba854b1fec20987eb0cca08cc1528ac725061fd41e881e70c6a2c2c33a8af6854b1fec3f582330cca199c20982a50fea0f441ed92e718e2316c5f180790c921ebc0f480bf0ae618d40ff88511d72233438a932b013212cc1ef873b18d633640db851f0b9e54fa152c7fb0fd608cc33086650cce0f440f387fb0826193441b87d307b64b9c66c8be300f2177415280e50e8634ea41bc1e70ff6104c32687d30fea0f6c9738be300f202fc31a85dd03fe336442882a51baa03943a18d6a906b18d403c481383ce316a3f5c7fb082619343e487d50fea0f441ed8be30f062e6454e8b8110261fac31a863700f22e442f6947f08bd080e19780bf1f16080c78548138fe6204a419d69b20660dc47f5482b8f5e048240dcc332a4a328a40cc7af1499204e59f820f1725200e32f8b0a90032b5c3c08ae88cbf197c56347f397020f9c59f47ef8caa162e3fa803c8b03185cb848bbc88931604133846d08910a9631a817d054a07f421a8855112e162a3f5ca9d167e1f9e5eb8cda8fc72e44b0d8b8e8f8b50d441b46759baa214433a81fc88b7116c03c47adac36358a0f6c1ed19111dbe2fa876e8f3756c4200873b26091e0e2fa93a68e731e7c0db8cd9081a54fa354c03f065a0cdc5574333807e0cca283c6671e250bce1f28506803f0bcc00f460783d6574a28ac0eb0ed9104e39c85f50826088c9be433386661452209c7f5007e1e0c1e883db054e104c5e486a91775104e39c85f50ede0f44209803f0fea14ac1ed82a70ef217f6196803f2bea477420b8ab30e761d0445588ad180a3ae4a9888d10e2a03ac2fe86072d56470c6014783807e1e0c3c5873908265c243fa803f0f361e961cd8bfc8f370f4c153839b0f330cb41f2803f1562250c8ee841717ee1cec45588ad1d7254c4468871501d617f430396ab23862fd23c1c7f50e7200fc3c1878b87362ee23c1c4132e1210ce01f84330ef30e945ee4433873600fc5f7843315611dbe11693a685ff042417f8245095d1db629e967a8e972cd459383e30e951dae3fa803f166a2c7c1f2874b164e0f44b14474b807e49944a888b523ee0e6c3a3cb2307b62c923a1c5490e4e264a39cd62d07b60a9c1e887f50e4b0e9c36bc03f166a2c9c354c32d1271185e111861683db215442d889703d919d60be8cd88cbf0f9c57b46178bea4df2309c0791821148e29285230b7a184c33546158a8a2c0a308d173046d116622c89b68943099c0fb4493916e1de48b74459807e298a031c01b10fd012625080490df6116403184928c1b1ccc32f4603957200fc58144038022006c06f405f80be100c90a45f9808e55322d8c615125d16be30a93508b570c145ba459f8c2e4e5a2cdd4b50add134600c89af01c111fea9c8c6a8247473c4e240f788fe2f52069c9b50b7a4f8a067c0cf0006034a02dc05b024603da23fc3a51819032e23f84d10d52032a2c6c6c326c915c61998bd484a7094c19b83351971094e1298b08897712ec60a455397fe154c594456babea309a2a9d54b182914ce6118437183506360c686288a57591c5ff83e71829145619b8aac8a272ad40778c0e8a230e945ed450787c62b12265c4cb1ad60f846a744ed9426132c62f83e318d1132e1f283e71a75120e1668f8a87030e041bf91e688571b5c26f43cf875230ca1d8c03f2a960e661d48ca286f7020c62d425184a22ccc15e8cf686a700fc5c88637007e2e445c080c70e4e1e543d78e39172617fc59f954502c7058c4a4434d9cbe31a21a5c63b0c921eec3f884b31726233c4a79342841734e4038854f0dde082a193cd391a7a0ace1978408854b510428084fd0c3a526a11ac0051f29039e3d780e7129227e2101c2672c1907b62b989d3166218320edc5f503662d9206bc2bb068100f601e80d703b601d41a941db874200f20dcd30304c601440f1403d83b60a9401e80d703de08ac808403d83da076c152803d0372035c5c5833f202e0fcc5a481ef1b2907b61e682a483b70a9406b807503da0a940ed8235000e1904101423583ce1e4a101c0d7046a0aec15982350be2035c15281db000207bc1e7836d1ff5076e11a81b7054a07b40f3803d0372035c15d80b7017e076c4b5896d0c860f341cc820312921ebc1f388a323320ed41db916d07e60d0c1518007071e0acc3cd87a10e56291a0f6c235054a00f40dc832712d62bcc4b68ac90f2a07b48ce85f1161e001c37786350fd50c9e1528235007a035c193834d18ad0c9e1108edd03ca))) (q (ReplayFast.packedGroup 6 0x58ec0be8a9d017e0cbc09c89b30c6e153ca65418f97c62a74197806d0c6a04e65c08a9d02c614a42e140f78dde302a03fc07f074e011403f82050ed5039e01f8abb066e039a03fc7f5008a1fec03f8b290aa60f4404bc3a117e101fe3fa81e70ff60814022820300da193432a803d0fa61f243ea83d107b60d1c5f18097010605640ad814d01ee17ac0d4807f00f258ec0be837f039212bc425884d0e3a46dc40287bb283657b426540f784061fec041814d0cca056c0ac8655007a0f6c5f183d10faa1f4c036864d17322e041a98dd525661e1c26685030a0223140d385b30c3a1c742608435091612bc3f18442812f1fec32a803d07b62f8c1e887d103ce0814022820300da08cc07b81a900fe01e42f68ffd0552127404b40f78caa00f40f38a9d17322e0405f8dd510a2116a03fc5df25aa060c227404580fe011407b839b007e2e245dc40f782721fd43e9807f007e01143fd82032e1203dc1e982a701ca05140c785071991063e01f806d07ca0e940c78bd481ef1fecb8480f6831f0cb42a480c3082e20f409b41398fea1f5403f80450ff604e4a72803f0bea076cae88c870cd6063c2098529157e097c55d41db807e088c3c5418f866e00fc1cd8bf717722ff42ca8223190e2fca09cd4e50fea1f543e487d300fe00fc02285f5040604e41e9807d014605161cd8ab080fb155c03e40a38736028a09cd4e501ef1fd403f80450865039e01f856b1809028e01f8bf712862ff203fc0450ff619543fa803d0a3d01ee6768bd0808b17d43fd820301ce00fc022808d29ca08b4b8486ff00fe1f4c3ea87f507b619ac4d79533054e14a40ae855f2212073c393861702890116073803f0bea1fec10187d30faa1fd41e883db25ce0a9c03d82230366168c02280a3074a2ab2051c03f0682558407b4045933a028c1118c870bea57443358529007e0114602825f1801028e01f89bb014501161118c870bea574433585290366168c354803f24ca0e944a4894b03b6466444a817d008a063c10a8505086a04e460c840918490856111899d0366189438e825705fe085209cc5dd00da163c3d3848f17a501ee35487f50faa1f4c3e8803f0ff6080c09c80e5068601ec333874319922f0427685fc80f70d0c335852900f609521a1c03f157e2accafa8aaa84ab00fc12a8bc917822eec3ca80c30e4e0f8c7b28921064f1e9c4c04255807e14ac0a885fd0dbe3324615853301861c9c7ac41398d521fd43ea87c90fa600fc3fd820304aa199c03e80df0a5605442fe8abe81bf00fc5e48bbb0cc62f0a03ed33b0c9a12fc22f84fd0272037c052899500f9095601f95d1190e19ac29481cf02a22adc55f84091575073e5e48bc308122efa0a8c03f0a5617f46049529184d039e2fa87fb0406039c116970902a2269c4d48bbd0faa2c6a0a8c203011a08b42fa87fb0fa61f543fa83db04aa19ac4d7852902ba05442af81cf028a091412484ae839f111c63840e78ff6080c0738ab50fa21f4c3ea87f507a20f6c5f181cf181a039439383410929073e5ff8c150f5e2ad42fa8327044657440e79343181d0c9e5ff8c150f5e1e5455a85f5177a551429581eb1292228c1da8343039e199c0e8891d070e144c8e4917c839f2534492929d12962254ae88c870976303c7b78c0a81cf1fd43fd82030fa21f4c3e487d507a20f6c5c480e682c702fc54240e7a5ce01e431a8be30c9a0d1c0e780e501ce199c193880316062c2c11e816326450c9e3a182f99a7631a43f38d6a81cf2f8c0738b0b0796284a073cbe3021e4b9c03c82f910062c0c11e8ac726461c9c0738949160a234436f87ab08250be60728be3021e0be20e7d2e700f218d42ee857317c601b41938667039e07442638b0b1a8631c41a8832f19b6215c41d812d026e03ac077854f1ae2358c25f9182898f2f8c97380790ae618d42fa8649098e200c11e8ac726461ebc0f48dd52d6225244288343108207fc1c384b3016e472436544c7817e131c3b78c5b1472079c22d8851236e4a6434180ff1a791dbe3d78cdb10a23ae46ea9343139203fc63544c7817e0cbc2638c5b1a72079c2a787e508b5131e05f832f19b6214442b8dd510762e7c2c043278bea19acae88c870a520c9c5858d4318e2358c6b8864b0dde201c2318cdb0b6a4f0c42a4327898e111c3f383268ed30894b8f8be88cf330345f187431569185e52a803f135908f611e8af680ef01dc563458198ce00fc5df4413960200fc55b43f18e7619e2073c1eb01cd0ec6634954b1a750d2e6ea8d3c85672a745cc8b8f17262a7c159420388260d2c3fd82030b02595a1a5c20308261fec1a583f1044e1fd41e78655007a0f441d845ad81c60ea440d43f18ff6080c1a584132e0e020c1e7434b84065c1c3fa87fb0406104c32a803d0fa21f4c3e483d107b60a9c30b8667045a2cfc5cc8b8103ce1fcc1a995450f5e4acc6ea89490b5a214445183b708b602dc15f859f06960fc441a445b88b607fa30bc76f054b020c59f420388261fec10182a50c2e595a283c0c30e861c9c2834617840a17d447a937c840719542c582a50ff6104c30b83d104062a74105c3a915a5080e3fa82a50ff6104c3e887d30f921f5410186670cca0f6c30b8be30b860ea43c381bf017e19345fc81ed2c760a34a3f817d0326066c3a181f910a2215475c8895109e19841358d3b2c36) (q (ReplayFast.packedGroup 6 0x46407280d317c6028c1ee801f0262030c09c8151a32258ec3c6819b1c6e3dac9638ae28273007c03e811901ca2f8c061861302a2063c0c981391815064e03884371d3a4c7c7ad418f82a218cc00f8be30c7a49cc0c781398a1e07a442b813929a1063e0318c0e82a32f8c061807d023203941ee801f17fe060c78181f90706215c7b58139924a0c9a098c0d300fa57e2069c03f01460e9c59a8b2724ca254445a83e3007e0e6caef87468147251432a80a316520f4401e40a3928a19541e88097807a025a03ed32d0146195401e80a3003e45fc31d807d246a203c2fa93e3007e19a429480d308262c1458585e70dde236c2ca889525a60a6c56940d38146195400f917f0c7601f491a880f04ba17d49f180d303ce00fc334852907b60f445f180bf08b6214442b883b08ee03bc1a58d7081a700fc563858118d631c401e8595065e59e2051c63b003e01f42fa93e304ba203c91a917f01462ad45de8c0b181e144c0698c150f661e7c410822f025b07ac5ff40d38f2a24742ca8bff065e5812051d32d025a18ec00f807d0bea19a429493e304ba203c91a917f01a6028c1e9843281471aa40518ab71576165455f412da65a0f6c1e8801f00fa203c8bf863b246a09742fa93e30cd214a4069852b054e17f43548151157d036e4a18c2481a701dc19b81ce80fb034c00f807d2832089c11885652322036c096803f00f22cfc43c8b74825b036c069801f00fa5064118962b1651036e996801f00fa15948c8823f01b601e42b980d3283208c411383d1007e2e0459f863507b60a9c2de8b990fe61ebc3ca81e70c9600fc8c8863b22fe4c8c48e8dd5129203ac42888a3108246140ff83b709662e4c05b82c309fe142c8f290a081b701f400f917f0c765064118823f0b7e034c1e883db054e2ca459580db24e249d443a832d0dde283a06dc74b1651034e00f807d2832089c11885652322034c096803f00f204c41ee873701b616c421c877b0e06366c0f48c5a8263007c32a8821007904b600f807d01a6506411883a7012d034e00f807d0aca46440698079265a00fc1e8801f283208c411385ad0ae6060c31a803f18b631c40f481fd031e2142069c07d07a2007c2b29191074e184c2b9932d2832089c1188bbd0352192c8bf8c0b17fe08fc2eb852b182a53fc3ca87af10c2219c2db895108c61fa4607873b01a50486206861e81c7428416190d880ff0f8c756407d80fe01f431d801f0aae00043374095800251c203fc07d253601fc03e865501130f5c01e407f80fa01fc5488b2f01124a6c59a4089803e45fc59583cd10562c9a03fc07d074206ea03ec63b003e01f42ab93e30cde28342de825a80fb007c8bf865500fa00fc0908095046614a442985bf00fe2a745c78b93167e04c423181e70f66550a03fc07d007e007c090823328e2184c31d917f00fe21d4b1b83df01c65074633407f807e195403f8089025a2c1203fc03f00fe2c02090c07d003e45fc32a812126e204c601f803d056659e2090c07d007e007c8bf86550242104c5829371025b14d423186470dde17a401f8b0b0f2a236c44a803d038a0f442db823d0c0253c2090d37100fa00fc00f917f0caa01fc038854f0112184c01e83db2c762f8c0be832f17f502262a78071007e18d4044803d07a20f6c69e8be3065e058a044c54f007e022409888c7100a466496a916d03d234841e88d4280ff00fc32a8d631aba00f41e883db1a722f8c0f48099017e2524402845a80fb007c8bf807f181e302c5948ab500fa04c49b88c1480ff007c8bf83a715222cac59783370b2a4cb459a407d98162ca455a8c0f0c0a2ef2032cc6b18da18cc031c4b50e820f52022d511063d007e3fa801f074e018c00f80452c51018e00f83a707b60a9c1e8801f008a1b5a00fc07f008a1fec101806d003e2ca45de85eb0faa1fd460a80630bfe46b4607812d1815018e00f87fb008a2ca404b87fb003e1f243e987d100fe2ef402282030c9a0f6c03185ed1ffa0dd40cf80652c36127433c4065a69e019499c4063803e1fec3fa8c1507a22ffc3d783db17c62ad43ca87d50fa601141018c1100c601f460680e50cf2030c39386330ab638e4607407d8be601fc3fd801f177a080c03687d50fea2ad41e883db17c606fc3c3832f182a2ffc3d787950f921f4c4d489a70c9a158403e8449267612ec60787e10a7a253441d8137016e167c40e406398222f8c55a8063181649f40908c0f0fe2303498f80c30e4e27ca00fc6550b16007cb8387fb00fe011400f83cf0271063e3d786491d72233404c932b09660fc463541398ff6080c0368b3f0faa1fd42ff91ad17322e4c5c785e7025b1bbc29a83f6803f069cb1d819302fa19341ed85ed0f92067c3ea82032346011414683750ff62f8c1e887f50fa61f440c78139003e199c3c381bf025a258c084840b128201941c5412d8bda080c8d187fb00da0cbc05f8743136607e42a7853d10a2215c3308eb910760ea4096826b01d634ec69c91871a79069e09c87fb041604e41e883db00f2060c3fd8be30fea1f543e9818f040601b419780bf136614a40f6418f80fe01143fd820300da2b1c11987f507a20f6c6388c5b17c607a43d7832f017e116c42888571d7220ec04c932b026e04b4635873b0a5203ac291413980fe01143fd820300da2cfc3e887f507a20f6c5f1818f00f2) (ReplayFast.packedGroup 6 0x7a400f83d70fbe1ff431883db17c6041423c85e10cb623f447f8eb9100a143c0ff81fd02fa089c090878d0c8224c491585bd016e040c1eb83db17c6007c49d96fb0c4a189c8e487dd134a06540af85210af2038a113cb910132102c5c9855908e504160f4863107ae0f6c5f1822701fa23f447f8eb9100a143c0fe812102fa1e3432084f52456356c2de8099020a3572113c6311316261c5c78ec1120e0f7c47f816d100a143c5c842198ae6060c4e988ef08fa072210ace6d221e126436e908524621be488a8687058a0b3c86186731e89040625f85592bca04045be420f937200fc533420bab060f8c637420381ee31a20fcc23706f507b615d89f509be02420edd48f16b60a243ce41cf836e0dfc1b9965a8387281c1bf83730c45069e5ad83af291d066e0db89852a7e078a0cac4550f6e37e20c9cf37059e41da0c7c3f3036e0884541821b08520bec6478b070725061e6f08b0a82d31d3caa041519f7643ec2c39112828b092c12483c9147104e62a58539171e4a245c94121827203e204bc121012e020209cc1e90f8d04c610c821b0b822e9207bc20502d103b611096fe81cf4064211900a81bf1084211906281a7001482e40c38c7e1e3a038c54f00e2238c44a884f19e21732051c7811821018e7a280632229025e3a79592811706dc0ca808b03bd022626a905c803f4cb400f407da68e1eaa031c4d521f901662c1803f030616aa00fc063007e016403e801f0caa00f41eb863d07a20f6c15380a31616284c0448d43246a159c6ba81e91732025c6b140a38caa018c01e83db054e0f441eb805900fa007c05180c3018e037c03c919128e2055406940df8c7a159c91a8353018e060c3fc8637007e34e40f4954b065616042ff8d5c818718f491a803f17225c1c09840a38f2a0f6c15383d107ae00fc03e801f160608f4072810f0c6e07a43d780c30826034c56b8437012e3d6c54e83c3263e028a069c07d003e054204bc437012d030e31e927319e62c1204bc18301da274a044c65500c600f401f807d003e4644a3886390702056c0af8a071975018e031807d003e00040dd9471000e18f4a01926f0f0202241d088cb165502261d08b2c80c7018c02c801f011218f491a962d17e202561d08b288113051455a406387ae018c02c801f011218f41e883db246a08f41538aab157e2ad41f185fc8113018c1e883db054e1c942a98bbc80c72e241eb80592e0e2ad41d38a9080b3016400f809500c501967cd972520c5018e02c926f00b201f400f8063079a0f6431e800116ee0a9c00394030a5201d406186330f020194044916d0f2623ac30481e911a623a426c408981ce2caa032c3a100e9018e02c8655011201f411280590232007c1eb863d037600040d09403165a305c0c280712d5d016604b85f5003e01f432a806300ca35ac60a8a6914da4bac7f28c710a5201640f38d71282e156c42a88571ac6225444b88d301a635d4973803c81a71bbc2f380c10c6e10dc55292cb2b761eac26c818702fe1194233877f0efa1c8c25c406580c6025c069806481b70744a3540d3a5ce17d400f88530c7a1e5408c8655007a2fc447a80d317fe276c48e85a90a26569c93980f681a7007c03e865525ce00f460685f51fca18f432687b907a62b948d98be301861c9c7b387d726e626340698f6880cb025c03180650bea007c429863d0f2a046403e8655007a30346088bf111ea1e0406d83d317fe24746ea851311ca49ccadd8c0a81b701f46068119003e2f8c07280c31ed61f5c0e14065812e007c031811900fa0f441ed8be301ca17d47f2852910a64bac31e811901b612a408782f900ca037c0f3941710a2375469f8d39086e1fe40db8f5b02fa4c7c0ef40df869a04e2032c55b00ca01640f385311a79036e3ca8119181a2ffc60888f513b624746ea85b30a26231447292732b56302a069c55b0975028e2fa8cd880c7025c01f806301464b9c3d240a3812e007c031947102324b9c05180d30866076a069d2e7003e18e42fa807d0c9a1ee41e9898d15ca0a9c3eb80db0186070a051c01f28e2088c31c91910bea01f4326855b0146034c3dc83d315ca0a9c06187271ece1f5c71b8f6b09362b8a031c09700c6037c01f807d19921e9400f8c2b00fa14cc2fa811907b603945f680c302733d6c1e1931f19b1039e39393c881bf018c04b801f25d6037c04b801f25d600fc08c833712722eec1f2839b0bfa20c45f740df807e046403e801f07a60f4407282a701be307c3b496a281bf00fc08c80db0186037c7b587810f322ee206fc03f276e3d6c1cd843717e5036e01f839b17e9018e01f8097003e01f40318cc9185618cc31e92eb24e62f2461384b501de235c15383d3181214ac3034063807e025c00f863d25d649cc069806301b6307a069c01f25d6046419b80df07ca083c073406380fa028c319803f07a60f44153806307362fda051c03f1782250c60e409781a6025c59480a317022e6432a803d165207a403e8b91018218dc3d78119003e505c4288857124a18f41ed8be301ca36fc5a38b9324e62e3c2a187270dde2942098c3b11425025e069865502620f6c04b413180fa046407280d317c6028c1ee801f026235ac60a8d430186143c42b89250272054430941399a8630540f48be300fa35ac00f893f29a2358c2f98fe50f4e14a481b413180fa))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c02a803f01164b9c6b986350ae60f446a081e907b62f8c6bb86490f5e00c46b480c70a1e1c9c4288857168e233441d88d3124a35bc25987ab1ac217dc235932116120cbc2a494a508ee136c03680eb086a12b429386eb0ecd00c600f805507ae00fc6bb808b25ce35cc31a83d11a820f6c5f1803101862c2466d8851236e4a6402b8c6f04161a0c10696271add015e1eb83db007e2f8c02a801f01164b9c6b9863507a2350466d805710a1030e04580310bee007c02a83d707a200fc6a08d7725ce35cc31a81e90dca023433a8c6e8063007c02a83d707a200fc6a0808b25ce35cc31a83db17c6358401880a196120cbcaba816300e632e2018c03f07ae007c02a8d61018631bc1eb803f00aa007c04592e71ae6176c1e88d411aee1ebc32486350ae607a41ed8be314c229943ca86ef2d6255149598dd5123a58044a481ad035e2144018884103fe226405080c51019030e01f83d7003e01546b0808b043e593a045c01f07ae015401f9671172d015e75c889f013235ba02ac055007e0f4402b83a5179d015e04580c300ae4b9c02a83db2c46015401f88b3241645ac4b38c190bc60702045c05700aa0f7c1f080c300aa0ff49738055007e038c0458929241645ac0c540e3807e0e945da408b8f0e1ecc603868b25ea06dc3cf873b29ee015401f8a45074a594c5e9807b8bee022a02bc0c325ce01541ed80e300f6015c01f832d26662fa203dc0c325ce015401f84171166482c8b5807b1855038e02a803f07c61de2061c055074e00fc9ca407b80aa0f8c36d4057807e0cb45f6405580aa015c1eb80c3156a0f445ff83db17c6007c2a8832f00f62ef411c8563182a1ecc0db840d039e066c40a8bd10cfa55ac810407b80aa015c9738c110c5a17641eb80c3156a154432c8903124a038c3d983d726961cec03d40e380aa015c1eb80c3156a15441ed8be3065e007c2058bd106821ff43789107038655ac88740c380aa015c9738c110c5a17641eb83db17c6030c3d9865b120624940db879f2b4210345e8873b0e9e54fc0ea89690af1030e1eb805500ae4b9c608862d07a22ffc60a893329f22ef202bc3d72cae015602a863107ae0f6c5f183d100ae030c62d81330479030e0f4863100ae0f5c1ed8be30186043c0ff880511fe039402a801f04723c648b580fd0fa21f5461c8c2d0209030e0f4805507ae015c31883db17c63e2403b84971616030c941916b11fe20140ff80b70271030e1eb805700aa01dc24b8b0b0f6625944b181e90c620f6c5f1810501fa4fd447f8079100a07f43c3817d0186310202bc0550c620f5c1ed8be307a2015c62d81e701c631dc69d40e380aa0f5c1e88c5b03ce18c407192e71a7e45ac47f880503fe02dc098816d1a8504c61eb83d100aa316c0f3863101c64b9c69f916b11fe20140fe817d1202225447e8eb9253217640db89691a72152c37796b51e1e161c69e8e25090d038e02a83d707a2007c0fc405787ae0f6c5f1805503d2015c97380e3042a125c31882030f6601e48b588fd11fe24048db8805112a143c0ff81fd016e05f40db879f12d259b46ad813107be19dc97a87ed07260dcc3e9951b0e15080e6b582031ae908566348c1f040715147f340e380ae4b9c26680f922d6038c0f4863111fe20140ff80b702db0f5c1ed8be302731ecc3c381b70f3e301cad0840d102a0e3c1c98731117104c637785d90c6204e2071c1e90c62015c97384cd01f245ac47f880503fa05f40ff80b71202225447e8eb9236e176402a83d707a2007c3fe80e3092e06dc4b48d630a961bbc09883df02734f34a6485b5090e161c38b413187ae06dc4b48d630f0e29ac5378643036a1cacaf28d7125a6118c03684870c4610d41bb85af0fb9038e3188c710f5e3b049a1932b288611fa02bc05507ae0f6c5f1801f046e015c101850f100a23fc07e82a480af190c2668055003e0f5c11b81e90c620a9407e88ff1202201409081fd0f1a586c0be8931086a03dc1138c6680ab015497383d107ae015c69f85d9036618c41ed8be329f208f405f8551065e371432c900f03ca182c47e80eb1d7208741ef87150822350a02bc05703d20154973863107ae0f6c5f18c3922d623fc4028cdb0a1e07fc4b18965160602dc07187b307f60f5c1ed8be30fa60f6c1eb83410e9a262445c935481c70f5c0d9865307b62f8c1e8801f08160d04b618ad30ffa1bc481581c303ae085202bd4f900ab0f5c1e8805517020f441eb839880ab038c31883d707b62f8c00f81e9026208ec08280fd11fe201466d850f03fe07f44b1896516162c0c09080b702fa31e445f87450c861e3427a87d30ade0154229933b00ad04c60f480e30c620f5c1ed8be3027203f447f88050a1e07fc0fe8121016e18c407180fd11fe20140be81310f1a24c421a8641044e2402098c6410f1a48ac2e085bf09ea15ec081865307ae0f6c5f183d1003e358c5278d5b0f6610448f580c3026219c493587d3226615a42cf924302be221209cc10303d218c45cc87b30822178c48388fd11fe24044819299100a2254492850f03fe2e4405b864327be04e45c9816d171e1bbc2318487086a45ec39d93e50ba618943e9850482db261c4c5816c844f152c44a857f273d038e1eb83d12c0618c41eb83db17c6007c071810501fa23f447f8eb9100a336c04c968b160904167c48a9c81c7) (q (ReplayFast.packedGroup 6 0x1620e2c3d1014301a4082805929f208f2043c17f2c6901ee03d82610366102c52280a12e0a173c043806a82134afc9b64105820a07a40ee810900d200fc0e286d3238907161cf8ad28213077431885e3007e01640348109020a071403c810b0cb2240c492890111c600c40f48ae9192a34643788ced12f21cec0be898927024a820eec6310bc600fc02c8069021204140e280790216196447f88052c9609ca085c551024209cc3b88191021507160828109006207a403486310caa191401f8573038a251c2a8821911fa240c49281dd0e7633b464a41dd9d72262469087af0132233468d811509663a9a0e2c105006201a401f821915d1045e10181c4822317c40fd81dc821301a4018803f2b7a18c42f1810526621964480889511c623fc40280590366042403c85f10c82044408b964b03f7077c91780da822f00fc03495bd0dfe1954b7f8116822301a4018803f2b7d042601f80692b7a18c42f193310cb2240c4928901112a23fc8cc916d15d2325468b8073125633b4646848d1a321cec0848d1a8217258c29c812102162c14088918683cb0cd40fd410b8a52154429c8121094e2c14015810b230d04862a88614822f1ff482b410988c24ff2082d4f900b103f6a46903481db0fe43e240b985f65912008c011003a045a045c753220501f674e82a11ec501a602c80ed00d2016411083f51dae06cc03e953d044d01a602c822103660fd410d8ed7286a323c034953d014101a631880590062001c8b588fd11fe3ae4402806902fa1372034c22103660fd410d851d286a09fc034843f1dba189c13b81dd03c617dc624835b23821a2406386f7008e0bec33e81150116328203ec22103660fd410d9435191e028202cc0b90f66016432a820d00fa08ec0df840f26963a7c8c5821b0742079432a803f0c622a745c089070432041447f86d3172a2f8c4028b9123f607fc39b817d016e167c28d9454817302e41d080588173016432a820d007e01f411d8631153a251c2a888ff100a3a7c5c087fd043247ec827968b01722e5202cc03100fa00fc32a820d04763a7c68481bf0212103c10d8ec50f664d2c5ba80fd1202287c5118ae900b201c468b8141055d016601f8ae90aa22dd432a823b034234740908059285a3e42084c07d007e00c4690807d007e00c45ba80fd11fa083432a823b15d25a2ca5e85151a3501f694d807d074204220fed17306b5042603e81fd0212100407583d301fa242441f93db0aa211da084c1fd00fa00c410a81e904ea2024318803100fa03f448088ff100a085466d93db06761ebc47e8eb907ea05f40c180070c820ea4045932b00e2045439d8c9722e6572c08442158752324a0fec07d041a00c41d48ace817305f4a2a408b9926026464d406f80de0cd45aa407d817201f44df882080fb02e41f7820d0c6206fc03e8aa9120e23fc4848805107e0f4ca6e8b71175a14ec117407d8172100404583d3120e23f4484883f0aa201f2045c0b908020834483808b11f902e694d80b9045a2e3410a820d037e0fd454d863103fa0794304860b043a531c08a8b8683fb241c47f88050c621b4c0fe8b8502fa08c41398b82845f576c8068476817308b4320821503d208343188655045e1b4c05c8ba7120e23fc480880519b647ec0ff8b7102fa02dc39b8273260e2e8421a854d06de4e7a05cc22f045a085411f87af042a07a436986410c6219147c4894711fa23fc48088a11d72201447191fb03fe05f405c922b0ef6178c3ca809926561ea439f873d06c21bb41dc857704820aac4418887121a20442ba88cc847f07a436986310bae196c47f880523f6175c32d88fd1d7217bc2de87af01324cac39d8231173a4ff45cd423186de5ad2117c215041a3262116c215044f069400342198312217210ac031041a2a645b9863128de23fc4028cdb07b22d82090c4cd01fa23fc4028120841b405c0188956841700fc52b87ff12c9080e3189393086e14fc4e7846508ce05fc26c877d0efe12da0fdc547294907e607e88ff2332201447e86310c8a15cc0c189a313a602f4b7380c3119a1ffc3bf80b9097a4fea06dc5f101b5073e179865e814b02942504025804a13420e2c5db2595070e01884e6838300c401e41af800e307a0d6d2e711f1066e01883dc831713e42c6416d806209ba0b4c0312d71058e01891f481ff155407f4117822e067209cc0ef03f504ce64788e082630664473410d864a2a3a084c431056103a61bb8bb681c71f0c34040c78d3a1fda062c4d50e51030e07e8901109e225447f919911fa1794322854b0dde071410c40a1822a0204084408b81d604540868aa280fb03ac08a84770eda2daa02ac631017e15448074031803e0f5c02a803100af1444609403187ae00fc02a801f01164b9c6b9863507a235041ed8be3006201f45848cdb10ae20ec46980571ad215248e18477096612d407581691add015e1eb83db007e2f8c02a801f01164b9c6b9863507a2350403e8b09065e015c2fb8031124635bc29e816300da1ce203ec08b00ae02342fb87390061015e02a803f07ae007c04592e71ae618d41e88d4107b62f8c6b0807d1ad2015c050407d818e143c393807c80af01541eb801f007e022c01892e518de358437787b307b62f8c9ef8d6f0a6a1e7c20681b7010604e41c78cb90dfe20540a6815506e62a840744031803e) (ReplayFast.packedGroup 6 0x22e04590ff22121d54885408b81161d7c3ac91108117022c88040df81be2124b4090b481bf21dc90388231116037c0759215023a00fc06740eb9ece3d8c3a98f6881bf3e0c7c087531f09021632081b703c901ae2f8859d085e31f40db857b033e01ac97c8085243e00ac15a80b5099218641a7406b833e0ffc0db80fb005639ac13c806b08ea2ebc2e783c1072902f61bc8e32813746e480c406f87e607bc2144069817a01a494d809b17ba1954037822107520512037c0bd037e0fd410d80eb017a01a494d809b17ba26f41ec8bed040a195480b813700de037c59a409b817a044409e8069075200c404d413d80d22c841cf81ba822301a41ec9423066203ac08a800701023a8c0c781ef17cd037e0f7818e817b4a6c1e680df027a06ec01883d90caa04448e4949f2c4a24c400380bd0c5a0e740d4413d879a4a6c06f803107b200040dc811183760f6464281bb000207bc7fd824f06be2f3c5ee96b11769037e1ec803125360f3406f81110a1a059a088c3d900620154320813d0222059e10681d88223000401883d900ea07bca6b8ffb08ae093c99b82930221037e1f9800100aa17c492e8191036e00c432083cd03ba10fc0b383d900620154320813d0002037c0ec867d0846415c14b8ffa81bf0f6401880550c8204f4000807503de10a47fd82f106da034c3eb80de843b1eec97c416182c20c3c190421986da418a0f2c5f103c9085616390c2841b0e7c96841fb9ff641741678f1883f354bc1c841e5832e56ca0eec1b710b20e2a0e4c63f053107162a28c0283532c9c58f89331669067e0838b7a830f18c424441838aba38320b7c5f1240a518caa68298826f04dc58e4145976601a459a4137959601a455f412f8f5e14b2088ca9515b62b04aa58ad08213428c14a8eea820b4a6c01e40ff80b200f2077c4d7141502f605e8055193e0e845ae40bd9642026e1d08bcc81333bb476f85871d49024e1be91c1003a077a039c3611fd501c6038890080ab0f3402a809b000e1764318865b11fe01cc0f38105233245b494d83d70126125c1148d2a8127026c00385d90c62196c47f8805017a46648b68909107e240444a88d1143228545b98d0d036e03044bc809302fa342c8cf8111192501561e6805480db1554253806c80ab0f6402a406d836e03fa02ac4cd0136154400385d90c62196c039810511fe46648b68903124a242441f880525360f5c02c86550f6a02fc66d832f00aa23045b9813701d603bc0be806d1a1e587c9c384bf10fa342a039c3cd07ae001c2ec86310136196c47f919922da016494d8c590f2a1544484883f1202225447188fd1d7215cc322803f189607a43d78099119a4cac62984b30e0e1cec0fc8b3b036e01cc235843b0a4e314407580c112f204240974073a6561cfc3ca89c113861c040398c4e822f079c960411180da079207fc5f701fd024e377811680e71ea403983ab0efe1df4487401d803a024a085c4eb262101ce03994cc821305f4b6b41059202213c47f880511fa46dc0f3818303524c54b6696e681370f3494d809a81870db47c3409b800e041408480310136069468a409b834a1e5450a8a1915ce0cfc1f9809b16e608ac21481ef07b2335a04dc1a5018645ac480884f11fe466440288fd236e079c2ec8183134606a498a96e713a60ea43be81c92dde026cb2c803b102e2b84478834902dd0426082800700b218c46328ac50062312c3c083a12d6a2cf4b3a8c5c820b001c02c8655006208641ec89d681ff190c07f40a1887a1dfc2c4405980b2042c2f8810900d201ec0508105007e051431583d317c6241c47f880514f205f4437410b807e01a403d865500b20284621853701d604242a880790bb218c432c8909107e11dcb02410980f601640d980a10f7e01a462181f1020a00fc0a2865312ca241c47e9299038a15ec2f881dd02162d344498109160a56a467a41098f7e07c4329889309661e6a03dc07b00b206cc08280690c6200fc6a181090aa2251c47f8909100a20fc1e98be3080a08ba084c06900f600fc0828d43030e016203dc059021201ec32092b7014218ac3dc8111023206cc0348655007e263c5d8819104e65154090819e822301ec02c8109014201a401f8641256e18ac63e811112ed01ee02c80a1131e071405080690c6200fc03d8d6d01f212d42d283d311fe2f8c46891c280f707148b588fd00f6046405087df00d2016432a803f0ada1ff41e996d917c6039407580bf25d21db46b2407b814201644c784cd01f207148b580a1121220fc084805900d200fc0fd8643132245ac47f919900d2016429d803f14b201ec8b68d1a8213028402c898f0211080e0c49392833f01642f880a10f7204643ef80690ca6195401f83d317c6067c05f87fd1ec104260ee8069023200fc08486310cba242441f80a100b207ee1e986572db107760508059131e02843dc81f100d201643298631007e07144498de109662c0458294cf11fa4a649bd96d8822337844b140a180b201a4082803f014234fc97392ab1a1102860828069007e18c4a3788ff233245b468480a1147228ec03d805881430414034803f0c620284a378901112a238c02c81dd0c8234e42a68a3b147206cc3778131022107760828069007e18c4a3788ff233234fc8b680311a1107160e280a103ba01a401f8ad715d2200444841dd9bc2))) (q (ReplayFast.packedGroup 6 0x23c17b82f508421c7419f8130811f023c1ec80c503de2c5a047c0c107b21c7405780c5083a106420d87d90f9605c404780b10042029c1fc81f71bd21bd2058c3d9018a28bc1b08fa8811f0f64062841902e21c7444e808f030618a405883f92cfd05c60c7889d0332067c1678170833f0d7c8744199859209c20c7c57d084d060e7098a331b5905be16482cf22260d9c874416782ce07cc1b382cb1e71059e7b282cb1e8505062118a748263007caa0866d00aa3fc2060c3d90e3a02bc00f80c503de00040a086410fba1c6c05680c105ee04c20a0cdf7113a02bc1ec80c502820516086891082830f646fb803100260ae438c813780021c7400f82f502630cfcaa0866d00aa2b7a085d08b06c6427a060c3d90ba20312057c3d9000203143eb81ef0e12024e91897168103171c51540559632015429c853d1629015658c8b130aa2361a011d0bd1e61005e00b8055143e008c1d089868047015400b8023143e269c0d28a5d00ce015400b80230caa024c1ff8c8e80e340647fd82c31e3101b67fd903506ce418a035c7d314e9015600b839b00d5009e3cb87128047007c22c801780321a6c0138055002e008c346869f083a09f202ac001079a0f6406280270046091c02a842907ea25d40fb806c80ab006434f869b004e005c011868d00a901b61248245004607b46d985b902160c4202ac41904f900a61e980c4804b06dc40a401b885a347a008c0190036004200cc0190282059c00c8069015e006602a842f0032051401f89cb00b2083c1d98f550446365c0cc80fe8033015400c802900da00947aa80f680db00fc02a813113de0154320838d1eaa04dc5298071041d00a600c89a9004a0e9c09b402593de015200cc14503061e541028019005200fc0f3816f0262063c012820f0ffa125c51d806d07a2067409b9425144501b631885e3007e01543208081085e1a842f882990b3a1dec0be89790e2e295c0368a52804b00fc02a80810d261a2c3e780250dbe295c37b8a5301821bbc788418f807e01543208081085e00a4119823925ce0a641d987cf1b3a1dec0be95a50416294c588885482df00fc0c18795040a0154320842f02de020c4d78a53046e083c14c863117bd060e537803f137905be02a81830101044e1ec80c50226108c21081fa8283217c02ac16f007e007c02a820f14be06940188a2280ab05bc0a08055038105be00f89b900d205160a289a882cf01a44dc4145874a267a0a0c7b32b8e020209ec33d0189044e1ec80c50226024209bc98b007e25ca098c955007e2592095c4210e5d044e21281da822341e484183691f3d031e16e929080e301c4a2240c5818e00fc5f1929b018e03140e0410587ce206499140c7854e2fac062d17900d22f8a057c0310209022e15a8cb480cf27bc0db87b30116103403340ab9ad200fc6104085807e3072033c0c5036e2d344f787b300ce1f049d240678f664bd43cf8651018a11bc0db8113169a17c44f78041003e4a6c04286410af6373443781410ad204c414c8c91018e019c248951d015602bc08840ab810a1e7c32880c508de1ecc4f78041036e044c0a08b4d25ea15a4063951d0af617c46e6864105321244033886f0262007c94d80ab0223205412193a6818b085c2bd85f10f3e19440db85fb081a0e4a05ac6410f120a4422886cc812729ac53189a71472016424b89c881171a7c34693a480d7287c01f89a08083021497386410082022c04980c507a61a4434a827b0be206dc3428341011a037c05a806a818b024c0db83ed0369024e02081b725ce024c062819107e610fa062c1b724ba107c0da409381160104347864101260314172844c818b1f5c049c57b0be206dc045846d2a2601043078e8d08f2066c15d82e305a2370c72b8705018a3a0c2cc81b70be2077ca8b925c811704440458041068204ac973808b0be206dc34883d32ace024c950412b836e1e846d08111011601041a08111011601042f8857b036e11c400f82e50ade0c04205840d04721ff427b411d807a2f6a088c08b00821e843488085036e17c4973811d083e04449d381f9275d04760db81b48223107cb5e93ae816b054c0a792ba81174b9c0db8041067e022c3e892a104f6037a045c6ff25ce19040db80410f4202142f8857b01161b8c37085d50222037c95087d7016904460db85f101be4be2045c7a1010a17c4320808b25f21ba40db92e70dce037e3d0869107260e441dd956681171e8404587d7036e1a543498041010a17c42bd80b50baa11d406f81910b3200ac5be8a8081bf06dc2bd85f10f42010434a869301161f5c05a85d508ea021406f84f702a61eec261802b18fa0cf40cd40eb986600fc5da40df82ba057c95c40b58c32382c0af81530f75022e32081b700821e8434280850be24a8414c8191242e022c34a86930c8215ec2ea847500562df426180b505ca4c4490f819a816b130c3ee87bb0c4e1ee40a580b505a2066a020c27b0081022e74987a71d0d010600f85f1036e1e84348808525ce0e4c1c883bb2ace4a840ef925d0fae106c02086530c32369c11c85f10c8202340ad821c80831e840db83930d224b9c1c883bb2ace4a843eb87cb0fa217c4320859d0af61a3c042846d0dba175407492f90dc213a427084cd008205bc15d86dd0d9e04ac177830b01be022a020c6410af606b453981950081) (q (ReplayFast.packedGroup 6 0x249467181ff2b421cec3a78d1b0a72145c57480f700ce325403c86f10eca0e5c0bf803703d603c407981390dfa02849bc87230f6211a404342e785c600c424b8bf085cb00c417182db00b22fc2171c031074a00fc5e642df80d22fc216ec031031e2fc216dc03105b600c400f806918ad0b6e6178c4c838f071c6a0407b80f62ffc6098c15181e18b473142d9803e1ff2169c8fb22260b1c7a1407b982201ec6b942bb9e9a3c0c1b48f6a82cf3efc8768369223101ce15d807280df0aec037404f8576013a062c1670189076e15d81da85a30aeca4e42c9899e0312139c27301890ae61ec80c484e309c406242b5857647f2159c2bb2c4906b615d81ac85630aec99b426184c2031212fc25f01890abe15d931a85530aec57542a785765afa152c2bb13c50a5e15d949a85270aec364429185764ffa146d6410189099e15d826685130aec538427f857633f2005c00b018909f615d96c484f30aec26f427785760e8a099c133018909d615d84a484cb0aec1a240f5857603d2131c2bb24fd096615d88c884ab0aec38d42458576260a116c2bb2aa1082e15d9568840b095406241f78576542a0f7c2bb2931077615d93ac83b30aec98141bb857651da0dcc2bb04b106ae15d871c833f1cb4062419b85d203120c2c2e5018905be16f80c482a30bb4062413785ce0312089c2d9018903b617180c481cf0b6c06240e585a6031205ac2d10189029615d826281270bbc062408f8e66031203ec2bb033501d639b80c480e74cdc0b680130c7e457a037c14f24f9013e8e49477293a082a011c01500020f6403780c4802b013c011801507b203140f78075022629d2027c0730eea1a440118015083200041ec80c503de0f34018807d03ba0bc4049804e80fb01cc3ba86970046005400083d9018a0f3403a80310186115c15c80e680e7008c00a8001079a0f64062807500620d6cab3817701861f5c3e587d90e5e1c7407485cb2929008e00a83cd00620f6413282632cbe008a027c3d90459005619f803107b2527400083cd018a01d413380150096030c8e08072802b00c400b83d904ce100c01580a9002a0f3405280210c86527400080c500ea013c3e687d709f216ec7fe81a30185013e1ec8031002e099c201802b079a0c4c0108643293a106400080c503de01d40278457000a3fd41b58234809f527400b808f03ba51d413d82fd0be202d412287dd0e3e1e141194015800200c41fc83cd0b0a04dc1e68001002a01f41ec901701ca190c018801701da012c027949d018a07bc3eb8b0d040a001a09bc3cd0002005403e83d90062527409b407d87b2029c80b933703550196032906f06c641d200ac01500020f3401884190b09008e00083d9018a07bc1e68075006247248f681f728ee23249819625037224c44168199000e0b1c1f48189030a01f45904015879a0f640628075006205bc8e4947704ca098cb12949f0d3224c43448015000e0d6c011815103b2067c5148369057e23ea0b7c3cd000205bc1ec80c501220f641fc842a82df00040dd416787b20aec01f8cb9067201649c2410583d60412045c16f02cd006600c808a84e7006439a40ed803203b2080c019020109c600c849284030064100426f8032330a135c01918e5098600c88f684bf0064306425d80322df212dc019140104ce00c813284af006454341b1803206c212ac0192ac9091e00c921e848b006445b424380324aa2120c019254508fe00c872a84670064351402b803200aa0c9d1ef25f60b140c94231a29e0d8c85c41138fae044a084c109052e4b0a105c5af2a150816105820483770f640dd419d833a06840298ffc845f31a401f8bc0845b1cbc062422b8af2358429a8d6e845308dca6b40c381860dac452407384520dac03942299f1a0d7c7c340c381863e62101c01f007e088c65c8cb7040632c2111c01f007e088c65c4227a66255d45844223807e03e47728c32844308847008e2c84430d7c1b68e72843b38cc1af8e76843738cc1b68e92843342841b6914c842f42141b69118841f08647fd420d86be0db47a5420b87b203141518195161a001c3a482bd2156426c2c38fa8840b438c7da858721ad026e04d902a83f3002473682bf1b8107ce85582c31ed5039e2118421064a0f640628f191ff60b0c07341e59ec6428c16190dc837727d4062418d81ba0632032c36d06be4322010c1bb07b203140008031004201940f28051079a5484002406587b200c401080c524fe07cc0fc800703de000403241f983e60f64018802124fe24c2011c1f911f6008c2c38b5683f30b0416389fa83db0084018841903da0bc45b381f787b21a620f9c02107b212920f6c00107b2031400281ba83cb004c0d6845683b700c461b419983320dbc1b0912083b343a47a482bf218d06ee00080af20ba06a61ec81ef0189067e6458fb083333f741b18fc4804300840c7c3d900ea0312010c3cd004104de2dc80c4811f078c4cd81dc804304dc04780af00620f64062802103de0d6c8e087770fba19045758dec82e30dbc8a74137815e044a095c3d902560312058c0b11f3904c6098907481633e941638ef2811f02bc1ec80c5011e02c4095c12b095d04c685282c71e4d03067088e2905823852058c0af011e0f64a5883d9018a42e41af836307d61f448a7408f87b20314057808f02e20bdc09b408f87b2) (ReplayFast.packedGroup 6 0x19444e81c3217101960ab80d509e21394279825d217205cc3148061878e095202fc2b12e22004c22b84ef039100e60078039009a04fc0ee403980be24440078039015a04341838279077a0e2a02fc00f05ea00e601c814b00be01340ee405f80d6520a024c4211fd500e604090b9009a13cc157400f8006424c00f8df7008a423c3568039022203b4089891100ca1d8c3ab876102164244846800f2112012475a803500be223c44591cf23c227347bc813f285a146c266859a80bf3ad414d8feb02aa0ae419980c517a1012615c800b025d00e6001909300721e9c8464039808a02dc01c809300ca000c8479093003e37dc02f80490192424408f80608193027438286ad2a1a28244444061813a0ae403090890076033408c83031ef2046c064412f82063faa030c6bd0936210a024c003008a423c02f803900ca027405b8df70216018408f80cd005e00ec75a90890d7a012208fc003008a423c02f803900ca1c1484986ad01c3282441440618232049c08f8eb51fd63de4030921280bf37dc26684d500bd03267f581031d69017e26990891be2042a01cc0b51222000c022908f0eae424401c82870612419a01cc30f1ef20c34184908720ce105402f400386da0d7c0638045144e1ac400181110072038486480b512220a3c3ab94ed224a21c4435830f104e22347be80c9007e4852070c111008a289c1af836d003e37dc151809301c23b540978f7d0292057488f880b0eaa0a0489282fd2165052615c8103206504be1af836d147a0a0417d90b281c3011451382951479000e1b6835f018e011451380ed1222000c02682210ec6449c88f87c90faa457c07081552065000e0638045144e044c032870501da244414786b1099a000c4e840c786be0db4110812f009a052448882cb057a448486480c7134a19fc1e3920882930d7c1b68149084240ca0a4c36d06be37dc097822106ba01f43dc806b144e0b1409c90c90faa0f1444e82f70c5213948928755223d04e63ee8c8102671904154412f86be0db408882cf00d64482094c12906da0d7c73a41299c5e0d8c70c4111841a0442001c915122e47848e3915d00060aaa090c1e70c622bc400d411d870a17e40ef411782b2053404941119e3e0d8c7934109a1220d8c8544107853a3aea081c1d10475040643494ec81f7128c00d40f9822203e47db83671f7903e61b28a8c804f006c3eb87d3004d03c683b8fb506e2438a073d0851f7e0dc488c40df8156006a068c01b0406023a05fc8331b6e3e62047c03717a1021e0508ade80ff00ec15c86d10b0e230c41480d1007e03e46b940759cee38cc1b38e92808b01d40224027804e42540789126808b01140cd801b0fae01aa022c0450336006c3eb87d3041d0116014804500fd021614f8aa080ff00c406e807f01ce066c0c280170036007c15c87d70f9a1f4c0cf8205047208dc77381b7010a0e2410d8ded03a2074c06f85d5011e0c5c3a88519010d023e18e8149043102163e9807f01ce0614047831b063e09ec0a492310109023e3e987d7036e00c400b8205033e023c06e819b003602fc34883590d6e193c0838ded1b3a074cae48086817f06dc09940ab945a3fea022c04500b2039c0cd81850062005c00d82b90fae1f343ed8029011e1f4c0cf80bf081606fc05580dd01f609ec1198ded042e0d646ce8957043e48c4199810917a103ee18d8319042204a2079d0a1229a0dc47eb40f186e23f2205fc08f0062005c3e9826f00521f5c022805900fe066c0c2801b003e0ae4a5e96fb022a15b405f8333181a305460784bb025e2ffa022c07f0336061400d801f05721f5c0228103022a15b412980bfa0fa0db488240ab840a023c6d08270808b52f400f82b9015608ec0478031002e1f4c137801f033e039c0c282b9081624ec022831f0632189437192410df6070408e8927182502ae3e681510062005c3e987d704c2007c15c819b030a006c1298216810b599c8a5407f806e0ae400f807f010a02fc0558226817f15142a48b08815702ac078843b024102ae6b4843b01e1021604280ab006e021400f82b9017e15046b040bf810a01fc294801f057214bcaa78d6e812f0904ad7408580fe14a40188017057200a403a87d304be15142a5808501f6041c24f8c1680ff0ae439d8097017e03cc014807500fe03ee01f80591a7635ac24b822e80ff07146068c230ae201fa079c0bf0157007c15c8075015502fe04b8545003e0ae40e08056810b151429c8085017d025e3e9809681e303c46b7853d161103c62a88539160902fe2a285391ac9025e0478031002e025a050c01f006e08aa043c18502a20592041c36f046900de1cd801a80570644015401b806e007c018818f003500de01882e300d2020c574803705ba00a402c8631120e02fc08b82da810700c417180690142348401b8029010e016416d81e7120e23fc40295ed1a32190c671817d1206249400f8083046e005c41095b102f61f4c39d81011a3614e40ea8c94814301a41718031006e00a4043805905b6079c48388ff100a57b468c864319c605f400f8083046e005c3ef87fd036e05ec07d8c95009e090c4b486ff0211020e034808700b2020c16d408780620b8c16f4037831e0b9401882e31a1201f401882e317e218c41738d210f6607ac2f18a1d1442007c48388fd11fe240c94c88052332)))) (q (q (ReplayFast.packedGroup 6 0x340bd8065005502360a980d280cb07d48af86290166064a015c01f0036003403281490946010403e87d702f61f2c3ec803100560234916817301e900ae0068031002e064c1e2817701de1bfc237802a811b007c00d800d00ca0524251804100fa1f5c0bd87cb0fb21aec01880170372012c0d8818b099a1e443b982e103c202340a98a07011d0196006804100fa1f5c0bd87cb0fb21aec0188017003605e41df877503261e442bd80f500ca062e2bd89b10be2065c0d8818e82f7006c10e8e8d1c660efc8234041801a006c00f82b9008200a40bd837d043a062c0a481910396074c0cd857b031d066e0bd86bb0062135c3c8419180360034020802902f60df407e418f8dba488a0c5c01b0572061e1cf81118036007c088417b8082003400d8a750062011401495670eee1f7432081a1036e1a2410d817a825b04b40f48812825b04b45de41778d7617148bb825a8057065c0154149846e03f2020c00d003637b415c81490d7600c400680290eea1e441ad81770082006c00f822902921aec01880290eea0ae400f81790f220d6c0bb893b00831f6402089b10be246d40ef4149801a03ea098c13102920b0c16790de82ff194c0bf400d8352003400f87fd240226220bdc0310df21bfc0c3817a812f2f1404b4019adba02ec00c41878bee17bc0d0417f8036007c11c8e0706da37aa0bdc01b00621a4436e9567044102561cd809482e300ec35784d5123105960ab8bbd182a549c6084157803607a40ab8c6d22d6463c964415780363b94544402583320094166817a829709d400d814b02c905460b88250804b055c1f4400d835200340c786bd0d76009401f893101d704d40a840258d7e006c35d800d1bee063c344803101fe1d3420787b325ea0c540c5400d831e009435d86b90d7e1a2400d801f01d6061c11b817f015e3fe41af8129001905fe018817f2acd061e01881bf01fe4d543cf818681d7063c01286b90d7e1a2400d8031003e1ff4033839f026a03ac9aa9567080e0efc040418f806e06120c5c40103f9030e00d801f046e030a0c3c0312ace48fc5668080830b32f400d417f877e48fc04041118736017a012c1110846007c3fe87b3004904460bf840b022105fe01881110846007c0bf81a10eb6108c35d86bf0d12006c018801f1bee0d6c7f18bd92ab105fe5a686fe82231bfc00f8423046e1aec35f803100362d340d080c2814b112c1b783631f8501265ad8051009209d40bf4051859a0afc870801b04ea4564052805112b20442052c031014905fe00d8031014a5c6c4ac82ba815f0db41b180ae82f736c41b7836121d50596169836f19163eaa003c01b0f02001a0aec03105a1055e1b783611e95052e13a801b0296055c64582c106de3d920abc2750296006c47d836f1de9052e00d82bf059a052a089c62901920dc46f2410f8226043a09ac1350035054600d801f18de2ef40d281ae8297437c1b7971b1f61052679a82c51ec905063c48785008208ca09fce8d1cde0b2c719400f865e0cb4007413383e6438a047c223011d025e12482b7012d04be1df807c80bf017c65c411f831a0a22082ccbb18660414651411385760b1c8ac8111a2460da47ef410fa1963ed41b490e2801f003c585410b803e08e203bc00f04262c2a034ca91007e2a7400f8069154d003e085800f021e01a400f823b1d3e01dc01b8a9d02422ad2087c00f0216044402c86310062005c00d801f00d201dc11c81e71dca00a456b8041035a1f0448388ff100a338c0ff817d016e043c950823f0fa207ea088c037021601a455a400f822208f408881130036007c1cd800e8227044400d81cf02260e6c56341138f5e042c01b818715690446034810b803e1f7c0e08abc820f042c0838da906de36f2086d5a10ff9042e6f1836f1d11041e1668ddf06de39a2081c57b06a903267188e330c5103163d390a2815f38640064085810a041a00cc249003102161928084815b076c0724081895e024a035c24b0eea08ca02fc05917a1012679b82c11ecd00e609982a4806b01ccb88400f9612016455a400d800637dc1ae800f001a00e401a805f029a3faa01ac03500920d7401c800d001e000c00f8df704420204517806b077a0e2c7f583070c223672035c9a500d50126001800d009237da035c1ab262101260e88fea8073000c0248003001a00e40ac8fea80cb0d744ab4039801a000c6fb8feb0023007c081400d800600340248039001a000c008810b1d6a003c6fb835d00fa1ee4032806b00e6423ca4182f70eaa4242032d7110222049c087839b156900e60068003001e00e4035948302a63faa01cc00d0006004408582f700d642443aa908e801b000c008810b1d6a003c8498df7122200e4056804d001a1d8c8474035800601947f5400d83860a6c26684f921121acc01a84810882230c40f800d1ef209fc7f540ad821624440408165061e1d748484039801e37dc1ae803900bf0ac4b88801308ae029c64881c9031642e201cc00f000602b2008c0031d6a00e47bc835d044237dc00780110222046c02f80c5015e01ac84781ed021e1c9c55c40af922228bc057827c818b017c00780c50282035a062c35d044237dc00780110006020451789a509c64c4202fc35d044237dc00780110006017c056c06b145d01962128a7480bf057c7f54011802e017c0ab81550022) (q (ReplayFast.packedGroup 6 0xefc00d800900f25c6c0724051806201e407282b30122022c042807901ca0efc1de800300360b5c028816702d2188a048c091003e0822048c01f0475022e018807901ca0f1c001864303ed021603c83c7077e000c00d8031010a320417582ba810b01e41df800300360b5415d407980060efc53a801a80d35a0488a87530ec2445a02bc95700ae01e40db85f1023a01a43ec859c80d306dc2f881df24ba007c00b85930fae050403380ff047225a4034814d02b6036c0d384c1059101e64ab80570be2006c0428c291bd9015e00d803f00f20e7c02b40858036007c041c17d007e0e7c9e285e300be11ec61940798036007c01f839f278a211c65b406982b23362009c419027a000c00d807d0776004c53a4065a0ae1d8481540598006069a02bc189196d014e7b387611ec500f689f8761227900ce00180de804b000c00d80d704fa039a009c1630006006c018802907760ef40dd82b3021d003e3ed870e801b115c0e48012801300247cc8361206500261b1836f1f19001600f8056800700dc00181a90036007c1cf805e800700dc0078085001e000c01481a90036003400481a90006003c002816f0fa2014c0be80c2801f007c0d4803300d21ff2002c037001e000c01481a9003600c400f803f000a03fc02c81c703d250ac6b98067003e006c01f83a100c900160d48003000a009407287d10186000c0d4801f004a00fc014801b02fa00f403c812100a501e601f9580804b06a4012806980ce00e201ec03f003e31bc7d38c5a807300fc0754025807e000c01481a90fa2006c01c8031007a18c40018029007e06a409692ae800b001401b8025006602dc0d4807900d2000c01481a9025a00c4436803c807305f40c492a1007101e605b81a90062006c00f80ff00b259440338d72809b061c00d4025806e001405b8003005206a4042800d00b218c409686d4801b006c00f9580801309b40414005806e00943e98003012606a43e8800d003600c400f804d00120014045806700f204d43c08c6f1fb257749aa408b80b201a603380ea801306a416c81a900ce007c6098c1100122202026c069009902160d496568107048462d4069804a006c1d080538352007c0328b3f27b22e5a012c003005206a43e487d50fa2006c00f817d004a014c182922b0b7e01340c08065167e2e045cb80f7092e18c40348b992082571c5c94053835200fc047404d8352023a01cc031003e304469f8d7301fe055a012c7d102fa4a8400d8025006700dc0074025831201e2007c1a903090026051801a800b06a416c40038006014c0d487d30f921f543e880050012453c040801b02a208c408f80b306da030407a400980620acc01887d300a6000c168814a800b0014126815d01050016004801b0102453c0b6825106e2389c1608e128007014c0d487d30fa2006c018800f00fa0efc001816d0066022c0c140038352001400780530fa61f243ea87d1001a00c400182b300fa0f141de83bf003600c400f802503a20514094804d122200e40b5829701ea0b2c04284ab00320a6406840258062007c11b80bb01222412001c1a9001e01f41df971b0005003e007801b0fa21f4c02980ad004a00c4168800f80a600140d487d30f921f543e88031002e003400d807d077e0f1407c810305960b3451f8a31025e03d43668097001e1d843b181552139014e00281a900fa014c46c81a901ad02462e0819c80a7024400281a9003e08e40ac815302be1f4c3e8800d003600c4052805304c602fa029c01b006204c41b680af06de02c40ba81a300a602fe255839f01a1029600281a9003e08e40a3815902be08dc03e87d1001a0efc05f801b0062098cb8d84ab270e029417b8525014102fe0d4807d077e00140af87d10036000c0578129018e0bdc84f8755021102460d4801f000a08dc03387fc800b06a4002807c8107006c01881830066041a002c0bf0fa605dc002971b012100163e887c90fa6020c05f8177000a0efc08687d50036058407c82cd025d058601887d3010602fc0bb800502e600340ec816082ef05dc0d483bd003e0bdc9d587fc831700dc605416b82da457c02585a709de03ba05fc1a900fa1f543e48083021a062c00287d1001a006c1e2815d1fe637a46f580bf054a169c0b5417381061f4400d8173031a001405382b1052202fa0c6c173021a020c3e487d5031700c400280ad077e19cc6f581ab031905ce0d480d702e50256018809482ef001404141738fa21f543e487d3010604340b9971b0fa602420b9c17301220b3400d8005015a120c8148369203505ce0978005003602b478b8f0d06d23bc2056c3bf015904be00d80311e4e36bc0c186a71de60da404a8f1e821b06a404182cb058a006c12687d30f921f4400f812f0d6a315417b810c825f01f41df86b4823f0f0403e41038206047c89083651fb9047e1b883671f89040e8528fa506d2423a001c01b0fa61f4471e8003015e4292077c03103e2529c14c8a5a8107020c0d487d30f921f543e8801b0062416c6ff8dfd1fea0dc41b38f95206203bc397915f080e02cc0dc807d0b2240f2077c1a9025d02ce0188407053248fa041c0b32e361f4c3e8801b01de0efc041905a81df5c6c3e987d10332006a059c1a900f902561df81ab023d023e04a801a80cb2ca402c8b96805701043e587d90fae01f401886bb0206) (ReplayFast.packedGroup 6 0x21cc8f0891b139a27447bb87570ec613348308021a85a413a005c00d004a0044005800703c600a40018e0b001200840694025800600c409b829305d601f4b8887b91901004600880ed001a007c11c80070006281c088401d800e000c00d8ebf1d4a0dc47764011801a53d4018807d2e221ee40398025001a1f5c00e803c801b000415c82670016001c018800d2c7a51d2005c03100160ae4133923d001a0004005400d85720024001801b0062034c17594d6801700240018031003e08ec005804b026e0bac069400b803e08ec0038003003600c422b81a1247e0ac48ad858301da04dc26695c51ff601b422e85992091001e01a800d0082001c005803b002201140768003007d00ee01a8045001a000c00d803b214e0dac7ef403b80060034005803501da00ec84280410ec2428a01dc003001600d4076801b06d63efc00680410ec23f6a01ac00d0016001c001801b006200d401e814f00fa01bcb88817b03ea1ee405482a70c8601cc064836b1bc900d6006800b006a053c0a6803a806b00340058007006a00843eb817e806b0034001801b0fae37b2010c0310f9a00d2006c00b026e00c4175816905260124b3780090006006c1b78021001a1d8416090dc801b00c400582eb02d204dc149800300363efc00681ee8043006c005813700620bac0b4829300920dbc1b180031fbe448c006c1752e1e04e2005c00b000600c40068169008e59bc7a2805d008a014a006c00b0006006c0188f2906d60d7c7818f4d02ea367478c400780160024001801b000e0034794812b06da1f5c7b5400d800e0ae40b4804700b9001e15c803100860084149816905d6098c024805105225c440068245000d014601082b900620bac0018009029a034a024c0090006438c8ac82c122310086010800900060ae401e842101a5008601084fb09f21f5c001801b1bda02cc53a403d8012000c1f580490c3500ee004800320323fec15e902a803b035c07640138012000c0094011829a0042009c19500bd002e00982b9001600ec001801b003a128c00880fc803b00f400982b90016007c0bc805100220184329823b00521f643e580e9096600744d8800300624bc407f801b003e480c08a839b00f5007601e8031002600a402882b90016007c11d81d70eea00440308653036603748e0801d08da1f643e580e9007602dc00b800300361b1c24e806b039a09cc262805480c30ae40854051807a1dd4009803b0062012c0149566807b004c15c800b0076000c00d8ded0022083a00ac009000604ca009c0030076002405b81950016005406b400b80160114001803d0076002408b905c8017002c01d80b7001200c400b8003032a064c0a186b90fae004c92883230e1a0ad436c91d927621ada005c051007602dc00480030016065416181591ff5002e028803d007602dc0048003008a024c00590a722a2050c8a486ab1f061d648ab82fd216e0a1433d810080bf01140494051807a00ec05b800900064384022819502b201c201ec03b001202dc39080810006064c09e403b816e000c0188169008e59bc02e80452a9a4814030809d0076014408c80690e0a017c01e8063142101a608c809d22a244fc065914900c7056c01f405f800605c487e405180c202740189205008e553405b816900ba0ae4b378003003e017c008806312ae075c03280510b421d8426a911900fe3efa032c003003645541b78fda80c702dc0b4804700ba0ae402f8011006255340228003003645641b78fde80bf000c0b480312cde02dc023805d008a00fa01ec0450006033c414891b00f200f201dc047006202dc0b4805d008a59bc001803b007f019482e403b807602dc0b4804700ba0ae400180310022015a01dc061008e00c413486a5240a553405b816900ba0114b378003023200ec0318a11007a056c044403b807e027402282b90006006c00f8069007a00ec06688251052473c48d8441088a160c03c91510de6017c111407980061c143b091f922a901a604e80450006445487e8705007603840664061808e00c405b816900ba0114b37800900064374870876121850176018822d00550146001801b22820dbc7e740498012000c1f587bd17c100ae00480030092445410a8f448013014400480e5016a010414583090055014602c800900520ae4151805100120ae408840598f66000c773402b8012011405a80030055014601b81048097000ca6b801a805701a48a991510eae443a00cc00300363a4c06483711bcd002603c83bd077e0024178838a801300243eb800904ea006402c40098046002200cc02300320026004807c8033017405380610096008c03e8031002e00642e482470fb205b413a81b905621f5c0d0808502aa053404380f5077a5b7401584ab00a20342043c003027d02163eb8275000604fc053805d037205b4025802300fa00c400b80190b92091c03085a703421f640d882b1255a08042588275010e006a02ec05d00f3008c03e405d84ea0efc00180fa8033006413a802300061f5c3c487850fb204fc2bd80a700c20254018801700fa0ef41e2826b01ea16742e08206803315ec13a80a700c2008c001801f00960ac425885970fae01f41de83c5027e038c00c8023000600c400b82750036007c0a0814880a3029c030801b049e014413b805d0b4d0146194907d21021d7c83f400980a2))) (q (ReplayFast.packedGroup 5 0x18bc47e8c0d29f60a34a1d80a08013001c15c8003003600c400f808300ad001e0048003003600c4011807d0016003400380110fae082c05e801514ea0db41e08e31001e09940624011800e003400480032e36064a003c0070026008c03e801707821f5c3ed87b9006200640dd80108033002c388801d000e0034004800300e1001e011807d002e0f04006800b0012000c00c800703f239e40ca800f003b1b14b4f4007804600643eb80070002002c00b8021003a057c001801b01e60024006807d0f721f6c1e080110e2209940f28485028e0eecb4f86c30d82188425580390315008601881ba8033008c03e800d001600040038009000600c40c9802b04c609640a3815f142212ac8f68931044a026420080d10542019200bc00d004601f43dc80090006005c0c9802b23da0024001810f0035005e00180310fb607dc013401380060024069400d82c6004c000800900060032009c00b0006006c01882eb0fae004c10d81c28027008c3eb87db00620bac005807d0f72000400480030036009c00e80f1161a047c5f280110152513c2848013002e04ec0aa815301e6039c15e8f7b21363ea404f805b0902048c417401780620bac3eb8032802700c417587d70012006c00180f1000242ac15e80e702a602aa008c0030036006400b86288017008c03e87b90006006c01886430016004417584eb0fae004c013811f0032482400bc1131d21004e005801109f2008c3eb803105d6000406a80d90c8601f43dc8003003605b405980ef00ea4822008c0010016008c03e87b9001200c40018c8105260036046803c8017008c01889570062008c00180090016064c3eb801b14ea01f439883bb002e0d5c0db81b504ad002e01886430006013a000c00b0002002c00f804d0471002e00580070012000c78c90191d6600341d683cd0026046c0928f77205600440388ffb008a41741568883238e02e4b5b40118006002c78c80071d6600341e68013024a40ac008816e8027000c41080768023002c00683cd0012000c06b809a801b0024001800b003600c400682b901a601c43eb820b20c60dbc7cd400d8016000c78c80071d6601f40068f770236016403b400d800e000c759800b1e3200340b7902b024a01dc3d9959f000e000c759816f20560494022905d005e002480c801f00221334269802080230274016400d8006011482e80071d66002480c800b1e32004c7fd800d20c2004426689d1122e471cb5b83152c89004600380031d66002c78c801f19f2413c09384d30c05003614182fb2011002e00380090006007c00680250022002c03e80ed008a40647598ffb2056571482e81bd10d2) (q (ReplayFast.packedGroup 1 0x2ef2001c007057200240028003006e00a45ff800b25e60592005c007057200dc00f8009003600a45ff800101ee00142f18067182a569c4998dd50dd6) (ReplayFast.packedGroup 0 0x60004a7c8009000e0ae40474003800e0ae40048003006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39695 : (runProg 6 (evenMask 217) (s39695,get4 s39695 0) p39695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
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
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6283 := (m.poolC false [15, 54] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h28 h30 h56 h60 h64 h78 h84 h87 h91 h94 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s39695 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R Z7315 u16 16),(R u1 Z3 1)⟩,⟨(R Z696 u30 30),(R Z4296 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u91 Z1610 91),(R Z5139 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2306 45),(R Z6281 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z167,Z3519,Z7430,Z167⟩,⟨(R u28 Z991 28),Z4652,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1850,(R Z5314 u84 84),Z1850,Z1850⟩,⟨(R u49 Z2502 49),Z6648,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z333,Z3760,Z7674,Z333⟩,⟨(R u87 Z1183 87),Z4859,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1992,Z5488,Z1992,Z1992⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6915,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z471,Z4072,Z471,Z471⟩,⟨(R u94 Z1351 94),Z5002,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2962 60),(R Z7166 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7337 u16 16),(R u65 Z28 65)⟩,⟨Z809,Z4431,Z809,Z809⟩,⟨(R u94 Z1665 94),(R Z5167 u78 78),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2324 109),Z6328,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3589,(R Z7478 u64 64),(R u1 Z207 1)⟩,⟨(R u28 Z1009 28),Z4743,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1879,(R Z5351 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2520 113),Z6752,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z359,Z3827,Z7728,Z359⟩,⟨(R u87 Z1199 87),(R (R Z4905 u78 78) u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2044,Z5616,Z2044,Z2044⟩,⟨Z2734,Z6938,Z2734,Z2734⟩⟩,⟨⟨(R Z508 u78 78),(R Z4138 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u28 Z1429 28) 60),Z5028,(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨Z2205,Z6008,Z2205,Z2205⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7191,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3403,(R Z7377 u16 16),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4528,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z5211,Z1754,Z1754⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6418,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z262,Z3639,Z7576,Z262⟩,⟨Z1099,(R Z4768 u84 84),Z1099,Z1099⟩,⟨(R u109 Z1924 109),(R Z5384 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2553 113),Z6800,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z384,Z3868,(R Z7832 u64 64),Z384⟩,⟨(R (R Z1253 u84 84) u120 120),Z4928,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2061 56),Z5712,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2795 56),Z6978,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4201,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u94 Z1498 94),(R Z5065 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2230 107),(R Z6098 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),Z7240,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3463,(R (R Z7396 u16 16) u64 64),(R u65 Z115 65)⟩,⟨Z929,Z4569,Z929,Z929⟩,⟨Z1784,Z5261,Z1784,Z1784⟩,⟨Z2477,Z6468,Z2477,Z2477⟩⟩,⟨⟨(R Z295 u78 78),Z3688,(R Z7629 u64 64),(R Z295 u78 78)⟩,⟨Z1133,Z4805,Z1133,Z1133⟩,⟨Z1970,Z5442,Z1970,Z1970⟩,⟨(R u113 Z2613 113),Z6869,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z400,Z4008,Z400,Z400⟩,⟨(R u28 Z1310 28),Z4953,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2086,Z5756,Z2086,Z2086⟩,⟨(R u56 Z2853 56),(R Z7026 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4263 u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1575,(R Z5091 u78 78),Z1575,Z1575⟩,⟨(R u43 Z2247 43),Z6188,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3232 u64 64),(R Z7291 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3322,(R (R Z7319 u16 16) u64 64),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),Z4320,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1614,(R Z5147 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2310 45),(R (R Z6289 u16 16) u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z178,Z3525,Z7437,Z178⟩,⟨(R u28 Z997 28),Z4690,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1859,(R Z5319 u84 84),Z1859,Z1859⟩,⟨(R u113 Z2508 113),Z6694,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3764,Z7678,(R u87 Z340 87)⟩,⟨(R u87 Z1187 87),Z4863,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1996,Z5598,Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z6919 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,⟨(R u91 Z1397 91),Z5006,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2176,Z5823,Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R Z7175 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7341 u16 16),(R u65 Z32 65)⟩,⟨Z813,Z4442,Z813,Z813⟩,⟨(R Z1676 u92 92),(R Z5178 u78 78),(R Z1676 u92 92),(R Z1676 u92 92)⟩,⟨(R u109 Z2328 109),Z6336,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,Z7486,(R u65 Z227 65)⟩,⟨(R Z1064 u23 23),Z4750,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1885,(R Z5366 u84 84),Z1885,Z1885⟩,⟨(R u49 Z2525 49),(R Z6766 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z369,Z3831,Z7803,Z369⟩,⟨(R u56 Z1214 56),(R Z4911 u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,Z5626,Z2049,Z2049⟩,⟨(R Z2759 u62 62),(R Z6945 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4152 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 (R u28 Z1433 28) 60),Z5036,(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u43 Z2214 43),Z6034,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7201 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3418,(R (R Z7382 u16 16) u64 64),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4550,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,Z5221,Z1769,Z1769⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6428,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z268,Z3654,Z7586,Z268⟩,⟨Z1107,Z4779,Z1107,Z1107⟩,⟨(R u109 Z1936 109),(R Z5396 u84 84),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2557 113),Z6821,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z388,Z3882,(R Z7839 u64 64),Z388⟩,⟨(R Z1276 u27 27),Z4932,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u56 Z2065 56),Z5720,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2830,Z6988,Z2830,Z2830⟩⟩,⟨⟨(R Z587 u16 16),Z4214,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1518,(R Z5072 u78 78),Z1518,Z1518⟩,⟨(R u107 Z2235 107),Z6118,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),(R Z7247 u64 64),(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,Z7406,(R u65 Z126 65)⟩,⟨(R Z933 u84 84),Z4585,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u43 Z1801 43),Z5269,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2482,Z6486,Z2482,Z2482⟩⟩,⟨⟨(R Z299 u78 78),Z3710,Z7639,(R Z299 u78 78)⟩,⟨(R u94 Z1139 94),Z4828,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1976,Z5459,Z1976,Z1976⟩,⟨Z2626,(R Z6873 u64 64),Z2626,Z2626⟩⟩,⟨⟨Z404,Z4020,Z404,Z404⟩,⟨Z1317,Z4958,Z1317,Z1317⟩,⟨(R Z2096 u120 120),Z5763,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7035 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4271 u84 84),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5096 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u43 Z2251 43),(R Z6234 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3237,(R Z7295 u16 16),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R Z7326 u16 16),(R u65 Z19 65)⟩,⟨Z752,Z4348,Z752,Z752⟩,⟨(R u87 Z1618 87),(R Z5151 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2314 109),Z6300,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z189,Z3553,Z7441,Z189⟩,⟨Z1001,(R Z4733 u78 78),Z1001,Z1001⟩,⟨Z1864,(R Z5326 u84 84),Z1864,Z1864⟩,⟨(R u113 Z2512 113),(R Z6710 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z344,Z3773,Z7682,Z344⟩,⟨(R u87 Z1191 87),Z4875,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2018,Z5602,Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R Z6927 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z489,Z4096,Z489,Z489⟩,⟨(R (R u91 Z1410 91) u92 92),Z5013,(R (R u91 Z1410 91) u92 92),(R (R u91 Z1410 91) u92 92)⟩,⟨Z2196,Z5856,Z2196,Z2196⟩,⟨(R Z2996 u124 124),(R Z7182 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R Z7349 u16 16),(R u1 Z37 1)⟩,⟨Z823,Z4450,Z823,Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5197 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2333 45),(R Z6346 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,(R Z7511 u64 64),(R u65 Z237 65)⟩,⟨(R u87 Z1071 87),(R Z4755 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,(R Z5373 u84 84),Z1889,Z1889⟩,⟨(R u49 Z2529 49),(R Z6777 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z376,Z3849,Z7813,Z376⟩,⟨Z1218,(R Z4915 u78 78),Z1218,Z1218⟩,⟨Z2053,Z5637,Z2053,Z2053⟩,⟨(R u126 Z2777 126),Z6964,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4164 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1487 u30 30),Z5046,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2222 43),Z6050,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3124 45),Z7223,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3451,(R Z7388 u16 16),(R u65 Z69 65)⟩,⟨Z895,Z4555,Z895,Z895⟩,⟨Z1774,Z5239,Z1774,Z1774⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6440,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z272,Z3672,Z7610,Z272⟩,⟨(R u94 Z1123 94),(R Z4788 u84 84),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1956,(R Z5403 u84 84),Z1956,Z1956⟩,⟨(R u49 Z2576 49),(R Z6828 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z392,Z3886,(R Z7845 u64 64),Z392⟩,⟨(R u91 Z1283 91),(R Z4941 u84 84),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u56 Z2069 56),Z5732,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R Z2834 u120 120),Z7014,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z602,Z4232,Z602,Z602⟩,⟨(R u126 (R u94 Z1552 94) 126),(R (R Z5078 u78 78) u84 84),(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,⟨(R u107 Z2239 107),Z6152,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7278,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩⟩⟩,⟨⟨⟨Z159,Z3495,Z7415,Z159⟩,⟨(R (R Z958 u23 23) u27 27),Z4592,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u107 Z1827 107),Z5276,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2486,Z6520,Z2486,Z2486⟩⟩,⟨⟨Z315,Z3719,Z7661,Z315⟩,⟨(R u87 Z1175 87),Z4832,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1984,Z5466,Z1984,Z1984⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6901 u16 16),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z4965,Z1327,Z1327⟩,⟨(R Z2101 u120 120),Z5773,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2916,(R Z7063 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u109 Z660 109),(R Z4278 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1602,(R Z5117 u78 78),Z1602,Z1602⟩,⟨(R u107 Z2272 107),(R Z6244 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3262,(R Z7301 u16 16),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,(R (R Z7331 u16 16) u64 64),(R u65 Z23 65)⟩,⟨Z774,Z4427,Z774,Z774⟩,⟨(R u94 Z1653 94),(R Z5159 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2319 109),Z6308,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3560,(R Z7467 u64 64),(R Z193 u84 84)⟩,⟨Z1005,Z4738,Z1005,Z1005⟩,⟨Z1873,(R Z5344 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2516 113),Z6725,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z353,Z3816,(R Z7687 u64 64),Z353⟩,⟨(R u87 Z1195 87),Z4884,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2028,Z5609,Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z501,Z4119,Z501,Z501⟩,⟨(R u28 Z1425 28),Z5020,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨Z2201,Z5978,Z2201,Z2201⟩,⟨(R u107 Z3037 107),(R Z7186 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R Z7372 u16 16),(R u1 Z41 1)⟩,⟨(R Z827 u78 78),Z4514,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1745,(R Z5202 u84 84),Z1745,Z1745⟩,⟨(R u109 Z2356 109),(R Z6400 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z249,Z3632,Z7567,Z249⟩,⟨Z1093,(R Z4760 u78 78),Z1093,Z1093⟩,⟨(R u45 Z1899 45),(R Z5377 u84 84),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2549 113),Z6787,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,Z3860,Z7818,Z380⟩,⟨(R Z1222 u23 23),Z4922,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2057 56),Z5708,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2783 u120 120),Z6971,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4172 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1491 u30 30),(R Z5060 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2226 107),Z6072,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7230,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3456,(R Z7392 u16 16),Z88⟩,⟨Z905,Z4562,Z905,Z905⟩,⟨Z1779,Z5246,Z1779,Z1779⟩,⟨(R Z2457 u16 16),Z6452,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z286,Z3680,(R Z7622 u64 64),Z286⟩,⟨(R u94 Z1129 94),(R Z4794 u84 84),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1965,Z5433,Z1965,Z1965⟩,⟨(R u113 Z2602 113),Z6859,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z396,(R Z3988 u84 84),(R Z7851 u64 64),Z396⟩,⟨(R u91 Z1296 91),(R Z4945 u84 84),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2079,Z5746,Z2079,Z2079⟩,⟨(R u56 Z2846 56),Z7018,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4254 u84 84),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u126 (R u94 Z1560 94) 126),(R (R Z5082 u78 78) u84 84),(R u126 (R u94 Z1560 94) 126),(R u126 (R u94 Z1560 94) 126)⟩,⟨(R u43 Z2243 43),Z6174,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u94 Z3203 94) 126),Z7285,(R u126 (R u94 Z3203 94) 126),(R u126 (R u94 Z3203 94) 126)⟩⟩⟩,⟨⟨⟨Z163,Z3501,Z7423,Z163⟩,⟨(R u91 (R u87 Z979 87) 91),Z4626,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1837,Z5292,Z1837,Z1837⟩,⟨(R u49 Z2493 49),Z6608,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z328,Z3741,(R Z7666 u64 64),Z328⟩,⟨(R u87 Z1179 87),Z4851,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1988,Z5475,Z1988,Z1988⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6906,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z4061,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,Z4984,Z1341,Z1341⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5789,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2942,Z7071,Z2942,Z2942⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4288 u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),(R Z5121 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2294 u124 124),(R Z6274 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3300,(R Z7305 u16 16),Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R Z7316 u16 16),(R u1 Z4 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4309 u84 84),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1611 91),(R Z5140 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2307 45),(R Z6283 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z172,Z3521,Z7432,Z172⟩,⟨Z992,Z4656,Z992,Z992⟩,⟨Z1853,(R Z5316 u84 84),Z1853,Z1853⟩,⟨(R u49 Z2505 49),(R Z6652 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u87 Z334 87),Z3761,Z7675,(R u87 Z334 87)⟩,⟨(R u87 Z1184 87),Z4860,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1993,Z5494,Z1993,Z1993⟩,⟨(R u49 Z2682 49),(R Z6916 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z472,Z4080,Z472,Z472⟩,⟨(R u94 Z1352 94),Z5003,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2155,Z5806,Z2155,Z2155⟩,⟨(R Z2971 u62 62),(R Z7169 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R Z7338 u16 16),(R u65 Z29 65)⟩,⟨Z810,Z4432,Z810,Z810⟩,⟨(R u94 Z1666 94),(R Z5171 u78 78),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u109 Z2325 109),Z6330,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3591,(R Z7482 u64 64),(R u65 Z221 65)⟩,⟨Z1042,Z4744,Z1042,Z1042⟩,⟨Z1882,(R Z5363 u84 84),Z1882,Z1882⟩,⟨(R u113 Z2521 113),Z6758,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z360,Z3828,(R Z7729 u64 64),Z360⟩,⟨(R u87 Z1200 87),(R Z4906 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2046,Z5618,Z2046,Z2046⟩,⟨(R u56 Z2737 56),Z6940,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4140 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1430 28),Z5029,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨Z2206,Z6010,Z2206,Z2206⟩,⟨(R u60 (R u28 Z3056 28) 60),Z7194,(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3412,(R Z7378 u16 16),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4530,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z5212,Z1755,Z1755⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6420,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z263,Z3641,(R Z7577 u64 64),Z263⟩,⟨Z1101,Z4771,Z1101,Z1101⟩,⟨(R u109 Z1925 109),(R Z5385 u84 84),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2554 113),Z6806,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z385,Z3875,Z7833,Z385⟩,⟨Z1254,Z4929,Z1254,Z1254⟩,⟨Z2062,Z5716,Z2062,Z2062⟩,⟨Z2827,Z6980,Z2827,Z2827⟩⟩,⟨⟨Z565,Z4203,Z565,Z565⟩,⟨(R u94 Z1499 94),(R Z5066 u78 78),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2232 107),(R Z6100 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),Z7242,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3464,(R (R Z7397 u16 16) u64 64),(R u65 Z116 65)⟩,⟨(R Z930 u84 84),Z4570,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u43 Z1789 43),Z5262,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2478,Z6472,Z2478,Z2478⟩⟩,⟨⟨Z296,Z3696,(R Z7632 u64 64),Z296⟩,⟨(R u94 Z1135 94),Z4807,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1972,Z5454,Z1972,Z1972⟩,⟨(R u113 Z2614 113),Z6870,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z401,Z4010,Z401,Z401⟩,⟨(R u28 Z1311 28),Z4955,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2088,Z5760,Z2088,Z2088⟩,⟨(R u56 Z2856 56),(R Z7030 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4264 u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1576,(R Z5092 u78 78),Z1576,Z1576⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6218,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3234 u64 64),(R Z7292 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R Z7320 u16 16),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),Z4328,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5148 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2311 45),(R (R Z6292 u16 16) u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z182,Z3545,Z7438,Z182⟩,⟨(R u28 Z998 28),Z4692,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1861,(R Z5320 u84 84),Z1861,Z1861⟩,⟨(R u113 Z2509 113),Z6696,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z341,Z3767,Z7679,Z341⟩,⟨(R u87 Z1188 87),Z4867,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2000,Z5599,Z2000,Z2000⟩,⟨(R u49 Z2700 49),(R Z6920 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z483,Z4084,Z483,Z483⟩,⟨(R (R u91 Z1407 91) u92 92),Z5007,(R (R u91 Z1407 91) u92 92),(R (R u91 Z1407 91) u92 92)⟩,⟨Z2177,Z5827,Z2177,Z2177⟩,⟨(R u126 Z2990 126),(R Z7176 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R (R Z7342 u16 16) u64 64),(R u65 Z34 65)⟩,⟨Z820,Z4444,Z820,Z820⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5182 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,Z6340,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z231 65),Z3614,(R Z7488 u64 64),(R u65 Z231 65)⟩,⟨(R Z1065 u23 23),(R Z4751 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1886,(R Z5367 u84 84),Z1886,Z1886⟩,⟨(R u49 Z2526 49),(R Z6767 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z372,Z3835,Z7805,Z372⟩,⟨Z1215,(R Z4912 u78 78),Z1215,Z1215⟩,⟨Z2050,Z5631,Z2050,Z2050⟩,⟨(R u126 Z2768 126),Z6959,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4156 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u28 (R Z1434 u27 27) 28),Z5037,(R u28 (R Z1434 u27 27) 28),(R u28 (R Z1434 u27 27) 28)⟩,⟨(R u43 Z2216 43),(R Z6040 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3105,Z7215,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,(R Z7383 u16 16),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4552,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5236,Z1770,Z1770⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6430,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z269,Z3656,(R Z7587 u64 64),Z269⟩,⟨Z1108,Z4783,Z1108,Z1108⟩,⟨Z1939,(R Z5397 u84 84),Z1939,Z1939⟩,⟨(R u113 Z2558 113),Z6822,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z389,Z3883,(R Z7841 u64 64),Z389⟩,⟨(R Z1278 u27 27),Z4936,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2066 56),Z5724,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u87 Z2831 87),Z6990,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z592,Z4216,Z592,Z592⟩,⟨(R u94 Z1546 94),(R (R Z5073 u78 78) u84 84),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u107 Z2236 107),Z6120,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u94 Z3191 94) 126),Z7268,(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3489,(R Z7410 u64 64),Z139⟩,⟨Z934,Z4586,Z934,Z934⟩,⟨(R u107 Z1815 107),Z5270,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2483,Z6488,Z2483,Z2483⟩⟩,⟨⟨Z300,Z3712,Z7641,Z300⟩,⟨Z1140,Z4829,Z1140,Z1140⟩,⟨Z1979,Z5463,Z1979,Z1979⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z406,Z4030,Z406,Z406⟩,⟨(R u28 Z1321 28),Z4959,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R Z2098 u120 120),Z5767,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7036 u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4272 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1597 u23 23) u27 27),(R Z5097 u78 78),(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6236 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3258,(R Z7296 u16 16),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R Z7327 u16 16),(R u65 Z20 65)⟩,⟨Z753,Z4368,Z753,Z753⟩,⟨Z1625,(R Z5152 u78 78),Z1625,Z1625⟩,⟨(R u109 Z2315 109),Z6302,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3555,Z7442,(R Z190 u84 84)⟩,⟨Z1002,Z4734,Z1002,Z1002⟩,⟨Z1866,(R Z5341 u84 84),Z1866,Z1866⟩,⟨(R u113 Z2513 113),(R Z6712 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3774,Z7683,(R u87 Z345 87)⟩,⟨(R u87 Z1192 87),Z4876,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2020,Z5603,Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R Z6928 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z495,Z4100,Z495,Z495⟩,⟨(R (R u91 Z1411 91) u92 92),Z5014,(R (R u91 Z1411 91) u92 92),(R (R u91 Z1411 91) u92 92)⟩,⟨Z2198,(R Z5968 u16 16),Z2198,Z2198⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7183 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R Z7351 u16 16),(R u1 Z38 1)⟩,⟨(R Z824 u78 78),Z4452,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5198 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2334 45),(R Z6348 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3618,Z7520,(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),(R Z4757 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,(R Z5374 u84 84),Z1890,Z1890⟩,⟨(R u49 Z2530 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3854,(R Z7814 u64 64),(R Z377 u16 16)⟩,⟨(R u56 Z1219 56),(R Z4916 u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2054,Z5638,Z2054,Z2054⟩,⟨(R u126 Z2778 126),Z6967,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4166 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1488 u30 30),Z5050,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2223 43),Z6052,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7225,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,(R Z7389 u16 16),(R u65 Z70 65)⟩,⟨Z896,Z4556,Z896,Z896⟩,⟨Z1775,Z5240,Z1775,Z1775⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6442,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z273,Z3675,(R Z7611 u64 64),Z273⟩,⟨(R u94 Z1126 94),(R Z4789 u84 84),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1959,(R Z5407 u84 84),Z1959,Z1959⟩,⟨(R u49 Z2579 49),Z6833,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z393,Z3976,(R Z7847 u64 64),Z393⟩,⟨(R u91 Z1284 91),(R Z4942 u84 84),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2071,Z5737,Z2071,Z2071⟩,⟨(R u56 Z2841 56),(R Z7015 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z604,Z4236,Z604,Z604⟩,⟨(R u126 (R u94 Z1554 94) 126),(R (R Z5079 u78 78) u84 84),(R u126 (R u94 Z1554 94) 126),(R u126 (R u94 Z1554 94) 126)⟩,⟨(R u107 Z2240 107),Z6156,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),Z7280,(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩⟩⟩,⟨⟨⟨Z160,Z3496,Z7419,Z160⟩,⟨(R Z959 u23 23),Z4600,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z5279,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2490 49),Z6526,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z318,Z3733,Z7662,Z318⟩,⟨(R u87 Z1176 87),Z4833,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1985,Z5467,Z1985,Z1985⟩,⟨(R u56 Z2647 56),Z6902,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4052 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1338 94),Z4980,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5774,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R Z7065 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4280 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5118 u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u107 Z2273 107),(R Z6246 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3263,(R Z7302 u16 16),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R Z7332 u16 16),(R u65 Z24 65)⟩,⟨Z775,Z4428,Z775,Z775⟩,⟨(R u94 Z1654 94),(R Z5164 u78 78),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2320 109),Z6318,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3582,(R Z7473 u64 64),(R u1 Z195 1)⟩,⟨(R u28 Z1006 28),Z4740,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1875,(R Z5345 u84 84),Z1875,Z1875⟩,⟨(R u113 Z2517 113),Z6727,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z354,Z3817,Z7708,Z354⟩,⟨(R u87 Z1196 87),Z4893,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2032,Z5610,Z2032,Z2032⟩,⟨(R u113 Z2725 113),Z6933,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z505,Z4120,Z505,Z505⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5021,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨Z2202,Z5984,Z2202,Z2202⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7187 u16 16) u64 64),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,(R Z7374 u16 16),(R u1 Z42 1)⟩,⟨(R Z829 u78 78),Z4516,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1746,(R Z5203 u84 84),Z1746,Z1746⟩,⟨(R u109 Z2357 109),Z6402,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z255,Z3633,Z7570,Z255⟩,⟨Z1095,(R Z4761 u78 78),Z1095,Z1095⟩,⟨(R u45 Z1904 45),(R Z5381 u84 84),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2550 113),Z6788,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z381,Z3861,(R Z7822 u64 64),Z381⟩,⟨(R u87 Z1229 87),Z4924,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2058,Z5709,Z2058,Z2058⟩,⟨Z2787,Z6974,Z2787,Z2787⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4186 u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u94 Z1493 94),(R Z5062 u78 78),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u107 Z2227 107),Z6089,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),Z7234,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3458,(R Z7393 u16 16),(R u1 Z89 1)⟩,⟨Z906,Z4564,Z906,Z906⟩,⟨Z1780,Z5258,Z1780,Z1780⟩,⟨(R (R Z2458 u16 16) u64 64),Z6462,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z289,Z3683,Z7625,Z289⟩,⟨(R u94 Z1130 94),(R Z4798 u84 84),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1966,Z5435,Z1966,Z1966⟩,⟨(R u113 Z2603 113),(R Z6862 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z397,Z3998,Z397,Z397⟩,⟨Z1305,(R Z4946 u84 84),Z1305,Z1305⟩,⟨Z2080,Z5753,Z2080,Z2080⟩,⟨(R u56 Z2847 56),(R Z7021 u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z613,(R Z4255 u84 84),Z613,Z613⟩,⟨(R u126 (R u94 Z1563 94) 126),(R (R Z5083 u78 78) u84 84),(R u126 (R u94 Z1563 94) 126),(R u126 (R u94 Z1563 94) 126)⟩,⟨(R u43 Z2244 43),Z6176,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u94 Z3204 94) 126),(R Z7286 u64 64),(R u126 (R u94 Z3204 94) 126),(R u126 (R u94 Z3204 94) 126)⟩⟩⟩,⟨⟨⟨Z164,Z3503,Z7426,Z164⟩,⟨(R u91 (R u87 Z980 87) 91),Z4628,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1838,Z5297,Z1838,Z1838⟩,⟨(R u49 Z2495 49),Z6616,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3756,Z7669,(R u87 Z329 87)⟩,⟨(R u87 Z1180 87),Z4852,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1989,Z5476,Z1989,Z1989⟩,⟨(R (R Z2677 u84 84) u120 120),Z6909,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z455,Z4063,Z455,Z455⟩,⟨Z1342,Z4985,Z1342,Z1342⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5790,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,(R Z7081 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),(R Z4292 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u87 Z1607 87),(R Z5122 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2299 45),(R Z6276 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3306 126),(R (R Z7306 u16 16) u64 64),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R Z7317 u16 16),(R u1 Z5 1)⟩,⟨Z724,(R Z4311 u84 84),Z724,Z724⟩,⟨(R u87 Z1612 87),(R Z5141 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2308 45),(R Z6284 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z174,Z3522,(R Z7433 u64 64),Z174⟩,⟨Z993,Z4674,Z993,Z993⟩,⟨Z1856,(R Z5317 u84 84),Z1856,Z1856⟩,⟨(R u113 Z2506 113),Z6677,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z335,Z3762,Z7676,Z335⟩,⟨(R u87 Z1185 87),Z4861,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1994,Z5498,Z1994,Z1994⟩,⟨(R u49 Z2688 49),(R Z6917 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z475,Z4081,Z475,Z475⟩,⟨Z1353,Z5004,Z1353,Z1353⟩,⟨Z2173,Z5817,Z2173,Z2173⟩,⟨(R u126 Z2978 126),(R Z7171 u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7339 u16 16),(R u65 Z30 65)⟩,⟨Z811,Z4438,Z811,Z811⟩,⟨(R u94 Z1667 94),(R Z5172 u78 78),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 Z2326 109),Z6332,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3595,Z7484,(R u65 Z225 65)⟩,⟨Z1050,Z4745,Z1050,Z1050⟩,⟨Z1883,(R Z5364 u84 84),Z1883,Z1883⟩,⟨Z2522,(R Z6763 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z365,Z3829,Z7730,Z365⟩,⟨Z1201,(R Z4908 u78 78),Z1201,Z1201⟩,⟨Z2047,Z5619,Z2047,Z2047⟩,⟨(R u56 Z2738 56),Z6942,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4148 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u60 (R u28 Z1431 28) 60),Z5030,(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u43 Z2212 43),(R Z6028 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u28 Z3061 28) 60),Z7198,(R u60 (R u28 Z3061 28) 60),(R u60 (R u28 Z3061 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3415,(R Z7379 u16 16),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4532,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6422,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z264,Z3652,Z7580,Z264⟩,⟨Z1102,Z4773,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R Z5389 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z386,Z3880,Z7834,Z386⟩,⟨Z1260,Z4930,Z1260,Z1260⟩,⟨(R u56 Z2063 56),Z5718,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u87 Z2828 87),(R Z6981 u64 64),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u28 Z573 28),Z4204,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u94 Z1500 94),(R Z5067 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2233 107),(R Z6108 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3185 126),Z7244,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3465,Z7399,(R u65 Z117 65)⟩,⟨(R Z931 u84 84),Z4571,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u43 Z1792 43),Z5267,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2480,Z6476,Z2480,Z2480⟩⟩,⟨⟨(R Z297 u78 78),Z3707,Z7635,(R Z297 u78 78)⟩,⟨(R u94 Z1136 94),Z4812,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1973,Z5456,Z1973,Z1973⟩,⟨(R u113 Z2616 113),Z6871,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z402,Z4012,Z402,Z402⟩,⟨Z1315,Z4956,Z1315,Z1315⟩,⟨Z2090,Z5761,Z2090,Z2090⟩,⟨(R (R u56 Z2861 56) u64 64),Z7032,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z618,(R Z4269 u84 84),Z618,Z618⟩,⟨Z1582,(R Z5094 u78 78),Z1582,Z1582⟩,⟨(R u43 Z2249 43),(R Z6230 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3235 u64 64),(R Z7293 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3325,(R Z7321 u16 16),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),Z4330,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5149 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2312 45),Z6296,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,Z3546,Z7439,Z185⟩,⟨Z999,Z4706,Z999,Z999⟩,⟨Z1862,(R Z5321 u84 84),Z1862,Z1862⟩,⟨(R u113 Z2510 113),(R Z6700 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3769,Z7680,(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),Z4870,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2006,Z5600,Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R Z6921 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z484,Z4088,Z484,Z484⟩,⟨(R (R u91 Z1408 91) u92 92),Z5011,(R (R u91 Z1408 91) u92 92),(R (R u91 Z1408 91) u92 92)⟩,⟨Z2178,Z5838,Z2178,Z2178⟩,⟨(R u126 Z2991 126),(R Z7177 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R Z7347 u16 16),Z35⟩,⟨Z821,Z4446,Z821,Z821⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5193 u84 84),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2330 45),Z6342,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,Z7504,(R u65 Z232 65)⟩,⟨Z1067,(R (R Z4752 u78 78) u84 84),Z1067,Z1067⟩,⟨Z1887,(R Z5368 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2527 49),(R Z6773 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3847,Z7808,(R Z374 u16 16)⟩,⟨(R u56 Z1216 56),(R Z4913 u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2051,Z5632,Z2051,Z2051⟩,⟨(R u126 Z2769 126),Z6960,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4158 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1466,Z5041,Z1466,Z1466⟩,⟨(R u43 Z2218 43),Z6042,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3117 45),Z7216,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,(R Z7385 u16 16),(R u65 Z67 65)⟩,⟨Z883,Z4553,Z883,Z883⟩,⟨Z1771,Z5237,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6434,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z270,Z3661,Z7607,Z270⟩,⟨Z1111,(R Z4784 u84 84),Z1111,Z1111⟩,⟨Z1943,(R Z5398 u84 84),Z1943,Z1943⟩,⟨Z2574,Z6823,Z2574,Z2574⟩⟩,⟨⟨Z390,Z3884,(R Z7842 u64 64),Z390⟩,⟨Z1279,(R Z4937 u84 84),Z1279,Z1279⟩,⟨Z2067,Z5726,Z2067,Z2067⟩,⟨(R u87 Z2832 87),(R Z6991 u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z593,Z4220,Z593,Z593⟩,⟨(R u126 (R u94 Z1549 94) 126),(R (R Z5075 u78 78) u84 84),(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u107 Z2237 107),Z6124,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),(R Z7271 u64 64),(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3491,Z7411,Z141⟩,⟨Z936,Z4587,Z936,Z936⟩,⟨(R u107 Z1818 107),Z5271,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2484,(R Z6490 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z302,Z3715,(R Z7642 u64 64),Z302⟩,⟨(R u94 Z1141 94),Z4830,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z1981,Z5464,Z1981,Z1981⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z6883 u64 64),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4032,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1322 28),Z4960,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R Z2099 u120 120),Z5768,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7053 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4274 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u91 Z1599 91),(R Z5101 u78 78),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u107 Z2269 107),(R Z6240 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3260,(R Z7299 u16 16),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3337,(R Z7328 u16 16),(R u65 Z21 65)⟩,⟨Z772,Z4425,Z772,Z772⟩,⟨(R u28 Z1630 28),(R Z5156 u78 78),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 Z2316 109),Z6304,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3557,(R Z7443 u64 64),(R Z191 u84 84)⟩,⟨(R u28 Z1003 28),(R Z4735 u84 84),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1867,(R Z5342 u84 84),Z1867,Z1867⟩,⟨(R u113 Z2514 113),(R Z6715 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3810,(R Z7684 u64 64),(R u87 Z346 87)⟩,⟨(R u87 Z1193 87),Z4878,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2021,Z5607,Z2021,Z2021⟩,⟨(R u113 Z2718 113),(R Z6929 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z499,Z4104,Z499,Z499⟩,⟨(R u91 Z1412 91),Z5015,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2199,Z5970,Z2199,Z2199⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7184 u16 16),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R (R Z7352 u16 16) u64 64),(R u1 Z39 1)⟩,⟨(R Z825 u78 78),Z4466,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1731,(R Z5199 u84 84),Z1731,Z1731⟩,⟨(R u45 Z2336 45),Z6350,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3619,(R Z7560 u64 64),Z244⟩,⟨(R u87 Z1082 87),(R Z4758 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1892 45),(R Z5375 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2531 49),Z6782,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3858,(R Z7816 u64 64),(R Z378 u16 16)⟩,⟨(R u56 Z1220 56),(R Z4920 u78 78),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),Z5642,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2779,Z6969,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z547 107),(R Z4168 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1489 u30 30),(R (R Z5057 u78 78) u84 84),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2224 43),Z6056,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7226 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3454,(R Z7390 u16 16),(R u65 Z71 65)⟩,⟨Z898,Z4558,Z898,Z898⟩,⟨Z1776,Z5241,Z1776,Z1776⟩,⟨Z2435,(R Z6446 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z277,Z3677,Z7614,Z277⟩,⟨Z1127,(R Z4791 u84 84),Z1127,Z1127⟩,⟨Z1962,(R Z5411 u84 84),Z1962,Z1962⟩,⟨(R u49 Z2588 49),Z6837,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z394,(R Z3980 u78 78),(R Z7848 u64 64),Z394⟩,⟨(R u91 Z1292 91),(R Z4943 u84 84),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2076,Z5738,Z2076,Z2076⟩,⟨(R u56 Z2843 56),Z7016,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z606,Z4252,Z606,Z606⟩,⟨(R u94 Z1556 94),(R (R Z5080 u78 78) u84 84),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u107 Z2241 107),(R Z6168 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u94 Z3200 94) 126),Z7281,(R u126 (R u94 Z3200 94) 126),(R u126 (R u94 Z3200 94) 126)⟩⟩⟩,⟨⟨⟨Z161,Z3498,Z7421,Z161⟩,⟨(R Z960 u27 27),Z4604,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1830 107),Z5284,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2491 49),Z6528,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3735,Z7663,(R Z321 u23 23)⟩,⟨(R u87 Z1177 87),Z4837,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1986,Z5468,Z1986,Z1986⟩,⟨(R u60 Z2648 60),Z6904,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4056,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1339 94),Z4981,(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5778,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2928 113),(R Z7066 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4284 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u91 Z1604 91),(R Z5119 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u107 Z2275 107),(R Z6248 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3293 126),(R Z7303 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3357,(R Z7335 u16 16),(R u65 Z25 65)⟩,⟨Z776,Z4429,Z776,Z776⟩,⟨(R u94 Z1655 94),(R Z5165 u78 78),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u109 Z2322 109),Z6320,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3585,Z7474,(R u1 Z200 1)⟩,⟨(R u28 Z1007 28),Z4741,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1876,(R Z5346 u84 84),Z1876,Z1876⟩,⟨(R u113 Z2518 113),(R Z6730 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z356,Z3823,(R Z7711 u64 64),Z356⟩,⟨(R u87 Z1197 87),Z4897,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2038,Z5611,Z2038,Z2038⟩,⟨(R u113 Z2726 113),Z6934,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4124 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u28 Z1427 28),Z5022,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨Z2203,Z6000,Z2203,Z2203⟩,⟨(R u107 Z3042 107),Z7189,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,(R Z7375 u16 16),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4520,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1748,(R Z5207 u84 84),Z1748,Z1748⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6404,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z258,Z3635,Z7571,Z258⟩,⟨Z1096,(R Z4763 u78 78),Z1096,Z1096⟩,⟨Z1913,(R Z5382 u84 84),Z1913,Z1913⟩,⟨(R u113 Z2551 113),Z6789,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,Z3863,(R Z7826 u64 64),Z382⟩,⟨(R u87 Z1230 87),Z4926,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u56 Z2059 56),Z5710,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2789 56),Z6975,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4188 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 Z1494 94),(R Z5063 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2228 107),Z6094,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),Z7236,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3460,(R (R Z7394 u16 16) u64 64),(R u1 Z91 1)⟩,⟨Z907,Z4566,Z907,Z907⟩,⟨Z1781,Z5259,Z1781,Z1781⟩,⟨(R (R Z2459 u16 16) u64 64),Z6464,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z292,Z3684,(R Z7626 u64 64),Z292⟩,⟨Z1131,Z4802,Z1131,Z1131⟩,⟨Z1967,Z5437,Z1967,Z1967⟩,⟨(R u113 Z2604 113),Z6863,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z398,Z4000,Z398,Z398⟩,⟨Z1307,(R Z4947 u84 84),Z1307,Z1307⟩,⟨Z2082,Z5754,Z2082,Z2082⟩,⟨(R u56 Z2850 56),Z7023,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4256 u84 84),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (R Z5087 u78 78) u84 84),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6182,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u126 Z3205 126),Z7288,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨Z165,Z3506,Z7428,Z165⟩,⟨(R u91 Z982 91),Z4632,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1841,Z5298,Z1841,Z1841⟩,⟨(R u49 Z2496 49),(R Z6626 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z331,Z3758,(R Z7672 u64 64),Z331⟩,⟨(R u87 Z1181 87),Z4854,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1990,Z5482,Z1990,Z1990⟩,⟨(R (R Z2678 u84 84) u124 124),Z6913,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z459,Z4069,Z459,Z459⟩,⟨Z1343,Z4986,Z1343,Z1343⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5796,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2949 60),Z7126,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4293 u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1608,(R Z5126 u78 78),Z1608,Z1608⟩,⟨(R u45 Z2300 45),(R Z6278 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7307 u16 16),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3321,(R Z7318 u16 16),(R u1 Z7 1)⟩,⟨Z741,(R Z4312 u84 84),Z741,Z741⟩,⟨(R u87 Z1613 87),(R Z5142 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),(R Z6288 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3524,Z7436,Z176⟩,⟨(R u28 Z994 28),Z4676,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1858,(R Z5318 u84 84),Z1858,Z1858⟩,⟨(R u113 Z2507 113),(R Z6688 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3763,(R Z7677 u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1186 87),Z4862,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1995,Z5502,Z1995,Z1995⟩,⟨(R u49 Z2693 49),(R Z6918 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z477,Z4082,Z477,Z477⟩,⟨(R Z1357 u92 92),Z5005,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2175,Z5818,Z2175,Z2175⟩,⟨(R u126 Z2979 126),(R Z7173 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7340 u16 16),(R u65 Z31 65)⟩,⟨Z812,Z4440,Z812,Z812⟩,⟨Z1671,(R Z5177 u78 78),Z1671,Z1671⟩,⟨(R u109 Z2327 109),Z6334,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3606,(R Z7485 u64 64),(R u65 Z226 65)⟩,⟨(R Z1063 u23 23),Z4746,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1884,(R Z5365 u84 84),Z1884,Z1884⟩,⟨(R u49 Z2523 49),(R Z6764 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3830,(R Z7732 u64 64),Z366⟩,⟨Z1213,(R Z4910 u78 78),Z1213,Z1213⟩,⟨Z2048,Z5624,Z2048,Z2048⟩,⟨(R u56 Z2750 56),Z6944,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z512,(R Z4150 u78 78),Z512,Z512⟩,⟨(R u60 (R u28 Z1432 28) 60),Z5035,(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u43 Z2213 43),Z6032,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u28 Z3067 28) 60),Z7200,(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3417,(R Z7381 u16 16),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4536,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z5217,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6426,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z267,Z3653,Z7584,Z267⟩,⟨Z1105,Z4774,Z1105,Z1105⟩,⟨(R u109 Z1931 109),(R Z5391 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2556 113),Z6818,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z387,Z3881,(R Z7836 u64 64),Z387⟩,⟨(R Z1275 u27 27),Z4931,(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2064,Z5719,Z2064,Z2064⟩,⟨(R u87 Z2829 87),Z6984,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u28 Z579 28),Z4212,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u94 Z1501 94),(R Z5068 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2234 107),Z6112,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3186 126),Z7246,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3467,Z7400,(R u65 Z118 65)⟩,⟨(R Z932 u84 84),Z4572,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z1793 43),Z5268,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2481,Z6480,Z2481,Z2481⟩⟩,⟨⟨(R Z298 u78 78),Z3708,Z7637,(R Z298 u78 78)⟩,⟨(R u94 Z1138 94),Z4827,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1975,Z5458,Z1975,Z1975⟩,⟨(R u113 Z2617 113),Z6872,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,⟨Z1316,Z4957,Z1316,Z1316⟩,⟨Z2093,Z5762,Z2093,Z2093⟩,⟨(R u56 Z2863 56),(R Z7033 u64 64),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4270 u84 84),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1588,(R Z5095 u78 78),Z1588,Z1588⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6232 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3236 u64 64),(R Z7294 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R Z7325 u16 16),(R u1 Z18 1)⟩,⟨(R Z749 u16 16),Z4332,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5150 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2313 109),Z6298,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3547,Z7440,(R Z188 u84 84)⟩,⟨(R u28 Z1000 28),Z4708,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1863,(R Z5322 u84 84),Z1863,Z1863⟩,⟨(R u113 Z2511 113),(R Z6705 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3771,(R Z7681 u64 64),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),Z4871,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2017,Z5601,Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R Z6925 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,⟨(R (R u91 Z1409 91) u92 92),Z5012,(R (R u91 Z1409 91) u92 92),(R (R u91 Z1409 91) u92 92)⟩,⟨Z2179,Z5842,Z2179,Z2179⟩,⟨Z2992,(R Z7180 u16 16),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z7348 u16 16),(R u1 Z36 1)⟩,⟨Z822,Z4448,Z822,Z822⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5195 u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),Z6344,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,Z7507,(R u65 Z233 65)⟩,⟨(R Z1068 u23 23),(R Z4753 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,(R Z5372 u84 84),Z1888,Z1888⟩,⟨(R u49 Z2528 49),(R Z6774 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3848,(R Z7811 u64 64),(R Z375 u16 16)⟩,⟨(R u56 Z1217 56),(R Z4914 u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2052 56),Z5633,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2770,Z6963,Z2770,Z2770⟩⟩,⟨⟨(R u43 Z530 43),(R Z4160 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1477,Z5042,Z1477,Z1477⟩,⟨(R u43 Z2221 43),Z6044,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3121 45),Z7219,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,(R (R Z7387 u16 16) u64 64),(R u65 Z68 65)⟩,⟨Z894,Z4554,Z894,Z894⟩,⟨Z1772,Z5238,Z1772,Z1772⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6438,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z271,Z3668,Z7608,Z271⟩,⟨Z1114,(R Z4786 u84 84),Z1114,Z1114⟩,⟨Z1955,(R Z5402 u84 84),Z1955,Z1955⟩,⟨Z2575,Z6825,Z2575,Z2575⟩⟩,⟨⟨Z391,Z3885,Z7844,Z391⟩,⟨(R u91 Z1281 91),(R Z4939 u84 84),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u56 Z2068 56),Z5731,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u87 Z2833 87),Z7012,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z596,Z4224,Z596,Z596⟩,⟨(R u94 Z1550 94),(R (R Z5077 u78 78) u84 84),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u107 Z2238 107),Z6140,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3195 126),(R Z7277 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z158,Z3493,Z7412,Z158⟩,⟨(R (R Z957 u23 23) u27 27),Z4588,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u107 Z1819 107),Z5272,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2485,(R Z6492 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z309,Z3716,Z7660,Z309⟩,⟨Z1144,Z4831,Z1144,Z1144⟩,⟨Z1982,Z5465,Z1982,Z1982⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z6885 u16 16),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z429,Z4046,Z429,Z429⟩,⟨(R u28 Z1323 28),Z4961,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R Z2100 u120 120),Z5769,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u49 Z2902 49),(R Z7055 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4276 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1601,(R Z5116 u78 78),Z1601,Z1601⟩,⟨(R u107 Z2270 107),(R Z6242 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3261,(R Z7300 u16 16),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,(R Z7330 u16 16),(R u65 Z22 65)⟩,⟨Z773,Z4426,Z773,Z773⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5157 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2317 109),Z6306,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3559,Z7464,(R Z192 u84 84)⟩,⟨(R u28 Z1004 28),Z4736,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1869,(R Z5343 u84 84),Z1869,Z1869⟩,⟨(R u113 Z2515 113),Z6716,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z348,Z3813,(R Z7686 u64 64),Z348⟩,⟨(R u87 Z1194 87),Z4882,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2022,Z5608,Z2022,Z2022⟩,⟨(R u113 Z2719 113),(R Z6930 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,⟨(R u28 Z1424 28),Z5016,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2200,Z5972,Z2200,Z2200⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7185 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R Z7371 u16 16),(R u1 Z40 1)⟩,⟨(R Z826 u78 78),Z4468,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1742,(R Z5201 u84 84),Z1742,Z1742⟩,⟨(R u45 Z2338 45),Z6356,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z247,Z3620,(R Z7563 u64 64),Z247⟩,⟨(R u87 Z1083 87),(R Z4759 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1898 45),(R Z5376 u84 84),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2532 49),Z6785,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3859,(R Z7817 u64 64),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),(R Z4921 u84 84),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,Z5646,Z2056,Z2056⟩,⟨(R u126 Z2780 126),(R Z6970 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4170 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1490 u30 30),(R Z5058 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2225 43),Z6070,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7227,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z87,Z3455,(R (R Z7391 u16 16) u64 64),Z87⟩,⟨Z904,Z4560,Z904,Z904⟩,⟨Z1778,Z5242,Z1778,Z1778⟩,⟨(R Z2456 u64 64),(R Z6448 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z283,Z3679,(R Z7617 u64 64),Z283⟩,⟨Z1128,(R Z4793 u84 84),Z1128,Z1128⟩,⟨Z1964,Z5432,Z1964,Z1964⟩,⟨(R u49 Z2591 49),Z6857,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z395,Z3984,(R Z7850 u64 64),Z395⟩,⟨(R u91 Z1293 91),(R Z4944 u84 84),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2077,Z5742,Z2077,Z2077⟩,⟨(R u56 Z2844 56),Z7017,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z609,(R Z4253 u84 84),Z609,Z609⟩,⟨(R u126 (R u94 Z1558 94) 126),(R (R Z5081 u78 78) u84 84),(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨Z2242,(R Z6172 u16 16),Z2242,Z2242⟩,⟨(R u126 (R u94 Z3202 94) 126),(R Z7282 u64 64),(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩⟩⟩,⟨⟨⟨Z162,Z3500,(R Z7422 u64 64),Z162⟩,⟨(R (R Z962 u23 23) u27 27),Z4620,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1833,Z5286,Z1833,Z1833⟩,⟨(R u49 Z2492 49),(R Z6532 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3739,Z7665,(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),Z4849,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1987,Z5472,Z1987,Z1987⟩,⟨(R (R Z2675 u120 120) u124 124),Z6905,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4060 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1340 94),Z4982,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5782,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2937 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4286 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u91 Z1605 91),(R Z5120 u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u107 Z2277 107),(R Z6264 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3294 126),(R Z7304 u16 16),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R Z7336 u16 16),(R u65 Z27 65)⟩,⟨Z808,Z4430,Z808,Z808⟩,⟨Z1659,(R Z5166 u78 78),Z1659,Z1659⟩,⟨(R u109 Z2323 109),Z6324,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3586,Z7477,(R u1 Z206 1)⟩,⟨Z1008,Z4742,Z1008,Z1008⟩,⟨Z1877,(R Z5347 u84 84),Z1877,Z1877⟩,⟨(R u113 Z2519 113),Z6742,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z357,Z3826,Z7721,Z357⟩,⟨(R u87 Z1198 87),(R Z4904 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2043,Z5612,Z2043,Z2043⟩,⟨Z2731,Z6935,Z2731,Z2731⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4128 u78 78) u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u60 (R u28 Z1428 28) 60),Z5023,(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7190,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R (R Z7376 u16 16) u64 64),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4524,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,Z5209,Z1752,Z1752⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z261,Z3637,Z7574,Z261⟩,⟨Z1098,(R Z4767 u78 78),Z1098,Z1098⟩,⟨(R u109 Z1918 109),(R Z5383 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2552 113),(R Z6792 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z383,Z3866,(R Z7829 u64 64),Z383⟩,⟨(R u87 Z1235 87),Z4927,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2060,Z5711,Z2060,Z2060⟩,⟨(R u56 Z2792 56),Z6977,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4192 u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u94 Z1497 94),(R Z5064 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2229 107),(R Z6097 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),(R Z7237 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R Z7395 u16 16),(R u1 Z100 1)⟩,⟨Z908,Z4568,Z908,Z908⟩,⟨Z1782,Z5260,Z1782,Z1782⟩,⟨(R (R Z2460 u16 16) u64 64),Z6466,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),Z3686,Z7628,(R Z294 u78 78)⟩,⟨(R u94 Z1132 94),Z4803,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1969,Z5438,Z1969,Z1969⟩,⟨(R u113 Z2605 113),(R Z6868 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z399,Z4006,Z399,Z399⟩,⟨(R u28 Z1309 28),(R Z4951 u84 84),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2084,Z5755,Z2084,Z2084⟩,⟨(R u56 Z2852 56),Z7025,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4261 u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1572,(R Z5089 u78 78),Z1572,Z1572⟩,⟨(R u43 Z2246 43),Z6186,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,(R Z7289 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z166,Z3517,Z7429,Z166⟩,⟨Z990,Z4648,Z990,Z990⟩,⟨Z1849,Z5302,Z1849,Z1849⟩,⟨(R u49 Z2500 49),(R Z6628 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3759,Z7673,(R u87 Z332 87)⟩,⟨(R u87 Z1182 87),Z4858,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1991,Z5487,Z1991,Z1991⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6914,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z466,Z4071,Z466,Z466⟩,⟨(R u94 Z1350 94),Z4990,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2960 60),Z7158,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4295 u84 84),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5138 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2301 45),(R Z6280 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3317,(R Z7308 u16 16),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39695 ok39695)
