import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27716 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 819734300642934800) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 138552156323916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144046262788374734) (lf 846767998806310924) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 900799099506311300) (lf 1144021519011135528) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11216124835161333628944) (lf 1008893184392462366) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023635) (lf 1144037459110920244) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 97866467393556) (lf 16577781943) (lf 16577781943))) (node (node (lf 97317584773263) (lf 10939433012) (lf 97317584773263) (lf 97317584773263)) (node (lf 9224227824150619963546) (lf 9298059825442386935848) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 9371873836529263165504) (lf 1827023) (lf 1827023)) (node (lf 3293449) (lf 15570567272) (lf 3293449) (lf 3293449))) (node (node (lf 10551960965571011592206) (lf 1135017068199903304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 9150512896649229615148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66527500509225) (lf 122607358967856) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 127555160834096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3539327) (lf 872488965) (lf 872488965)) (node (lf 10994736873683535806474) (lf 8855301925681393827856) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092016033906830) (lf 139653010145376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856689) (lf 1071933684510752780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 9297996769550045495326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8120901705) (lf 8265060179407863906358) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 129752305074196) (lf 8523833403) (lf 8523833403))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 113261241024556) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 9371873840927309676616) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 6567833613938326896676) (lf 3522841) (lf 3522841))) (node (node (lf 123705863954577) (lf 1008919579315667022) (lf 123705863954577) (lf 123705863954577)) (node (lf 1646665) (lf 12482723892) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063144) (lf 6051198663690790535176) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359055) (lf 16376103028) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221601413) (lf 1116999919636250640) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 756691604454309918) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843418129) (lf 900822184887795764) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727597867093) (lf 846773496498749454) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 918828891648401540) (lf 13422362691) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638307680295) (lf 1134993975838146590) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 9150449853951027707962) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139105067180221) (lf 792727003643379754) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 253975) (lf 107214866645050) (lf 253975) (lf 253975)) (node (lf 140200551866527) (lf 6863008545114027376684) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693637) (lf 9298239990318203011150) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 9003074047650059616292) (lf 3309861) (lf 3309861))) (node (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 1044945627757707400) (lf 12214501430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 6494001586253917896712) (lf 62129722466349) (lf 62129722466349)) (node (lf 3440987) (lf 134156391448686) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7305658333200028598407) (lf 107212987596830) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884109) (lf 102265185058846) (lf 130304812884109) (lf 130304812884109)) (node (lf 974937) (lf 109956800512052) (lf 974937) (lf 974937)) (node (lf 138555110105316) (lf 1098966279941685268) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1187857) (lf 16912449571) (lf 1187857) (lf 1187857)) (node (lf 16711688361) (lf 136350717116456) (lf 16711688361) (lf 16711688361)) (node (lf 794717) (lf 9372026955618059157562) (lf 794717) (lf 794717)) (node (lf 140204578824383) (lf 103366039699506) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1269787) (lf 1008913531800387648) (lf 1269787) (lf 1269787)) (node (lf 12953559201) (lf 9371783753541599313964) (lf 12953559201) (lf 12953559201)) (node (lf 7449927719) (lf 9372081019704308629600) (lf 7449927719) (lf 7449927719)) (node (lf 3522869) (lf 882808892466692138) (lf 3522869) (lf 3522869))) (node (node (lf 1035927981128999074) (lf 774698304234946576) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551710789) (lf 109964048269376) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368015970476) (lf 81373255860236) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 918813493921480720) (lf 11879653541) (lf 11879653541)) (node (lf 100949364644900102929465414) (lf 131955220676686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856946281) (lf 8707628891700623392780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 900812294115631236) (lf 107213926858796) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 132504104607917) (lf 1144001175226843166) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023623) (lf 7084387493895012302902) (lf 2023623) (lf 2023623)) (node (lf 1693419988264583256) (lf 1098981673104474132) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 97317584773257) (lf 131948911951907) (lf 97317584773257) (lf 97317584773257)) (node (lf 139101174472891) (lf 1008898681950863400) (lf 139101174472891) (lf 139101174472891)) (node (lf 12986944728738600517712) (lf 1135012667535818816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293455) (lf 16375873652) (lf 3293455) (lf 3293455))) (node (node (lf 88521357615247) (lf 927853686511222860) (lf 88521357615247) (lf 88521357615247)) (node (lf 1026932878649893058) (lf 1144008871808499756) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132506789404873) (lf 950363985986175012) (lf 132506789404873) (lf 132506789404873)) (node (lf 3260741) (lf 1062952878098710578) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 878288798419763216) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204834) (lf 900799095949033488) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 44535523155985) (lf 138555109113976) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507124957360) (lf 130851279847436) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 5167521805) (lf 1335348) (lf 5167521805) (lf 5167521805)) (node (lf 133602945163411) (lf 7600923336363444011038) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711950553) (lf 9298086854736732602422) (lf 16711950553) (lf 16711950553)) (node (lf 16980598971) (lf 765702107344224292) (lf 16980598971) (lf 16980598971))) (node (node (lf 434197) (lf 918841538581725238) (lf 434197) (lf 434197)) (node (lf 69823216705567) (lf 136350985551916) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 1144024264971288648) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 8707655926492527198244) (lf 3473693) (lf 3473693))) (node (node (lf 123156108132496) (lf 136352529055828) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535120437257) (lf 13825065012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 81372987424776) (lf 7315742763) (lf 7315742763)) (node (lf 3539279) (lf 1062957271447371844) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7231862348606289805445) (lf 86864908541982) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 774706000816341022) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192721) (lf 1008908577555300404) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727329300565) (lf 9530114062) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 43432789811215) (lf 688163) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544503480342) (lf 9298239963929923944478) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056413) (lf 8855337977568157040698) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703804) (lf 1044928582776586282) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 8855256905078282829868) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906709733) (lf 1080987063388209236) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 96768163708966) (lf 3326247) (lf 3326247))) (node (node (lf 95119098552453) (lf 1144050655733727352) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 8560081958509419560968) (lf 132507057873069) (lf 132507057873069)) (lf 3408225))) (node (node (node (lf 4899020807) (lf 1116999920575774750) (lf 4899020807) (lf 4899020807)) (node (lf 8707709976289488486540) (lf 123155906297886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 778311) (lf 112155823800372) (lf 778311) (lf 778311)) (node (lf 8121147447) (lf 846767999343181844) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175854089) (lf 17047249022) (lf 26939175854089) (lf 26939175854089)) (node (lf 16644489384) (lf 837761893560385576) (lf 16644489384) (lf 16644489384)) (node (lf 8389369933) (lf 7527172407557188288576) (lf 8389369933) (lf 8389369933)) (node (lf 1148553160883421374) (lf 107764757299268) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 483355) (lf 1116998271643877440) (lf 483355) (lf 483355)) (node (lf 1597507) (lf 8265042159511796252716) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 950340894631034892) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 12617859114) (lf 3359035) (lf 3359035))) (node (node (lf 1384489) (lf 8855211853688846254096) (lf 1384489) (lf 1384489)) (node (lf 59928820162573) (lf 123158187999296) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574827) (lf 792721504743063564) (lf 69826572574827) (lf 69826572574827)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 1143993478645448720) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644899552838074382) (lf 15033172052) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722695729) (lf 8707655913298387664908) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403029131) (lf 900827139401121836) (lf 10403029131) (lf 10403029131)) (node (lf 132503030800529) (lf 819741999237611550) (lf 132503030800529) (lf 132503030800529)) (node (lf 1777753) (lf 8264979114614571089974) (lf 1777753) (lf 1777753)) (node (lf 16712114409) (lf 104463537258516) (lf 16712114409) (lf 16712114409))) (node (node (lf 792721505079378060) (lf 138546787024931) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 138551351550138) (lf 9371954888128416448552) (lf 138551351550138) (lf 138551351550138)) (node (lf 123709958095064) (lf 9298276011418640646208) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457297) (lf 8560036937906308562980) (lf 3457297) (lf 3457297))) (node (node (lf 105014166282383) (lf 1008918479804039244) (lf 105014166282383) (lf 105014166282383)) (node (lf 5302198343) (lf 9371954890327439704108) (lf 5302198343) (lf 5302198343)) (node (lf 132506789388489) (lf 13154017348) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408201) (lf 8707718984583891894322) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 9371864802941729341456) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 900819985864507444) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315699) (lf 792721504877281294) (lf 16846315699) (lf 16846315699))) (node (node (lf 95117487743109) (lf 12215148598) (lf 95117487743109) (lf 95117487743109)) (node (lf 1089973376418857106) (lf 9371810767442782191646) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 761931) (lf 1135007169977679926) (lf 761931) (lf 761931)) (node (lf 16846315707) (lf 882795697656070180) (lf 16846315707) (lf 16846315707))) (node (node (lf 10000416900) (lf 1008913531129298998) (lf 10000416900) (lf 10000416900)) (node (lf 106115691405495) (lf 837764092583641132) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925315) (lf 9372026963314640552008) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 7010564478907416199204) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 139651063988308) (lf 303139) (lf 303139)) (node (lf 99135164195684672269221896) (lf 16643981364) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846282987) (lf 87970057682952) (lf 16846282987) (lf 16846282987)) (node (lf 3473749) (lf 130855037943876) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4765048839) (lf 878301993499017246) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884139) (lf 7527046288075924013086) (lf 130304812884139) (lf 130304812884139)) (node (lf 1728707) (lf 900825483422728244) (lf 1728707) (lf 1728707)) (node (lf 112434676543674628493180980) (lf 792721505279934484) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 87420906365063) (lf 15033720928) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819292327) (lf 94569274638376) (lf 12819292327) (lf 12819292327)) (node (lf 2056395) (lf 9298086856935755857978) (lf 2056395) (lf 2056395)) (node (lf 1139544861982818492) (lf 801737501433020464) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 12282159239) (lf 1144021520219095098) (lf 12282159239) (lf 12282159239)) (node (lf 175926223028272) (lf 7379535393577343860780) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443613413) (lf 1135039055815114836) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 127554489745446) (lf 3178801) (lf 3178801))) (node (node (lf 8412490009117514285188) (lf 86871082516496) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 112162668904506) (lf 13893214411) (lf 13893214411)) (node (lf 139104396091597) (lf 9127460872) (lf 139104396091597) (lf 139104396091597)) (lf 3514795))) (node (node (node (lf 40134926016521) (lf 837761900606865448) (lf 40134926016521) (lf 40134926016521)) (node (lf 35737416605713) (lf 139648580960286) (lf 35737416605713) (lf 35737416605713)) (node (lf 974871) (lf 123151745450036) (lf 974871) (lf 974871)) (node (lf 16712130803) (lf 93468420816916) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035389073414974177288) (lf 102265520603188) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 34638576115755) (lf 1116985074618105896) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980386013) (lf 9150485886046581620800) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 12751994942) (lf 3227907) (lf 3227907))) (node (node (lf 12550660251) (lf 918844288233209928) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 9371846803936382615596) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 9395920908) (lf 15503777959) (lf 15503777959)) (node (lf 3244351) (lf 855787295105073200) (lf 3244351) (lf 3244351))) (node (node (lf 26940786663433) (lf 9664102416) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947084) (lf 139650862661696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735787) (lf 1062937482385784844) (lf 140203907735787) (lf 140203907735787)) (lf 3178869)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 15637749897) (lf 9371765723749927010320) (lf 15637749897) (lf 15637749897)) (node (lf 1071978770998051014) (lf 17046683732) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577312604388730732592) (lf 12617613324) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476787339) (lf 107213927120940) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9371765731446508404766) (lf 1466419) (lf 1466419)) (node (lf 729173) (lf 900819986669961270) (lf 729173) (lf 729173)) (node (lf 8389615723) (lf 1044916484390387732) (lf 8389615723) (lf 8389615723))) (node (node (lf 82814444134824463330082835) (lf 139648916504628) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356244535) (lf 102266124582956) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709958062240) (lf 9298077857433082495048) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408153) (lf 846770199440212004) (lf 3408153) (lf 3408153))) (node (node (lf 8191210140627843104910) (lf 1135019269370642508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490512007) (lf 9298276000423524368428) (lf 13490512007) (lf 13490512007)) (node (lf 136905372803241) (lf 7231754255613330292744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342667) (lf 1540176) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 918841536031588368) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 9372080975723843518480) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 1008906378532012084) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528306159701) (lf 1098966279539032078) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 774698310208405636) (lf 12482797626) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 9371864810638310735902) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007699) (lf 9298276005921082507318) (lf 1007699) (lf 1007699)) (node (lf 14020088513050675347548) (lf 765703206855852070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10000416900) (lf 1144021519950659638) (lf 10000416900) (lf 10000416900)) (node (lf 140200686117047) (lf 1080958476085526572) (lf 140200686117047) (lf 140200686117047)) (node (lf 7315726437) (lf 9298167931624653324364) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 1062952877159186468) (lf 3522847) (lf 3522847))) (node (node (lf 1351843) (lf 1135030262339436640) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 105565330604086) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 846766899026231304) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 15972810832) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577741) (lf 9297933719155262193694) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632900) (lf 1080969471201902644) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135043461982863588) (lf 882793497827508244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 711647915559436422) (lf 16107044931) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1144016568389894202) (lf 1810525) (lf 1810525)) (node (lf 14093884496544365527102) (lf 1044931881311469616) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 153937533648916) (lf 918841539252813888) (lf 153937533648916) (lf 153937533648916)) (node (lf 21475369008) (lf 8264979109117012951084) (lf 21475369008) (lf 21475369008)) (node (lf 16443547813) (lf 1144052852273938516) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 8707655929791062081578) (lf 3195187) (lf 3195187))) (node (node (lf 10847144904496058220550) (lf 756683907872915472) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 131953878499386) (lf 13893197963) (lf 13893197963)) (node (lf 139104127393965) (lf 720657313635139596) (lf 139104127393965) (lf 139104127393965)) (lf 3228003))) (node (node (node (lf 92918464454789) (lf 1008898686447255592) (lf 92918464454789) (lf 92918464454789)) (node (lf 62125695639569) (lf 900806791724957726) (lf 62125695639569) (lf 62125695639569)) (node (lf 1777863) (lf 139646433132596) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 8781442893991406600212) (lf 17114783987) (lf 17114783987))) (node (node (lf 79724190736521) (lf 109955995041827) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015911211163) (lf 8264979106917989695528) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 8265069192104676802624) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 130852622024784) (lf 3350935) (lf 3350935))) (node (node (lf 156136825372692) (lf 1008916278633300040) (lf 156136825372692) (lf 156136825372692)) (node (lf 46734412161093) (lf 9150503889449974857772) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 116009483894820) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440961) (lf 1062952877964492848) (lf 3440961) (lf 3440961))) (node (node (lf 57727649128485) (lf 123154966773776) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472097464516) (lf 113263388508236) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735759) (lf 6493992581253686394892) (lf 140203907735759) (lf 140203907735759)) (lf 3408249))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 837748699420852240) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472097415308) (lf 139651667968076) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144046262788341966) (lf 6494019602851450667020) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7379454313395251101828) (lf 11544059948) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751766697) (lf 1080950779504132126) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728663) (lf 1144046255204073524) (lf 1728663) (lf 1728663)) (node (lf 9372063017957968363702) (lf 855787293226024980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88520417976457) (lf 13086916660) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224218816401005428890) (lf 8265060171711282511912) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089183) (lf 1008911876090396736) (lf 2089183) (lf 2089183)) (node (lf 3178765) (lf 1099008062188847212) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399830) (lf 1135017070347386952) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 9298086849239174463532) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751488355205487820840) (lf 14161510560) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178821) (lf 9003074054247129382960) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409359877) (lf 1597475) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431499) (lf 9150449830861283524624) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523156041) (lf 136355548954736) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507124990184) (lf 9395896332) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1140957195) (lf 1144008874291871788) (lf 1140957195) (lf 1140957195)) (node (lf 92487031319405306755432466) (lf 9371783745845017919518) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729161) (lf 9298077847537477845046) (lf 729161) (lf 729161)) (node (lf 17114833147) (lf 130851816718356) (lf 17114833147) (lf 17114833147))) (node (node (lf 172051) (lf 900819991971561526) (lf 172051) (lf 172051)) (node (lf 69823350956063) (lf 11543412780) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 1008916274136907848) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 846773497975144484) (lf 3375389) (lf 3375389))) (node (node (lf 123708011454623) (lf 123156241842260) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 12885426228) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 846758102933078024) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408207) (lf 9003056047545201262654) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074183301) (lf 1135014318145765392) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 9297915704756752678942) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192777) (lf 918836583665713204) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727597867061) (lf 12617629710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1171471) (lf 13423370312) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 1144001175227105310) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 9298023806540972556346) (lf 1827037) (lf 1827037)) (node (lf 139104664527037) (lf 801734202898137130) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 188423) (lf 1008908577555300387) (lf 188423) (lf 188423)) (node (lf 140200551833759) (lf 7379517379178834346028) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693605) (lf 9372026966613175435342) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 846770199574429734) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262138234951729288) (lf 123157516910646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016382146554406048989228) (lf 8560036922513145774088) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490139))) (node (node (node (lf 1122313) (lf 1008895937332641822) (lf 1122313) (lf 1122313)) (node (lf 6936768500368374268044) (lf 105563719991326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 729111) (lf 1008916274136809524) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 10738630676) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 12886393000) (lf 138549740404776) (lf 12886393000) (lf 12886393000)) (node (lf 6241820749) (lf 9298276008120105762874) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 1062947379332612146) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 253979) (lf 1080969471201902627) (lf 253979) (lf 253979)) (node (lf 106115557105825) (lf 7527172396562072010796) (lf 106115557105825) (lf 106115557105825)) (node (lf 6912794663) (lf 9372081028500401651824) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 103365502173226) (lf 3359031) (lf 3359031))) (node (node (lf 1035920284480454790) (lf 6715389541134645952528) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 42336231399437) (lf 112163071557696) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298226494919463764140) (lf 738678309214519308) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 97318121808009) (lf 1080943082922737680) (lf 97318121808009) (lf 97318121808009)) (node (lf 100948774286038799349235726) (lf 136353267253326) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 93467883945996) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2885787659) (lf 819749693805658147) (lf 2885787659) (lf 2885787659)) (node (lf 132503030833297) (lf 7084369466302363254814) (lf 132503030833297) (lf 132503030833297)) (node (lf 1630359) (lf 7379535399074901999670) (lf 1630359) (lf 1630359)) (node (lf 13872496543863466164312) (lf 12617678868) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6493974569610265067656) (lf 131954482479156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 139100906021037) (lf 1080956277062533160) (lf 139100906021037) (lf 139100906021037)) (node (lf 12986944728738600517712) (lf 1144019866924777536) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375377) (lf 6494001601647080685604) (lf 3375377) (lf 3375377))) (node (node (lf 105014166282395) (lf 112161125466188) (lf 105014166282395) (lf 105014166282395)) (node (lf 8412634141899923931268) (lf 8855446056262632734764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789404841) (lf 14161362986) (lf 132506789404841) (lf 132506789404841)) (node (lf 3293509) (lf 1098981675117740082) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 774708755769425936) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 9298059812248247402512) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412361) (lf 139654620758136) (lf 53331750412361) (lf 53331750412361)) (node (lf 132506990739632) (lf 846758103335731214) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5167751181) (lf 548916) (lf 5167751181) (lf 5167751181)) (node (lf 837769598262853778) (lf 864777995511398430) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885001) (lf 9371873831031705026614) (lf 16711885001) (lf 16711885001)) (node (lf 17114816755) (lf 792723705108496420) (lf 17114816755) (lf 17114816755))) (node (node (lf 696341) (lf 100066497560630) (lf 696341) (lf 696341)) (node (lf 69823216672799) (lf 138550008840236) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990887) (lf 9298167929425630068808) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 9002803831672416895012) (lf 3490077) (lf 3490077))) (node (node (lf 123158188531870) (lf 138551552344148) (lf 123158188531870) (lf 123158188531870)) (node (lf 57729259970569) (lf 688180) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 738678308946083848) (lf 7449960491) (lf 7449960491)) (node (lf 3375445) (lf 13153992772) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 89620801290270) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 6715389548831227346974) (lf 103915460059301) (lf 103915460059301)) (node (lf 696403) (lf 1080966172666970164) (lf 696403) (lf 696403)) (node (lf 68727329169461) (lf 130851414065166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9961376916589078724614) (lf 688195) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819292339) (lf 9372026940224896368670) (lf 12819292339) (lf 12819292339)) (node (lf 1810587) (lf 8265060181606887161914) (lf 1810587) (lf 1810587)) (node (lf 1139548161054572732) (lf 1062942981286101034) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282159251) (lf 1080971125435793466) (lf 12282159251) (lf 12282159251)) (node (lf 1144019321196298398) (lf 9150404810258172526636) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443580645) (lf 1117015860944044116) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 7010564480006927826982) (lf 3162411) (lf 3162411))) (node (node (lf 125905692565637) (lf 1144050657881211000) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302231115) (lf 139650191573046) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091621) (lf 96766150443016) (lf 139104396091621) (lf 139104396091621)) (lf 3440993))) (node (node (node (lf 1140924421) (lf 1135014319085289502) (lf 1140924421) (lf 1140924421)) (node (lf 8707709976289488437388) (lf 131951999451166) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 778263) (lf 1008918473160097844) (lf 778263) (lf 778263)) (node (lf 8523800691) (lf 8560036929110215540756) (lf 8523800691) (lf 8523800691))) (node (node (lf 26939175837705) (lf 100066497314868) (lf 26939175837705) (lf 26939175837705)) (node (lf 136352328237224) (lf 864783491727261736) (lf 136352328237224) (lf 136352328237224)) (node (lf 761933) (lf 7600959383852160712768) (lf 761933) (lf 761933)) (node (lf 9408965512754617893054) (lf 129754989854828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3959676955) (lf 1135014321366990912) (lf 3959676955) (lf 3959676955)) (node (lf 565315) (lf 8855337969871575646252) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 882782498349154316) (lf 16040911047) (lf 16040911047)) (node (lf 3391803) (lf 9003074050948594499626) (lf 3391803) (lf 3391803))) (node (node (lf 26940786663461) (lf 9150359758868735950864) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551661581) (lf 131954281152576) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574799) (lf 855771899526365196) (lf 69826572574799) (lf 69826572574799)) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 6863008529720864587792) (lf 128104447385737) (lf 128104447385737)) (node (lf 131405532717255) (lf 16107044948) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722499121) (lf 7010564465713276665868) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 918828892922937388) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607889) (lf 8264961087021922041886) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288981) (lf 9150422830154240180278) (lf 6510288981) (lf 6510288981)) (node (lf 1121531563521933528) (lf 882786896194338836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 792721505079378056) (lf 138549404860468) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 138551150198956) (lf 9372080988917983051816) (lf 138551150198956) (lf 138551150198956)) (node (lf 1013431976714764448) (lf 9372062987713613070400) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 91270471270436) (lf 3522833) (lf 3522833))) (node (node (lf 105014032031887) (lf 1080976073842098252) (lf 105014032031887) (lf 105014032031887)) (node (lf 98531217785703672605851654) (lf 9150666019036560490540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 130856044576848) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424585) (lf 1062953978281427006) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630814725) (lf 878304191582781456) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 1116971880478834704) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412305) (lf 918834384642424884) (lf 53331750412305) (lf 53331750412305)) (node (lf 9224480056519836713138) (lf 87970460336142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112709673787525) (lf 13087719478) (lf 112709673787525) (lf 112709673787525)) (node (lf 29140480991253) (lf 9298059819944828796958) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 1144014369366638646) (lf 1007709) (lf 1007709)) (node (lf 16846250171) (lf 1062939682751217700) (lf 16846250171) (lf 16846250171))) (node (node (lf 10000416900) (lf 1080971125167358006) (lf 10000416900) (lf 10000416900)) (node (lf 106115691405471) (lf 918828887084269612) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990851) (lf 9298276015816687157320) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 8707664933691781955620) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877768) (lf 16912449588) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040943819) (lf 10738532360) (lf 16040943819) (lf 16040943819)) (node (lf 3490133) (lf 1062977062656868432) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9597689991) (lf 837759151492251678) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 8264916051025648255006) (lf 130303739125901) (lf 130303739125901)) (node (lf 1990867) (lf 918839882200645684) (lf 1990867) (lf 1990867)) (node (lf 139104933028083) (lf 801728704534691860) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819292311) (lf 11274715176) (lf 12819292311) (lf 12819292311)) (node (lf 1663131) (lf 1008908577555513402) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 103365905481776) (lf 2089087) (lf 2089087))) (node (node (lf 819742003734659206) (lf 900825489529700416) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21475369022) (lf 7527109346167288709164) (lf 21475369022) (lf 21475369022)) (node (lf 15906676933) (lf 1144046255204073556) (lf 15906676933) (lf 15906676933)) (node (lf 3211569) (lf 6567833617236861780010) (lf 3211569) (lf 3211569))) (node (node (lf 1026913085091496068) (lf 711647909451644944) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15772262603) (lf 113262180548666) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 127552476479496) (lf 139104396091565) (lf 139104396091565)) (lf 3539297))) (node (node (node (lf 4899282953) (lf 864783498371137576) (lf 4899282953) (lf 4899282953)) (node (lf 62126769446957) (lf 819741997224329246) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038938879508502) (lf 131948912214068) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114800375) (lf 846773496901402644) (lf 17114800375) (lf 17114800375))) (node (node (lf 10035389090457605750796) (lf 107214866432052) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104751532957909018) (lf 1134999473396023336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353229) (lf 9298059838636526469184) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 1062957274937262148) (lf 3252619) (lf 3252619))) (node (node (lf 837756402512576650) (lf 927851487487967304) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630403) (lf 7600977387255553949740) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 122606285127700) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 882808892869345328) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128487) (lf 100065222246416) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 13422461000) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090831) (lf 1098966279404814348) (lf 132507192090831) (lf 132507192090831)) (lf 3277173)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 8560081976655523119240) (lf 7084387473004291375120) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 999912930287337614) (lf 131956428636256) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507192107241) (lf 882782498147827724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624270987) (lf 1008900885470511148) (lf 13624270987) (lf 13624270987)) (node (lf 32439284441139) (lf 7084387480700872769566) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510288969) (lf 8265042165009354391606) (lf 6510288969) (lf 6510288969)) (node (lf 8389615675) (lf 1062930883168305172) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 139651063988276) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244511) (lf 105564659515436) (lf 35738356244511) (lf 35738356244511)) (node (lf 942115) (lf 9371864833728054919240) (lf 942115) (lf 942115)) (node (lf 3424537) (lf 7010528450110397169700) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627843072142) (lf 1144026466477916236) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15503843527) (lf 9372062976718496792620) (lf 15503843527) (lf 15503843527)) (node (lf 132506789159081) (lf 630578719991365640) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 15570796648) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221568645) (lf 107212048072720) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 92369580261406) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 1116992771199516724) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727329415253) (lf 10738581518) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 918813498284261508) (lf 13087752250) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387172460461703188) (lf 9298086841542593069086) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1007691) (lf 7379562422871689527354) (lf 1007691) (lf 1007691)) (node (lf 1711436586065756252) (lf 792724804620124198) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1220740) (lf 864793393975787578) (lf 1220740) (lf 1220740)) (node (lf 140200686117023) (lf 1116987273641361452) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 9372026965513663807564) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1098981674178215972) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 109963377180726) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 8560027915313891016712) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539287) (lf 130857453863016) (lf 3539287) (lf 3539287)))) (node (node (node (lf 13355835527) (lf 918841536971112478) (lf 13355835527) (lf 13355835527)) (node (lf 103915460010125) (lf 9371720695450234617886) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762089264516544363790356) (lf 1116998268757737524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 138555110105330) (lf 87970862989332) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 7600770206283894702214) (lf 16107724912) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953510057) (lf 113260972589096) (lf 12953510057) (lf 12953510057)) (node (lf 6510321749) (lf 9298167921729048674362) (lf 6510321749) (lf 6510321749)) (node (lf 14093884494345342271550) (lf 1062946279820984368) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1261056275651919880) (lf 105564055699520) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12953575613) (lf 8855274919476792344620) (lf 12953575613) (lf 12953575613)) (node (lf 15369543845) (lf 9298240000213807661152) (lf 15369543845) (lf 15369543845)) (node (lf 3227955) (lf 9002803834970951778346) (lf 3227955) (lf 3227955))) (node (node (lf 88859811120682653817520134) (lf 9297915697060171284496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634004080183119200394) (lf 136351925076026) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9298240007368016167116) (lf 846758103201513484) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3309923))) (node (node (node (lf 110510650499205) (lf 1008913530189774888) (lf 110510650499205) (lf 110510650499205)) (node (lf 62126769446929) (lf 918821190502875166) (lf 62126769446929) (lf 62126769446929)) (node (lf 2023641) (lf 1080987063388209204) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 96766955749396) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520417992845) (lf 109962102112308) (lf 88520417992845) (lf 88520417992845)) (node (lf 7010609527555859234970) (lf 9297996775047603634216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1040479) (lf 8855365002464456196160) (lf 1040479) (lf 1040479)) (node (lf 3482023) (lf 1310800) (lf 3482023) (lf 3482023))) (node (node (lf 156136825372684) (lf 1008916280780783688) (lf 156136825372684) (lf 156136825372684)) (node (lf 46734412128261) (lf 9298077842039919706156) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500738633) (lf 122606553661476) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473729) (lf 12617908272) (lf 3473729) (lf 3473729))) (node (node (lf 57727112224777) (lf 136349106503696) (lf 57727112224777) (lf 57727112224777)) (node (lf 990904631520952460) (lf 13690896460) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372026984762366017742) (lf 846766899294666764) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3424633))))) (node (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 15637749927) (lf 864770297587728400) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 13825114190) (lf 1695823) (lf 1695823)) (node (lf 1144045712696983758) (lf 846770197829599244) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 900812293645844612) (lf 13087637548) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030833321) (lf 1116979577059967006) (lf 132503030833321) (lf 132503030833321)) (node (lf 1827015) (lf 1144050653250650164) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 103364025778196) (lf 2039929) (lf 2039929))) (node (node (lf 97316510998665) (lf 123156241842228) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227823600260169882) (lf 9298077839840896450600) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826975) (lf 1080969471202066496) (lf 1826975) (lf 1826975)) (node (lf 3195149) (lf 1099009161700474990) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399822) (lf 1144024267454660680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 1008900880974118956) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807456308923179341512744) (lf 122608298491966) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 130853695766576) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483101701) (lf 107214597963811) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 9298023783451228373008) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750412365) (lf 138554572243056) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919587504) (lf 127552744914956) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1140957189) (lf 1144021519279570988) (lf 1140957189) (lf 1140957189)) (node (lf 102816619585683) (lf 7379562407478526738462) (lf 102816619585683) (lf 102816619585683)) (node (lf 991321) (lf 9371864823832450269238) (lf 991321) (lf 991321)) (node (lf 16980599027) (lf 134150351650836) (lf 16980599027) (lf 16980599027))) (node (node (lf 5704425491) (lf 900827140072210486) (lf 5704425491) (lf 5704425491)) (node (lf 34638576148511) (lf 123156845821996) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 1080973869248577608) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 7010555471708161441828) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454609) (lf 123158389325908) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729259986953) (lf 13422362676) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 8781316786604770230280) (lf 7449976939) (lf 7449976939)) (node (lf 3440975) (lf 130854635290686) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221666949) (lf 1144021517400522768) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 9371702681051725103134) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 927843783054671924) (lf 53331750363153) (lf 53331750363153)) (node (lf 66528306045013) (lf 882783597659455502) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 43431850270731) (lf 13691805772) (lf 43431850270731) (lf 43431850270731)) (node (lf 11437512784544503578646) (lf 9298167906335885885470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 9371810782835944980538) (lf 1810643) (lf 1810643)) (node (lf 139104127525053) (lf 103365502828586) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 450583) (lf 1008908582051905594) (lf 450583) (lf 450583)) (node (lf 864796144299327646) (lf 7527091331768779194412) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7852564549) (lf 9298276019115222040654) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 846773498109362214) (lf 3211559) (lf 3211559))) (node (node (lf 88253503491431971867082756) (lf 1144046259834699888) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1044953874296258696) (lf 131953610063926) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623227781164) (lf 846770197561163784) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3318163))) (node (node (node (lf 1140924423) (lf 1008913529518686238) (lf 1140924423) (lf 1140924423)) (node (lf 8707709976289488486564) (lf 112160789856286) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 680007) (lf 1135017065582231604) (lf 680007) (lf 680007)) (node (lf 8523817079) (lf 846766899831537684) (lf 8523817079) (lf 8523817079))) (node (node (lf 26939175854093) (lf 16913031292) (lf 26939175854093) (lf 26939175854093)) (node (lf 136352328237224) (lf 139649252048936) (lf 136352328237224) (lf 136352328237224)) (node (lf 8389369941) (lf 9372062984415078187066) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443547838) (lf 11946688562) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 221203) (lf 1080969471201927232) (lf 221203) (lf 221203)) (node (lf 12953460897) (lf 7600959372857044434988) (lf 12953460897) (lf 12953460897)) (node (lf 16040927463) (lf 630578720192692232) (lf 16040927463) (lf 16040927463)) (node (lf 3408183) (lf 1044938479052324906) (lf 3408183) (lf 3408183))) (node (node (lf 8486322021408760414342) (lf 6862963493724590800912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 113262583201856) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007367613317292) (lf 747685508469276684) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 1116971880478572560) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465358) (lf 138552290541646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856913457) (lf 846773496364531724) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885804043) (lf 837764099630121004) (lf 2885804043) (lf 2885804043)) (node (lf 106114751733905) (lf 7527091324072197799966) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023575) (lf 7527109351664846848054) (lf 2023575) (lf 2023575)) (node (lf 1693419988264484952) (lf 8560145015501272629268) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 720655664502898824) (lf 136350381572148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139101174472877) (lf 1116985074618368040) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348696) (lf 9298167925027583557696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408145) (lf 846768000416923684) (lf 3408145) (lf 3408145))) (node (node (lf 88521357582479) (lf 112163272949836) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026930679425286276) (lf 9150593961442522431532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 950363986791481392) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 12617924658) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 878296495001272336) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 9371846788543219826704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 139654889193596) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 81373390077966) (lf 7852679219) (lf 7852679219))) (node (node (lf 81000834017446539126980612) (lf 1597492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089973376620322978) (lf 9150449838557864919070) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 136354476007624) (lf 1008906378532257846) (lf 136354476007624) (lf 136354476007624)) (node (lf 17114816747) (lf 103365100175396) (lf 17114816747) (lf 17114816747))) (node (node (lf 5704687637) (lf 107214598209590) (lf 5704687637) (lf 5704687637)) (node (lf 11732417495893935570974) (lf 139649520484396) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1892547) (lf 9371954905720602493000) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 96768029491236) (lf 3522845) (lf 3522845))) (node (node (lf 1008911880453079184) (lf 139646433132579) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729796874249) (lf 15033172020) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 765699906710355976) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 127556503011396) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2617319431) (lf 107212987334686) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125925) (lf 6862963501421172195358) (lf 130303739125925) (lf 130303739125925)) (node (lf 942163) (lf 1116994970222805044) (lf 942163) (lf 942163)) (node (lf 64328208916533) (lf 738678309751390228) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 87420906365067) (lf 1597524) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282388647) (lf 9298275992726942973982) (lf 12282388647) (lf 12282388647)) (node (lf 1728715) (lf 8855355991966666555450) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 1098971778305130538) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10671546503) (lf 1116994973108994106) (lf 10671546503) (lf 10671546503)) (node (lf 1581121) (lf 9297978762848117375020) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 1135030259721961556) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 12617826342) (lf 3195179) (lf 3195179))) (node (node (lf 774711505958748292) (lf 1144052856904466556) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7181295691) (lf 105565599039546) (lf 7181295691) (lf 7181295691)) (node (lf 132507057823949) (lf 12617580552) (lf 132507057823949) (lf 132507057823949)) (lf 3473761))) (node (node (node (lf 2751602697) (lf 1144021518340046878) (lf 2751602697) (lf 2751602697)) (node (lf 1450033) (lf 136350046027806) (lf 1450033) (lf 1450033)) (node (lf 974919) (lf 1080976068271767604) (lf 974919) (lf 974919)) (node (lf 8523800679) (lf 846770198366470164) (lf 8523800679) (lf 8523800679))) (node (node (lf 44531361882121) (lf 107214597963828) (lf 44531361882121) (lf 44531361882121)) (node (lf 16644571304) (lf 918826688061014056) (lf 16644571304) (lf 16644571304)) (node (lf 1024093) (lf 8265042170506912530496) (lf 1024093) (lf 1024093)) (node (lf 3162371) (lf 1540256) (lf 3162371) (lf 3162371))) (node (node (lf 10671579283) (lf 1144019869408149568) (lf 10671579283) (lf 10671579283)) (node (lf 581699) (lf 9150485875051465343020) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 76971384635404) (lf 16040911015) (lf 16040911015)) (node (lf 3506491) (lf 7010564485504485965872) (lf 3506491) (lf 3506491))) (node (node (lf 22542605918217) (lf 9297933711458680799248) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947140) (lf 136352327729216) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438324303) (lf 882793497290637324) (lf 69826438324303) (lf 69826438324303)) (lf 3457393)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 11879653513) (lf 8264961079325340647440) (lf 11879653513) (lf 11879653513)) (node (lf 113813078204559) (lf 16643981396) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510795824) (lf 1044938477039058956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624254603) (lf 918841537910636588) (lf 13624254603) (lf 13624254603)) (node (lf 864788446778294416) (lf 9150404802561591132190) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 5973385289) (lf 9297996782744185028662) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 8781532965983954173972) (lf 2056315) (lf 2056315))) (node (node (lf 792721505079361672) (lf 138546787147828) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 138551351550124) (lf 11543150636) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714764448) (lf 9372081002112122585152) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391763) (lf 6494019616045590200356) (lf 3391763) (lf 3391763))) (node (node (lf 8191075032088930599054) (lf 1117004870861127756) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 9298239971626505338924) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899593) (lf 680016) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457353) (lf 12752224318) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 878307490117713936) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 9298167898639304491024) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434513) (lf 927841584031383604) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007157) (lf 1044923084010487822) (lf 2007157) (lf 2007157))) (node (node (lf 112711552868493) (lf 12482723875) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 9371846796239801221150) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 9298167919530025418806) (lf 761883) (lf 761883)) (node (lf 9372081034555501134010) (lf 1098968479770247204) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1220754) (lf 1135014320695902262) (lf 1220754) (lf 1220754)) (node (lf 140200686117051) (lf 94563637559340) (lf 140200686117051) (lf 140200686117051)) (node (lf 1990819) (lf 9372081006510169096264) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 855787294299766820) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 1117015863829921888) (lf 352291) (lf 352291)) (node (lf 99135754527527676485861384) (lf 17046683700) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943787) (lf 6125057697579801018376) (lf 16040943787) (lf 16040943787)) (node (lf 3539285) (lf 1099008059235991632) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10134560903) (lf 878304192522305566) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511141) (lf 8855211861385427648542) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728659) (lf 105558753935412) (lf 1728659) (lf 1728659)) (node (lf 139104933028069) (lf 103364831641620) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 113810124972175) (lf 15033983072) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282290327) (lf 100066832859176) (lf 12282290327) (lf 12282290327)) (node (lf 2056347) (lf 1116994970223018042) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902529118) (lf 855780696961564720) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 153933104447496) (lf 900827140743299136) (lf 153933104447496) (lf 153933104447496)) (node (lf 175926223028272) (lf 7600896322462261133356) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 1135043453861691476) (lf 15906676901) (lf 15906676901)) (node (lf 3309873) (lf 846773498377797674) (lf 3309873) (lf 3309873))) (node (node (lf 1026915284114751620) (lf 7084261372214724771856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980235) (lf 12482936890) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 720654015100207116) (lf 132507057627309) (lf 132507057627309)) (lf 3162467))) (node (node (node (lf 79791760605864921497911300) (lf 900827139132686376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416572945) (lf 837756396002246686) (lf 35737416572945) (lf 35737416572945)) (node (lf 1777875) (lf 136347495596084) (lf 1777875) (lf 1777875)) (node (lf 16712130791) (lf 792714903646765076) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389090457605750792) (lf 105564055535668) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11585104751532957843482) (lf 1144006672784982056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553499295948) (lf 9298077853035035983936) (lf 138553499295948) (lf 138553499295948)) (node (lf 3293443) (lf 13154648132) (lf 3293443) (lf 3293443))) (node (node (lf 156132396138508) (lf 109962102210632) (lf 156132396138508) (lf 156132396138508)) (node (lf 1663171) (lf 8265060173910305767468) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 116008409497620) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 103365904826416) (lf 3375425) (lf 3375425))) (node (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 136352864600136) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735783) (lf 10738565132) (lf 140203907735783) (lf 140203907735783)) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9297996761853464100880) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 136354475212896) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107185) (lf 107761535320076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11476885643) (lf 1008913530458210348) (lf 11476885643) (lf 11476885643)) (node (lf 32439284424723) (lf 837756397747126302) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120967257) (lf 9298059833138968330294) (lf 8120967257) (lf 8120967257)) (node (lf 8523833459) (lf 9932767252) (lf 8523833459) (lf 8523833459))) (node (node (lf 12013707411) (lf 878304194132918326) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 109962706092076) (lf 69823350956091) (lf 69823350956091)) (node (lf 106994141370981130044981282) (lf 927851480038883400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 8707628904894762926116) (lf 3473689) (lf 3473689))) (node (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893165191) (lf 9372080991117006307372) (lf 13893165191) (lf 13893165191)) (node (lf 136904835670185) (lf 720654014831771656) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457357) (lf 15839232108) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 1008913528579162128) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 756691602306826270) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192781) (lf 1135007169977434164) (lf 62128917192781) (lf 62128917192781)) (node (lf 64329148440629) (lf 846766899428884494) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 918828891648401546) (lf 13087801408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1387172460461588500) (lf 1008893184392724510) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 614427) (lf 7600923351756606799930) (lf 614427) (lf 614427)) (node (lf 1711436586065690716) (lf 1098969579281874982) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1237015) (lf 900827140340645946) (lf 1237015) (lf 1237015)) (node (lf 105015911309471) (lf 1135001672419278892) (lf 105015911309471) (lf 105015911309471)) (node (lf 7047258149) (lf 9372081008709192351820) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 12617809956) (lf 3195173) (lf 3195173))) (node (node (lf 1400995) (lf 1144037461594194016) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258756) (lf 112162400469046) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 9002749773083725561864) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359067) (lf 134155988795496) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11208417415) (lf 86867056025630) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 10603626526) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632852) (lf 1135012667535654964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136355885498596) (lf 1062937482922655764) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 927820697673220230) (lf 16643981347) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16711688375) (lf 11274977320) (lf 16711688375) (lf 16711688375)) (node (lf 6510321741) (lf 9371954898024021098554) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 1098975076840013872) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 153937533648904) (lf 107215269298240) (lf 153937533648904) (lf 153937533648904)) (node (lf 12953575585) (lf 9150422824656682041388) (lf 12953575585) (lf 12953575585)) (node (lf 7449944167) (lf 9298276029010826690656) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 7010564482205951082538) (lf 3424565) (lf 3424565))) (node (node (lf 100616656707719) (lf 9371702673355143708688) (lf 100616656707719) (lf 100616656707719)) (node (lf 1679437) (lf 138550948364346) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 7231790286609372577804) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 1080971124227833896) (lf 110512261177481) (lf 110512261177481)) (node (lf 11216124835161333661736) (lf 927828389891833886) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777815) (lf 1117015860944044084) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 846774596413046804) (lf 17114783975) (lf 17114783975))) (node (node (lf 97316511015053) (lf 112161125400628) (lf 97316511015053) (lf 97316511015053)) (node (lf 9224227824150620029098) (lf 9298023796645367906344) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778271) (lf 9150512907644345892928) (lf 778271) (lf 778271)) (node (lf 3514795) (lf 1071984265401319528) (lf 3514795) (lf 3514795))) (node (node (lf 156136825323532) (lf 1080973874818842696) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 9371864818334892130348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 122606956314666) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506497) (lf 882802289357127728) (lf 3506497) (lf 3506497))) (node (node (lf 57727649128457) (lf 138548129792016) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 123158993305676) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1144046262788374758) (lf 7010501415318493364236) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3449251))))) (node (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 900799095143563280) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028197556295) (lf 123159127523406) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 7010528436916257636364) (lf 1974385) (lf 1974385))) (node (node (lf 900812294115631238) (lf 94568939159596) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106114751766673) (lf 1134993975837884446) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826967) (lf 1144052852273938484) (lf 1826967) (lf 1826967)) (node (lf 13872496543863466164312) (lf 1044938477575929876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 97317584773261) (lf 123158389325876) (lf 97317584773261) (lf 97317584773261)) (node (lf 106115557187757) (lf 9371864816135868874792) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 1116998268757901376) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 15973220462) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777367054) (lf 1144024269602144328) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 125907840311429) (lf 1116987273641623596) (lf 125907840311429) (lf 125907840311429)) (node (lf 136905372803303) (lf 1310803) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 134152230699056) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 136352529055779) (lf 4630585349) (lf 4630585349)) (node (lf 837764100167843978) (lf 9371810759746200797200) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62127843434573) (lf 139654083887216) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990128) (lf 129751768203276) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3020038157) (lf 426019) (lf 3020038157) (lf 3020038157)) (node (lf 133603213631667) (lf 7527136360068471586846) (lf 133603213631667) (lf 133603213631667)) (node (lf 15101272265) (lf 8265069186607118663734) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 747687708834709540) (lf 16980599019) (lf 16980599019))) (node (node (lf 172037) (lf 918834390481076278) (lf 172037) (lf 172037)) (node (lf 69823216705591) (lf 131952938975276) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 1135017065582329928) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 8560081973902582349860) (lf 3440925) (lf 3440925))) (node (node (lf 105563922088080) (lf 131954482479188) (lf 105563922088080) (lf 105563922088080)) (node (lf 57729796874309) (lf 13690830900) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742795) (lf 9002677715489687502856) (lf 7315742795) (lf 7315742795)) (node (lf 3457359) (lf 1044942872669454404) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511147) (lf 94568603549726) (lf 103915728511147) (lf 103915728511147)) (node (lf 62127843385361) (lf 102260219002932) (lf 62127843385361) (lf 62127843385361)) (node (lf 66528305913909) (lf 1062927584633421838) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43431850270727) (lf 13826023502) (lf 43431850270727) (lf 43431850270727)) (node (lf 11437512780695877238806) (lf 9371954882630858309662) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810635) (lf 8265042167208377647162) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 882798996190953514) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691241495) (lf 1008908577555374138) (lf 3691241495) (lf 3691241495)) (node (lf 1144019871287689398) (lf 8264961094718503436332) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6778560549) (lf 9372081009808703979598) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 8560081975002093977638) (lf 3309863) (lf 3309863))) (node (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044953874296242312) (lf 136351656640566) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091627) (lf 846773496096096264) (lf 139104396091627) (lf 139104396091627)) (lf 3375457))) (node (node (node (lf 2751537159) (lf 1080971123556745246) (lf 2751537159) (lf 2751537159)) (node (lf 8707655931444491223180) (lf 10603888670) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 974931) (lf 1144024264971190324) (lf 974931) (lf 974931)) (node (lf 8121147495) (lf 90169885884436) (lf 8121147495) (lf 8121147495))) (node (node (lf 44531361898509) (lf 17046986878) (lf 44531361898509) (lf 44531361898509)) (node (lf 16644571318) (lf 819747494782468136) (lf 16644571318) (lf 16644571318)) (node (lf 761941) (lf 9372080998813587701818) (lf 761941) (lf 761941)) (node (lf 1148555359906676926) (lf 104466222415934) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 221195) (lf 1080971125838446656) (lf 221195) (lf 221195)) (node (lf 869299194305052832) (lf 900814489111822380) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16577798375) (lf 855758701561626632) (lf 16577798375) (lf 16577798375)) (node (lf 3424567) (lf 1062952877561839658) (lf 3424567) (lf 3424567))) (node (node (lf 1035927981061849222) (lf 8264916043329066860560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 12885590080) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 765699906978791436) (lf 1957999) (lf 1957999)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 1134986279256490000) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929432590) (lf 139651802185806) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856716849) (lf 7010555458514021908492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9597722763) (lf 878304193461829676) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607913) (lf 7600878300367170224158) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002143725928598) (lf 837769591886659638) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130793) (lf 9002866873271107174420) (lf 16712130793) (lf 16712130793))) (node (node (lf 792713258540826760) (lf 136352529055796) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105565801365676) (lf 9298167911833444024360) (lf 105565801365676) (lf 105565801365676)) (node (lf 1585320401457315920) (lf 9298239982621621616704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440913) (lf 7010510435711887654948) (lf 3440913) (lf 3440913))) (node (node (lf 105014166282391) (lf 1008918477656555596) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026932878448541828) (lf 9298167914032467279916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136905372803301) (lf 1728700) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342663) (lf 8560145031993947045938) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (node (lf 1053944578863022218) (lf 9298077826646756917264) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523123217) (lf 837769590141796404) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443662515) (lf 738678309348737038) (lf 16443662515) (lf 16443662515))) (node (node (lf 95117487743115) (lf 12214255651) (lf 95117487743115) (lf 95117487743115)) (node (lf 1089971177395601554) (lf 9298023791147809767454) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 761939) (lf 1116992771199762486) (lf 761939) (lf 761939)) (node (lf 17114816699) (lf 855774099891798052) (lf 17114816699) (lf 17114816699))) (node (node (lf 5704687637) (lf 1008906383028650038) (lf 5704687637) (lf 5704687637)) (node (lf 11732696719070832541726) (lf 819749693805723692) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1990891) (lf 9298239987019668127816) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 846774597486788644) (lf 3359007) (lf 3359007))) (node (node (lf 123158188531856) (lf 139646433132611) (lf 123158188531856) (lf 123158188531856)) (node (lf 99135754527527676485877828) (lf 16107044916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726059) (lf 792721504474628104) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 129755526299716) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 819744752982736926) (lf 2617368583) (lf 2617368583)) (node (lf 103915460059277) (lf 7379472335485979164702) (lf 103915460059277) (lf 103915460059277)) (node (lf 679955) (lf 1144016568389681204) (lf 679955) (lf 679955)) (node (lf 112434676557187077582389300) (lf 765699907515662356) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 113809185431691) (lf 15033172003) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282388631) (lf 9372080983420424912926) (lf 12282388631) (lf 12282388631)) (node (lf 2056403) (lf 9298077849736501100602) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 11409817642) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12282224791) (lf 1135014320964337722) (lf 12282224791) (lf 12282224791)) (node (lf 175926223028272) (lf 9371765739143089799212) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1144037459110920276) (lf 15638241445) (lf 15638241445)) (node (lf 3244331) (lf 9002866883166711824422) (lf 3244331) (lf 3244331))) (node (node (lf 1026915284316102818) (lf 6346391609265000529936) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99740291179273090748661770) (lf 109963645616186) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057823917) (lf 882780299124572168) (lf 132507057823917) (lf 132507057823917)) (lf 3490145))) (node (node (node (lf 4899086345) (lf 13087604776) (lf 4899086345) (lf 4899086345)) (node (lf 35737416605737) (lf 138549069316126) (lf 35737416605737) (lf 35737416605737)) (node (lf 581655) (lf 1144026463994478644) (lf 581655) (lf 581655)) (node (lf 8523800631) (lf 9002776801278559600660) (lf 8523800631) (lf 8523800631))) (node (node (lf 10035244958226898321416) (lf 102258474123299) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1531963) (lf 92364614303784) (lf 1531963) (lf 1531963)) (node (lf 15101305037) (lf 8855337980866691924032) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 1062953976402378814) (lf 3187075) (lf 3187075))) (node (node (lf 10671579275) (lf 1144021520621748288) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 9298059827641410191404) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 1062926485121818636) (lf 16577781927) (lf 16577781927)) (node (lf 3162431) (lf 8707664940288851722288) (lf 3162431) (lf 3162431))) (node (node (lf 57727112241189) (lf 9371720687753653223440) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344237589254090412032012) (lf 138551351017536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438291535) (lf 1044923083876270092) (lf 69826438291535) (lf 69826438291535)) (lf 3482023)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 9297978747454954586128) (lf 128104984289417) (lf 128104984289417)) (node (lf 131405532717199) (lf 16912449620) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488242360368) (lf 1062952875548573708) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403045515) (lf 94568939421740) (lf 10403045515) (lf 10403045515)) (node (lf 1080969475564863656) (lf 9297978755151535980574) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120901717) (lf 9298023804341949300790) (lf 8120901717) (lf 8120901717)) (node (lf 8523849851) (lf 107762072190996) (lf 8523849851) (lf 8523849851))) (node (node (lf 3422724115) (lf 138551552344116) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 100067101294636) (lf 1564735) (lf 1564735)) (node (lf 123709958095008) (lf 8265060189303468556360) (lf 123709958095008) (lf 123709958095008)) (node (lf 3375385) (lf 6567806592340562624548) (lf 3375385) (lf 3375385))) (node (node (lf 8191210140627843104918) (lf 1135019267223158860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503794375) (lf 9372026947921477763116) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803273) (lf 720652915320127496) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539273) (lf 13154877508) (lf 3539273) (lf 3539273)))) (node (node (node (lf 10000343173) (lf 900827137522073616) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416811) (lf 9298275985030361579536) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750395977) (lf 100061195714612) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867123) (lf 1071944681774759950) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 112711552835717) (lf 12483584058) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987412501) (lf 9298077834343338311710) (lf 64324987412501) (lf 64324987412501)) (node (lf 680011) (lf 9371954895824997842998) (lf 680011) (lf 680011)) (node (lf 2072701) (lf 11007164452) (lf 2072701) (lf 2072701))) (node (node (lf 10000416900) (lf 1144014371850010678) (lf 10000416900) (lf 10000416900)) (node (lf 106115691372703) (lf 1008900880973856812) (lf 106115691372703) (lf 106115691372703)) (node (lf 8929278100447367282850) (lf 1008918473160163404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 1044938478649671716) (lf 3490079) (lf 3490079))) (node (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 102266795671606) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 6493992579054663139336) (lf 15772246187) (lf 15772246187)) (node (lf 3359063) (lf 15838576720) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208302727) (lf 878307491057238046) (lf 11208302727) (lf 11208302727)) (node (lf 103915728511117) (lf 9150359766565317345310) (lf 103915728511117) (lf 103915728511117)) (node (lf 64327135043605) (lf 1008911876090232884) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 855771900063236116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 113810124955787) (lf 16107044899) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577388711) (lf 102265856147496) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956932425629850) (lf 1135009369000935482) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902398014) (lf 882802294725836848) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1261056275651919880) (lf 918839888039215168) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028272) (lf 837764094328520748) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443547845) (lf 1144050653250650196) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 7010555475006696325162) (lf 3162419) (lf 3162419))) (node (node (lf 10847144912192706764834) (lf 9297870661063897497616) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15772278987) (lf 123157785346106) (lf 15772278987) (lf 15772278987)) (node (lf 139104127590605) (lf 78074720927756) (lf 139104127590605) (lf 139104127590605)) (lf 3195235))) (node (node (node (lf 92918464454791) (lf 107213658685480) (lf 92918464454791) (lf 92918464454791)) (node (lf 62126769446953) (lf 864777994169122846) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827033) (lf 138546787287092) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 8560081965106489327636) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389090457605734408) (lf 107215269134388) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105016045559963) (lf 819747496795750440) (lf 105016045559963) (lf 105016045559963)) (node (lf 794719) (lf 9371864829330008408128) (lf 794719) (lf 794719)) (node (lf 3326211) (lf 127554087092304) (lf 3326211) (lf 3326211))) (node (node (lf 1279072873453092876) (lf 109964249694280) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1613893) (lf 8855355984270085161004) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1062965520469164052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 1044938479454978096) (lf 3408193) (lf 3408193))) (node (node (lf 26940786647049) (lf 9664364560) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629901) (lf 139651399532616) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507192058063) (lf 6272631652368769122316) (lf 132507192058063) (lf 132507192058063)) (lf 3375481)))) (node (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520700901422022666) (lf 7379562399781945344016) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1071978770998018190) (lf 138553498501216) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192074417) (lf 1062926485121794060) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 13624500363) (lf 1135001675037114412) (lf 13624500363) (lf 13624500363)) (node (lf 63225878470707) (lf 9150422816960100646942) (lf 63225878470707) (lf 63225878470707)) (node (lf 794713) (lf 9371846809433940754486) (lf 794713) (lf 794713)) (node (lf 8523833451) (lf 127553281785876) (lf 8523833451) (lf 8523833451))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211743) (lf 112161729380396) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 9298086864632337252424) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 9002776810074652622884) (lf 3490073) (lf 3490073))) (node (node (lf 106113677910161) (lf 113262784577614) (lf 106113677910161) (lf 106113677910161)) (node (lf 8486430125394151096454) (lf 12214255668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 720657313366704136) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490125) (lf 15973449838) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 1080971122617221136) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 6862945487022662680606) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395921) (lf 1144014369366392884) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727597867109) (lf 846770197963816974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 918828891447050372) (lf 13422362659) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1499191) (lf 1116979577060229150) (lf 1499191) (lf 1499191)) (node (lf 1007643) (lf 8855301948771138011194) (lf 1007643) (lf 1007643)) (node (lf 14020088513050675347548) (lf 11141382182) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188435) (lf 918841538850160698) (lf 188435) (lf 188435)) (node (lf 140200551866551) (lf 1144008871808237612) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852630117) (lf 1080977167783460942) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 127554355527716) (lf 3227941) (lf 3227941))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 972888033719779464) (lf 113261912113206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 90169080578056) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391835) (lf 130857722298476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 86867056287774) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 729159) (lf 1144019866924613684) (lf 729159) (lf 729159)) (node (lf 138554908754148) (lf 1071944682177413140) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 927828394254614662) (lf 16644595832) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16711606441) (lf 123156577386536) (lf 16711606441) (lf 16711606441)) (node (lf 8389402717) (lf 9298239979323086733370) (lf 8389402717) (lf 8389402717)) (node (lf 140204578889967) (lf 11812470832) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 153937533632520) (lf 1008911880586788928) (lf 153937533632520) (lf 153937533632520)) (node (lf 12953559217) (lf 9297996777246626889772) (lf 12953559217) (lf 12953559217)) (node (lf 7047274535) (lf 9372063005305799114848) (lf 7047274535) (lf 7047274535)) (node (lf 3506485) (lf 8707664936990316838954) (lf 3506485) (lf 3506485))) (node (node (lf 819747502366670982) (lf 94567664025616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921925) (lf 139650460008506) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855504637150434525356) (lf 666609716033650700) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178857))) (node (node (node (lf 756683911430455428) (lf 1144006675268616232) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11216124826914660876304) (lf 86867056164894) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728711) (lf 1135030259721961524) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 9002812830075578630164) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520417992841) (lf 112163272884276) (lf 88520417992841) (lf 88520417992841)) (node (lf 9224227824150620029082) (lf 900812290088566824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 9298086860234290741312) (lf 1843423) (lf 1843423)) (node (lf 3547567) (lf 1099005863165591656) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 8265069181109560524844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 116010289201200) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522881) (lf 107763951239216) (lf 3522881) (lf 3522881))) (node (node (lf 11342766245) (lf 139647641436176) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464460) (lf 136353133035596) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1080995317913796814) (lf 8707601870102859120652) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p27716 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43f624483c2a1f704ac0ac4df5815237d27f3c4fd06563f9a7ecc6691fb143e624e84e10a1943de36b90910a19408e8118300a1eb0c641a950f385360bf2878c50506823f72877c4a10afa1a32284c49b08861422866c309219943b60948178a1d701bc0ab50e98b8e1a9c36350e78a9e073a0e3c179038e2052871c50521c53f9e34b8fe71f99439624d84450a15438e1998fdca1c3138483f50a38eea1df440b87d10e5e1f3c8518182a1bf41fc0a087d303061ce63c08738a1bb13bc28950db8ffa1d9a86cc4e1093e41fc0ac90d78f9643563fe871aa1a7192c83246718cea19c429b4fe79fce4212822d0450305434634b907aa19f1a8483d50cd8d521b2a865c0a9094601bc1c88d6502ba43262398717102e1eda863c7750efa205c3e8872f0f9e060c25a850ca0f70c8483d9086a083410440a43518eea0d4285ac4fb09c242d2862c5030676065c26a86e4a1871ab43558536a18300f485fc131002a02fa84ac4530d5618ca39bc737212a0d5285ec5030d5e0d0437550bb81aa106a85cc17b0142042a85bc7d10f9d42d624f90b3a1321432858c16902f142be0bc90ada09a1c62855c163028240ec0c150a99fd605621ccc14120e502260a68399091d021e04380030111414e2c79052a147118c28646558ce6140c32986550d46428a853c12b20b3112c82c50a58d361aea851c6e30be317c42fa8536a0bf13ec82f50a18a0a0cdc84fc14f032d417e28687c7102e1cbc40a905ea0c313b4830509d82de03340ca50658932112c832509b9f9e42661a990978f9e42563e8877ca127112c24c8141025a056438b8719102e203439787ad030612d422e50918f8e423e40b8814a11b038c0bb508b8d52422627985d10d99421e27d866f06421b5a842c4fb0cde0cac36b5083867a053c7ee506186464182840c5970c5141fe24f850ca0fb1b5c83dc815102e41e63ba8352a0d319bc1909068a0b713fc82d5077872a0f1283ac80d101541ce27e831b02d6060a838c80f0f5e1172837c7b30fa2204435d506d815201bc6cb47918f5a20343c847af8ffa1eba835c4e70896124c22e900d1f9d41a627d8697207e1b5c833c80b101a2062832c45d02b2418e3d6880d0e31418627d8697207e202c40687311032417e0c184710dad417635786730a060cd4372505b8952145282cc45d0f5e1ff43938178a0af159437150558d7614347ffcfff1015414e33985030b0e14dc35685f10dc5414632986550a6d413e8008178a09b2034392451589e21452825c68920931f3c3e88800a08f0c7c7ef904586a6410e3979041902e1dd281fc6970d7540f60b18fdf207705e439781c7902e1c8a019c033038d40c6252815c8ae3024c2f2456f8ae215bc2474fc58d5e0b9633f86e485af06ec2b8903080bf06ec17282d7091e15c402f42e58376078417286751f8940e6400822d8fa21c7a07ec0fd017103062d7809304a608b205ec0bd000a030281bc5af045140d618d8a468dfb11e423d86fc80bf017c0f15033813208aa3c5c1bf0c5e0aba1fbc7c50f150fce1f983f709ad159e2b3853686ff0dac22b837e8ddf1cf4377827ca063017c0f24fc58ae2123a376c6ed00010fd636286c11f8d0a063a88280871f0dc41fa838e8eb706e47e24757900a1d5a37fc6ff0e411d3e26883fe8da31d6c3fa874e8d931b2426486d0a05f0dc41c747f380be123a3f5c7eb0fe5409e0dc803f04b607322e1c5a9036a170a3f3c05903c51c1638286ef900e1d4a2e1c08b07d6170c3f386ef204d1d0e4028742a05b06e4023855b03a51f763f385c28df3147437c87dc8ea31d0c40287508447005411182b08e9b201c3a6502b8b5e08aa3a5c74b0e0540a61b880470ab60e323a5c8050e951d662d785de88071d14403875887fb100c26383fc8f0f1fd43c350278e960882812c62f05611f660dc80470ab6074239fc7f50e7d1bce37987d90a39408e04c85e58b6a08aa2f0c5e10a421792810c1b5009e076280fc8170e5d40765068a330c9628da7d9c4390afa3eca80dc04d0abe076280cc5370bee177a3cac7fb0ffa1de237ec4ff0dc6134420c46fb8ffe200437d86fd0f2a1c7c1d9815b88de056a80bc7ef0f29405627f84a70a253fd653c8a850afa2a0a6dec0130006155c1c64dbb83e607ac6dd4da789fe12a428a4da19b42369c1598dbc9b430adc15a8da09fe713fc7fa43b98a023fca1dbc3b9076e123a809c5b50bfd1ace35986b10a6d40467f2819d201f05bc00f43c7878e11e41e045b18b6616c426b500d8f92402e40687aca013139c22d900782ee40163d787fd0e4d400e27081770a1640063928fff901a1f227fec3cb07dd3b5e75882091dad3fee6f182091bd13fe65e7834117ed11ae238846b0dad3fde28083951feb0f4420d4ff3872a107a7f8c39509fe106a7f7c6af0dcd3fb627f84ef0a2118c61e883f88c071abc31882b08c0316d411745298c0614a43004feb8e5e205c38b4fe98dae3f9e39b87d1103d0bf60b482f285f70bf426a82fa9fcb05240b6819c9fc7152c2cf4fe1815203ca7efc4fd02c63f427eec171032d3f6e18c8fd985360b127ebc29b05753f561b58443087a0df27e9c4a50d113f4618f8fcc9f9f13dc24984db0a193f360a381829f9713dc224849f0a1d3f2624f85089f8f024404a84d69f8b010c0ea411d823a0aba7e1c1b1038d) (q (ReplayFast.packedGroup 6 0x3fac839472f8d4640d43978b6ca26f46bc89b91b1238b13c4815513796ba2d8489b8a4c8a231444175c6a305ca0baa8e0c4f10a2d14465688767163646bc28291c10a2246c68d88b68a3832b448d7850516b214462788510a35f46bc8e091c3a36e2e6a8e0c4f7093a43e485987cf0f962dc43e887fd00e61604400871b232205728d7d1af16a146fe8dc8b24a37b171c29b503589ee43e43e787d10efa2c6481a8352a37713dc87c87cf0fa21df458c835306322c5a8dcc4f1221946de350831d2166118483e51b588462dd28d9c30f2111427e27d86a1213d46c65c68b910b02128433286a1063a3f3634687f7102b205c27d88150dad2e0627f85148e5f13dc24d91b30cc61cbc87c858123591cbe8d88169236619fc27b8b4b063246d452b8fcd0e5e205c3e391a5170146d627084f706a61df43e887cf21ca2e048cf89eaa367140c37286e3062e17e484c8b818936138427b90f90a1610ac5c051b18936140c27b8b5d21f216043e387cf102e1f4439788010d1a4684331847116821b941728317149a058c0c150b389c213dc18e90b2a35f126c27b8b5d16c243e42c08665235b412434651ab8e4e43540aa51a98d4213ec193866f0dad417e27086a102d20ca482f91a788c611847f450f38d420c9c879451789fe068428b470f80e21c3a8d2c5030bf21b8c373867f0689468e24e86a10652417a85dc505072a42ea8d0c6690d190b96282834305c9467e28285f901aa1b8c244841ea33b112c22d5195815205ea7efc0a9087e388a3b3cfdf09fe13c43b384a90a21464e0948b21a2f60d623b3cad116362c847ef84f109fe4434815847b092246543b386a9233a0c5c3729193162946760b184fd069e1dd440b872f233705040c147678d522c543b383170dca464e5cd8b8922a30504094912189ce424e32390648ecf464c0b184fd0ece45448908b890c8e424a3b3c16309fa3f440a386690e5e1ccc40b87fd0e2e1d9c16481f12061464e8c98b3aa32b2c848ca8b1aa333139c8cbc12b20c946565689195226e2cea8cac323226e464e27e8b870252139c855473789fa1cda8c8c4710d1945ce82687768e1f45cc07a87930ffa1c3a8c7c391076543ee3d0870a9fbf2c8458d918f02823f7c39788170e2e43ec24c8b849fbf058c27e8fdf03062d1c191917d172143ee87d8b84a31f2c8458d918d05c645f48518b3ea2a313f45a18073028245440ae518d893e13848a5c1630282452a82cc4e720b1462e0979058a14713840b184fd0646428c1a95155825e05e289bc3230cca13f40a084a522aa44da37ac0010f8a1bd28c4c4e102c6437e27e90de8bcb06f42f25187828205628c2c06d02b9460e4f780a916f946064f180a9168945fe27e832b1f9945f62819120a2d741343864b21a2d62c828b8c4eb22dd1ece3e887b28e271e04389516b85da4586278915f895240ae27f85108f43205c3d0415f837a40aa0aac15f08c60552590cb21148d4256339865521031a4c84a9052964345c45908b14a0ff12fc259817896432c945688b1b09ee457c19e913f2106030c0d780d502022c841ac877d0fa21f3c8704b2189c213dc8b08b21093e04a483f90d90f8e1f243e5846f102e20343fe87a10e4a1c6c0bc815f097a01cc2088b1d0bce42028afcb1b0d5245f48b2915f09ee45ac5a7517da2be0d04596517b82b245e686a8778a2e32c5458d8ad122e22c928bbc44b092e04bc32384e708b945d6054842901e545ce2c084a100e20e4421783b2a2e32ca427b849d21f21f3c3e587d10ffa1df4400871b06b204a486c815f08e207f4346515389ee454a3f6c7ef0fd945be054817c9e9f13cc2e886c69e97135c36390e90ba20f6a33ac6750b0e1a4a787cf4b1e9e0ad4787516d891e1a4c2cb839ea2d704a48b4c14521b1459e27986c6a2cb140c33986e4a04719fc81190bca2c705840bc516184ee2c9a8afcb1722bb0c8485a515b893243ea8acd0f922af1f3c3e8877d06b1455640b87750fee1c5c1ab868d03fa05728a9d09921f145467f58182a25f04ac0bc504589fa4112405c689225e202a821c31b02820d4c8219072a29f41d43bb514d89da452e09490ed229342b40ac50238d5e0cfc0b89023227d451e350914586523fa627d8fe8a26712948995143894a13b4225812b0c8211748a0d1190d1141f627d907ca247112c0959122a27f14140a78171033944f62be83b2a27705a487651398c6a1b22825c49d1f9e191c82550f789ee137c34b90f6a26f1cbc40a8183097e1b5a89ac4e5223544ce0ac90390d1144c609784e70c8e41627e2c33109fe3f12897c80d0ff1446e34b86650896125c320911aa25b139c095814120c944ae34d86430d753fa67f48182a25319fc880c5032201449e26484cb05fd449622591238c821172841c5052105448619f8fc4a23f13b42528641214d427e332831d20f91cde39b8182a08341041aa44c38996130c84f511d89fe145a88dc45d0f5a1ecc40687d10ff2206440886870daa182435c5119a0161fe282ac4f7093a137c82a5117858a445617987658eca1dae406876a8ec7205c3b151138ff21a22888d08f0fed1ede40b87b708e5443e33c867d0a6d421625f9084a21b13fc25385108eff1e043bf510b903a1e9e3f787a6a21317441ff5107825644163209064a20712f40bd51018d461b9287fc06f02b9) (ReplayFast.packedGroup 6 0x11c863c55b03a942ae2fc90a78d461b8a81bc3cb0811406e270850aa01340240565019a0c64672808c54d071140263788706a007201c3144dbb8b2e0e541de48178296007a406c4f922b1201e2d690188e1f10bc3874805a33e46923fec4e723151fee27b90d88feb13dc86347ef89fa42aa3f2c4e7214d1bee25186fa8fb7141480847d7889640223eac4f720051f460b591a28f8b13b487645c3847a170a2a3c4f721c900ce2a380328f8713b481f47c189ee43e2044c50501111efe0de90368f0307c46dd4223802e088a287c1f52035061627e8184854713dc28742a1836e0a82110c1b7054507660d981d883af06cc0eb41b5836a088210fc1b5043d0df61b5837c87030dac1c0440b89f2102a22ec44b08b9116622584588daf13ec36b418189fa06020c3c4fd030d1b6627d86d88dab13ec36a46dd89f61b72208c4f90821103e27c840e881313e4204440d89f210320e2c1b103891d863c087608f331f443cc472b8fa21caa378c7f50de11ee640387b88f0b201c3c2473d900e1cf23cec7ef0f391c463f787108def1ff437b479b8ffa1fea3aec7fd0eb91c5640687148233203408c478f901a1e6a3b9c8170f1d1da640b8768879f1dcc1e743938ee60e4a3dec7730fc91e363b9878c8e131f1438447018f8a1c0228ec8050a391bb640286ec8edf20143b7451d8faa14723ddc7db0a391ee63eb851c89831f0426047998f8613023c7c7bd09811c563df84c088e71eec23946f78f7211ca1e7c799079d0e4e3c7839282331c5408c40018dee0002378c6f100014516350816b2289076e0d981da8a1313dc28451bb828e060e27e81828a17127c167c4f70a15047e317811f059e0aba36dc4fb0db53f4e3348fd29fa313f47e8467d8a0619f28d9c1a5223914562818514a06706f481947e783761f9a2b8c1bd0ae140960df9024a02715b48094fef8a063fba301c1bf0c0518060de860083ab06e40ea41d38372074a1c4c37107110e361b8838c8c67114c319412188aa04820e7c1b9039d07460dc81d0839b06e40e641e5837607920f3c1bb03cd089e0de82268a2713fc28941e38376078a0f0c1bb03c1077e0dd81de87b70dd41ed438b86e20e2a20dc5010835146627f8518873f0dcc1cf422f837a08ba114c1bd045108ae0de822a883b140420e44198a02106220fc501083d108628084208dd7140c37546e38a061b8a373c5030dcd0ac60df82b0855f06fc15742ab837e0aaa156c1bf055904760df811c833714140cd41958a0a06527eec5051fb9065e2828196833314140cc46e58a061b92374c5030dd146c625390dca27f0cf489f51658d4645928d7c339225103060de80c0a337129c7f64fe58a0a3f920cec50503390e5e1cb848ea2d310f42de8fb6a2b3060425e840a826f003c09b4fc9828a127c27b815d21ae3f2289bc3d107fd444625585970d25415e88886888cfb19f482b51238d460b92849c12d2125443e2e3910ea23314041ca848ea13b141484e50e7828a41925c4c64b1711437627f90dca1c313fc2558518a16713dc8b4509589da42c244bc64b112d41c60b18fe6a06b20443cfc7d10f3d2e2622584ed1711360e3d9881097131aec097907096cf1e441d74b6189ee43825abd1190d152d5606680d1003d226625284ed2245225e276918a8a1b13dc286488f8cd21a22405c69b20a91f3e85781548ecf13bc1fc472f8cca1a5c276864310161aea390c4fd23351a9e273812b21610bae0dc90e6852f0bac14b8b1b15a21d9c18786a704ee3dea353c2eb164d144627b915887831a9c352853685d72b443b38b1b0a22124417584ab09521f3c1e086a308f611dc37185f922ca0c5c39082e305ca1cba3c9c7fd0f25116e225812b2162401422d47cf96d21f3c5ac488da1ae0552288c2eb0ece1444351867322ca223c2cb86930c6a22341718169059646fc270849f214e226444b9094911f223c8e28b24911f141c28882eb0d4619cc28186e30bf217d48b2876705c60b940d5830f1b060b4c165848f06e60e7c0089094911b1a8c8b2888d111e425416582e28a232c6c3b38511237e2c648db8b2c96a3172c8de451196361d9c56883c10a222b448e28b690f9f01cc3928b848e371c6c3fe877906a5144658d8ad10ece0f048e28b5887830f048db9136878313dc5a8807321c21f2c3fe871b02aa04ac5ab42eb96361d9c568851107820bac81a91be85d72b443b38b1b0a220f04351847b08ee1b8c2fc86e5062e124439082eb0e5f1f3c039872e8f9f2d9c5b28a4f09ce04ac27c90aa8e5f1c9459147218bf22d445ab8b5500e61604095839116a6055421183790e420ec43c087968b031a8c8d943c1892211e42c084a707821f3c3978b908f9f13dc27090b317362e2487c812b0f5b1f4c858872d8f021cb21e0cb5d16c22d645ab866509c2112c0958fcf0f921f3c3e5880d0fa21ff43d688010e36116c346815506ee15d403183c08b03160489b909f16da41cc5c3513796e22e24839c0730e4b139c095871f82aa42b4858458189222d745b08b510cca01cc2c0868d16ae200409587d10e3e0552288cb1b0ece14448df8725206b2ca4351903505ca46ea392d1b90e4a2e445ac872fa13e2e32392cb192386138427b90f9213e1f24406872522762cfa288cad116361d9c28891370e5e47145b48b5914a6128c039814102ba))) (q (q (ReplayFast.packedGroup 6 0x67c16d8ad125262e345c88b370afe4a2c8bb864716ad4a4e0958fcf0ff61f2c23890d502aa01b44f5904b13c1222e58d92bd079e46bc08e85e98bd2294c5c68b91166e050494945e982563f3c3fd87c90282402c52b917714910f3e08e92bd170a4ae458d8b25033e3f3c3e590d525aa04ac96692c925a6139c3e4900b233a0dac22e8635209a1f1c27b815902aa04f42388145027e050c035888b079e2d04354817106660c040ce90330b5e1b221e7d08f09ce112c0b486a102ee1dcc36a80a9014617ac2f483cea5ab48ec4f152cd9f9e139c09587c92016117431a87cb21aa1e3c0cf92cca5a71f2c86a87c9209a04ac273830925a54b36351836102b21b2c0a2928509e611248c092cd0fa94ae658d81a901c24ae45a38b8d250a19a48fe8b36a573038495c8b1aa5a742c491d8b40a59f04ac3fd52c9a4762d3a14ec3270d4205a433784fb028a04ac273844b02b21c5c38c8763211e1edc826900b058a0b2436e8177233a0a7414f80510ac617a405280a30a8a469281dc5490d91047695e8b1b05ba139c81d819f259e2d1c0958145023a1d6631a9064823b2d1c09592c91722139c303811d16b2071e0b481c7235104764f386a9061205c419990cd0eb20bfc279852316ea02f4054811d1bc14b46095845ca59f4aec58b52cd897a05a45a08309219a1b2427985b923020fc45a252c9867645923acc6a9061205c419990cd06021b242798758a077139c0d492c914a62d1c09581632076490c8bf8b5920ba2e42964c0e1257304ac95c52bd970a4af49648b228df31be40328000a5934b245c78b8d02564b1c32087f90e324852965c72d212a2d62964cfcf0f92402c9638b9922ee2cf2963d00b113248b459d52c5971e2e34960c12b22254af659192c125794b0e34b8b88a5830b7458d52bd970a4af459252bf82d2225c59b52bd82564af4859d0b316994af65b087c9201648b459792bb825642ca95cd2850ff54ade09592b589ce058c8278b60a56741340bc52b1a12a4abe8008b60a55b0c943f752aba35e2cb2954d0850f8d4a9e01d902ea54b0dd426b52a38fa61c4c07a52a189b60b3a94fc5f908310ed60a082e1253e2cbc5688b4d00da0ed294fc14105c22b44036815d0e2e407c9218b5f076a2cc294ec35d22c940e63209038a537192c85252998aea185a94bd24316314a56246819c8b6f055c0378b6e813f16dc04f822aa52719948fe5291807e0752344c6650d114a3e91b8b40a51b154432e528b8cca19bc5c682dd168d4a262a885ad0a6d41268248fd2a4830324920840c81e3032407852878192060291bc16b246d4a160a2814113c6067c5254b858932127c5c2528380da3f227bfcf7f08ae39ea940c16322fd49fe0b18182a4fb0e7c247527b86f23eba93cc12f1d1549de325812f1d1149d6391901f0f42491e9238180a4e745d430583f0a4e3155c1c4526f8b7a389a936d0010a1949ae4009269a16e1432933c08f0171499635786eaa4c70e5420c51d1a09a41d48e8526189760fc292fc16302f1497640890b70a15443e2e5910ea4b70f2c3b952598ba218aa92bc391206d495626d8493086e0de48eb51d9a3b21172929c38d0aa60ffa3eec51d0fb9169e2d38772a4a31a8c927c6730dc549361538632a49702a470d43cf879e0002924c7a70f99491e237840aa48b109481b5243864a05ac8dd5241897a06021f7c3ef0e3148fe86b901aa47b122421043ef81520fba91dc14522b548e61a18196a283450422e523786521c8291ac63508b90e2e020838aa467102488586d4901b0504064815721aa2032918c6ff102548be2468196a1cb439422e43b5825a4394916415b876a0ecc22b815aa45b1394096864b08b948ae0508400a45319fc1a186ea8eab1bd43aa522787e21e7439451f5a3ea456a912c0530101488e34b92118cca484290ec5bd243948861a0921f8d5e1b9290ec0a91c4d486e3d38734a43304b483252178d2e1b5290ac159242711c434452118bd61b52907c5750785483601d803507f9482e252814523de419438c863520161b1c8ce84d106ee0fe2904c4d107fe481e1fc804107190fbe275904d0f1e05dc25e83eea40b45dc901d06302a948068bb8647228147fe25d86d4a10b407c847908522fd47f6323812d22651cbe252872ea3f71a5c8fcc6650da947de0b8819ca3eb1bfc41051f381321792406c7330f4a203281cd1ef20723f4a30ac5b90c2916c633286d6882f16c420b83daa3e30e5420d51ef828a05722c1c5830f731ee43f051ed811e02fa8f5c4a90a31205e0a88816a3bf477c3d5500789da04ac8038898a3d305040b18180a3cf403422c51e58d82135a8f1c4e10a1a058c8f0c7c723bf407c0c051db80fa476a8eed0910a19476e255859d20ed476680587c90a191ec61bc919d07da1e743d851d7a33a402c3e482ce96cf138c1bc8b67233944f61c8913ca3ab1a5c36b51d3832a05c41a351d1a0fe1aea8e7c5bd0c29473640786baa3970de4749466187a2106232dc6610a46196a889c4990c82139422e9065201611c488951c98796102a8e3c4bd0815470e167900d08b904860a481208f231e441d851bf8ada079a8dec6a30dcd4066275812b22b60de480c51a58dea1eea8d1c67f0dc946463048408a31743543cd84a52322456a8acc4ed214943e6252812b113243968318156a1b3) (ReplayFast.packedGroup 6 0x29540b181410c2e18d42f48b9509e243345ad876d246e1cc4399904d21aa05dc0ab80a900de2ddc8cd8b6a8edb068c52a85e9172a2e5c8d7928a8bd3058c24c88971671151e40a87c6838f1cac3b6411d823a2e1458d81c7105617a42a3482d80da05522f4c5e905ba2e34095882d033e279c16d8ad100da055438c900b22ee2cda416c5e905ba2e3452981410256139c416413b89e617441fc41358276001c09a45e98bd2067c09582db15a2277c036888d1f9d17a616e86d30bd1224e31a82bb88ba1ed43b082ba8a8f2c6c2a38b472306294c0cf89e7028a04ac273836122b6419438c8635209a1b242e8916f16e9151e58d854711251f5621f80a90fa9224e9678471028a2d2c8258b2e8a8f04ac273836105c22b44449819f0a8e05149428b2f00da055438c90d5209a402c3e5913b08ba0b3c5a08635087e1aa47a78b448a8f04ac273915b20ca1c6486a863520161f2c364919d059e17441bb89df0a8e10cc21f8b6316e622862558dba91270d8409584e703520384942915b20ca1c5c38c90d50c6a413480587cb0d92467416785d11126292c5a2816307ce05da449d01f2502291a415c0e3164d071e08e8b8501c62c6c0e388a1105646bc5cd8893033e27bc09582db15a22cfc036920491272e4495b8a5a905704ac273882b168e2e340a2882da0ca191c59b482b9692067c09584e706ba0d84415882d028a2c5a416c12b09ce456c83290d50c6a1f2c36482cf087e224a415c36106ba20ac416928513de41948808635221e1b225a4c12b09ce06a40709285256e295c83288958c8e2922449c5d116fa224c44a910f2201228658d811d16920b744504b49a53a2e42450cb1b01c62e1408e88a1038d278694e8a5a914304ac273835d06c245945a790e7028a18d48ad86c90e3243542e8904d20161f2c5be919d059e10fc1f389ef02ee067c0b18a5a838f04ac2738b97235e2d240a2929d172641943238b38823b2c6c08e81c71655227e25585970779071e0958b85038e27848898b8c838f2e1416e81c7164913de0a290d2838f1a5c0958b890ff60514597411d970a139c0718b1b0256047416e81c7211a2e3c44f88a1173a13dc33f917d06721b943748b5f09921a5426886ab0bf217c40b48b8321660b3c215842516de2dec1c1c383171542ce273844b0f8e1f243b9904d20160f2c0bb919d16f602841bb85cd0801423609589e1171a2e4444c917d25961ed2806c72d21292e2e2e683f8823b2e1408e8b1a96bb05148824b59a1a62cfa5a6c1630fc904765ac92c513c22e6408e8b4c93c327847e741c7838e2e4a5accb5d171e2e4495f905d16b12d7609590b302563f3c3e4900b209a42549168b3120ba2cfa59ec7c9209a497a3ddc5ef0f75278696387c8838f2e2c0e38b94823b051408e41c79f9e403444c411d8256444c3fd8b8e81c72c8c58d811d01c62cf40d281a3038e2d742788a470cca058c0a0914723fa278430b8635219a2c625b6c5eb1c512d7684685e1893204ac278814113be185c31a90cd05ba2d74886923716da17843994b3d838e46bc0d181a513de296c30b91611736191c59f40e3963604740e381a3034a04ac07184fb167a296489a908d85ba295a59ec4fb0256139c0a0908d223619948fe8b3ca11b058c24c81c705ba2e6444b8b3a8c2f05040b184990256139c872845d0f561ed480f872d211a0602071c4991636038c52c8a5b1f8a29340b488971491178686a90ea81c72c6c0a08163093204ac27385e113da038c5ce867f06721b9437484c90bce44345b7844700de15f40ab87170e321c7480f904d0fda06040bb80e50c2d2de63b9872293db447c4f645e1828212640958b1b16f20b745cc8b5d229242520e3c1c70bc127960b192ac8eb304ac27390af25a9071e0d181a52516278c525812b09e2139c3ac81c714991d660a287592199278e24c812b09e2139c0b1814113c6460c8868b4300de43940ab863521aa4334399928e93c7278c337917f228e1cc44f2900b246a4332945c499025613c427381a32516292c52d929d14ae19a4956914102d218d48668a4ca51706940a0928b252605040b18499025613c427392ad221a2d0c03790e50c8e2cba956c12b09ce4a5e857923aa527278c33491fd13c14a2e0a08499025613c427389eb22c22d2c8868b6d00de43940ab86350e2e433480f924316b927ae0d289eb253a27ba90ed0750d750ed624c905d076946064f189ef20ba4ab44f245e18256068c0d285e121f3460480390f8a3bf2d348c1d23b1fd64a0287cd11314b1401e59580e38282058c803889921f2038c8ef5181a22627b22f0c1a3034a460c2f08b9914ae41c45a545e1895216dc7f689cf14b2181c2f080bd243a29422dbc4a9093204ac2738163028216dc8a481768b6f058c9458141015246047f3928116f61ccc8cd90d50b6d46067f69180a51727b47f389e2a30704ac27381a3034a2de48c18a5724df2d2c9568b5ca30704ac0d181a523060d941b082e115a249bc13c8f7aa4df12644f6922d13c1460e3d587b5203e1cb48c1909514b2490c5a65183949a4a5c5a04b798c0e460c5cc89eb17361abc19a86e508f63fb42f080bd243a2de28c1c607095241745ce8fed0bc2460c05e926f16f9047608e8b22911704a43fd43cf8152028c1be878d000104765c28b1b023a0f3c95e91af1116)) (q (ReplayFast.packedGroup 6 0x2e745d55121893e2e7416d84db257604ac5b087c90f96402c86a918b233a05542ba83ab06ee018c1e38c30a2370e74069841a8a5f14bc32e4b8f80fa2e3a881cee11caa0acc75650f78cde43da87cc16d0292065a875c64b20d539d626d91d8824305b40904d57866606621e7c0a5079d35563239177025e1d7a649c58500ea1c043f14b9d93da04d41b090f8973345dc8058b838f922d8259ec14511152a7e09484e1229244ea4f6c13513d92a0e2128a51879610324f6c1291d1521268bb900b0ff21ed437f812f0c8e13de252921487c7440c1f840e5826a0b8416d90eb06ca0d841ae81a309ee03944248a5109e20f8c4f68a82949702a41bc8ddc93db19a42528129028a178438b87190ec6402c8bb8ac313da292c54e4a8395222a64527c4a50252191c2738a4e94a3196c0948a511522191c7444a51894a05142f081290e32402c8bb911b1581212627b816310920f8c5288147094a17848a68719201645dc60b4a5182c612940a08129229a4484658484982c613dc42484a5028204a48a681590e2e1c6480f900b22ee32c46598a5109e248dc6478a4ba19a18d48994a33892e4802506c5d30d99212642484f693cf125c8984849828e058c25285e102522e6438c832b201645dc60c4765825a2e72373c4d10dcd19e62f586da81cb43ac16d81a3053a03945d543e389e219e214ec145028229ca072c12b09ce112c16d82e1026a43ac1b2836106ba13dc25281a50346056483287170e3218d4320901f209a402c8ce836b01ca212453989d3150e13c486686c90cf21b2c53a8a890d2a05a414e84fb0ee605dc54183e30ba229ea072c2db05c204d4875836506c20d740d28163030205dc0728a01141e4a042788679142113de0d281a309ee31d44f38a85141a292c273812b0e2e1c640b1901f209a06040bb80e581ce039473a44f7834a068c09484f709e219e45258a330d521d94273915b0e32413489d8c93153e33923b2ccaf1aae2afc66a832b0ec928ce52586cb0c6a2cf46578d5714662afa59ec4e720c9292e0a28a4a94670cac7414679a2021a8c33c86cb251a1b3227bc129167a051427b8d55157e28cc27681631ce61f3c0758b8289ef13dc61447b188720f2c8c887b09707058c0bb87230e4e407c86a818101d205523b2c66f0ec92a7e33781451706445454f876585361d9288ac12b0932058c5cc4dbb85360c9488a8dbaa26b196c752511b8c863a22887d10f0a26444e23d847d2189443e26584c9067648bc19d86e4a20b04d473150eba1d604d487cc1291cc543ce277911ca1d742cc5d550e7894e0f12869c4f1223942ce09a90a896af125c5ab845ca15304ac731508d8afa3c02837c4e7028a465a82bc5b90d7940fe0b18720a077174c364500d8b7a401e34d86bc9fb3129c28c4fd7894a01bc8f74fc58cca450a748c063077d36ee0a38dba93df04b44f74dbb864a3f6261ec79910212e7627290649733051c85491ba901b0e444064b97a0de11725cac6ad0dd52e4e39f87068ebf1d7c7eb4b8f8b360f1a5c5c47d0a252e162e9826a97070c9c1958a9e96ef2ddc5c28b831ea92e16119823f1c092e0e11c8e0c96ef3c8c5bb8f1896fb08cc1208f6696f708ec7bc4b77846a37ea09bc003026d2dbe2ac81d496d7174c1324b5f828242a4390480d80de20325aec6db16b742441674b5989c611725a6c4991697129424f8d4a8a97152c81d45478a8e0b3a12fc55504be07525a4c14502b12d1663c832b186d2cf665784f719712ce632384e322812c9e1bc919c952b360c81f4a598c8e283a52bc32b178129563218a538d2e415c36b4a518cca19a46594a4f8cca4502526c4a50f364354346847102b1278606489e089ef139432584f720ca292e0a08a9493df139427b421f811a087a129c25302bd1ece25a84b31fd10a0e141826a8ebf1ecc3af49ed864e3f624f5cc3b0c8230f24f4c14505360c9c3378765a1e61d94162474d8e9a1d4a4f3d23b187527961ad8e9093c705a4276817a93c337546ce80eb1c61273e224850a914b1274936489589c2497a3fac31f028e1fd41a9463189c22cf43e040e381c62c8a2f4d2a70779178609481588b6f46e427885d1241242221dac5d10c610476826817a81c72c6c08e81a3034a139c071812b093217a41da91b90b6e0b742f08a57139e293c037889524061172451c5e70c4917862788499255617845a686350c8e4334598882b8cca1db60a091448eb343548ad45b7a37213c424c812b0346069427385b722c2278c5258a57139e293c0a2806f203229442e8920a8b6f46e427884990256068c0d284e70b6e1d6452d8a4b149e1a8c0a29065203218d47a78a508eb304ac27381630eb2185c31a90cd24de191c4f28b2e8b6f13c40d18685095227844f586170c6a19d41ae836122ca1b2436588a3114a172c1e043b59636139c1da85b705ba1db452c8a57102b226434b864120dd1db624c8b4d1652190459545b78b6e04ac27388150eda295a40ac12b09ce050483288150c82477a40ac16316963f9c5cc45b78256139c2db882a876b0ed440a82dd165120561da88150256296452d88991f8a1ed48068a4c902b058c80389ec876b2054594812b09ce0ed4415ca59149613dc52443b58256139c0a09181076a2d645ce4815825643e23b6ca5916ba292a2f4c4990256068c0d284e713d2) (ReplayFast.packedGroup 6 0x3a6c22b8fa8a4c31af42599260a1270ac416c4feb89c6424a7d1c3230b6316c425f87209f270c747c7d04126413e2618d81410e823fac8184f83894a1a3262ecc5d0c86190462a4c5d98ba191c6844f6b9f263d9c1788f889eb70dcc228848e9e5702bc058801e9d1b3e3c74682b71f453c7e78f8f2b048208cc7b54f2b9f0608ec7ad4b599e562d62041c053006a020a428c44b09c61c52427c84f10a2007a5c5c1990336132c5c553338cca1a842f59232967312940968b38a66313ec84787b7097216c2289c51308f211f420d932f89a60652996c4e3164d40360f992e08ecb192c3b244e989d240326ddc16b1b75465627591948bc305142f0532b894a46125b3c49516cd4ca601b807ea387136c8e14b7b84662dea993c4a523410e4e25291ee8233113c08c436d86da0e4a830c16320c14c962ab838ca6471a5c8434f3380723cca91cc099044d48b60a79238836312649164033836200ca8ebc49309b6475a887c1a3221d4c86350831d0b61441e2769106a56b17ac90486d8a3bf04bc95a4619883e10741ce91de8a13142422187cd0fda186220bc4d70136105a98fc897097e2e2298ec1710a0a1aa427984d6a63705c40ca52df87964b7a98cc31911654c5e24f849913494c5606f8110a6274c4c4818641122d4c4e323864313552e5e3258b968ecf0dc41ba8766a6230dc41b9852d0a4a129c1de83bf00fa1682987c6411f794c360558838a61712a486e46b58d6a135a965c495094226a2788c5fd0841372646d8dc38bd623a26dad2cb13651e066da8dc90f023c440fb8dc2a6130ca436b818388e2060a983c00b00323d1c05f5305933e099294fc6a90d9937760548ddc93131aa426b4973913e3d1c4c48425086e25ca4c4c989085625c27a3c37106ea04ea793c37506e64a7a6e4cdb51b923c9c0f68f46913f0dc41b9889ea607136c95592a0a603406c800913aa5ff2ddc07152fd815605d297dc12f09ce40f297cc95906f2257297bc99d130e0de44d8504b8cca412a1ecc0cf07b2106a3d8c39109d6128c1bc812b233a2d9c3d587a10f61473e22091ce8fcb12643f2509196c242448d452f3896612fc86f4d7d871a0fe21c7c0410aa60e3a471c8e311ca14da287c227045200146be4253837e06f418140938126094a0d9c1b30a1d4b8e00480be9afb14840e84d7b9afa35ea6c0c093044d35f66c082331af91d060b58720840f081c97947018e021d02368c23525c5170e2a085c285431b4415052f58c5a045c15052f38ad2015c0f252f18b5206d2977c5eb181915b62b681e080b301640ef52ed80ae077a51dcad715ca0ca451d52eb809e157c0ec52e981321802950c49325414b9e84786d8a06716147e1c7bd0e911f9e2b687e68b5f00947e142498b5e092481952e381164b8a972c02b1f854b8e2d5827f0e9a06d2970c04f25c11c1613f870501594b862af827f0ea2076296fc3910856102a96ec4310819262e4c6898b003d4a3601a80f925194b6e2d685da87770eec2a6803b071903c621480f0a5b315242a88692a493126c21582cea46b126c91a4f7789360a8a7b2c14f066e067c0cd4f0b886217ac40e86d508c211b416792490811207640e881f0f4e42dc204845f059d370627090990a1936de7068f23048a3de24cfc229045e024c135483b82060fea126c24d02f91c3e43b8861107625dc4cf80c90e1d36d66db81f903e607f46da4db79b6e07ec0f78dc09b6f3c2c6db4f379eca3cdc1198f769c2b3cdc70a823f1eed175e27985d70d994b5e32e86c8a58b4b5c9628e05047637ea962c23d25894b5e70b8f3904723d9a96ac1ef03e63c8a969c189012e0362966c019001602fa965c9b70afa25ea79acf711e6a09047c949a193424b2c4be843d12e14b2e2218437132526864d9897b085a2682964c92d1282490c43051c38926470a07bc0a901ed4b1e2ac81ce9e83191c7a052c5848a3c6295fc03f03994af607282e8823b047439852b9864a2972956d04d02e91ff60b487fca55740040bd4f41a2ee04bc795c7b50ec20af278fcf1f1e8208dc79552a985e23b3a7b7c0e51edd46b62da82289edf45948d782e89e1707d47854f5f893a15fc8d6850c9ea71384957913a9e67082c0e64f21828a2a7e24f8a9e9e2f3c5c7908f6f04663cca790c23704763c8278bcf5f1ea6090478b4b578c8e2d5a0bec555039d05d60ba84b502f94a9e24e850ca53b1374167529386762d52947c041251b023c05d47b98f721612945d0b716c14a160dd81b9043549be1ad8eeca4db14b429885fea4bf1abc5d047b38f664aa4286523f862e4622163c1b3036e0b1a91ac4df059d48be39a87a70e6613f406483910dee12de25b840aa41712940ac520989761022900c79b21dd3f9684786d49d5f0d842894deb9bd63abc12f8eee9acf13e40a28669094a0e440378fd71ace43223edcfe523fa06743ed84d3073a106a8fec48b029a106c8efc3d9003d476620f841d0916134c0ce51bb845616d42d78626a32f15f47dd4b55a1f22d528c8c54904352d565aa900fa1f2066c0cc814d201d01e603c8077003d097e01f825ea307023c06e5181a47e456a8b7c07d022545262188546a28b067c1998366987705c40cc40e5987603945ce8baca24304ac72b4c3b973a0b8416d9121228a30ea8a3c3f909a23d3a8a2c145259e31d2890d1212267)))) (q (q (q (ReplayFast.packedGroup 6 0x179c920446b830a061c25f846aa81710cc28592f30f8d470e09691c29a7f12ac2cb86931a7e0b8aa04c5650a6d487690e87768307407c84786d90db612fc0c14dfb84d24d541314aff848637ea4ecc9d900de2bfaa03c37506e21002a02c6970d79147628e864ea8071b6c23692b4a80319cc349859905c54a0e22492828f67127c0a0832b0cde1eca9ffc66f1fd14fee0398fc8a753155c1fc40d9802600641b980d908354bce3d0901f0192061c0c291c788de471a7f5c49d1fd5425e84b82a28b634bcc0a0849d0cca16c49d445918b224fea9fec0c3150544ae26f912aa7f7162429b52a588a24a9239bc1410e6d4fe618d8bd4a7ef1494299865ca7eb17441fe46cf8bb21b3a7f5c4db1fd54fce7ff86bca7e31a6c9f7c5bf0d794fb62cd83bca7d30f4420e5241a7d210cc92053eb81924faa30ac5e70c294fae92093e988de103a379c6f30ee1498e1e89262a7cf01bc07a53e58cfe0ce437453e38796491e0649246a7c3041c31553df8736107a884c4f322113bde77b83ff0aca3f4a9eec57d0a1116068be8580a34315fc8d053db814205d29ebc009003604c252ad3d721a62952402c6a310094f5e7e693d717d14f667e380bea7af3f340a0888b17454f560959254a797154c817537984763b129b2ceb703d63afa992d07d24d74f2c1a94fcd94aa434c7e641d98e8607627e6d26b1f9a4dc49b74fe3828241127e6c7c10fa61dfc3e590d50f9241343e3901f09c2058c0a090311f9a060233ec67d1fa63f8c363526ba6ca4c9452a917d24d64dba992d32526cb1a1417353258cfe295435186e5062e454a022c045264949ae9bc9364a4d3110c15152458ab60e3285cc28b17093dde1c88f770f8e1e849224fcd8186018c85c4fa3a4d21df23fbc6650fee1a34259926a8fef19947e644fd808607321d2c141094213f43328fa306463fa43fb87170e4212e43469031074a1cca9e9cdb31d6e07b475f50b9a1720d629e8c2a70a6d4f3e0df81bb05b14f361a9866520fa4f2e3bb904d20fd4de618b831b26f24f2628a847b22014e560b1812916bd4dbe0a08163208945be148916e85f706fc0de82fa9fa33f44399936f272942e613690b8a78f1a8c7a753c58d36139490e4a5594aa4f145f747a98f521ce40c053c582c6447c52a8be6a6d7425486fd0ad230d34fe244847b0b364daa692c06302b9347668e8443085634fa68ecd25086234725cbc4e5172d202e320880a964f137c86f443988722c9a9e1c35522e605ea929d25307f54df69be89fca78312c40bd451d8a3a1fc29dfc4eb015605ea9cac14127294ef618d8dc0a77709ec1aa53b9a2f20d629dbc0a702f54ed61398358a4c31bf42fc84c70992106424486e2a4af16f427680a9088205ec394872d0f3a204c9304d598846495a52aca551ab22eca9d6c49d064619940a08fa325e64ea63e393ad1fd14e6624e93aa9ab34e646ac512589ca44926acd3a9176a29569d48d592752129452a81410eca30626accfb522a2356252ac32314a94ece05a83fca763139485253af86362e829d6c4b50a194ea69d493a3869a4e8a9d5c4df0a194ea61a693a78d0a4e968be82e6a427118c90953a386223bb29d0cedf1b6607dc75b527581920f2c93a817aa73f058c0a084a522994e768be8bc8a73713ac054827b02f645cc1ac427784ee0d629ccc66506461a5c83e539786462ed29cac669063e045a9c9c64717654e4613a8356a39310948e447f5893a1fd29c6c37927194e3e38987b4a71b125c2718458872f1a041cb538b84f6306a9c4c27515bd4e1e33f833f24c94e162a98388868b1a8c1a286e4a70709ec1ac4ffd88523ff29c0c5e724c92d9e32186f78c822eaa1cac4a7072a0efa1d2c3a50ded2c9e271857d164e2d9c805846d0ff243ba2f4c395094e17a483b537f8aa615241de537d84f630929bdc77906ad4de61918bde8dfb17e437e902aa6eb13f49ba537788ca1c529bac3cb019210a499a818108ca1c54398537384663cf27e9c5490b3d08863bc81178f36435486d93271fa6482c81882c5059218b408b82208807306c13b8ade8443088420181b2a6e30c8c610407780ee007a9b7c31f0282034c1a945b1a03e423c2d840d38cd212943ba87790ec61e6c86a82c51fa60adc0ac4077902e077403b80d326db0e74030536b80fa0f129b4c3cb0f421dcc2329036a6cf149c29a8658a6cb2fa49b1c31b17ad4d8629085cf045e099a9afc5cf0ab2099a2d0c5250a5a1682341c52d0a661a0c7ad46b58a6614c41ba86b4a6bb1494296859e9e2314b41b9853106ea3c428a0c49722814d6e02980d8a6b301bc6d9535780864d1202ec1df03c201742b75125892e44929aac55503a54d4e064840aa3470ce48d1535187c21dca9a7c69b0d2e33829a6c67f0dd14d2e23b84d69a47125c2508d22903b207436d53498c8648529a3c42525394d162aa81d4a6871ebc2605341a05a0f1a99fc55903a54cf6610832917ad29563328a54a3cf127426e864723cd4cee64e806f142d17262e48536a42b127428687cb0f36435490a5339872a0f6299bc3791f55479e21b837923ce0b3a5cad2db172a176a297c5210a5d3fae323845c96732ce42388feaa0ef129c83b5335879603240c0921b0815453e13b827315a141e68a783589f6b0c8c83c8fa3a03e423c7d1473782d60c6c39b4fa99f6a) (ReplayFast.packedGroup 6 0x1e9c06485eb22ad1be603586f88fdf50e499647eba45a13549144789863e4452327c4e702560c6c3f7451b965a2ec208cc36b0a8a0df43c187890fd6193c28d862d02321bb2840c673210150fe009801901b9294e320866514a5412682492a6a75313cc9d4543d82564672a1dd2af216150e63d587a11ab150de339921ea86b06946d34fe98282058c1918fe8a06b40d435e543389da4d260949348a5a3139c96851cd8f5e12fc8e653e386b24e9e8bc8154a47b1fe44008803209a08b43bf812902ea4e9c0aa51ab825246ac0ba46e78dce48f2078c0a927c61c2c07853ff89ce04ac0bb478d8952068c28c43818f1a0e029f7c1a317013ff627580a91ff94ec6339922096f313ec273844b02d21a9c3508b78a753176477347998d36112c320879910224ec293ac163015210a493a53a781d60d622d9c5b307b54dee86a937aa7271534349438589a6132c1c280b307f54d0625583c49deb14ec77a531382e21abc1a08300a1f70f2c87d840aa5e7199436d52e58ba63b9a8c7c34122c943962a485da911b04ac03992028a1b22342865045a1322d8281ed3ff19c5344678a8d10a03b06fc0de83049fa329e41bc8a7e8c13114c15843af87da18241d74f399e2a2a12688cd11150d2d9e9898b668137026c06e4f159e2a2b343258abe9e2b190c3238ac09a23190453f4c5d98ba3aaa683c23d1e29317676082391bd1296680e8a5913ed2df662e8d111a0e192c62d4b679352243c32589c6965b2d9c9c98c1694b3190452c4b258646058c34b907d08e24112523c0a91bad277e59280459e722c6c5be8b29095201144ef81a1148e3f4458a8129207a2cb458b4fd189b240aa596c12924b650bc18d8b2d22fa2c624efcf3916fa2ca44ef84a922c240ac2778b1f017a02a418a8e188cc70e4427c84a3089604ac27390e502ae18d438b871d0f6e405c331918f0aea1a4a79ccf3900892df60228b7d1e730d340714b7d96362df479c8b2d1fa22c640b492e5162e448c595911f16454b9687a8777209a1a9c5914fd19e724e9c5964f398cca2c8c09584e725e645025becb1b094a291c821816316323f4458b8b2322fa04ac596832316bd0116879804523d62ca25bdcf3916fa2dec7aa4f399e463ce411b8f18a24b03547b24d838c8245646c19124841b0834175424984921b2219ac3351edd455628183390cfe123c26786e49aaf165c9a0878084ab139c8aa405f84aa3cca02ec05f00b9150e2a1824525c91e7e0d18d5687c713b4054940510221cac3cf83e2a5631e84847903708da1b52947c4ed27dd00de01b81389fff3ffc94e51d382524ac217ec69b05f93e8e7d18354a34f0c741a951758cde0c84992509789be127c7d190f49f17469c98487c69e77127c84b83528b6f174427886cd0d9216dc26893a89dcf1aa418586cc9d8b04b49014a29884a4a748ba87c68dd319cc37449d993b201cc0368a28871b15341c642d59dce0bc4762405f85aa017a797c5d507f90d268e9834880eb01d47328f3b056e3cba03ac0751cfa0ad4744407585720acc7c54033804e00cc03a528da51e4a341df5431829e1bac26a819ca85f0c8c3f7542d83423f6287fc4a321fd50ae19d8f6e82db05b40ca5203a4064cb2a14c12d240606c29f1c7a1203e058c9f152a99de24aa477254279e7a3a2c1598f8c9f2f37341d58f96a3c3003c00a80dc8e030014380411b823605ca6fdc16323c2142a380c0991bf500ce3808032a84b13ac2768d38a84712748f1542183424052a0fc6650cd230faa0ed0012129506e40890b72541506601c81d38a9e074a8f2c6c523c9505e29d81b306fa1e143a25415813208baa07d177025e1ed4a06c72d02e94fae02980811b6f001406e4aff9b6e2bfa94ac41725294f9e231846f07654bce3238b14a4fb12741514eb58f42423c8ab4e1789ca16526dbceb51b6e08fc70b4eb5848a09047064aff9e722bfc6db4eb19d6a393422b8eb08adf15bc93e52738cde0b2292dc1290fdd491e3d0901f248d47fe26e843f0a1545d627c84dd24b543ee87d91748e2b11149f34465869a2952203c465080e1c52375c67f0dd5455e207840d08da47fa289c0d50a26068426384cb0836442e2458194a0831f1c84793210f9619940a28321022d12c621992f30f8e50342584187830e06142378471097a12fc208910b0db91ea61e58429019213ac054816303021ea439887350f1e1c4493946e38d5e1b8a784c0210a720fac77ac3ab06f92c7619090412645011658f90d316562c8c3208fd91e122c7409583791cc6011477a49cf84f6455c4e750c389c214322cac12b0fdd11ae191846a8b1b16542c690c2a34f05ac35091a7054511ae847901f08d54bce3d0901f27d512c628582a30962503a22fd2f30f8e117a95ed2bd05cd144e0d08512a1170c24845524d8cf64932691c49d1a454cb624a932c810703e4041516d8cea45b27a5d2a51e95056e251815aa45f10bc91751fd829247f281cc4972071504e0a2914ca033126480c50e5893243923d8c4270f6148f691e86e8a823018c2ce83c2a817137c9f9530982d6423c80f86a126114ffe3258cd4a6a70c8c2f58182a437051c9ff44b58646306222fc0c90866502c15184b50962117c0c2921b26a5503e23187a8a81b12d428547a981921ea42065241819210cca05850b062e1f1c375901f0f42)) (q (ReplayFast.packedGroup 6 0x17ac72f4ee98ce63ba48218ef50f922d844328e2f027a177c4304ef5a09a1a9c4304eeb825606ac7314ee9919a3bac77a8f090d4e04ac273904d1dd21f241a18fcf22ca26ea784ceeb119a1264353904d0f924eac46a4ef58cc62332775c6731c5e04f42ef88cc9dd350ec4984ed9894a43d48bc8b489daf058c769d0af230d3b3633b8e2e9d771aa475d4ec989322e22763d17d2442054a761c4ef0baa0fe275dc50502e24a9275cc3090d5214cc292865d0d953ab693693869d53443c718c6a307ed38be27f84a91eb5084e10994189c1f3bac756411f833e047a703c6771bdf14140a78f5a9bdb02cc03d81149bd337a411f82391ead37a670782331c0d3796320912c8ee31aa46f246f18de21dc26f3d0df02e9379689386cc8b93173c2e44de3841e4cfa6eac4df28364a6a3ebc16909460de4054812b0fad36c61ae926e9b3b2f0c6ce8c209b5f04a45d54dad8bd63c1a6cec9e91759047e0b886a921c60ccc184819905fe0c0408f9144903f4a2c40f4d9785221664315435786824f221a8c27b06422cb41a84221828a19a41908f9304420d5a33ec6a30cf930f609493e290030e4421685eb241247e23ffc06f0afa111c87787ff1002405c11692aa96c704a49e6451da5a250f42a2851c83ab00140ea4b5f8b7248aa38fc71f23fd2d5e9e98ad0830f10d40c34b2da11e1e842f584352805202618a902281e310a407847f3819209ec3d4846f21f5061e19181868fc7109c2de8697280a17ac95888088f7b1a5c33284270796488c2f587bd24651f662f587d923f11f8661e84e88fb34ccc3ded3771031061e2f58b2d0192061a1f1c5bd08820f8a3dcc32303e918e632286390f711e462f585bd1f7d1e1627384a30f2250f23c1c1a123d504b609691868ebf0d0c9a64757828240623a4c0a91ba91d1e273912e8adf1fcc2b74745825601bc996938f01ed1c7e8009194876b13cc1da47098c564a2431446fd8ec63f6a331c1450bbf1a9c2e0d0ad22b5054e009801d02a63d6a2cac64b025a1d7c0d8455b85a215b227ed259017d092624f85e083c3127c0a29184823f047c124405983c201640ef852d0006403a1fbc019003a05cc952420b825e082a1bfc12d1fd50a560be92c70d91085603687ce8417139c5ab420989c204a438f42038346420a0ffc19f245907d6273859483cb01bc33141db80de3b12082c1630282453207ec16316bd032e250922e80bf118488b404f8dfa17e4264924e808f011c21591b4808f2da42128b628087013c81080cb0e121d1a013c5ad0c3a177a011c027004608f411b93e70462010c7568ee927823b4a021ceb7008637b47fd87d880874a44813855b1dad00c62af85851f864082013c023047a08dc9f382311dda009c75b80311bd2511476c4031841208348138dee804f3bb4011823d046e4f9c118802707560e9c0188043204e073401c8d968087082402340319d56378c6d5835f052a04146d840279dda008c11e823727ce009c0188eab204e37a2018c0271dda008c07e823d0462409c0e6805f039e000c6cb851f03c637940fa8030804f008c9f38043004e076c0f282151b55079610481db846e3aac023c20f1b5d010e011823727ce010c2af81db04124f9c021855f04063a9a021c023046e4f9c023804303b6082407ed3e71d6d011e0f48047004608dc9f3902101fa076e75581ff1d7503f61048eb6808f15043a287bd0e91010e0f48031004608f411b93e70462010c023820b1bc638bc01a810524cd011e1188eab1bd238c401c9440808708c46d58daf1b2e367401f80fc8063157c1d580270a82505c0d985c12065008e0238ec70a820fdc9f38ea90b7208c49bc8031041e08241088dad1be23b0476480230e1a0dfca2140319d9a15041d081cd039e000c00380430072147c291854f1c9e36b4764845700621e0c3a1875703b63b3457781f51d72079415f82cd25ea3b0a1bfc7e11c9e00fc3c2403180620dfa023d3e71d52011c11890c687ef4f9c75483f7041213f23c2c7851de913f61fb93e71d5208c427e820d1d9113f69f38ea9046213f4a1c8dad27ce3aa411887d91d8e0eac72792bf1bce3c243c18743039a001c96381cf1d9a148c22b8c6103b70adc76182af057e0b3475c804d0abe07d40ed43f7a7ce3aa42dc82311be21c3401f81cd04624f9c75485b91be21c3401f8ec116de3b3429f94391b5a1f8c3ad854f0ab63b2476383f71deb009c77a83dd217d1f8e9f38ea90b7237c4386803f287236b47278023248a3b1a011c23127ce3aa42dc8df10e1a00fc7608b6f1d9a14fc01183f787ee1f8ca2154458a9e4a42a21c1e903fe084475c8ec90abe0eac30885848047008c11893e71d5216e46f8870d007e2dbc766853f06fe0eac1088ec8a8734f9c754820f2871510607c9266a87308c401c81cc852b085414a405580aa01fa07ec08f01f94f9e11d8ecea6f308c4963855925224de41048df0a6f3082438647bd8f0a1ef41be85c10b093bae9bc8eeaa78308243ec5247a48e379c1198de2a48f08fc11a8ea89aff35fc1198d789be337c4121823d1d8137c676582351db51c366f48df1046e379a110c0d304411c2e0648163014e09c4079870b0e1a491c82693c0a5574f9c87f40d3828a034a914c1a12105455e9bd815483070c8c0c1511589c205a405392ab0a152cb639c88210e6a) (ReplayFast.packedGroup 6 0x1e6442084a111be22442be8983258225da448c86913561a9c8c5872690d34b04466484189fe0bbc27886a307ee0b9495e47e18d3613e41e587e089434d744be89c10942002c00e89a70266139c095845b0e4a0ea41d58e988f33113446d86b511be22f43cc909f208621b23ccc8bd089a14c429685fb0d6a4d7446387990d6a4d740058013130e15f478081a1108a02040378dd28f3b04ac74f47998bd61e640d08f068f3317ac8cb831d106e09ec7c745419dfa38d42f580c91089119e8da8b80889b22f435a88c708ce224422688410f3a4b2c7a38d590f32427c2a089b0908313fc177879d238213c4718479d8f3a21044c684ef0a2e410c430484182d2193c413911f132a1f5c4344827933221ac3ebc1a121e51e7696584230a82410c77d81a110c1150627585408f3313ac96589a90a830de422d444d82d213e40058019002643ec05d844d0a82265442083cb09d61f5c0549195138e1c8c34d8773010201bc6b24541889a002c00c90fb017615043eb8798889f05a4227479989d60f2c0b484f90f3202a48ca87230e5235c43ce89ab06f23ff23ccc9f70f32210a3ebd0fb09fe0bbc27886a307ee448c3eb4541a1f62312226d0fb12fe11342a0909f1339150687d882f02d246543918729211e1e7499092f71ff9113e03787ce889b002c00c80bb02d20e4427c837106d2004c41389951082272c1e5842309d602a48ca86a10e461e843b99369081611342278d6f1ad617bc2f68081018a150437c8d6492ff16e487d816912fe01146b68d599ab226526b6c3cb084613ac9df80ab244d356684f8c0292ff16e487d81690ba6403c4bf800b003202ec4ca8d6d108125fe807800b003202ec0b48d5909d635b4422884312fe4c826b6c4eb079613e4217919501521c8c6b687729ab3300c4cc932109da25fe83394049123119c45e86b5118e0dc41ba897f02d2356441b8ffb130e0c749908f8f103209c48268891232a3b0c4b84ffb9ab220dc0b484f90016006487d897101760f2c2759195015249d439188591ae23fec4c14d718d3635c43b94ffba2463fea6acc16912ee447c327898323822162233c8c3117a231c46a849b246605a423388e909364d1c3e387a125be030c6ac85e724a6469c98c849b1b81494e423849b2779119e9a387c7211e1a8418e86d708ce28a2928c0c91c9148ce46388d5085648cc46285310a6614b429292459e8e238a919c69b09be48d43e4904d20ea1af42dc837113c602841fe88c49e5f02d4797522fa24626ea904c07f077d46d623d926d214d360e0958d82a34f0d0ca184e1b86e24be470d514986e20dcc25393eca1f70dc40058375003213bc8cd925307f2175405c405589560dc400583730b2e0b8402a83c291ef0384005801d002624d470384ab135604cc04088f7209f04ac6d4502389be142c3e4904d1f7f4254792c12b119923de03789828e43231c298852d0c0e17ac2fd8fb88d6b1ad44638721105223dc4df8dfd1dd34c0448d4dfd885610c44c3889f138923de45686b511ee20a4177800b0a660074158813105ba04a498b8dfd1262269414d82bb1cfa0d6c3258f6f13753a0614d8e809bfb231c35a88f7105244ec9808727085610c486a87af049237f40d88973178a46bc4e14dfd934e227c4bb48f78e423ba44b78ee90d6a2584463882911ee255444f8b610f9241346fe896b1e3749b49284dfda12a2c9e095895c91ef10ac98088f68e431ad477488c70d422c9c4b0849f0e42215c78d89210cde0c9c414914921ee259c4b98dfc9e37258470384ab12aa10ac6fec95d09b605a46fe4b27964e0b744594dfd8256413c9504b27a122408a390c6b511aa0ca40b5849f164e1c8480f87390f8e20844638fbf1f9e0a8c4b989a69bd337a47928f1b046a37f286fcdc31215431e3e592a0a0471ad446a482989c2139c4d2474981921d2235ac8cd118e1ad47749023218e0f74005801d026600648f581a3034a02ec414812b085202a46ef50c79dd21ad481190c710c226340d1930aa18f1ad477490231fd61264254885b27de381c0b489991252504c47f50238952215c703892112ba0514095916112d6170484a41e583ca255235acee9118e408c8b086b4a17f0f2c0b584f909c621448198731246e211235ac8bd20d2002c00e8133003205fc177817302d613fc1b88451218e403c35a90bf09b2227c819883713ee0de40958e96a18f05fc25484ff0ce60b740a950bf87ba149429885db003200740bf82ef02e605ac228900f0d6a13648198843107e27dc2de812b1d4141a60d291ea8f6326c44e287b1130d40ce0a09374a0473ba446391611fd6408c0b5800b003a0064009899902824a1c398898b09da04ac95950238016007400c80131fd61d2c09990a913151d2e4ac81a5107100a634d84ed13c6425435e8029011602b43a592f0a043192c834500f8d421a6c4e64973918e10ac4b9889f13053fee4bb866312491f5e3eb81451ff51f5e49688310fae24a27fdc1690016007400c80130bbe27dc4c59195215a43fa784cfeb10713ba67748f089fd712a47f64fbf8d4217ac36c4f09a0863efc7f589b10d423c248db89a49fd71264353812b0e4e413486a87c916922d847e18fdb937e24e40a78ecc9f871a9c8268777234d3efe436831d10c21a9c7abd04d0eee0d4a784c4a91c0e26c483d892c9deb))) (q (q (ReplayFast.packedGroup 6 0xdd427783fa89c705c43cf421781ba44fa078c6b511be231c177821709c612740b484e101e210c416787c70f92407c847904d0b421c3c3a0876d89c244ba3a0c9b1285646bc964470f89c61384463849d01e210c416787c920ea4134387912b22b21904481470f89c205a489789aa8b431a8490840f181e2236a271c8d501e2138c10b82ef118e002c298801d0a5a16844e187d9134e04cc2fd89c5025619947518a3321bd16866c189a689c7231c10b84e301e214c429685a10bf626c433285eb0eda3c1c0d188608b43168410b84e305de1f644d545a1918e085c27185a1221e21849cf89028b431a6c0b484ed09f226c491187bd10322634277874089c7360c005801d026603c410b86b5118e138c09585a126224d744c1857d085a3a622d0c8c70032004c42185a1221e21ac06d80c91c59168646385310a5a17ec4e685eb1d45138e0b4800b003a04cc07882170d6a0bbc46385310a5a1f642fd84e30e1e129c8cd93ef0b42216a387d35d02563a7c751857d0bd6261a271c2ef0fb2139c1e5842709c61c3c3d847d989e213fc754470f89e213fc17784a726224fbc1fb870f0d2a1a8c85f47998a6214cc296852511c5177605a85dc8e8313b41b88375209a41d40bd8b5f0d79138e27c86a10fb10a3e41e800b002602044bd806f1b3503c607888d5042e231c24e84e30fc23d1c1478f6f235e0c5c3cc87410e66407c86a87c7268e24a491d898c8f3350ac24e885b0f32435c9a3428f9e8e1384147899d084a3ba2147cf47118a1a840b4849d1452361c0cf828e8fc31f845b04827825626aa3f0c7c909c221043f08826908341340b4837102f602841fe85b920ea41340b481790256401c4d548279332202c4c647e189c21f24826913b06e2127448b9075209a13840b4869b13c628a435e83eb1b21138e271882e8f33002c00e8019002650ac8d788612476213a387ce3110d9138e46384e1093a10cc16787c92016138c4728899204626aa271c4e1118e10cc9809115042e1ad444493f7061a40ea147c8e920be211a078c217118e002c00e80f1051e06947ec90f32366434c26c813309c626346c1882689c723341e584f90896138c4c1869b113205a49a144e386e2108c1bc812b1d250a3e3b9800b0026020487d8019017603c410b828f09c6068c42344e38016004c040801d0266138c4fb906d12ed138e1b8812b1cb237641bc80a9106d0a3e42d89711072068c9ac40f1842e13fc17788c702fe05ac14781a50ee643ec27183f709b213c43cc80f102d6447c93a884289c71a5438786a302d6138c3ccc999223e2632271c16b01e2138c819882e8e1f168485f80f193ee25dc03780f08b4320ac4ce428f82fe085c005801d1fb204cc2d0826d05260a3c854870e8b431684005801d02663f64879817f118e0dc400c80130f32036c04089e1107220dc4fb8379025639623ccc5a102fe006400993148b43002c7ec90f302fe006496680bb042e0a2400580190026039404280df022512866e48e36863720fc98889b284e710cc218883e842f0c6c13988bd042e12842d084a10f3226944968773285a411c430479982d2177c88f8145126a46e449845a18f821f243e9904d0efe43d4353892c894312841b883730b42140c33f8799094e3d6c6f783bf027a018c2ef8f8910c11e662d08169134a193c88f922f10c91dce1b8800b06e6004c2539149241116862d0909f137d16861b88373094e0efc031909f0e4a26c210bc31b042e12863e087c9209a1a9c46642178d6a09cc10b931111a9085e18d8273117a0dc41b984a1042e168441e84a70d4e04ac3928727149a018c90745a18ee616844d94773894e168432b864f213e219c4e2867f1bdd195e3318bc48b431a9c8b99382842f128418d8273117a1ad4463800b0a620064292816913ee269c4d2827b086a3e4c4d88217131a13ac0548657278626ac18b8319225224b210bc4a706e2002c1ba8373003213bc1fd83bd077e0fe405c85a1042e09847ba465789da1adc0b483dd015216f43f080bb0bb635ba284c0a91c45136e4df919b18051286466831b0f821f2482686a686371ad418d89b71352113695786a6863709cc8dc86b5118e26a44e384e50d36112c27c837106ea05a435387230e5a1dcc40983cb132a13bc82b83f884e71284226827309b60c6c4be89b3134e264c8f3890a8637128422682731342136c35a935d11860dc42be8fa7118a0de44664273889a136c35a935d118e14c4296850912ee269c2be82730bf621044d84273917a128432b844d09b613cc28489a51a3a269c18d850512ee15f41b883750d464a940b087c109c21f24826817b04e648aa18dc9a505de218418d8f8b1362140c71845098f32230a139c5b90bb209cc28447998cae22f422684a10f3121062f58fba8f332354273816909e6136c463842b26060284a0385b90bb2236c9ee827384e6221226dc6b511bd0ebe21892a10f961e4c3e4878f09b6126c1c883cb06f20ebc7bb465789421ad422688c70f32195c4db89c7135210c46ea890e8caf14cc29284a10d6a113432b935d108236d44dd930f1349210629985250942231c35a844d0f32195c9ae8841130615f45b38fbc9083231c35a844d09421e642188d2309be0b3c3e49075214a1904466479992fa27044d989c3134e10ac9508641278a1f22250c6b5089a) (ReplayFast.packedGroup 6 0x2db202ac06b107a237c463805512f610bc14743cda87e0f0e46f8783075f01ac46a41a98eb21de2063c4ef0342369a035c8df035201ac3f093b111d101ae3f088df00d6031c0d488c5118e109426e83cb07860ebc337881d0cde0f0c21284dd09f217ac24f8145059e151c3e384b90f6e0e441e643af884a0ebc45943c3884a0ebc18b83ed11660c841e143ed884a137461d80c3093e0b3c3e387a11d6a4b7c2f583cd8fb2230a1e1c19f11790ebe1b8800b003a381c25588ad026223344618129239506a603588c501e222ec46f81a9075e211c339926d247e49921d7c8db0a6214b42fd88e9118e17ac46384251f7106a642388c711be01ac44f88c3093623143cf934682a704a444a40c780d6237c0a980c70026006406d882f118e0dc4219889f0352032472288cd06d3231410bc379118506a61b8800b0032216c430885906f202ec92540c7918e20bc219837106e60da406381a90192216c433885710c23c6c13d83af254221b442c87cd0bd612ac1de87ed253106a6009801901b6231c10b882e818f004c00c80db118e20bc21980f10a6214942ed83c3035219cc35780c71c8e0f34433899309ba49021e6c433079a117c258831727010f3642d85bd10d506a629285310bb6004c00c80db118e10cc0d483cd22d2392406488668787149429885db127e253c42a894b019216f472343698026006406d88c7105e10cc078836924a221521b4c0130032036c463882f0866417410b80c910ce1c844364217886639220a9c06b0a66007400c801302a61f840b8836906661e64354830905fe085c1574369917a237c03583c30fc2231c41784330a0e002c29880190a5a138405d813906d217ec1f6850b0f8e12ec4c9892906422cb225dc4330152372471043ed8016006405d8433133a27140548dc31c410da646f83c311d2141c3f0813909c220bc46384330a161f1c8478369116619bc19086da86d301ac3f084e1118e20bc219850b0fa61dfc3e4878f0f8e423c3038507027217bc2f6850911660c84843939109761a74462836910460fb2284c00b003201ac05d88c7105e10cc29c8509125114e646384e1105e10cc28587d30efe0c849c8806b118a237c005801900d602ec1b888c7105e10cc29c85970b3221d499b88768a7302a471243ed8b0614ec29c83ec879b273439089c287874ec43f0432d8b3a01fa0d4c9930e4226720a9c8c7105e137c219850b0f92413480588cd036223fc054812b02e904e60d7908280d7237c09c806b105d04660998740818f0324423406b91be01ac09c80130fc2054c00c8217118e04e4005801d0266004c04080c7124a24b4037904e818f127c219850710520b3c3e590d5093e09245a480c58256240a035c8df02a6127c46384330a0e0dc41b984ab113e381c41482cf0f9643540358bc5078605148c28157282221f2035c49f118e10cc46f85070fc2054c44f84ab1c0e06a441482cf0f9643543e4900b0f8e423c298852d027206bc82e85fb06660d34005801d02660e841ba8451263a05fc1ee80f106e21ecc59685eb1d6a030c06380c523ee04f41968827135623dc74a815725a20924427806b097e0462196c5eb093e0da434b9217109e3c2c336866b104a24b419683cd25a2192437947b393624aec49c41a982a612ac703889f0fc2127c46384330a0e002c00e8829059e04cc3e590d503520f0e255849f06e20dcc095892d028a078443b859d1a4a0f0a0d4c8c7276249b46e48e5e82a71f8409c8507118e002c00e80190026036c41481a90266207c255889f10ca218409587b31ae619cc756815290cb032471d481f893e10cc16787c7203e002c00e81330a0e06a40098081103e05040b19286903f2164430806f103d213e2f5866f0da9207e0958d9e827304e43f0c0f1117504e609c8b610f3f1f24826879e8fb3227c46d479f82c61db446647418bd63c9472f41398e821e7c463800b003a04e4430813302561ecc44f88590856396a3d9c86d118e14c429685fb1dea219a09cc7410f660b7409c47b38a0e06aa09cc7e10f3e231c298852d103e1f643d989351e8e17ec09c47d99362477c48d41398f66002c00e8bc50bd624b409c87d911d9207e3f081630f3e23a47f388b28fc3141c414879f0e82231c27c800b003a0064009886d109e19bc3f0881f10ce227c42c8391093610ac9248d950f8e21060a287b6903f17ac40f92168fc321b4463800b0a620074296886b10c23d1c2fd8867109a04e42f587d9825e3a8a3dec7c512051e7e3a09437062e462442347418e82420c459849f16c21f2c86a85e111591d06298852d0f3e1d0433985ff21791d063cf819f118e14c429685fb0e8225bc3ec89668e830dd4228931d0f7a1d044e187d9886217ac7dc47418f7a1a5c283882916c21f2483a86bd0b720dd4228931d0e820dc41fe47bd86ea114498e850710520dc46fe89cd0e1e142c3e4904d20ea1ec60ba907f0d7a02842dc83fc8f3f4ec41b8819f0a0e20a41ba8451263a1e7c4b7896b0d2e2d843e4904d20ea1af42dc83fd01422c9c0ba479fa7620dc4797819f0a0e20a41ba8451263a1e7c1fe85b916c21f2482690750f62501435e870f20fd1ec6005801d026625cc4d5812b062a3a123cfd3b106ea114498e8741814203ec89f8b610f9241340ba81290e1e245c86888ec8e1f04a448d46b586e2)) (q (ReplayFast.packedGroup 6 0x4d748cb4183801600648cd931112b202ec41a80a91c51032e1e6816112ce1a1427c917d124219a40a380cb106a4c444aa895d094a0e4422590c92475032e94387a912b2466c065895481bb0374062806b00aa1f84474917d117a03c63fa88b281bb03140358055093a231c06e843105461f1c9a988bc81bb1b4c4b387c10f8e37240c140c580d6015406e849d21861f2c86a87c9209a054c062918681bb14c429687e1066a17ec18486a900d603c406e89bf09e2069436588450c6a185c4d840f1936613c40d286cb107e18d430b89a681bb01ac0bf88c70016007400c80130bd623540d280db0266392c75180c9025627da03fc6651fd101ae078807f077e252419689410256002c00e8133108e0dc47318e97034201ac87d91b9078501ae02a807f01e2231c42383bf129203744a88665128204ac27391410c6a002c00e813306e214c4296894b0bf617ac035432d80fe03c4196805481bb0374196c94f2582250206ec50506ea114427886a305ca250426b891d09ce04ac0b0929680ff12ec4238019002601fc84180dd227d01fe4638055108e0cb403f847d0a3101ae7e0806b1f610ebe246922080ff123409e8171079a06840c784c1243e01fc1d790d1258224b203fc00b0026210c49a89cd00fe0c844e187730102359c4c144c1834605c41e6896b220e2572196c8470032004c196834121e247dc06ec1a101b90cb64238171079a141402a86850d061244253832d0982438c7ee896b12ba25bc18b8a52898306840d1883512d624844ae895500de40e2196c34d108e05c41e6832d00a912ee1df88d489731e9440d8800892b19a442044578d0a4af2219c12924290fb60958e74877f015446687c10f92402c8bb88ac865b0cb41d7c9b125822732196c5310a6614b429288e3117a4344459406b88ae3a8a02ac05500d6211a0f2c7670bba1ad2035c8df075e12a427f81e508660efc196806b12dd0cb61df843303ca0ebc46f88c720ba058c24a84b907da3fac44f899d065a261c1c8933520d2211225cd05d20b613c486689b1034a18d430b884487db0efc21988df20ba0ebc1f68495827a051c766893887db10cc46f905d077e0ebc02a88c70016007400c801307da50d406d884501921c3c0998e2c87db27344e283710a621494277899d0bb616f43d48845034a3f6497b8ef2877f237c21984b9092a0efc299801d05ba0d741b082af224d0efe1d784b90016006427783bf0176004c02a80db11be231c1f68749105d0efe1d788df20d21252196c4a906e2002c1b9801323d6069425d83bd065a0efa25dc4bb0e9610bc4b844bb8852108c41b4495875e12e427781e511be231c4ac8495084e108c4b3889f12a912560f283af0972257422584d902c6231c27c84f112d61a5c2778959079613043d7885110321e8c46f84bb12ce227c4aa92f9092a50f225dc5eb206e11b490b44b991be457c1d7443391be0ebc25480f12056250424c816309e2253c44b88f283cb03c40f288ba878724f41bc893e86a31d6439941e58786237c1d781e5069a01544638019002610cc30383510972036c42280c9086a069c71944b98c0e14c429284b9133a1d9c35a91610bb912e621383dd0c0e002c298801d0a4a45844e685db026616f43878e9a88670dc4005801322fa27147f5889f05be26744c38881010a108c03992f71b9d0f0e1e188df075e0794463800b0026236c7f5889f05be2314461808510de108c0398dd087db3fac46243c3918e061c41788c706460ebc46f81e51d9a04f41e1832324fd0f3627f837508a213c44c443c38bd612a41b8837506e61cd439c87a7104219e436c846d0d2e4ad4213842d22c226644c190dd09de20ec1df41e583ca22ca1a8c8df0a6214b433985ff0dc50a3e272902083cb233497d88ac80d719cc763405580d6235402a83c311be03c4463800b003a12a47038133051e0d440f283cd12964ec44e243cd81e2002c00c8feb113e02ec1e693b111750f361b8899d25ee1c3c6ee41e58952381c1a8800b003a04cc1b8801903ca2f144968feb113e04ac05d8929149624920f2c4a91c0e0d440a283cd1296269c8ad8717211e4c8c0f289c2879b051433784f9001600640098feb113e02ec04083cd131a432c4bb43cd828a19bc27c844b0932456c38b908f0f6e4c8c1c8893d03ca260a1a8c83113ee20fc7848145113e406441b428f91be12a47038055078601ac07888c70a6214b430383cd0bf60a3c2f58351106227dc190866f028a47d436d43518bd6002c00e81331d460d44095892c879b19cc9d88e2f1066250409e827b03520d62147c8451fb626c413d870f09324ee45a441e589e23aea03fc351126901561e188df118e14c4296852500aa12a414781e50346443c9f78da70bf613bc2ed807f107221144218791107d01fe0f2800b0032068c6d384ef017603c403f8df5127d079641a88c7051e259c21a84a91c0e2484005801d003204cc0a2895d025607948cd80bb12b202a46f041e5906a12a40f2428f86e2002c00c80131fd6227c05d878d106a25644aa80a9010201bc97c8d9880ff006400980dd09c501561e1806b11be03c4005801d002625244b0883d00aa0c1c483813105c204a443d807f00da368a02ac06b01e2252446f905d137e0ccc1e1883d118e002c29880190a5a227405c80a7079a47dc02a89b30bf6) (ReplayFast.packedGroup 6 0x3e02099c3cd030e04cc07a801d0ce638bc1ca88c3079e23321cac02706e20dd400c8ff1072a063407f935a879f236c1e688e50b7a149429883dd0bb60dc493d43cd803a458400e88db0a5a149446f88cd238a129c461859f0afa0de41b88fac826700748698133030f236c47285bd07ba0f3c00e4133a3d6007207ac02706e60dd4298852d0bfa106200ec8d5004e0dd400e884701ea47c4061849f0282478a07ac8d51186236c221801d108e009c1ba83730836030c0a0832c803b0074079c02706ea0dcc06a841a803b14b429888db01e609cc06180f50bfa235441788c3030e1f4c38987cb21aa1e4c3e4900b0892002c00e80130e2a020403788cd026604ac1598da50c1a056a07ac8db11aa0fb407988c3030e1f2482680d901ea0f3446f40f581b20fb446a942b01ea23921e6d42b11ca41747df88ba84e70dcc0138375083503ce1f688db105e03cc13c80e510dd03d6a1988ac81e7235441788db08920dc41b980f311be12ac13980c310520f343e987131d2203d2139c8d5105e0fb446d802704e63fdc46291ff0f8e1f3480f87ed0842101c47240f387da235446d882f0892009c1b8927d0f8e1f4c3e6901f0e261fb421c842111ca101c06180f3014202a446292630c2a0ff221cc0270a6214b42fe827324c6030c7f088c488430cd4a1591af1176211c92188b2880f009c1ba837308423fdc2f391cf11890fb646d88d5105e22f427089ce879f237c46d802706e60dd420c852d0a4a4b6c46283cf2622167c7d988c2879f23140058019105e02ec22080a91c3d0f3628588d4878722f446d827b105d0efe2348406874b067c949408f811e1c02196c4e11bf50c7e24e87f68637092c28742f989260fb217bc4ed2809031625180c485831264a1e42b389324b4213ec4e1284903661ba80d884e73c44013426f8072378a128cf27004d091e013916c841f0dac1e741e5a35e16020ebc49708710716332933081b303640134187893649a20b7c6b1249905ae108933e81cf36c41a3402b80562e4c2a1402b80560fa407380ac82a73db4798823f1c25051e7bf8f8681e348e4078402f805e48e46d8802f01e306640b78226805f00bc1838db125d206640b78600805f091c12883070496093c1188ebf1b6243e4017816b1d6e0d340f580f11bb2054c72f40f185660ae40f58db121f20d3477280f105563c0c78282bf0c1615840a3416b9ca23aac15982b91da203c476e402f9dbe3c1c1a68eb703d600bc6ec81539cba150c30586ee828f09f43a881d6805f15840f5802f038a1cec39e87430ea6075c13e82bf0c160aac77782c11dc503c63c59083204903765578aab0c822ab2035c33301aa30ea02fc29b064a05ac0a3925b01fa12cc02f405584de1442013c05500d6009c3cc939f11590326298852503c90316217880c804f1f8402a80c5004e032445e888501b70c2434285330a4a174c96b40c98192009c06287e100d601544638f4701b6264427092a70f9241340a988fe81b7058c05584a501b6002c00e813304624c1c4b089a5061204ac6ed40db81e24d1a064c027018a1f8446384f11e8e46e40c18045260e03248d9895912aa02ac2118e1a819301ac0bf87e1018a009c02a88c70032004c06d8183260e01147a3818701ba03246eb40dd89e21a1475c8834804f01ac0bf834d01ba009c08c4187814e4c320c1c4f125c9046627881a72239009e02a806b0fc2031406e83cd02c246e47a3802702320c8c1d281f512ed046660189870eae26c2013c0dd018a471423d84f100d61f848dc8f470d520f340bf800b0032149400990a72202037c17b82f9141a1b340229307004e043c5bb820f0109037602a806b01ba23549d6891b025218c2078d001277d03763f0917d11aa01ac0788054818b1f84354806b00aa231c06280dd02320cd40c189b312ce3f34270883f04e6490422f867f063e2f120c1c7e102320cd406e80c500d601544638a550306258441a849d096203248f185e7028e4e1c49041838fc2046419a80dd00d6031402a853114aa231c296882f086a17fc9c388d508be0c7c459411991b6231c06285310a5a17ec474800b003a046206ec0c50fc20154298852d01ba17ec0c181870fc201ac463800b003a04cc18d896f12ba17ac0958e5e863713c486686351b5a44b44d8418789e21a1475c8966830714c429685fb00d605fc02a88c70032004c0c1846501b620fc06484a0830701ac1a685310a5a17ec283817f00aa231c00580190026295406d8183233602ec0c388450e92136a0c3c187105d060e1a68a550d0a4d742a0857d130e061c41b40dd818a119a065c47b214d03163f0806b00aa231c06e80cb018a45f446a818312660c6c41884350e161fcc02293a912510c6e499868500160074988935d124a04cc2be879d1259060e03590470195031606287e101ba26cc1e68161019601544e2806b03060e944be4183936601ac0bf80550d0a231c00580190026466c988831b132602ec06d80c9148d0316463805500d61f8406280dd019614c429685fb030617ac4df817f0d0a002c00e832d26ba261c216857d026626c40958e988307060c4df817f0d0a0cb4342935d232e261a0c1c32311aa3e941e682f71f3d032e06e80c50fc201ac02a88c70a6214b44b38961019625bc2fd85eb03050cb698881a68307259c342818312aa))))) (q (q (q (ReplayFast.packedGroup 6 0x128225dc6a30d5e13845c1904d2276330c5b087cb21aa09249f28c948967053c16c819d05b61f9a258ccd11a8a32a46dd8aba81db1a8c35780ed17b912863518c1e81db03b43518407183d10d602f8a16880b11441c1c6a317dd03b6076845f0d461abc2648135025244747428361062103b622f84070252114435186af09920e0c0768405094240ac25481350922129c25181a5096210d42178d2e8947196c25944a182521a8c6868d5b086a1284562805f1a9a32d424e82dd1ab910160768405004e0e0c22f840702521b7c22886a3099244746868d5b137210b46958d4d09ce126424e8d5d0b1a0b742558cb50d260a6c44940ed8706101c35180ed183d127624c8169226103b622f812908a21a8c35784c9223a40ac25481350cb611e424884a7096605a409486a309a2443c0d284b1093a106c06180ed1592111c55940ed828206043988733209a43540ba80ed02ad12766a084471a3d0e0e35185f9181a117c203812908a21a8c35784c90706128c2178423093a457c09a865b096246cc259c31116fa3a22258c169146e44c44fb449d84a21aac35184d1099234344dc8a351a7217c414985cd0c5615341fc438384a217d420386e108be114435586ad0d461abc258849d137234ac1c185f10b2210a451a82930c5617242a9855516560c4c8d683c716ee040c1b3449d89621a8c264910f221a457c24e8d3322a2349a1c1c2510d561a8c26884c9137234e41c18d2a89631a8c2648cf3221a3432250d10f033e28d224ec6a309922b14557910d23662acc21789d6880f117c7a9840687070e0c2f84469893e0c646e0445f8d462eca228c6a308a22ecc22f8451173e1abc2288469093a128484b8bac89434114624449d86322e82234c4690992457a234c43908bf11a422f8451176111ae5d68ba110162eaa234c45f0d5e1144351834d0622196c37b8fa088cf06ac776445f88be1abc228846708be0c5c37486af08a21a8c1a6831109aa1324916915f029e0c5c0ce92e9069a06bc08080d501f603fc0708f691ef63e6470c8dcd0116008411a8bad175210ac212843105be2e945d787050fce355a233d3af14b9117e35786a3069a0c447ca86af08a20d0c52e9043174111664f8827b175d0bf609a8e8a838f42540e382fc88a304a409a834d0d461abc222c3111d1510e61a682e688434f5ca134419a43a4e0a20ac5552321101e35186af17b90fb622a860887cb0f449039136879f182c17b43cd826a49e21e1c321184d0e5623f847527964e1401d83c4871308440e9437585ba19721b8c53d03de157c2c24369825631ca196c64b0c862e1a167cb3b0c822cd2151c03508fe11d41de808484b311d49a542179ef2383411e8f54835b06b411f8243046a3c720d6c1ad1bfe08cc70441ad846e09046fb418d8a3e14842fe40f581ea38747d583e91f5d061e280847f082a135a07ac0f51f6e0f9c71340f587ca0fac71140db823206b206cc67b0acd02ee9c589f88103502c151401da48e317200cc38924e24e4a009c0d911aa007429885330a5a1494040801311be227c4618445086e20bc46280192489004e0408013117a007412888e906ea009c1b9841b01b2235429885330a5a149443488e31e8e231421f882f01aa4eb44234081803a094447480d911aa004c45e802706e60dd420c85e70836030c29885330a5a149404088e31e8e231426e80bb11be127433282cf0f8e423c23586d5108e12fc06a882f119a22b409787d48177007429985250a6214b404088e31e8e23141b8889f119a085c7d54081803a09444748697115a3b244664013803a0944474802706e60dd420c85e701b2235404080bb11ca137c00988df093a2d6c8fd4013803a094447480bb11ca1a5c06c88d50102009c1ba83730836004c06a88470832179c061889f118648d43e3908f0daa11c419640bb8102036446a801d1e8e231405d88df113e233446183790256475a05dc0d911aa00747a388c509ba009c1ba83730836004c06a88470102094447487d11df622ec07d80db1c4602ac4424081804e0dd41b9841b00260354423801d0186036446a85310a6614b4292801911c63d1c46284371186227c0a0942311bd0066013837506e6106c06a8847003a094447484190bce030c06c88d50d2e21a446f889f1186126c86191e30f8e11c47f2401381b22354417801d04a223a4013837306ea10642f3800b0a6214cc00c852d0a4a2d843e3908f0026230c44f88df23f6238c7a388c501763f7a009c0d911aa20bc00580130742111403780811ba1036607a8187117a069406c4187803a061c7f588c5004e457c466889f11860de426c926111d20dc47d5843b105e144c423812b285d061e00e88df030e3d1c46288cd167222b206cc1a301b1061e013801d24c223a446f866506e60dd420c85e70a4a239434b91fb1032206c80590750f36233432084e50d7216e43b384970d0e23142ba81330bd2230a099c641271903d6013837306ea007420c85e724c223a429291eb21a6237c47288cd0cca1a5c8fd84970c82139440c881b201641d43cd84590d721a1c2dc85750ece17a41b4401d803a04cc46284ef223a009c00e8133118a0dc41ba84ef07f60dcc20c87671fe603d4280800b08a20064296801301f60364969910f031a135c1e180b90dbe098412c8e2f23363f4c46180811f2e) (q (ReplayFast.packedGroup 6 0x4f3c0ff847d027a0b7432d8104811f017c454805f27ae06f429381bf094203b421a86ab0d46023c325812f0cbe12ec1ad82f0811f06fc0948e811255017e02f84c1011d017e04784a1086a03b40a5805f09da4e7c89d87270f5e06c416e8c14829712840a58135011e1a8c094814d221e0b7478a9134829b023c076843502d2093c608414b811e03b421a814d0d5e1aac15684a101da10d40b4910f257a09440a584b2829b2f0c2ca8c1082971324158408f894205348878bad09420604339814d011e0cec0a580ed086a05a427686ad0d5e135426886950992127c5b084dd0f92413483a876d0f7a05ec9f890a50d7a31a40508b350c6a16e410b84ab0b1a1a4a10bc401205209ac133941506c206620c0c14d0942443c21a80ed030208560b48b610f9241343b68baa830331f46c18c70811f1284887808f01da10d40b484ed18f62d843e4904d06d205e20a6c14d14ba0c5c125414d829a1284076843502d20b745d8911f1755053621a814d25722e7a0a6c4a107063bc20a5c4a106be12841b28eec811f12840478181257a1284047910f01da10d40b48181029605343e287270f5e06c44958f2111a10536250808f06761ba42fc8027074a052c0c0910f01da10d40b484ed05c21f1439387af036227dc10a8af71e422c220a5c4a1011e0cec37485f9004e0604339843508a21aac35686af09aa22a482985f1074a052c072814d09421abc35682890452023c19d86e90c3a17e401386ab03020ab421a840706ca0b520a6c2ad06ce053411480e3042e15442ac8b7a842f038c114869308fa06741178b7702fa085a117d2670006460a0a6c5cf0c55052e33984a1011e0cec37486ab0bf2009c45485f1026a0e943578181055a1a8c26a831305120b842b68361222643140cc802f210205348c1935e811f052c35786ab011e0ab4076843502d204d411781291cfa0a6c3e2872717821ebc0d8422f826a12840a5808f086a08bc5398a7f257204ac741812b06ba39520a5c4a1011e03b421a84c9026a4af40a5805f02d209447908595157a0ac62548eae84a32a44127c64b0fc9017e094805f08be2f020a5c14b045f08bc125c1f5175508be1928b9e829729cc53f92b902562792047c4a101da10d435586a3099219fc19c808f037e149c0dc93d7279e11f409e82dd0cb2041608280751d5e142454f8862820b24344258de51201023e25080ed0d561a8c35784c9020a11f40a582dd056204d432d808f06be40ac117807508d508be082847d094213249f2808f20561abc14482dd073e0d9430f8293091610d40b480ed205a3ccc1de824e811f128419c86ab0d5e04140a893e50bea094435185f1073e078c0a582b1086a1144356822f011e0c4c1b0824b25510bc67478e6f05e239fa047c54f0aaa0544245847d0c0e0d9c10b82310396205c248808f1ef6390c7a68dcd1f3603a48064217845207340718f6b007e085c12182371c1508be25083390d561abc082815127ca17d412886a308fa17c416e8135073e078c0a582b1091603b421a84510d5a08bc30d84db06ce267c1328b7b01c5136e25093e50d5609442f8810508fa0b7435684c90d5e1a8c22880ed086a0ce4245814b02a20ac409a839f0bea078c1178591205605a4189836109b63cac043824e89b7128419c86ab0d5e04140a893e50bea094426486a308fa17c416e8135073e078c1b083130d5a114407684350916052c158822f0b2240ac30d816926c2099c0029415010a042c127c46b169a36cc44b89d8845f196c303822f0f02136c03a831306c208c42e7824f04ce50546d984e30c86192c58644e39dba3af477f8df31c7203ac970424f80ea093c95444db95de28f46f28af0845f12440028035045e4d8418992ff06cd1246042937f0c550e7e07284a0820b12849f285f50bf2139427184f709b60e7c248810501d9136e21a816901da1324886939f09b63072284c141020a1d945a544f789ca03b435784c909ee4434235c46b176113de25093e50bf217d421a80ed073e12449b584cf82562eaa1cfc3390cfe133c28191550ade0e7c16c800f0c05138e2718a5c89cb0b7425044e3894203b421a816914da279c32184ed025212943e287cf229a1c9c238875d0f361a2c15e81fb05b6290210ac1290429137621e8fff09d1136e26d8c1489631c8c12a402989d200a2250c4a10992457c25844db8926225a260c0ed23a610d225dc1350cbe3a22259c29b025204d473e44b1886a12c4076845123a62fa2258c4511745128e408872b2275128635186af01da10d40b48451094204d409484a28943316c88f8c5488bf192c8964435a4be11445ce86af179908b632186bb1022203c116879b025213da203c6ab0d461abc829862b05120c4c1b28ee0880b3a2c1b08e62874b1abc3558181055a0cec37485f10d5a1a8c26a819f074a0a4c0cc911306ce5054840831301624d7a1c1c3611f2907fe19c867f09664f920c0d3e50bf20ce433f84d503fe053c259819d23c2180a076c4070d46101460f84a101da0e0c22f818106ba1ba20c0c1a527ca04a435186af0d2a12ec25284c109b6058c0a091870e2e407c0c080c30dce12c494384351439136e35186af15422a5c6aa8ac089831a8c18b80fd14dd12ee0948ce3159a017c65c44a181da4f942648da725790e0e228838308a2117c07684bb221e) (ReplayFast.packedGroup 6 0x2b74572904b15c1025e2e88b77014208c48609103175a025c9d08a3c812f13840b1811d030902560be809681230a4c00e80910ba60c3436482db04de4cfc058811481230074007808386b601ee16d8294803b003c198829300f60b6c00e407b8526174c18686c905ba14bc982401d95a20b44104400f85260b6c1b3830d001e007431282eb061202540e6401d85260d9c186830905b607548d786c50d8217440be807b1eca073408d80911476070c6bd8d7901060072048c2931bd202446c280828123362c6c482331b19020e1498367061a3f1c05f8035022501ee1498367061a0c240e6829306ce0c3416d817d061207542e8807b23da007203dc293001e01ec04185690c51020e03d8681000e0a4c1b3830d05b605f4007830903aa087424585730b120244041801d042901ee00580090b960a4c1b386c10d86003c16d82dd16a219ec31982cd012201ec2d1862881230a4c1b3830d06120b7416d81d502fa085408d801d01420244570940f15b902460e18dab1d5607c4753401b856a0adc733400f8482089c048829305b60d9c184830d001e033c00d8095012f0bac315401b8bee140436286c30d8217442e583f7003605cc20b848107da052c24193ce8037006c403867b055218ca007d1af05260b6c113824104ba02443f3836706120c34302851f0aca073c92c80950d8a1b0404b821d001e005406f40978906121c0a88417012e037a12ec29306ce0c3429085c7039e0252120c29305b602443f3836706120b748d790f90986053c892821d0c0a14bc874422785260b6c04887e706ce0c3410a421d8a561a04849421595a23b7c75f820903e60bac7804209a6ca3b7a0e6cb19162a3d4c4ef409185260d9c186830905b6434c8d78f65039a024404a811304122cdc59f8b3120be2922104c063163208244ef409585260d9c184830d0429024636286c10ba2172c30d8111022600d481780bf001a024404a80850546096426b8485077908560ea83f2839b409c0e680390215052e36186c1029507566c092390221052e3198b5082370d7c08d836106120c3409a8bab025639440a581d51c99052e11f82411bb2030472e411b86c2046c1af801d04ba052c2678e4f1ca208d46ec411b886a0c9c0b4821506c20c2418680e506b60d7c16e90271ede35ec1f986c1043a362c1fa811b1c9e04ac53f832918f108763608f6f204e0c9c0b4821506c20c24186821d1afe0ca41fa811b14e6089c8908a7e87e7008c1f9842b1db510d610a843506c204d48548a7e886b4af48d7835f06b60c9c0b4836106522ed21f9c0231d9508761b0821d00460fcc12e8edb204e10ae1198eb287e7087410a836106120c3436186c102fa35fc00e8d7b07ea046c63c838f02563ac41198e508237046c1f990c086531a8491b83290e623b543b582f5046a08dc1198dea842b36c41938361085608545d6442ba7de11f4072819702c213c480a8ad3099e2eac5d2807309ce1f3a11cc361003906b60d68238813b02740ca432786120d8409a90a9188d089e193832b14e9075611482270a42075211dc4e1114a44ea11cc23904760914683423b9bf208ec701440f97420c9c5cf415382a63db2205c4e102f5101e2c3905082a73cc40a9824104663e440608f5c871b01041c643fb825212946f340cb81962e021f8c44925463f2a1f4c6a909e61b3a1d2c05f23450e7e56a8ad7064e2b921c2c67300be1b921c1c53f0fb90da626f84e9087a4972146c55f234904ce5e49165179503b622085bd01d9004e45b80131b62067c5aa90f9000a04cc5eb83e917a202cc14690a1176e0e0c5ec8293081637b403c8bcf06d22b5a1c1c19f1b620a340cc80d517a604cc5eb843102662f5c80d87cb21aa067c14690a1176e04cc1d28bd6851b067c1f48bd11b6222dc0098b5501660fec2058bd9051a030c1c28bcf07e22f4c1c8813317ae0e0c26a901b080e1f1c3d0839f081d102e1498114880f04cc5eb83e917a236c445b819f00262d541c28bcf070613845db93fb01ca2b5a146c3fb02662f5c1f48bd11b6222dc0cf801316aa0e145e7838309c202cc7b2810b176e0a349fd8ad687f70fa45e88db1116e067c0098b5509a6132c059803b07f50fc626984cb016603541fd803b02190fa66d8819f07d22f4c06a81990336134c245841a87d32f540998bd7084a0fa45db83f10f5e2e848bb82dd17b50fa65d0813317ae10941f490c687e31f2c099901b17ad0fa686a813304922f5a1d2c24917410e7e2f385eb0dd62f7a099c1330f1a2f6a099c51317a6067c8798bd1079636c45c5942d01862f3c5ea8391073e102c3d1900b21a604cc5ee439f884643cc5e8436980e60da41c1cdb1116e067c0098b55086e110c2158bd117b22f4c059829301aa04421b4c4e11f910d9683f86bc8673068482d43258d32169c35e42f1887e4a8409787c9209a45c216ac4ed215e482a11cc1ad1e523d6411c8e1080cf05d40bc81550042059c0b2806d00ce4022158c7ad1f9d0a6e2328abc85130cd4114425d9be21c32015c245005509462409294849f13b48e8424b825e0954117d0052659085e08781150322037a0ffcd7707d235d20c0c6530c65053627983fe8297155412e875a820b1d3413f40ed897a12fc81a83f0811f05a492b405f894203b421a86a309aa132402f81bf03724f5c047867f0672))) (q (q (ReplayFast.packedGroup 6 0xba003c025000e0c240e6400781ca00940058293000e1b0c17486910c55001e09a8031000e001414982390049001e149800724b2009408d803106c20c24002800b069a181c070930700a6005c041835b05d23dbc00d85cb0b8e1b14360867103021a4c801847508ee3f1c05f8f4b006a05cc02c8781073e3c3c74681531b42024476a4007804a046c0188361061200140058293000e4c1c02982e90d1e44442c7858700ae132426886c1078200246be801680af161c34793071e9e005c0a5801b9e3e006c78b405380ae0ab2003c1ad0d8a1b0404a811502220ba434780532222161c0428009000e0aac0a54095804e09cc28080d507ed015e15586a5002a001c7a780be80630a4c0728094804b033c012803f268a2dbc364402f8526097c3154025852600bc0128f22805f0a4c002802f019e002c07280571e6e00941a6860701c200c46dc80911e1a0a4c2b68628812307f414081b280630a4c79b834d0c0e038408180f906ce18a471e855b1e1a4b5414092ea804b0014149800b005e033c072805716f6172c79b9259006208cc01283a107163d841d38f62804b002c01780cf01ca015c01882330526001479b86070c5202440fc853d01c20dc43ef874325d638fc07c8dc5004a02ba018c293000a002c01780cf01ca015c0188dc7004a3cdc071853d16f6172c92c860701c218a408580af012315b4048411d8006003405f410b87420eb41d5838b1ef902be026855f192500c6005800505263cdc0718b7b0b964964303810301f20d9c314855b01223b0429e8e41015e00c41d083a707163dca071c29303de07ec04892ed1b8d015e1498ad101c6042c7c081ef03f63d2402b8dca82170a4c0fc81f703d6374c02b8f5081c70a4c79f8f2d03fa07cc6df8f1300af015c06fd1bf0c51033e0028293019e2ddc017834d01c603945688eb71e0207e476f40cf81ca0a52017c02f04220a52057cf6304663dd2017c293000a00bc03dcf6926e63dea017c00b05260d340728ad101c6082410393a0800b00bc00280af06c206940cf86c900f60cd40a8407b830a001606785c7045600142e582290612002c03d80e503a20d340718093052600bc0d2800d03be2b7c0858099021e021406f92bc82174b547008f45047e3c3206fc34d0b2e038c31482e1049a15c470a40af819e0a4c03d862723e615c4088407b8526033c2e3809304560264088402f819e00bc03d83090f7d01ee067802f0f7e047c067802f0b8e06f4005829300f6037c057822b01320d7408840af869a0d9c07280e30b8e172c2e88135257a05f40578a7f053a213453d91990ce2406431a911114f1037e049802e80f700bc04980cf005e171c14485d1093e002c149834d247e0d9c07280e302c6050409a817d015e01ec8ad811d0e2e02ac80f8c6f250230ca03dcb4500f502be0948e651ce608fc6ed407b828240fc07e873302523dc486a90db18f230dc577815d03e249ca017c0cf037a0a4c1a6802f030a0c2406f86c9098e18d489686270c5602bc2da91f30a9601ec09a85370c5e08ac2b88005021506160678293235a189a085cb6f15fe038c8818b3481bf0c2494f402f819e0a4c06f86c9061200bc8d68624805f037c364813506c20c24005802f21522a4453f8f21153900be1b08309019e002c1499239005e081c6c0810a81bf0a4c00580de819f06f400582930ba60c343648635019e45140c183351dce089426c8151039e07548378635052621848248185157d075624f830d0ba61b2431a8293225a306482492810e6643542f0862b18ea240c20341cf8d9218d40e78cb3225a2a620e7c6c90c6a073c17c8a90839f1b2431a912d14ae24b42d88caf030b101c31541518016308431a8151157a41bc54941518c6a0544398900b056630420a8c16322fe2f0a06fc62b0d224af2067c29301be0c3417080ce81bf002c95e40cf8ba61b2434886250b6a18049828005267d02be31385650c55011e0238b7f16e610dc5b240919e8608cc7a2407b86e6106c013400f837e1084443400b8016003c1b08293069a01ec07185d3170a099405786c927c2152c313860101be0a9c1ba407b85ba003c03d800b06c246bc09a8091019e2eac0cf8ba714ba02ac0a840cf85b604a473281c3019d0246149908924b21744352854b25ad01ee005800f034a0d84149834d01220d7416e807b21160bec0c280e30ba6099436480df0c56189c11293f7054e152ca04407b85ba003c1ae80910016067c0d28361235e0a4c1a6807b039e038c2e98b8504ca02bc3008626839f3cd42e88185830a34dc6388d4b01560fea0c2c15101562ff20a8c163028204762e093fe8123003c0cf81a514d1005e00b92e280f74cf4534400b801e01ec2e9800b27c202c41c4400b8526003c03d85d3012e0d843648559037209a416d933f0016024206fc3310ee10246149862b0c4e02442b285b506624f443b84097842618aa048c10f25d2189a03dc00f06c201ea00ecf67048608dc702400f801e0d6c00e4083802a001c05f401d8122003c00e829305b6020c2e986c904de4cfc058810a803b007414982dd001e0b2c1988337062e46bc11881d50106383c149823103aa2ddc86985d1012e43048814097975a29745da85b11761024600780910462020c1989239066e0c5c1ad82cb05b60a4c86980c316ee03e404b8e0e819f) (ReplayFast.packedGroup 6 0x5f417182ed059644fc34992d90bc6414409a8083284e039a00bc00b033e004c06a8513002e015c012826d020e0a2c30f820d23b210741dc8317013e4b1400d8b1a804b189c01280d5021e00fc0cf82e3227e00c201fc03f03a500c62f980d5006201840e64025833e0354084810304262bfc135802480af005c10c80170b320a44005819f002603542898057037206f402c8b7b04ca0b9c44d913f0121015e14880d5021e005c2c9827300ae080407c929080af0a4406a810f002e1664005819f00260164030805680b30354039405780ae0a4406a810f002e164c2cd858b0b32002c0cf801304e6144c31385f30a6e1b24229807d22363cac02c8b2b065a0b3a03ec5130a0a104c173814f01b212b424740578522035408780170b32002c0cf801300c2015c039c5f9234e0b9a030c23116f6027c2b8841c80af005c2cc80d50c6a0a44087800b033e144c02c80b100ad016658d8b1500c22e445c6805916c501860308b9b09c210ca030d0b500b30c840e6913f162d015e005819f01aa09cc03b811c80a706fc0dc80748077041410f403598a6315c62893d518a900c614580d504e609ac1329305020606f489f80af01f10096171913f0399006e5688b15208a2da40398c3c802f002c00993e10c4618ac084828b0522179400b92c515a2373479e81fb1f35005e86c83fd01ea2c7c70c8f9d047a3da2005c01301aa144c01285f70016000c004807d00c20a4c145861d0bca078c00b807d1e6600fc0864017802e0434962803b241a0b8c07a908316662dd47a98b52802f00d47078b56801700942fc801301aa09cc289801b002e122c0a7841b09a2134c0cc8253062e0d1c002800b0262149c29a8659037206fc5a68075120a23ac48c90f71225002e06a8013002e122c20d84d104e6006c2698253029e00942fc8199068e0a4c08883d1098e1234241847d002217cc28280310b2e002c349401781aa09cc00d81bd0372004401285f90026144c0ca819b09a604c485d801700620d24029811305161874707800e80630a4c17080850225005e0cd931b002e0a440898111006203941a4403185223d9410c81bd037200c45b584fc806314d40dc8527037e196403a802e802f0044042811305260bb2009c0d5002601641398057002e006c03e828b0062053c03082e280fb044c01a811080c309cc14880790225016600980d500b244fc03e80d500b244fc0098057002e09cc030831501be042c04a8079021e098408e4033875200ca08ecd9705cd042e06f801300c20c5406a8059227e015c00b82730a26042c03c810f01f2098410293e082172b6456a810b16264574587410b828a43444458b1081f3035408780b11e5647f49b640e781c631c4631888d18d5038e1a9877d216e138484d850b18c210dc63440df81aa016489f81e900260b8a057c56d05ae107a04acaf315ea2b9c8688aea80c30164185801300ae005c06a827300c2040c04b801f007e0c2c04b80d5227e0254173859901be086a04bd11b07a2047204ac0d5227e0b8a030c05901aa44fc0098057002e09cc087807905c501660098057002e0354139830f06220a2c2e980590fb647640588601021e00e4133405980260c3c18885d30516015c00b80d5031e0164030825b012e043a030c3470c020c3c18885d3051609cc13381031e560e74168806080b3174c145862680af03542fc91d90682201418840178026035400b8057012a44fc02c807d85220b8a02cc09502e2035489f81bd037206fc289810f00c602bc18a86a9060a220c0d685d101c60c5c031805905c601f407c80e7216a24da07cc98f12f23b144d140e7893e1c6c8f740af837a06e418582670baa02bc071c91f11ea2cf44af40af80b202bc49b8b3d137902be057892f04fa04a4067c49f0a1902be19090d1216a26e204ac1bd03720c3c188828b0ba6099a02bc1b90376035428981070206025410d859905ce44fc0578091137a015c4a240af91ea24ec4af823b12d1025606a851305c644fc18780b5012a23d449d8f5312bd025604181bb012224144de898f128a427c275812902d226d43e78d5700e625e2048c02f1ea622da041c87310fe21e48db887080b323d448288eb22ba246200bc009002603542828017021a044c12b80310906122c20d84c709a20f449ec40178026035400b811105160a44018814f05c500c698d830e802f009400980d50a2600c4245814f0836134c1e88199068e005c02c89b9125e26f4868895e80b301648b782e280b30c5c2f38059062e018c13e80830122126c21b929d16ba1f2c236866f0f260ec41bc892a80b325b44cd8059130902464c0897511f6248c147895281070024008899712ae262c47e828f124d016621b8f3a802f0c2c00b4031814200942f380d50a26065498d819b02c2134c1a383172176014c02c8031127625148a9894c80b325b44e49153137900c6018895f00af427c4da40538012004416f808480631a8420592e70e4500be47a890511e246dc48c401381aa09cc149819f0226044401a801b004a17e4009402581aa107420f84d32215006e06a801f23fa4cbc88d4013a24a067c03585130026241447588f121222462009c01311ce27a4458400b89ae0f6c2fc878b000e039c18182531e5608aa003c0270a024a92002c293000e0c340028b6b0ba61b2413480b102d6)) (q (ReplayFast.packedGroup 6 0x4d402d8a7e813f05a49cd406b982a02fc04f80c917aa427c03540c999a6427c6a7409f9782027c891801a813f02fc03d80c9013e27da064c4eb04f6273c66987371579027e89981ab017e027c5b087c7203e032466a8399157d03268998a5514cd0136334814509da05a434d90f506323b6488b87750eee1de40938123053e1d8c3b4904d20ea1e6c86a82c905ea278c8ac86bd264e0e4c026808b0c7e16a414640c18cd20514252831921ea034c3ba87790ec61e6c86a82c9058a468444793270726013414f85770af219440ec87f08037006c95e407f991e427c65940398342005a00dcc170036304c01b8507169a430c3e4907506d216f417b803917a9006e60a8c172266006c5f38c13011e1a5c332913300fe299c84180b313ee06bc1f187ff17f6466c5f940b3a4523042047d09f17a9006e01c8bd52266006c5f3816909d602cc4fb80a902f641343bb808f27063542059d13317ce30640598c1100f3068403c40b3a086299a00dcbd50036305a058c4a500de44f200dcc1501622fec89980b31a16353c6a98ac3135a26bc00d87d713ed02ce05880b3017e304c4fb88c91196006a05fd13317cd02ce6098bfb1822030406484ef0cfe02fc86e91b108fa299c1a1922d0fd64f3c5aa8bf309a602cc2be8ef681832fec05f91b114ce144c5f9842d180902fe0d08a66816344cc057d04317cd027e8998d031a9606ac14d409b884e3be204bcc19180a17ac60940958cfa4232047c9f7011e304a039c0731821024e7a98c76812304a4267408588f63fb2011c0f10045020e31583f9071a0ffa03ec3dd00f700dc60840778cfe140c35193c72156079403b86e480f348b426a82e4801f003c5d540778baa0a2c05a8f2f029a01dc31584cd07aa085c1db8dbc80ef175479783bb0c5501d60b493b6806f00dc039cf53175501ae7a98c7880c3273c4fb405986160fa202bd0d1182d014e8238bc0806f2f5402b803b00ae00dc018850717f6014c841913f035e040406a813500b22d843e9877f17ce2eac6098c0502524ed42188e8506162c8a02cc5d122462d843e387c90f96423c8268bab182a30640948665149a41fc2ba88a30da9015e01b80310a0e015c0299083227e06bc06180d501c201645b087c70f921e848268bab182e304c60281290f8a10c48e387fa80b3181c9d88be718322d843e9877f0f9643543e49075209a127c2708bab182e232446581290f8a0bdc1ac81750a1a059c121802100b1014e018803700a5016e5b087cb21aa1f24826849f09c204a472b817502b214348c38179065e008409f814310be21740b386f080b3019c38240578cee141c5fd84f30d52014c0a78ebb210644fc19e93cf035e040407d803516c21f4c3bf87cb21aa1f2482684e105be2eac5f388c911962b746098129276a019a029d17d0097127c270804b1586452c63c404b97ce428c533403fa65611c47af403d88623ad201bc03700620b7401dcc1709c22eac9a48c14807345f460c403780622fec01b8bd5066e1aa4184817105fe0a9c18486a909e643342eb8374806f2d843e4904d09c2299c5d5816321d900d62e891090c563d3c1e984068067067c035403197822d843e590d504922eaa017c5eb25b90096053817480374e0c3bc90d50f361ddc83a904d09da1a6c20c86372162278c35e81270246028c2dd801b0c7e3e0c23886670df240c200dc5790aee469437c81432061005e1d790f0802705c42828341244209447f7400f8632370487a846308c21bf43ba400ba5de30b2004c05b08fe135c0c3809a8007181c07080d504e6004c005819f002e006c0f48291004a00dc001800900f2043c00785f90c36024c10d802f04623cac058804b03ba446c3ed834709a2134c1c782ef06061e2c7d08031006600ec73982b91e4500ce71e82b91c5500c67b08f191b8a00cc7b1402f81aa09cc03c82910436043c01a809703ce0b34a13400f85220354087803504e64fa48ec841d0c32131c26883d70162003c29b85e30d9618bca13400f8a4610542a882d1055e01d2004c291037a014c004810316ee098c007400980120a44942810f0c3616649f493670ba602fa001c0d504e6005c00d8291006e002c0cf80130a26000c482802f02064a142ba861b0b32476402c890d062e0c7c48c402f837a2ddc131888680070354139801700360a4401b800b006a067c03c810f00620b9c8ed8599043600bc06a803504e6144c2fc81e70006446c04b87db07a2174c18b8ba301c6320461c90d118fd00c600d829101aa09cc03c810f002e00dc009913f006201da01bc1b904be01e408740318162030403d8b14805f107c1ce81e68037002c0cf801b05c500960988037007a043a00dc0130016005c00d80d5006a067c1398513227e0bb433b803123b2107431491a7059613441eb85490d2218cc09a8537004a00ba018c0130016067c00b801b01aa44fc01a82730a2617e430d8601007200c401f80570206018404180f9012e007a030c057016201ec568405796ee098c568403f8f02040c5bb8263039900c60dc803126a900e60dd81e30ab6000c3ed40358bee4f7a018c17d007203e2012c05300ea17240be401b833e035413985130516187431093e923b210741dc841f09a20f5c23c84890736467c00d82ed0d264b642f19051006a04a44af895312ae49544ad401b862e) (ReplayFast.packedGroup 6 0x1c06c80c9069a128417240df825a42b412a40d9a2fa02b2064ca6d0c9e2f6a056c0070871027631a82f8809f139c8ad802ba0c60b02008c60125d20272003c00701920e1418b813509520d3409581f5005602b405782df05a60b44165902b098a13c41888e69002218d434882b30fca3a1c3da81690ec229d451f81ef057900460278027095219cc281824700224202056c02b069a12a4a008635056641bc3da872d015900ae1c2831703ea04ac24c834d0942493c2f38feb009e12a433984e7244245f4815940105c613c431a81e90566466483787e50f561ed43d7846f053a2a3c5468a97097a12fc0b387a10e5a203c208840916b21afc01581748193032409a834d02fe3baa064c007070a04d41a680c922fa0d0c0d5849905be0b2c0958e531caa0d34250924f0bf2009c3038311061e174c72e8a5d01b2393415a8e610ffa214c32a40d98636409c8168e4f1bb2170c72c40c981920d3400382e301a604ac2cc834d026a3a2c18785d3050a18aa069c12b069a04d422240c9826a19cc1a692211dd5030604a8bc8817f297404a8a6e80531a6c0b483550eea1ddc3b4904d20ea0bd49f88028812b04bc8754007800e0d340958095034e441204ac0af276202545e281450bbe2f62057c343070902569d8812b09320e1418b807f012a4eec3bb904d015b1a9c5db4095893204ac03f89f280e72d248bc9382800f01cc0038085a7620ce40d093a280d317648b3400780e6001c24c812b00d202145b087c90f96413486a86a716922eda042cbc3028a177c5eb40698256126400386d3068202145b087cb21aa2d245e2813305f2139c5b087c920160b042a2812b09321f2c86a8b490fa61dfc3c99075209a0bbc0bf80e10da641fc3b68175251e1af40b28167005a16f405687070e061e1c3b7837d1faa01a40ad8611065e0d52034c36b00d222bc3764085a31e307c24c931f17590136095849909ce2d2402487190b72402c1fe837705810126095849909ce2d2438c904d20ea0d92003c007276201241a19165009a2d843e4904d0d4e2f742738b610f92402c160837720ea413409587b0809b0d0c8b28bd702d2023c3f2404997fa2d843e4904d0d4e2f42003c12b09320d0c8b2834d09ce0f7427a80070092306c5b087c9209a402c35382c119be01341f38174809304ac24c834322ca01245b0843d0f921f4c8eb904d0efe1a9c02682df04ee2bea024c34322ca2f5c353872d102613a460f400787ba0d0c8b28673029e4f3c28181710d5e47dc7ee90bd101204d400380fb01a203fc066841708aa35a40ff801f172a16b4872839503960122039c073012a02142548fed22ca0c5c0fa8a64812b01cc04a409f825e133a04ac095013e12a47f68a64813f025404f812b093229a45b087cb21aa2d2452f409f869a06ac04a812b0932038436984e7057e04d404b8b610f92413480586a70582395404f83110e060cfc3b7832f1cad027e72a817902ea0c540b3802d046202b204bcac5263e2a0204ac14106a240fc18b8384811f2eb43258c1e80e701cc8b0808582560d34040c1ab220901fe38d8b4880e701cc03f8a6f02561264273808120fe45f45358a5f0b7a2d2491886bc81031c9c86a8b4922fa297a03fc0730f124e7470b8317286d01ce03580730e5a204c5378a6109d229aa039c6a714c101ae0b184e7093204ac769404da0fe05d41f580808077139c64583790581005e60a80bf002e0254899809f00d645f45e04017982a01340398341001202fc00b8c11006e1f043e387a1007646f491085e70bf2123460293fd23ed01ce00480bf009a005c8998c19182200dc3e087c70f4201cc5e09083227e030c5d5888b08de47240d780d5180901ce3e590d5094a1784820401780e61abc1a0926122fa1b9400b847b091a12240d08fed23ee27dc5fd80a9018630145e08429012e388c9468bf280e701cc8e089f70306011413880a7094a0d643bb87790ef641343cd871102ea04a404286350d1231e2039cc19182e1cbc5d5404d982a02fc004808f17aa01cc0268c17224647048dc8bc113ee01fc5f9404da4c2301446588c9009a2f040a7834305ca132426a910d0a2e06745f989f727d601bc2178dd0812f13e42528fd7085e0e4438b87a1096e1252042c6a923723d3c6308bfb00de10ec07b407f9fae45e487a404b89da08b200dc2351ce1004e0b4817a8013304c60a8009017e012c00d807f05de027c0098669028a3064190822116c6045c13d881b13ee4bcc289809680271aa4278834122020214009409fa08e299a03fc009017e006c35b80c117a9002660a80bf0036012c03f809f178205c435484f109fe448c914913f13ee09ec00480af0cca1ffc5d58bf3025248f41ac8c3d1f061dd43bb80630aea423c826907720fe484460240af84f6129463c923d232630f4238806300de3e0c694857521cd027e03f8bc1017e45f404acc191f6a299a03fc0bf0096006c057807f13ee0324647809f27062fec3bc919b21aa32643ff847121fd01fe27894210342032403f809519310326891808f811e3062057d13300d72f540578a668097304c025814500c330444458baa8097305405f807b09d630440308c1100f601ac0258bc1227e030c06a805b0bce4e1c04b405b96c21f1c3d08a831809012e8998c1100d606ac025913314aa2a4417786d3067e)))) (q (q (q (ReplayFast.packedGroup 6 0x194c2b5870881cf3484212808f1bbe02ac5b840df98421264095813509ce0d3406f925501ce30fc64f82f1143234fc31a91c30576109414c8cab02424ce400140e7828a48ec02791810e320f9c95640df82561aa41a680df194a3d3c9d4863505661ed4a068b4f0ba2029c50c8d9705c5037e354906f0c6a3d3c601408f8ba60c2c31586910d9100b6003802d011e037c08884e71f9e1f2480582c106ee4134353812b20ea0bdc0ba85b901c70fac050810c81bf001c014802d011e037c7e18cda81bf1a5c27d860709ce112c095849900fe18ec0248bd702d21a9c08e8b78811f042c24c8c2127561f2482686a717bd00b600380df01c6023c09584e7069a307c7e782f90f8e1f24847904d20160b041b58545179244fc84181af01aa2ecc445863d04aa41fc0ba8471028604fc0b3802d11c2303408386d4811f038c34b84e70256126403f8ec9011e4eac3e4904d201641d40ba82c105ee02841bb83eb0b720ff45d340e3985a0d3409584e709324c7c6408c3f275644fc84187c9035e4134805907501f641fc0ba82c10d7a0ddc2dc83eb07fa31ba06fc00701be040c07189151222039a071d0d101bf037c6b08b3d190d037e06f809501c5037e4f78c80805300a48b080de824f04ac992835308e206a206fc0df000e139c6138c1b09263f3c3e387c90f4241348058baf025e040c835919d2162477c0bc8175178a193431e8bd914d612f40b38165005a420c89f80c31836235c46c834d035e03544458c0908de050c20881078dea17b43dd4105825e0ac207bc44101ed037e1a68105035600a435b80070266052c06f8fcf0fa61dfc95b812b026a041c52f812706b1037e5d680df14d104ce61092b714e104160038105000e04cc09a80290d6e04ac0a5814d069a054489f9083035e03547e787d30efe1f24826812b09ce41fc3b68277097a3c2c16f8ada82a33f3c3e4904d0256139c5cf825520fe222c85a89cf097a04f418b89f31e1647dc06a8bbe829b0d345e1913f210606bc06a81010a52301c2f58e7905be100a099c34d026630845e5913f2106030c0d780d51f9e1f2482687c70f422ed460782550862471c4454105829a04140a881079f9e1f2482686a7176e3f3c3e4904d0d4e1f4c3bf8277020d05467e18bd6829b001c09980290d6e052e09581450ff6234c46780e6826704ac0a287fb18410426856810882632ae40268ab4825b3f4453d41279caa0c2c16f914e813709d404d410785be2b5a039c4ef07c900a6014800700e6041c6128007005201cc083812b13fa048e08782df15c5041e08381230d2e3b245d741238d2e04ac7648123021e0b7c56941238d2e3b244f84107984e04ac24c931f13fe09ec04d82df15e901fe273810680e700a4003807300fe358c5e28321247643543bc937d069d039e27d844b028a1264337923b0e2e1edc190876324e6158c83782c50c5a1c64805908f09ce040c073908680ff00a40398007185a01fc13d8bc902270c849bd923a821f01b49d3938280ff285c190807e821300940224073800e01cc5e290d1184d01ce01480730d2e042413d8b1d1d922e7a084d0d113e501ce0148007179601cc4ff41078fca4734159407382561264039409b80da4f8a024c31d17ad00a60878fc302560124083810f0052001c25484e7013650bc550409b99be144c0d092ef19a24374294809b199d00a634b84fb01c2139c225812b0932042431d811302d21a9c18e8b790052047622d8723209a1cb40e3836f0ed2423c3bb8813036e0bd48ea835505ee0c9411b866d07c20e0a089cbd909ce04aca1784a914c2144c0d08bd321ba1f8c5e8410f820e12a40248007021e339c6b1864f159e144c0d08d4721ba300c213852900163be2087c1070952012400384e70896043c670934f02d2193c353849915961c8c396845b0a2606844098d4321ba1af427c93511a75043e0248107000e12a4273849917be193c34d86a708b61cb41bb881327e213a435e85b9021e068486e8c02821f296c9d98ab8820f0124083810f183e04467e787c9209a1a9c5ee410f821e306c8db8bd8821f0384273812b00522f5c7e787c9209a402c83a817505820bdc05083770b7216f4086c3fd17a100a634b84e70d4e0c74391872d0052423c40983cf0db1042e673844d1ac1041e0038049020b30842268bde818333746969073162101260828007185a1ee406080492452041453740df82c6126406f410580920304083810482132a5422e4107964a1a5c914849917122972082c049000e0304035922914e101260248bc9000e01246168bb3020704bc8ba404d828a4062024c0c109ce012402681631fce41843258b9e809b1a5c254907b178a297c28981a121ba2efc3f18bbc8093001c024904717950126254804d034243745e58049078601fa024cc030b7a012207ad0d114e5013654c8acb009216f42df8ab914b602d402640c1800e0302073c69f0a390306073834d018204bc07a8103012a04d473181ab227e0354080852901e23092081cc1f01f31a5c76440c1825e03d48ba80c1025e45d465a828f178503d661080951859039e07387b91769039e52e80e7227e420c06a81010a522ebc09a84cf01e33a74751860f1cf5039e5cf80e3828a01fc9678321190101fe095849900fd0366185903a8193477c53640ad93f609c45944007815a) (ReplayFast.packedGroup 6 0xc7409784e71eae42c2003c019005e001c2738d5f190a0414672407182da000a017c019008e00bc064805180322ec2017c04700523f3c3e49075201641343e3908f0f42124c00c84e7069a1d1c25e84bf210e2f1c841913f035e030c07d8bb1013e03540178051233a302c1bb888b08de47249fa8bfe80273f3c3e4904d0f8e423c3b4849309ce05a4350831d00260bd417990b10dae1b647d1808b0b5608d40da81250cd60a8202ec32314d901462738c2902560b0435e817506ee16e41f583fd17fd00be611802f1815011e00c8c1c805300640038c2a803304ac00c8029069a45840404029803200a4003805d0f721264095802900320d340238feb00a20b7c09a8071150e2adc521888d156643842cb802b034e18d41598b590f6a070c37f804502aa0a2c0fd81f71ced01c67f58499258601fc53d8a3d0c6a22340158a7880a3011c7f58499003201c40288a9680e34b0c07a40478932006404b80472169017624c812b09ce3b5c24c812b069a2b3c04a84ff09523fac8158ab9098a01c416f81351512291404494290c962d642cb81ed03f6017473540719fd6023c03886350055025656380951511023e8378a9880a3014455b4089948a2ae44468ab480e304c454c4047864602fa016c32314d1006e054802c8033006c8b0801901a500ee9e786290e121f9c15382d8805b08bc0ba40198052006c3c18feb0952001c095802d0cee053c89f81350076006488685970056131431a808922320acc3da86ff016e055200cc13505be04ac3c18feb003218d415987b50f5e1bfc396880f0f86011c047807102ea02a4515408f95e622346324047960a20b45174019a27e030c33b814f067a4f3c16f8ecd02e21e0c7f584a902de19d4349858f0a6e1acc0238019093204ac1a6808f00e228ac58080a904ea01b40ba916b01dd01c644681db13b500660958feb0cee12a400c8e9706f22e92023c49902560d34023808f160a3464517827500e230f2023caed0136282201dc677029e0cf49e782df227e3b3409581710f063fac25480470c6a0acc3da86ff0e5a00ec8868597098a05540449119016f018c1e385571b6e40ba01dc12b007645c4516888d13b9011e16f8677093204ac7f584a9069a05bc33a802b0d26163c29b86b30076011c0478a3903b634d2047c4e70c9649dc15d831505320894182404798ce223457a403b9a7a2c1c68d8a3118de01c4a14402d8256006c3c18feb000e00b431a906f05661ed43d7872d101e00ec3e18a1722e2328a01dcca522e22862016c02900361e0c7f58007005600b40148feb0f0600ac24c812b0076011c0478c3125863272047c49924064cec0378697172e2802023cc332586328a01dd0d100a23002016c12b180600b405481750e4e43543d7923b265a327a016ca19009a28b2015c12b0952139c2cb869309124d041de806306ee00ac0aa401b8052001c016801b09ce0d34095804720d63f3c31a87c90f96413480590d521620b0491d8377011e00ec16f80b7052e174c09a8ea101c605d205bc12b09ce3f3c3e4904d216205d40558bd08077323401d85970956444424483bc811f13cc2e8808f1e9d019e1bb8635228d011e09580470182019c05b863505661f943da81690efe1d8437f8c4900920af40aa834f03ee041a05bc0c1026a02dc2e986770932139c88882df01be039c5bc845b07c20f7c1bb8fa881cf331c4468af8816f04ac1a6830f1d15019e09a80c10256139c1a683dd01ce0c3c11880b70c6a0acc3f287b502d21bfc3968943128e019c083c2df15f102de118834d01ce174427983dd029e19dc09586b70c0e139c7a7911109a2135408387270f5e0acc16083770a8a3cbc20081af04b6095c05b8e5d032a393472892250b8a367c3f481f70e7e16ba083cf4f09a205d4050910881cf174409590890d92134431a82b322121ed4050940c81bf332c68b90731605030624c834d01ce174406080df1872324418791390ff9039e24c84e701ce30e46508c9102d22de422d824b07960ddc64d88a1194d039e33180511995037e2e9849909ce03046488b7908b60f241bb813a818313cc095906f028a48ec31a804f0e323d3c1bb904d011f13449ed8400808f33740b486630fca32dc31a867722220b7c060401b805200b435484e7069a04ac24c8135011e41ac7e78e630c6a1f240d78f4f01b2402c8ce837701be19dc89f91110202035406680fb028e3a748dd8de10036011a06fcfcf0f96435491d87c9209a0d3409581351cc606bc83586351a7e037c92a92fd1685037e7e787cb21aa48ec5de408f805a00a409a812b0d520d3406f8677029e0cf489f9083279e06bc08080d501f6009c01a8de1011e2ff405589de81bf00b4003802901be126409580e717fa014461c81070c6a0acc5ac87b503821cb40ba80a1015602a45a38a15061642e2083c4990256139c06c8b47015605d439390d50f5e05548ce932d00c60ddc64d8597095643f48884051893204ac27d84e7089641bc0a2923b0cde0c84026804f0e2e1c6437f847306d615141bd8763211e41341629273058e05e483f862d00a2158c0b381650dba00048d285ed06d9039e3548f4f0c6a41bc5e140df825604d4354834d1842037c33b814f067a44fc84193cf035e040406a80ff01f6009c01a81031806495407341038b2e12ac88883c50c52)) (q (ReplayFast.packedGroup 6 0x12e402c8bf8809b2f1446b88d9009d010e00386650085006600980070cca1b4c04b80890032280c3ff808c8033003400b80130032001c04086350cca022c04b805908b227c43ff805d18d900660038665012e011400c8a0b008743bc3ca93b48033001c33287ff04e2242404f401381164704009808b2372003400b86d3012e281c47c808f03060114138809e8027022404591c1001a005c04b801900ee0de40098a0302560252009d1b909e21aa40c18045017a02ac70e92710025006604591c1001a005c0038665012e0064026804314063114037812b1f0610bc37d4077801a005c04580971412310c037812b030604240aa404d8aea022c8e0800d002e025c2e8862b04da010c0598a028087022c00680170d523d3c31a808080274e14363401180ee0044056808b09e24434006867d0012025c0958ff5026a3a7a008c00700ee022c278809b2842144c009804d0d460b940d090f3019601f49e4851508fa42742d9825903260bbc008800d0cfa00240708ecf1e0238ec2bb857f00863afc8df8137215101f600686570011013604584f1284200340048007009a1a9c2ef872708e248045fb404d800e34c409586a700fa1c9439383ab1499004e04d81a1011613c4a108077001a004c35182e527920d5c33e8007011613c4a1081a121e60034004804d1e0215f47fc404d978a33240268ccc8027026c04b800d069a004c62740778136022c1a691c12372471423d847d00fe0bbc056834500ee003400b8097025a01f203fc09b011647040569261001a005c225808b2372025c0038a7514f229f48be84f9072229cc03f8717247502b604d808b2382025c544409b815a026a059c8ef013d02b6045834d0096448c08c408189ce02cc003404f800e04ac27380ad0112125c3328321022648ec0a280810e2e1bfc0e2804f10361d8c401908725e649cc346869f0c1a15740f983a30c7102de00384970256461a04dc0971769022e045809a816704ac056409b812e2eca045c08b013502be04b8a5c815b41942389140813f001c09584e7092e2c841ac8471027e050c3bb87792282413480590d5231619140ba808702aa0eac107409b801a005a04bc007001a212400b409580de10ec1f78154812702245d04091801a0d349d2408f98820224633408d99060224625405780ae3ce203ec4e700f9022e96080068113427c003408789ce0b02042c7c1000d0036342800c8103051408b407f894a1252024c0491841010e046804280fb126422d40578d0a3442029d39714b9012e00386850871011e17282e6807711641ac40378c86012c09484bf049e0b543fc9212800f00340038c14805f017c172400d800e00bc0068a67006e12d49b7403794ce058c8be93f91fc500be0038053001a001c5334015a31a27c2007c31724b5003600a9161000e003400a800f069a0c44014c13501223a2a007c00f0052305c282802f029e0cf489f82df026a00dc04389d91b5e36a201bc2df1d9a19dc254910d0b2e131434983970c6a00ec3e1826d20f100be8688bc0805327dc00780291aa200bc02b8cb0805f31dc0948122805327dc007802904f62c745e08bab05be04a40878adc805343445e28c7302520b7c04d8b0a802b00340038029005e00544fb8037008e47fa00ac01513f2334c6388bc1063a04a416f8b09271201b48ab407b825200c2017c029001a001c017834d035e420c5e0402f864201ec4fb4029801a001c017807d13ee01fc0148d4f19b205a438f407f93ee459418b807b982201ec01b407d805e00341a681af274501ee84c91fe805f003403d807d069a06bc841802e80fb4ec41a68139196d01ee03d82bf005f4ec4017407ba7623082032c0a901da495a007d3b1183100363c18007001e0032001c3d9000500c69358030808f1f4c3bf804680c304a48b1400f98222d843e9877f001e011e1a9831d17a900c683e835308e211848bd4015a19e334a007c01500fa2fec0078bc1227e030c06a8030801f003c00ac321216a0052018cb610f8e1e845d58c05111611bc8e4401598e204a48ba400f816632b2006c00d000e021460c400d801a001c60c400d800e00348b28343231e2f04608800f17a900360238505000e0d3401893b1015e017c1c293a3249e467c0c585f50622363c27a8bc109ae16cc006801503ce0aac7a68f8d0586018202dcb610f9643545e28249175d00c6023827d000e2fec018806516c21f2483a805b0126335a032cd4918e2353466984a309d1016e5ea84e9182500c65fd8673217a179c6088031227e030c06a805a806300c46084047818e0f74023405180a20b945cf405188d22e82023c00700f500be5b087cb21aa2f2c1248bb4805300dc6a740198ba216dc7f68479233613bc1da83d11fe644dc03983870106095c9334007803200a40038065024d001e028807f008e0384003801911ba00bc6118183237202b45fa806f187901fe00c8051185203e40144065863a2f6a02ec43b0e89011e023801913f5011e095802909ce50bc00c812b0052001c02391c10052006402e8126808f04d41a68047034239540098310808f2a1407c8acc805f126409784e704f64e0c61e91930eee01bc032813f209a402c0ba82b3058219341074013a4520b9a003c02f0032001c009807f17b5004e02380071f9e1f1c8478019005e31348d4801280ff) (ReplayFast.packedGroup 6 0x1c6898037144e48a455891511a1500de00380a7281e342a013c00d003208c401b83148023067c841400d93be016400680270022018403d806300fa05fc16e807680fb0c345d9407b80c62ec44158ba080ef103c1a58f9480c70c1c021406180c2058c7f382dd173d01860b184ed009a05e439688130f861adc28d4011801a0164013812900aa00b4899912d22a20044030805305ba010c1838c9480c3010c18683072079009e5da800d00b205040b18027226500b6016913280b3003400c800717460164030916100610186003805d805a2f9a02cc0071746001c00b915117d900460b1801080ab058c02a90850e4641fa02ac32b243501160038be480234c24258400d802200340228bad0022003402989de808b0114186804280a70c3400a400d803e004400c800d02520bf40038b1b0616458400b91c109ce04a40038053149e46e46608a23089e33c2029c007198a1274689404f97d617ac5f24037a2c20b9a013c5c104a900460088027006e2eb2026c12b226500de01b8011004e29a44ef804d00a60b74027405386660c1c0298367050e27e2029c19f13f1013616e804d009f36745eb404d82520b8418380e11d1604dc9948dcd00da2b7a01bc011004e307c01b8c1c804f01343c6804f00a2274c0d2802680a33fac53d805121c20d84021c0432265014653c9133003704ac00d404f809a1e34027805120d2275a028c1291fd6014487083610029014655b8ab3003644ca027c04d0f1a013c34b8ec92265013e52d9133002a3b24183869b15450136015804d150a2a1c54484ed102a44ca026c129005604d432d80571d49012ea0f91428057068c013d0b3226500460138019001a007c003801100561e0c512402b800e004468484990252012c64b8feb19ea02a400d817519e61c9c39487af0e220acc31a82df00562bf4687827900da03da025c129000e178438c904d02ea02a47f58cf48023004434b8ec90093001c5f3403ba1aa1782018c00717dd00b624c931e804f007c013800718be345401b8d12804f001c5f6872f17dd00860038bea803f001c5d1401d800e2fb200cc00717d100561e691328023001c5f8400d94c6001e003800d0282007c04287cb21aa40c43e9877f06b2058c27087c9209a05ec075834d002205fc0d58a550029003600f8019015e003402f809100a1003602f8011001a0d344459045009e04f418b8161032e06bc21c917d0dd6179c02e4019803e008400c9045004e014a00cc019012601ca00cc34d00320c3c04287d30efe1f2482687c7211e1f2c00384e1111641140948f53009e0d6409e8471062e033c526907f02ea058413681fd00e6067407586d5014248e430686d116322ddc73693570039008600f802114ba009e008834d035602143e9877f0f924134270802c8043001c04287d30efe0064010802700220d3484181af162a4ed402a87cb0f362b4c5d78bb50cca3e0c04287c9201613840068017099e021c067837707562e3c5d2402780b22e7a00fc011000e00340134019803e003400c92b7002d0066018801914b900c600f80850fa61dfc3e4904d09c200441a6801903564634016c12906b2033c0ba826d00c603ac050811513a1007e0088bad003e00640258007094a0044026939522fa4d8a00fc01f0042007c00c805320890086003800d1732005a00fc0110032007c00384a5175a04a407e8031158d007e9b8802d158d0066025808b003e053c006834d004202143e4904d00921d7c1a185e70076006402e80170d4e2e8202ec0850f8e1e844458f53009e11bc0b084bd033a030c06a841117a500ee0258011003e0d340248021010a1f4c3bf81af245a058401d804f810a1f2482684e121d9012601080850fa61dfc3e5879b0f9241343e3908f000e007c02480730cca02247c18bd9174204a41ac907f0c1a47e2024c08b001a0c2c00b8043826a04ac7454021800e0044025801f001a008402186d30cca012489f908301aa04042948017026a04ac51980f118f5010e04580430095009e00b80810c8e2eb200cc14f068619fc9e786a3061605c489f908305fe4c4c06a80cd01fe034408082ed054a089401380190bfd008600f804b002200341a681af0176420c0248359245a1ddc0b0904d0e8e005a00fc08b0096448c303814f04620044006834d003e0174039806101c2001c04287cb0f3619947c180890fa61dfc3e4904d09c20d645d088b51172222c094813f0286033c0ba817903fa00840b3804e80c300441a681af011202143e4904d09c2411418b819700c22e82039cbdf1ea62ed202ec34d001a0044025808b003e448c024c01100923084008808900f6312200fc30b0d520cf40b8913f21060bec17f8301035e0a9c1528223051603cc07d80d1170a007c0e482ec80b302143e590d5000e12948ae85e11769013e3aa827e809b004453440438022448c610403d8bd600f200cc01f0392404c2b2821a80230034008801709ce058c09590af016d004e0c68072802300440578019011613c4044801328422f3c04584f10026508400c800d002e025c91488c1117e013c5dd4013801a005c009809708b227c4453809e803300642898007001a005c0448043009a15f48c584b917a50136021808900262f62021c00d002e001c04086350256006428980130116025c914804d0afa075c021918b008a))) (q (q (ReplayFast.packedGroup 6 0x222a001cb610f96435424f85e11ea6000c5db40058016000c002819f21c604f4004d2cf226500160208bb480072d843e4904d033e001400890a102c2000c7a987c517b9000e0cf90a102c23d94061833705ba004400180050c0e0024643800d189d00265b087c7211e1e843e4802b09c22e845d888ab114e2ecc350800923f6003c2d283bf0bde472400940038042122c0a480028043035484e8070801700845b087cb21aa127c00580071746009e2f08bb88043002c010800b00762d843e387a1000e00e489f80c301aa14a401380450862294401e840d1b2633dc1e4931c8073002c01c403b96c21f2480580070076316468781b11a0900ee5b087c920ea13840038039227e420c08080d50a52009c7c28fb90c2610c4680940519fd00e60038ba300633d4c5e6400b801600c408f807316c21f2c86a849f00823d4c2f08bb68063067c8418f65224a030c018803397b23d4c5d7403180e62d843e3803d00572f4c7a98ba88017067c00581710666004401990e3033204f402d849f01862d8401887c70f9600ec01c400b801600aa020cb9f21222e82005c19f224a4284294816116c23c1c3e4904d00162ebc5b087c9209a3d4c3e28cde801714a400587c5176a36b45d4403981862ed401e8ba880632d843e38bc5111630fc01e8c34805700ac5b087cb21aa127c2f08ba12122321c006c00d226500ae5b087c9209a13845cf913b176d004e82a80130013137c00440278c0e013a011c89f0205007604e9132803747748d440138c6e0e0a007c23100450036249812b283a4eaa004d3f32731000600080270086009c0098001801a45840068027001e0004004801b00c61294173812b22fa44a418b801d0c8e001c82c87fd00c1007600381f514ed006e03c82e6800300340078027000200740d393c900120c5c0fa801a803b011c013400d804e0c448be800d007200740358048803b001c0208a8b009629da006c00f0002003401880590041006e03b8007154e069c015801b01ba01942538514801f003c899801d00a2009c887806b14d901460078043004d0076013800f00be468c22b400f800e009c02884eb00ae007400b807b18aa003c1c2401d80ae00740138063095240ac278831122fa500431a8007225a29dc02089ef1515018e003806b1559015e013805f05ca0b9c01393b122c20c4200ec685002e01ac0008027000e01443428047026a04ac9308aa900ae46e400e806480af1a14013831122fa4af2023c05f008d0146000800c809727bc03d404386b60e1201bd011270a18aa015c2b3225a04ac3da802b2819007621183790fde3a4c2f39011270a188a006c00717c500060008fed095243cc0d2801d006e00047f684a921e606840d28007002e012c006830f0bb202d402180690c6a44b43f2816915350036283917d0019012e273800700d629dc5458647028a486201bc0011fda12a487981a1034a00dc00b800716fa44b45564037800243cc0d283111fda12a401b92c1002d00de00b93a5006d01060038aae806f001c02b8d14800313bc8af80008027017c8d192bc800300041b090f2800313bc8cd84ff00fa0104000803707a23fb488e80db08ea11e423d8ff30322062488091e5002500060038001002e466c095807f000e00040d3801700fa0104277919b0096009c33e93c9062e07d48468aa48097001c025806319dd0006028800717da001c020807d004e448c033800117ca111c00380b10f2e1bfc7eb8bb88003001c67d8bc509f210bc1c880630cd20002033c00723362f82000c00712ca258c03784a507ba019c65f816918b204a48d581550f9e028c05287170e3a12bc3db9017027e050c1d983b1000215ec1c04067800e4ea458d8c59014e46aa031c06f000e04ac9028c58808301f4277919b1fda1744879847901b6018c1e883b5226e3fcc041804101ae095c05c4063a1e601f406d8fed08f613bc8cd8007002e018c2e8812b00ce1ed4396874702ea05a40508cbb197a0ff41bb8a1b072201bc217878480cf174404380670565018e00b85d11dce48843548b1b026a459c31a812b05661ed437f872d02ea029c0318a23144e281433281551e82082c1d682451d3501fe5118cf119fa0314556407d804e43cc7f681a708f6488418840278a0e009a03dc007155501de00389d480cb001c5524063800e287a030c1631535013e0278bf080b313b4032805080af3f145f7405580aa10dc2128cea80ab33b42118cf880a3001c4fa404b800e2882021c4c90e9d00de33084791fd900ae00389d501522a9a013c027001a010a013c027001a001c09a8e8b02563152013c9ed001b0034013802b0236007a015c00d004e2eb41188315062600ac10182dd226604ac2738499026a196c752805702c605040bc8e630e461c9c0d28363203e435452c8e7b23d203a40ab402b84620c54899812b09ce126409a802b00b20a7473181a506c6014473d816302f21c8c393901f21aa47a40ab80e9006e2842015d133025604d432d804b1d4a27ac015805500ad01660d18e628097321c0258c8480a301444e94037940241c450740278252009c1b09104804f0034013801904620c548b0803704620c3c02c92290252001c00b8499149e2ab40b19187215a1d1a02cc231062a04a40038017149e288c05381750e4e43540aa806f237233c201bc231061e) (ReplayFast.packedGroup 4 0xc0404c8017003a0362007c003001600144f8800f00230c342e9801d0d91003e5b0801303990016008913f01860014072800e802f0b740af822b0a5e1b22007cbaf001e2b4a008c00500160b7400880730066005c0e6804d061a2d843e4904d0f8e423c24f84e117422ec40b486a10b4205dc3ea91f9005602845d385e709e6176493183d1080240a4141401796c2004e3e4904d09c201d45d04011800a0b742708b610f9643540198bb1007e2b4a007c06d04f20fc2005c00f00162d843e590d5176604a44168b610f96435424f85e117920b6c571400f8016000c4fe400b805a002c0078b610f92402c5d888992265003e0168b610f96435416e82e1173e0784569400b80060014a1989fb000a2d843e590d5093e178400182dd13e500164f88003801600141738005001e002c0018007093e2d847a987cb21aa17849d88c88801f007c005c00500060cec1c292bc800b00bc001c00b0006001c002849f16c200363e590d5004d002e001800b0a0e001c5b087c9201600340b8913f067a420c07980d501fe040407d801f0252003c354901d0022004c689837f1a15004e00b800720962fb2008c6a9000e19dc01a8135004600dc74e8da91d2e01541d48ce8801f001c02e8bee801b000c0038031000b007c001c00b033e001400190e3027a)) (q (ReplayFast.packedGroup 3 0xcec1c292bd074a0016002800f00160c2400a4005800a05140044005800a2e7a007c0050016127c0018b610f921f2c82690d5001e04a47a985e1142600940298b40801f0014005849f0006138400b801301ca2d843e590d50f92413424f84e1003601d4008800e80372ba40f08c2e8027001400180e509c2127c00b8b610f964354009801b008230fa00dc49f0036078457a40179422280400d8a028027280c6258ae9250630ba007cb2f1662006c59f400585b6001416e800f22662d843e590d5025220b43e4900b06fe2b82007c00505ba000c8998b610f92402c1bf89fa800b0cdc0058005001e05c418486a9227e) (ReplayFast.packedGroup 2 0xb000e000c0028000800f001400c400188ce00140008009000d002e0008028800f001c002800b000200648c68a628017001c0028ba28013000c00c4005a26604d409584048007001c002800916c2000c24f800c8007141c0018005035e420c00480070061002600f8005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27716 : (runProg 6 (evenMask 217) (s27716,get4 s27716 0) p27716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h64 h76 h78 h87 h90 h92 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27716 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R Z4826 u90 90),Z1019,Z1019⟩,⟨Z1994,(R (R Z5564 u23 23) u87 87),Z1994,Z1994⟩,⟨(R Z2837 u87 87),(R Z6950 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z189 u76 76),Z4312,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1226 u23 23),(R Z5242 u90 90),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2233 107),(R Z5646 u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R (R Z7247 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z387,(R (R Z4446 u90 90) u106 106),Z387,Z387⟩,⟨Z1516,Z5388,Z1516,Z1516⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5773,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3357,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),Z4614,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5491,Z1756,Z1756⟩,⟨Z2648,(R Z6248 u16 16),Z2648,Z2648⟩,⟨Z3620,(R (R Z7681 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1065 u23 23),Z4864,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2048,(R (R Z5580 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2879,(R Z7024 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨Z1278,Z5266,Z1278,Z1278⟩,⟨(R u43 Z2250 43),Z5682,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),(R (R Z7289 u64 64) u128 128),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z455,Z4476,Z455,Z455⟩,⟨Z1579,(R (R Z5424 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2507 113),Z5801,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3439,Z7423,Z3439,Z3439⟩⟩,⟨⟨Z812,Z4656,Z812,Z812⟩,⟨Z1837,(R (R (R Z5510 u23 23) u87 87) u90 90),Z1837,Z1837⟩,⟨Z2676,Z6749,Z2676,Z2676⟩,⟨Z3680,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,(R Z5202 u106 106),Z1108,Z1108⟩,⟨Z2065,(R Z5599 u90 90),Z2065,Z2065⟩,⟨Z2958,(R Z7109 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4387 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1371,(R Z5301 u106 106),Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z5714,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3193,(R Z7320 u16 16),Z3193,Z3193⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4532 u106 106),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1614,Z5443,Z1614,Z1614⟩,⟨(R u49 Z2528 49),Z5848,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7484,Z3495,Z3495⟩⟩,⟨⟨Z883,Z4712,Z883,Z883⟩,⟨(R Z1886 u104 104),(R (R (R Z5526 u23 23) u87 87) u106 106),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨Z2750,Z6794,Z2750,Z2750⟩,⟨Z3737,(R (R Z7852 u64 64) u128 128),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z139,(R Z4232 u106 106),Z139,Z139⟩,⟨Z1141,(R (R Z5224 u23 23) u87 87),Z1141,Z1141⟩,⟨(R u43 Z2213 43),(R (R Z5619 u90 90) u106 106),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z7186 u16 16),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨Z353,(R (R Z4413 u23 23) u87 87),Z353,Z353⟩,⟨(R u92 Z1457 92),(R (R Z5337 u23 23) u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5749,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3252,(R (R Z7344 u16 16) u30 30),Z3252,Z3252⟩⟩,⟨⟨Z618,Z4572,Z618,Z618⟩,⟨(R u92 Z1663 92),Z5463,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u49 Z2588 49),Z5868,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3570,(R Z7598 u30 30),Z3570,Z3570⟩⟩,⟨⟨(R Z984 u87 87),(R Z4800 u90 90),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1949,(R (R Z5542 u23 23) u87 87),Z1949,Z1949⟩,⟨Z2784,(R (R Z6916 u64 64) u128 128),Z2784,Z2784⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1026 92),(R Z4830 u90 90),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2017,(R (R Z5568 u23 23) u87 87),Z2017,Z2017⟩,⟨Z2841,Z6967,Z2841,Z2841⟩⟩,⟨⟨(R Z193 u76 76),(R Z4320 u90 90),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1242,(R Z5246 u90 90),Z1242,Z1242⟩,⟨(R u107 Z2238 107),Z5653,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7263 u30 30),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z396,(R Z4453 u90 90),Z396,Z396⟩,⟨Z1549,(R Z5403 u106 106),Z1549,Z1549⟩,⟨(R Z2456 u64 64),(R Z5777 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3388,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z752,Z4624,Z752,Z752⟩,⟨(R Z1778 u106 106),(R Z5498 u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩,⟨Z3637,(R Z7701 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3984,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1090 u87 87),(R Z4870 u106 106),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2053,(R (R Z5584 u23 23) u87 87),Z2053,Z2053⟩,⟨(R (R Z2891 u104 104) u128 128),(R (R Z7035 u64 64) u128 128),(R (R Z2891 u104 104) u128 128),(R (R Z2891 u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z262 14),(R (R (R Z4370 u23 23) u87 87) u90 90),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1296,Z5270,Z1296,Z1296⟩,⟨(R u107 Z2274 107),Z5691,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3141 109),(R Z7294 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4484,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1588,(R (R Z5428 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u113 Z2511 113),(R Z5806 u106 106),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,Z7430,Z3455,Z3455⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4684 u106 106),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1850,(R (R (R Z5514 u23 23) u87 87) u90 90),Z1850,Z1850⟩,⟨(R u49 Z2688 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3688,(R Z7819 u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z87,(R Z4201 u90 90),Z87,Z87⟩,⟨Z1125,(R Z5209 u90 90),Z1125,Z1125⟩,⟨Z2069,(R Z5603 u90 90),Z2069,Z2069⟩,⟨Z2963,(R (R (R Z7162 u64 64) u104 104) u128 128),Z2963,Z2963⟩⟩,⟨⟨Z309,(R (R (R Z4397 u23 23) u87 87) u106 106),Z309,Z309⟩,⟨(R Z1385 u28 28),Z5308,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2316 109),Z5721,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3206 u128 128),(R Z7327 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4536,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1623 u87 87),Z5450,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2549 113),(R Z5853 u106 106),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R (R Z7511 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨Z921,Z4726,Z921,Z921⟩,⟨Z1890,(R (R Z5530 u23 23) u87 87),Z1890,Z1890⟩,⟨Z2764,Z6824,Z2764,Z2764⟩,Z3759⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4244,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1145,(R (R Z5230 u23 23) u87 87),Z1145,Z1145⟩,⟨(R u43 Z2219 43),(R (R Z5626 u90 90) u106 106),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u43 Z3009 43),(R Z7206 u30 30),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z359,(R (R Z4420 u23 23) u87 87),Z359,Z359⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R Z5341 u90 90),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u45 Z2337 45),Z5753,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3262 u128 128),(R (R Z7363 u16 16) u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4578,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1678,Z5476,Z1678,Z1678⟩,⟨(R u113 Z2605 113),Z6034,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z989,Z4809,Z989,Z989⟩,⟨Z1959,(R (R Z5546 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2789,(R Z6920 u16 16),Z2789,Z2789⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1030 92),(R Z4837 u90 90),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2022,(R (R (R Z5572 u23 23) u87 87) u106 106),Z2022,Z2022⟩,⟨Z2853,Z6978,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z225 65),Z4336,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1246,(R Z5252 u106 106),Z1246,Z1246⟩,⟨Z2242,Z5658,Z2242,Z2242⟩,⟨(R u92 Z3093 92),(R (R Z7271 u64 64) u128 128),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4461 u90 90),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5411,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5786,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3395,Z7406,Z3395,Z3395⟩⟩,⟨⟨Z758,Z4632,Z758,Z758⟩,⟨(R u43 Z1789 43),Z5502,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2666,(R (R Z6649 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3653,Z7708,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z4882,Z1095,Z1095⟩,⟨Z2057,(R Z5589 u90 90),Z2057,Z2057⟩,⟨(R u113 Z2937 113),(R Z7056 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z285,(R (R Z4374 u23 23) u87 87),Z285,Z285⟩,⟨(R Z1305 u90 90),Z5276,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 Z2299 45),(R Z5696 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3150 109),(R Z7300 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4496,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1599,(R Z5432 u90 90),Z1599,Z1599⟩,⟨(R u113 Z2516 113),Z5813,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7436,Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4692 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1859,(R (R (R Z5518 u23 23) u87 87) u90 90),Z1859,Z1859⟩,⟨(R u113 Z2718 113),(R (R Z6773 u16 16) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3712,(R (R Z7831 u64 64) u128 128),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4208,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1130,Z5214,Z1130,Z1130⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5608 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2971,(R Z7176 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z331,(R (R Z4402 u23 23) u87 87),Z331,Z331⟩,⟨(R u92 Z1391 92),(R (R Z5313 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2325 109),Z5736,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3210 u128 128),(R Z7332 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4552,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z5455,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2553 113),(R Z5858 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3545,(R (R Z7560 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z932,(R (R Z4770 u23 23) u87 87),Z932,Z932⟩,⟨(R u109 Z1918 109),(R (R Z5534 u23 23) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2774,(R (R (R Z6873 u64 64) u104 104) u128 128),Z2774,Z2774⟩,Z3763⟩⟩,⟨⟨⟨Z160,Z4270,Z160,Z160⟩,⟨Z1215,(R (R Z5234 u23 23) u87 87),Z1215,Z1215⟩,⟨(R u43 Z2224 43),(R (R Z5638 u90 90) u106 106),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3028 107),(R (R Z7226 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4426 u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1477,(R Z5349 u90 90),Z1477,Z1477⟩,⟨(R u109 Z2358 109),Z5758,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u109 Z660 109),Z4592,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5480,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R (R Z6097 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3609,(R Z7652 u30 30),Z3609,Z3609⟩⟩,⟨⟨Z995,(R (R (R Z4813 u23 23) u87 87) u90 90),Z995,Z995⟩,⟨Z1967,(R (R Z5550 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2815,(R Z6928 u16 16),Z2815,Z2815⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1035 92),Z4848,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R Z2043 u104 104),(R (R (R Z5576 u23 23) u87 87) u106 106),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R Z2866 u64 64),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4348 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5257,Z1254,Z1254⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5674 u106 106),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u45 Z3113 45),(R Z7278 u104 104),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z429,(R Z4466 u90 90),Z429,Z429⟩,⟨Z1573,(R (R Z5420 u23 23) u87 87),Z1573,Z1573⟩,⟨(R (R Z2486 u104 104) u128 128),Z5794,(R (R Z2486 u104 104) u128 128),(R (R Z2486 u104 104) u128 128)⟩,⟨Z3433,(R Z7414 u30 30),Z3433,Z3433⟩⟩,⟨⟨Z774,Z4644,Z774,Z774⟩,⟨(R u107 Z1819 107),Z5506,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2672,Z6724,Z2672,Z2672⟩,⟨Z3670,(R (R (R (R Z7786 u30 30) u64 64) u104 104) u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4020,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,Z4903,Z1101,Z1101⟩,⟨Z2061,(R Z5593 u90 90),Z2061,Z2061⟩,⟨Z2949,(R Z7066 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4379 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,Z5291,Z1327,Z1327⟩,⟨(R u45 Z2307 45),Z5705,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3179 u64 64),(R Z7307 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4512,(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1605,(R Z5439 u90 90),Z1605,Z1605⟩,⟨(R u49 Z2523 49),Z5830,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R Z7457 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4702,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1877,(R (R Z5522 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2734,(R Z6784 u30 30),Z2734,Z2734⟩,⟨Z3719,(R (R (R Z7841 u64 64) u104 104) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1137,Z5220,Z1137,Z1137⟩,⟨Z2176,(R Z5613 u90 90),Z2176,Z2176⟩,⟨(R Z2994 u90 90),(R Z7181 u16 16),(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4407 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1412,(R (R Z5330 u23 23) u87 87),Z1412,Z1412⟩,⟨Z2329,(R Z5742 u106 106),Z2329,Z2329⟩,⟨(R Z3235 u64 64),(R Z7338 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4560,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5459,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),(R Z5862 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3555,Z7574,Z3555,Z3555⟩⟩,⟨⟨(R Z959 u23 23),(R Z4793 u106 106),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1931 109),(R (R Z5538 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2780,(R Z6901 u16 16),Z2780,Z2780⟩,Z3769⟩⟩,⟨⟨⟨Z179,Z4294,Z179,Z179⟩,⟨Z1220,(R Z5238 u90 90),Z1220,Z1220⟩,⟨(R u107 Z2228 107),(R (R Z5642 u90 90) u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),Z7235,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z380,(R Z4433 u90 90),Z380,Z380⟩,⟨Z1506,Z5368,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5769,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,(R (R Z7385 u16 16) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4602,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1742,Z5485,Z1742,Z1742⟩,⟨Z2639,(R Z6234 u16 16),Z2639,Z2639⟩,⟨Z3616,(R Z7656 u30 30),Z3616,Z3616⟩⟩,⟨⟨Z1002,(R (R Z4821 u23 23) u87 87),Z1002,Z1002⟩,⟨(R Z1990 u104 104),(R (R Z5559 u23 23) u87 87),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2821,Z6934,Z2821,Z2821⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1020 92),(R Z4827 u90 90),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R Z1995 u104 104),(R (R Z5565 u23 23) u87 87),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R Z2838 u87 87),Z6959,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z190,(R (R Z4314 u23 23) u87 87),Z190,Z190⟩,⟨Z1238,(R Z5243 u90 90),Z1238,Z1238⟩,⟨(R u107 Z2234 107),(R Z5649 u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3047,(R Z7257 u30 30),Z3047,Z3047⟩⟩,⟨⟨Z390,(R (R Z4448 u90 90) u106 106),Z390,Z390⟩,⟨Z1517,Z5392,Z1517,Z1517⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5774 u106 106),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3372,(R Z7393 u16 16),Z3372,Z3372⟩⟩,⟨⟨(R Z747 u16 16),Z4616,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,Z5492,Z1769,Z1769⟩,⟨Z2650,(R (R Z6258 u16 16) u30 30),Z2650,Z2650⟩,⟨Z3632,Z7683,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3918 u23 23) u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z4865,Z1076,Z1076⟩,⟨Z2050,(R (R Z5581 u23 23) u87 87),Z2050,Z2050⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R (R Z7026 u64 64) u104 104) u128 128),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z249 14),Z4366,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1279,Z5267,Z1279,Z1279⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5685,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u109 Z3134 109),(R (R Z7291 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4478,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1582,(R (R (R Z5425 u23 23) u87 87) u106 106),Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R Z5802 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R Z7425 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z813,(R Z4674 u106 106),Z813,Z813⟩,⟨Z1840,(R (R (R Z5511 u23 23) u87 87) u90 90),Z1840,Z1840⟩,⟨Z2678,(R Z6755 u30 30),Z2678,Z2678⟩,⟨Z3682,Z7810,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z5206,Z1111,Z1111⟩,⟨Z2066,(R Z5600 u90 90),Z2066,Z2066⟩,⟨Z2959,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z300,(R (R Z4388 u23 23) u87 87),Z300,Z300⟩,⟨Z1374,(R Z5302 u106 106),Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z5715,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3202,(R Z7321 u16 16),Z3202,Z3202⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4533,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1617,Z5445,Z1617,Z1617⟩,⟨(R u49 Z2529 49),Z5849,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3498,(R Z7492 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z894,Z4716,Z894,Z894⟩,⟨Z1887,(R (R Z5527 u23 23) u87 87),Z1887,Z1887⟩,⟨Z2757,Z6801,Z2757,Z2757⟩,Z3739⟩⟩,⟨⟨⟨Z141,Z4234,Z141,Z141⟩,⟨Z1142,(R (R Z5225 u23 23) u87 87),Z1142,Z1142⟩,⟨(R u43 Z2214 43),(R Z5620 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z354,(R (R Z4414 u23 23) u87 87),Z354,Z354⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),(R (R Z5338 u23 23) u87 87),(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u45 Z2334 45),Z5750,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),(R Z7349 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4573,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1665,Z5473,Z1665,Z1665⟩,⟨(R u49 Z2591 49),Z5871,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,(R (R Z7599 u30 30) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z985 u87 87),Z4801,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1950,(R (R Z5543 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2785,(R Z6917 u16 16),Z2785,Z2785⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1027,(R Z4834 u90 90),Z1027,Z1027⟩,⟨Z2018,(R (R Z5569 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2844,(R (R Z6970 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z200 1),Z4321,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1243,Z5248,Z1243,Z1243⟩,⟨(R u107 Z2239 107),Z5654,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3076 u28 28),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z400,(R Z4456 u90 90),Z400,Z400⟩,⟨Z1554,(R Z5404 u106 106),Z1554,Z1554⟩,⟨(R Z2457 u16 16),(R Z5778 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3392,Z7399,Z3392,Z3392⟩⟩,⟨⟨Z753,(R Z4626 u106 106),Z753,Z753⟩,⟨Z1780,Z5499,Z1780,Z1780⟩,⟨Z2661,(R (R Z6446 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3639,(R Z7703 u30 30),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u87 87),Z4874,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2054,(R (R Z5585 u23 23) u87 87),Z2054,Z2054⟩,⟨(R (R Z2892 u104 104) u128 128),(R Z7044 u30 30),(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z267 14),(R (R (R Z4371 u23 23) u87 87) u90 90),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1301 u90 90),(R Z5271 u106 106),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2276 107),Z5692,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3143 109),(R Z7295 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4490 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1591,(R (R Z5429 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2512 113),Z5809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,Z7432,Z3456,Z3456⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4688 u106 106),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1853,(R (R (R (R Z5515 u23 23) u87 87) u90 90) u106 106),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R Z6764 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3707,(R (R (R Z7822 u64 64) u104 104) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R Z4202 u90 90),Z88,Z88⟩,⟨Z1126,Z5210,Z1126,Z1126⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5604 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2965,(R (R Z7171 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z321 u23 23),(R (R (R Z4399 u23 23) u87 87) u106 106),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u92 Z1387 92),Z5309,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2317 109),Z5727,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3207 u128 128),(R Z7328 u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4540,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1624 u87 87),Z5451,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2550 113),(R Z5854 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3517,Z7514,Z3517,Z3517⟩⟩,⟨⟨Z928,Z4728,Z928,Z928⟩,⟨(R u45 Z1892 45),(R (R Z5531 u23 23) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2771,(R (R Z6828 u64 64) u128 128),Z2771,Z2771⟩,Z3760⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4248,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1147,(R (R Z5231 u23 23) u87 87),Z1147,Z1147⟩,⟨(R u43 Z2221 43),(R Z5627 u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3011 43),Z7210,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z365,(R Z4422 u90 90),Z365,Z365⟩,⟨(R u92 (R Z1464 u76 76) 92),(R Z5342 u90 90),(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5754,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3263,(R (R Z7366 u16 16) u30 30),Z3263,Z3263⟩⟩,⟨⟨(R u45 Z634 45),Z4584,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5477,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),Z6073,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3591,Z7628,Z3591,Z3591⟩⟩,⟨⟨Z990,Z4810,Z990,Z990⟩,⟨Z1962,(R (R Z5547 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2795,(R Z6924 u16 16),Z2795,Z2795⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,Z4838,Z1031,Z1031⟩,⟨Z2034,(R (R (R Z5573 u23 23) u87 87) u106 106),Z2034,Z2034⟩,⟨Z2856,Z6984,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z226 65),Z4338,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1247,Z5253,Z1247,Z1247⟩,⟨(R u43 Z2243 43),Z5660,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3099 u128 128),(R Z7272 u104 104),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z404 u104 104),(R Z4462 u90 90),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5417,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R Z2483 u104 104),Z5787,(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3399,(R (R Z7410 u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z764,Z4636,Z764,Z764⟩,⟨Z1807,Z5503,Z1807,Z1807⟩,⟨Z2667,(R Z6662 u104 104),Z2667,Z2667⟩,⟨Z3654,(R Z7772 u30 30),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1096,(R Z4891 u106 106),Z1096,Z1096⟩,⟨Z2058,(R Z5590 u90 90),Z2058,Z2058⟩,⟨Z2942,(R (R Z7062 u16 16) u104 104),Z2942,Z2942⟩⟩,⟨⟨Z286,(R (R Z4376 u23 23) u87 87),Z286,Z286⟩,⟨Z1315,Z5283,Z1315,Z1315⟩,⟨(R u45 Z2300 45),(R Z5697 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3151 109),(R Z7303 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4500,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1601,(R Z5435 u90 90),Z1601,Z1601⟩,⟨(R u113 Z2518 113),Z5814,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7440,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4696,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1862,(R (R (R Z5519 u23 23) u87 87) u90 90),Z1862,Z1862⟩,⟨(R u113 Z2719 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3713,(R Z7833 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4210,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z5217,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5609 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2973,(R Z7177 u16 16),Z2973,Z2973⟩⟩,⟨⟨Z333,(R (R Z4403 u23 23) u87 87),Z333,Z333⟩,⟨(R u92 Z1392 92),(R (R (R Z5327 u23 23) u87 87) u90 90),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2326 109),(R Z5738 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R (R Z7334 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨(R Z559 u76 76),Z4554,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5456,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z5859 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3546,Z7567,Z3546,Z3546⟩⟩,⟨⟨(R Z933 u90 90),(R Z4771 u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u109 Z1924 109),(R (R Z5535 u23 23) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2775,(R (R Z6877 u64 64) u128 128),Z2775,Z2775⟩,Z3764⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4274,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1216,(R Z5235 u90 90),Z1216,Z1216⟩,⟨(R u43 Z2225 43),(R (R Z5639 u90 90) u106 106),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3031 107),(R Z7229 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4428 u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1489 u30 30),(R Z5350 u90 90),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2363 109),Z5759,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3322,(R Z7379 u16 16),Z3322,Z3322⟩⟩,⟨⟨(R Z665 u78 78),Z4596,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5481,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2626,(R Z6172 u16 16),Z2626,Z2626⟩,⟨Z3613,(R Z7653 u30 30),Z3613,Z3613⟩⟩,⟨⟨Z996,(R (R Z4814 u23 23) u87 87),Z996,Z996⟩,⟨Z1979,(R (R (R Z5553 u23 23) u87 87) u106 106),Z1979,Z1979⟩,⟨Z2816,(R Z6930 u16 16),Z2816,Z2816⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z4849,Z1038,Z1038⟩,⟨(R Z2044 u104 104),(R (R Z5577 u23 23) u87 87),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2867,(R Z7016 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z233 65),Z4350,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1255,Z5258,Z1255,Z1255⟩,⟨(R u43 Z2247 43),Z5675,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3115 45),(R Z7279 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4468 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1575,(R (R Z5421 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u49 Z2503 49),Z5795,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3434,Z7415,Z3434,Z3434⟩⟩,⟨⟨Z775,Z4646,Z775,Z775⟩,⟨(R u107 Z1827 107),Z5507,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2673,(R Z6725 u104 104),Z2673,Z2673⟩,⟨Z3672,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4028 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R (R Z5194 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2062,(R Z5595 u90 90),Z2062,Z2062⟩,⟨Z2952,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4380 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1330 u28 28) u30 30),Z5296,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u45 Z2309 45),Z5708,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7308 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),Z4514,(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z511 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1608,(R Z5440 u90 90),Z1608,Z1608⟩,⟨(R u49 Z2525 49),Z5834,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7459 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4704,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1879,(R (R Z5523 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2736,Z6788,Z2736,Z2736⟩,⟨Z3724,(R (R Z7847 u64 64) u128 128),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4224,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1138,Z5221,Z1138,Z1138⟩,⟨Z2177,(R Z5614 u90 90),Z2177,Z2177⟩,⟨(R (R Z2995 u90 90) u106 106),(R (R Z7182 u16 16) u104 104),(R (R Z2995 u90 90) u106 106),(R (R Z2995 u90 90) u106 106)⟩⟩,⟨⟨Z348,(R (R Z4408 u23 23) u87 87),Z348,Z348⟩,⟨(R u92 Z1444 92),(R (R Z5333 u23 23) u87 87),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2330 45),Z5745,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3236 u64 64),(R Z7339 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4566 u106 106),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u92 Z1652 92),Z5460,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2558 113),Z5864,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3557,Z7576,Z3557,Z3557⟩⟩,⟨⟨Z960,Z4797,Z960,Z960⟩,⟨Z1939,(R (R Z5539 u23 23) u87 87),Z1939,Z1939⟩,⟨Z2781,(R Z6908 u30 30),Z2781,Z2781⟩,Z3773⟩⟩,⟨⟨⟨Z180,Z4296,Z180,Z180⟩,⟨Z1221,(R Z5239 u90 90),Z1221,Z1221⟩,⟨(R u107 Z2229 107),(R Z5643 u90 90),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R (R Z7237 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z381,(R Z4434 u90 90),Z381,Z381⟩,⟨Z1513,Z5371,Z1513,Z1513⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5770,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3335,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4604,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1749,Z5486,Z1749,Z1749⟩,⟨Z2642,(R Z6236 u16 16),Z2642,Z2642⟩,⟨Z3617,(R (R (R Z7659 u30 30) u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨Z1005,(R (R Z4823 u23 23) u87 87),Z1005,Z1005⟩,⟨(R Z1991 u104 104),(R (R (R Z5560 u23 23) u87 87) u106 106),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2834,(R Z6937 u30 30),Z2834,Z2834⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1024 92),(R Z4828 u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1996,(R (R (R Z5566 u23 23) u87 87) u106 106),Z1996,Z1996⟩,⟨(R Z2839 u87 87),(R Z6962 u30 30),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4316 u23 23) u87 87),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1240,(R Z5244 u90 90),Z1240,Z1240⟩,⟨(R u107 Z2235 107),(R Z5651 u90 90),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,(R (R Z7259 u30 30) u104 104),Z3052,Z3052⟩⟩,⟨⟨Z391,(R Z4450 u90 90),Z391,Z391⟩,⟨Z1518,Z5395,Z1518,Z1518⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5775 u106 106),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3373,(R Z7395 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R Z748 u16 16),Z4618,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,(R Z5494 u106 106),Z1770,Z1770⟩,⟨Z2651,(R Z6264 u16 16),Z2651,Z2651⟩,⟨Z3633,(R (R Z7686 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3926,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z4866,Z1077,Z1077⟩,⟨Z2051,(R (R Z5582 u23 23) u87 87),Z2051,Z2051⟩,⟨(R Z2888 u128 128),(R (R Z7030 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u14 Z258 14),Z4368,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1292,Z5268,Z1292,Z1292⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5686,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u109 Z3137 109),(R (R Z7292 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u14 Z466 14),Z4480,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1584,(R (R Z5426 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R Z5803 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,Z7426,Z3452,Z3452⟩⟩,⟨⟨Z823,(R Z4676 u106 106),Z823,Z823⟩,⟨Z1847,(R (R (R Z5512 u23 23) u87 87) u90 90),Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6761,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3683,(R (R Z7816 u64 64) u128 128),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4048,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5207,Z1114,Z1114⟩,⟨Z2067,(R Z5601 u90 90),Z2067,Z2067⟩,⟨Z2960,(R Z7152 u104 104),Z2960,Z2960⟩⟩,⟨⟨Z304,(R (R Z4392 u23 23) u87 87),Z304,Z304⟩,⟨(R Z1383 u28 28),Z5305,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),Z5716,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3204,(R (R Z7323 u16 16) u30 30),Z3204,Z3204⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4534,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R Z1619 u87 87),Z5446,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2530 49),Z5850,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3500,(R Z7503 u30 30),Z3500,Z3500⟩⟩,⟨⟨Z904,Z4720,Z904,Z904⟩,⟨(R Z1888 u104 104),(R (R Z5528 u23 23) u87 87),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2760,(R Z6809 u30 30),Z2760,Z2760⟩,Z3756⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4236,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1143,(R (R Z5227 u23 23) u87 87),Z1143,Z1143⟩,⟨(R u43 Z2216 43),(R Z5623 u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3005 43),(R Z7193 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z356,(R (R Z4416 u23 23) u87 87),Z356,Z356⟩,⟨(R u92 (R Z1461 u90 90) 92),(R (R Z5339 u23 23) u87 87),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u45 Z2335 45),Z5751,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3260 u128 128),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4575,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u92 Z1668 92),Z5474,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u113 Z2602 113),Z5953,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3574,(R Z7600 u30 30),Z3574,Z3574⟩⟩,⟨⟨Z986,Z4802,Z986,Z986⟩,⟨Z1955,(R (R Z5544 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2786,(R Z6918 u16 16),Z2786,Z2786⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,(R Z4835 u90 90),Z1028,Z1028⟩,⟨Z2020,(R (R Z5570 u23 23) u87 87),Z2020,Z2020⟩,⟨Z2847,(R Z6973 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z206 1),Z4326,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1244,Z5250,Z1244,Z1244⟩,⟨(R u107 Z2240 107),Z5655,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7267,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4458 u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1560,(R Z5405 u106 106),Z1560,Z1560⟩,⟨(R (R Z2458 u16 16) u64 64),Z5781,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3393,(R Z7402 u30 30),Z3393,Z3393⟩⟩,⟨⟨Z755,(R Z4628 u106 106),Z755,Z755⟩,⟨(R Z1781 u106 106),Z5500,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2662,Z6462,Z2662,Z2662⟩,⟨Z3641,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3992,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,Z4875,Z1093,Z1093⟩,⟨Z2055,(R (R Z5586 u23 23) u87 87),Z2055,Z2055⟩,⟨(R u49 Z2902 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z270,(R (R (R Z4372 u23 23) u87 87) u90 90),Z270,Z270⟩,⟨(R Z1302 u90 90),Z5274,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5693 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u109 Z3145 109),(R (R Z7298 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4492 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1593 u23 23),(R (R Z5430 u23 23) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u113 Z2513 113),Z5810,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R (R Z7433 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R Z827 u78 78),(R Z4689 u106 106),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1856,(R (R (R Z5516 u23 23) u87 87) u90 90),Z1856,Z1856⟩,⟨(R u113 Z2708 113),(R Z6766 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,(R (R Z7826 u64 64) u128 128),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4204 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1128,Z5211,Z1128,Z1128⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5605 u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2966,(R Z7173 u16 16),Z2966,Z2966⟩⟩,⟨⟨Z328,(R (R (R Z4400 u23 23) u87 87) u106 106),Z328,Z328⟩,⟨(R u92 Z1388 92),Z5310,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2322 109),Z5728,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),(R Z7330 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4542,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1625,Z5452,Z1625,Z1625⟩,⟨(R u113 Z2551 113),(R Z5855 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3519,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3519,Z3519⟩⟩,⟨⟨(R Z930 u90 90),Z4732,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u45 Z1904 45),(R (R Z5532 u23 23) u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2772,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2772,Z2772⟩,Z3761⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4252,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1201,(R (R Z5232 u23 23) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2222 43),(R Z5628 u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3016 43),(R Z7218 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z366,(R Z4424 u90 90),Z366,Z366⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),(R Z5344 u90 90),(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5756,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3317,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u109 Z657 109),Z4586,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5478,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6077 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3595,Z7635,Z3595,Z3595⟩⟩,⟨⟨Z992,Z4811,Z992,Z992⟩,⟨Z1964,(R (R Z5548 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2801,(R Z6925 u16 16),Z2801,Z2801⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1032 92),Z4844,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2035,(R (R (R Z5574 u23 23) u87 87) u106 106),Z2035,Z2035⟩,⟨(R Z2864 u64 64),(R Z7004 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z4340,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1248 u87 87),Z5255,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2244 43),Z5661,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3105,Z7275,Z3105,Z3105⟩⟩,⟨⟨(R Z405 u104 104),(R Z4463 u90 90),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R (R Z5418 u23 23) u87 87) u90 90),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R Z2484 u128 128),Z5788,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3403,Z7411,Z3403,Z3403⟩⟩,⟨⟨Z772,Z4640,Z772,Z772⟩,⟨(R u107 Z1815 107),Z5504,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2668,(R (R (R Z6669 u64 64) u104 104) u128 128),Z2668,Z2668⟩,⟨Z3656,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1098,Z4896,Z1098,Z1098⟩,⟨Z2059,(R Z5591 u90 90),Z2059,Z2059⟩,⟨Z2946,(R Z7063 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z289,(R (R Z4377 u23 23) u87 87),Z289,Z289⟩,⟨Z1316,Z5284,Z1316,Z1316⟩,⟨(R u45 Z2301 45),Z5700,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3153,(R Z7305 u16 16),Z3153,Z3153⟩⟩,⟨⟨(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),Z4508,(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z508 u76 76) u78 78) u90 90) u106 106)⟩,⟨Z1602,(R (R Z5437 u90 90) u106 106),Z1602,Z1602⟩,⟨(R u113 Z2519 113),Z5816,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,(R Z7453 u30 30),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4698,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1863,(R (R (R Z5520 u23 23) u87 87) u90 90),Z1863,Z1863⟩,⟨(R u113 Z2720 113),Z6779,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3715,(R Z7838 u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4212,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1132,Z5218,Z1132,Z1132⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5611 u90 90) u106 106),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2983,(R (R Z7179 u16 16) u30 30),Z2983,Z2983⟩⟩,⟨⟨Z335,(R (R Z4404 u23 23) u87 87),Z335,Z335⟩,⟨(R u92 Z1394 92),(R (R Z5328 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2327 109),(R Z5740 u106 106),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3232 u64 64),(R Z7335 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4556,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5457,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R Z5860 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3550,(R Z7569 u30 30),Z3550,Z3550⟩⟩,⟨⟨(R Z934 u90 90),Z4774,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u109 Z1925 109),(R (R (R Z5536 u23 23) u87 87) u106 106),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2776,(R Z6885 u16 16),Z2776,Z2776⟩,Z3765⟩⟩,⟨⟨⟨Z164,Z4280,Z164,Z164⟩,⟨Z1218,(R Z5236 u90 90),Z1218,Z1218⟩,⟨(R u107 Z2226 107),(R (R Z5640 u90 90) u106 106),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3033 107),(R Z7232 u104 104),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4430 u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1490 u30 30),(R Z5351 u90 90),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5766,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3325,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R Z4598 u106 106),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5483,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2628,(R Z6210 u104 104),Z2628,Z2628⟩,⟨Z3614,(R (R Z7654 u30 30) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z999,(R (R Z4816 u23 23) u87 87),Z999,Z999⟩,⟨Z1988,(R (R Z5556 u23 23) u87 87),Z1988,Z1988⟩,⟨Z2818,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2818,Z2818⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z4857,Z1042,Z1042⟩,⟨(R Z2046 u104 104),(R (R Z5578 u23 23) u87 87),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2870,(R (R Z7021 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1266,(R Z5262 u106 106),Z1266,Z1266⟩,⟨(R u43 Z2248 43),Z5678,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3117 45),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1576,(R (R Z5422 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u49 Z2505 49),(R Z5796 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3436,Z7419,Z3436,Z3436⟩⟩,⟨⟨Z776,Z4648,Z776,Z776⟩,⟨(R u107 Z1828 107),Z5508,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2674,(R Z6732 u16 16),Z2674,Z2674⟩,⟨Z3675,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4032,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5195 u90 90),Z1105,Z1105⟩,⟨Z2063,(R Z5596 u90 90),Z2063,Z2063⟩,⟨Z2956,(R Z7073 u30 30),Z2956,Z2956⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4384 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z5298 u106 106),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u45 Z2310 45),Z5710,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7318 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z512,Z4520,Z512,Z512⟩,⟨Z1610,(R Z5441 u90 90),Z1610,Z1610⟩,⟨(R u49 Z2526 49),Z5837,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4706,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1884 u104 104),(R (R Z5524 u23 23) u87 87),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2748,Z6791,Z2748,Z2748⟩,⟨Z3733,(R (R Z7848 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4229 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R (R (R Z5222 u23 23) u87 87) u90 90),Z1139,Z1139⟩,⟨Z2178,(R Z5615 u90 90),Z2178,Z2178⟩,⟨(R (R Z2996 u90 90) u106 106),(R Z7184 u16 16),(R (R Z2996 u90 90) u106 106),(R (R Z2996 u90 90) u106 106)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4409 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1446 92),(R (R (R Z5334 u23 23) u87 87) u106 106),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2331 45),Z5746,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7341 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4568 u106 106),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u92 Z1657 92),Z5461,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u49 Z2576 49),Z5866,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,Z7580,Z3566,Z3566⟩⟩,⟨⟨Z970,Z4798,Z970,Z970⟩,⟨Z1943,(R (R Z5540 u23 23) u87 87),Z1943,Z1943⟩,⟨Z2782,Z6910,Z2782,Z2782⟩,Z3774⟩⟩,⟨⟨⟨Z186,Z4300,Z186,Z186⟩,⟨(R Z1223 u23 23),(R Z5240 u90 90),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2230 107),(R Z5644 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R Z7239 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z382,(R Z4438 u90 90),Z382,Z382⟩,⟨Z1514,Z5380,Z1514,Z1514⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5771,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3337,(R Z7389 u16 16),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4608,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1754,Z5487,Z1754,Z1754⟩,⟨Z2645,(R Z6244 u16 16),Z2645,Z2645⟩,⟨Z3618,(R Z7667 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1008,(R (R Z4824 u23 23) u87 87),Z1008,Z1008⟩,⟨(R Z1992 u104 104),(R (R Z5561 u23 23) u87 87),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨(R Z2835 u87 87),Z6938,(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z4829 u90 90),Z1025,Z1025⟩,⟨Z2008,(R (R Z5567 u23 23) u87 87),Z2008,Z2008⟩,⟨Z2840,Z6963,Z2840,Z2840⟩⟩,⟨⟨(R Z192 u76 76),(R Z4318 u90 90),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1241,(R Z5245 u90 90),Z1241,Z1241⟩,⟨(R u107 Z2237 107),(R Z5652 u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3073 u64 64),(R Z7260 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z393,(R Z4452 u90 90),Z393,Z393⟩,⟨Z1547,Z5396,Z1547,Z1547⟩,⟨Z2435,(R Z5776 u106 106),Z2435,Z2435⟩,⟨Z3375,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R Z749 u16 16),Z4620,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1776,(R Z5496 u106 106),Z1776,Z1776⟩,⟨Z2659,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2659,Z2659⟩,⟨Z3635,(R (R Z7687 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),Z4867,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2052,(R (R Z5583 u23 23) u87 87),Z2052,Z2052⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7033 u64 64) u128 128),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z4369 u23 23) u87 87) u90 90),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1293,Z5269,Z1293,Z1293⟩,⟨(R u107 Z2273 107),Z5688,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R Z7293 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4482,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1585,(R (R Z5427 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R Z5805 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,Z7429,Z3454,Z3454⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4680 u106 106),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1849,(R (R (R Z5513 u23 23) u87 87) u90 90),Z1849,Z1849⟩,⟨(R u49 Z2687 49),Z6762,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3684,(R Z7818 u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4200 u23 23) u87 87),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R (R Z5208 u23 23) u87 87),Z1123,Z1123⟩,⟨Z2068,(R (R Z5602 u90 90) u106 106),Z2068,Z2068⟩,⟨Z2962,(R Z7159 u104 104),Z2962,Z2962⟩⟩,⟨⟨Z307,(R (R Z4396 u23 23) u87 87),Z307,Z307⟩,⟨(R Z1384 u28 28),Z5306,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2315 109),Z5720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3205 u128 128),(R Z7325 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4535,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1620 u87 87),Z5449,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2532 49),Z5852,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,Z7507,Z3505,Z3505⟩⟩,⟨⟨Z906,Z4724,Z906,Z906⟩,⟨(R Z1889 u104 104),(R (R Z5529 u23 23) u87 87),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2762,(R Z6820 u30 30),Z2762,Z2762⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4240,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1144,(R (R (R Z5229 u23 23) u87 87) u106 106),Z1144,Z1144⟩,⟨(R u43 Z2217 43),(R Z5624 u90 90),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3007 43),(R (R Z7201 u64 64) u128 128),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z357,(R (R Z4418 u23 23) u87 87),Z357,Z357⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R Z5340 u90 90),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5752,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3261 u128 128),(R (R Z7362 u16 16) u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4576,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R Z1675 u128 128),(R Z5475 u106 106),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2603 113),Z5997,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3575,(R Z7601 u30 30),Z3575,Z3575⟩⟩,⟨⟨(R Z988 u87 87),Z4808,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1956,(R (R (R Z5545 u23 23) u87 87) u106 106),Z1956,Z1956⟩,⟨Z2787,(R Z6919 u16 16),Z2787,Z2787⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1029 92),(R Z4836 u90 90),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2021,(R (R Z5571 u23 23) u87 87),Z2021,Z2021⟩,⟨Z2850,Z6974,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z221 65),Z4328,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1245,Z5251,Z1245,Z1245⟩,⟨(R u107 Z2241 107),(R Z5657 u106 106),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u92 Z3087 92),Z7270,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4460 u90 90),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5410,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5784,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3394,Z7403,Z3394,Z3394⟩⟩,⟨⟨Z756,Z4630,Z756,Z756⟩,⟨(R Z1782 u106 106),Z5501,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2665,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3651,Z7707,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3996 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1094 u87 87),Z4881,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2056,(R Z5587 u90 90),Z2056,Z2056⟩,⟨(R u113 Z2928 113),(R Z7053 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z276,(R (R Z4373 u23 23) u87 87),Z276,Z276⟩,⟨(R Z1304 u90 90),Z5275,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u45 Z2298 45),(R Z5695 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3147 109),(R Z7299 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u14 Z478 14),Z4494,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1598 u23 23),(R Z5431 u90 90),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u113 Z2515 113),Z5812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,(R Z7435 u30 30),Z3460,Z3460⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R Z4691 u106 106),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1858,(R (R (R Z5517 u23 23) u87 87) u90 90),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z6767 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3710,(R (R Z7829 u64 64) u128 128),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4206,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,Z5213,Z1129,Z1129⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5607 u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2968,(R Z7175 u16 16),Z2968,Z2968⟩⟩,⟨⟨Z330,(R (R Z4401 u23 23) u87 87),Z330,Z330⟩,⟨(R u92 Z1389 92),Z5312,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2323 109),Z5730,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u107 Z557 107),Z4548,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5453,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2552 113),(R Z5856 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3521,Z7544,Z3521,Z3521⟩⟩,⟨⟨(R Z931 u90 90),Z4769,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1913,(R (R Z5533 u23 23) u87 87),Z1913,Z1913⟩,⟨Z2773,(R Z6863 u104 104),Z2773,Z2773⟩,Z3762⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4260 u23 23) u87 87),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1212,(R (R Z5233 u23 23) u87 87),Z1212,Z1212⟩,⟨(R u43 Z2223 43),(R Z5631 u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3018 43),Z7225,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z374 u16 16),(R Z4425 u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1466,(R (R Z5346 u90 90) u106 106),Z1466,Z1466⟩,⟨(R u109 Z2357 109),Z5757,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R Z7373 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u109 Z659 109),Z4588,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5479,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2616 113),Z6085,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3606,Z7639,Z3606,Z3606⟩⟩,⟨⟨Z993,Z4812,Z993,Z993⟩,⟨Z1965,(R (R Z5549 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2804,(R Z6927 u16 16),Z2804,Z2804⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,Z4847,Z1034,Z1034⟩,⟨Z2038,(R (R (R Z5575 u23 23) u87 87) u106 106),Z2038,Z2038⟩,⟨(R Z2865 u64 64),(R Z7005 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4346 u106 106),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1249 u87 87),Z5256,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2245 43),Z5670,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3108 45),(R (R Z7277 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4464 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,(R (R Z5419 u23 23) u87 87),Z1572,Z1572⟩,⟨(R (R Z2485 u104 104) u128 128),Z5791,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3432,Z7412,Z3432,Z3432⟩⟩,⟨⟨Z773,Z4642,Z773,Z773⟩,⟨(R u107 Z1818 107),Z5505,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2671,(R Z6715 u16 16),Z2671,Z2671⟩,⟨Z3660,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1099,Z4901,Z1099,Z1099⟩,⟨Z2060,(R (R Z5592 u90 90) u106 106),Z2060,Z2060⟩,⟨Z2947,(R Z7065 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z292,(R (R Z4378 u23 23) u87 87),Z292,Z292⟩,⟨Z1317,Z5290,Z1317,Z1317⟩,⟨(R u45 Z2306 45),Z5701,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3158,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4510,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1604,(R Z5438 u90 90),Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R Z5823 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,(R Z7456 u30 30),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4700,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1866,(R (R Z5521 u23 23) u87 87),Z1866,Z1866⟩,⟨(R u113 Z2726 113),Z6781,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3716,(R (R (R Z7839 u64 64) u104 104) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4216,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1135,Z5219,Z1135,Z1135⟩,⟨Z2175,(R Z5612 u90 90),Z2175,Z2175⟩,⟨(R Z2993 u106 106),(R Z7180 u16 16),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z341,(R (R Z4405 u23 23) u87 87),Z341,Z341⟩,⟨(R u92 Z1395 92),(R (R Z5329 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2328 109),(R Z5741 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3234 u64 64),(R Z7336 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4558,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5458 u106 106),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R Z5861 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3553,Z7570,Z3553,Z3553⟩⟩,⟨⟨(R Z958 u23 23),Z4782,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u109 Z1930 109),(R (R Z5537 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2777,(R (R Z6900 u64 64) u128 128),Z2777,Z2777⟩,Z3767⟩⟩,⟨⟨⟨Z173,(R Z4292 u106 106),Z173,Z173⟩,⟨Z1219,(R Z5237 u90 90),Z1219,Z1219⟩,⟨(R u107 Z2227 107),(R (R Z5641 u90 90) u106 106),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),Z7233,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4432 u90 90),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1495,(R Z5357 u106 106),Z1495,Z1495⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5767,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3327,(R (R Z7383 u16 16) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z4600 u106 106),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1731,Z5484,Z1731,Z1731⟩,⟨Z2633,Z6218,Z2633,Z2633⟩,⟨Z3615,(R Z7655 u30 30),Z3615,Z3615⟩⟩,⟨⟨Z1001,(R (R (R Z4820 u23 23) u87 87) u106 106),Z1001,Z1001⟩,⟨Z1989,(R (R Z5558 u23 23) u87 87),Z1989,Z1989⟩,⟨Z2819,Z6933,Z2819,Z2819⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1063 u23 23),Z4859,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z2047 u104 104),(R (R Z5579 u23 23) u87 87),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2873,(R Z7023 u104 104),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z239 65),Z4362,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1267,Z5265,Z1267,Z1267⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5679,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R u45 Z3119 45),(R (R Z7286 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u65 Z446 65),Z4474,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1578,(R (R Z5423 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z5800,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,Z7421,Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4652 u106 106),Z811,Z811⟩,⟨Z1833,(R (R (R Z5509 u23 23) u87 87) u90 90),Z1833,Z1833⟩,⟨Z2675,(R Z6748 u16 16),Z2675,Z2675⟩,⟨Z3677,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5197,Z1107,Z1107⟩,⟨Z2064,(R Z5597 u90 90),Z2064,Z2064⟩,⟨Z2957,(R Z7098 u30 30),Z2957,Z2957⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4385 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1360,(R Z5300 u106 106),Z1360,Z1360⟩,⟨(R u45 Z2311 45),Z5713,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3183 u30 30),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4524,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1611,(R Z5442 u90 90),Z1611,Z1611⟩,⟨(R u49 Z2527 49),(R Z5839 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,(R (R Z7482 u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1885 u104 104),(R (R Z5525 u23 23) u87 87),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨Z2749,(R (R Z6792 u64 64) u128 128),Z2749,Z2749⟩,⟨Z3735,(R (R Z7850 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4231 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R (R Z5223 u23 23) u87 87),Z1140,Z1140⟩,⟨(R u43 Z2212 43),(R Z5616 u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u106 106),(R Z7185 u16 16),(R (R Z2997 u90 90) u106 106),(R (R Z2997 u90 90) u106 106)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4412 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1448 92),(R (R Z5335 u23 23) u87 87),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2332 45),Z5748,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3248,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4570,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u92 Z1662 92),Z5462,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u49 Z2579 49),Z5867,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3569,Z7584,Z3569,Z3569⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4799 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1944,(R (R Z5541 u23 23) u87 87),Z1944,Z1944⟩,⟨Z2783,(R Z6911 u104 104),Z2783,Z2783⟩,Z3793⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4310,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1224 u23 23),(R (R Z5241 u90 90) u106 106),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2232 107),(R Z5645 u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3044 107),Z7246,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z384,(R Z4440 u90 90),Z384,Z384⟩,⟨Z1515,(R Z5384 u106 106),Z1515,Z1515⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5772,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3339,(R Z7390 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨Z1755,Z5489,Z1755,Z1755⟩,⟨Z2646,(R Z6246 u16 16),Z2646,Z2646⟩,⟨Z3619,(R (R Z7672 u64 64) u128 128),Z3619,Z3619⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z4825 u23 23) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1993 u104 104),(R (R Z5563 u23 23) u87 87),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R Z2836 u87 87),Z6942,(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27716 ok27716)
