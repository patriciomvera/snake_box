import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s32261 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021519011135528) (lf 57349) (lf 57349)) (node (lf 1071961176731369638) (lf 756691606870229022) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 778263) (lf 1044957720103157796) (lf 778263) (lf 778263)) (node (lf 1693419988264484952) (lf 8707800041680603316260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 113260302033030) (lf 1008913531800387648) (lf 113260302033030) (lf 113260302033030)) (node (lf 105565532897448) (lf 7600923341861002149928) (lf 105565532897448) (lf 105565532897448)) (node (lf 2089183) (lf 8707628889501600137224) (lf 2089183) (lf 2089183)) (node (lf 3473689) (lf 8707718983484380266544) (lf 3473689) (lf 3473689))) (node (node (lf 1302683) (lf 92361929850896) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 8855301946572114755638) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 738671706776043540) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 1153055658985029712) (lf 3490135) (lf 3490135))) (node (node (lf 26940786647049) (lf 6715326495137909162008) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712331) (lf 8855446067257749012544) (lf 1712331) (lf 1712331)) (node (lf 16040911055) (lf 17181376672) (lf 16040911055) (lf 16040911055)) (lf 109964249595920))) (node (node (node (lf 1105927) (lf 10939727916) (lf 1105927) (lf 1105927)) (node (lf 11215908654132547092496) (lf 8264961087021922041886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023623) (lf 950367284923760682) (lf 2023623) (lf 2023623)) (node (lf 17181917420) (lf 8707718977986822127654) (lf 17181917420) (lf 17181917420))) (node (node (lf 46730922074117) (lf 954876383787122766) (lf 46730922074117) (lf 46730922074117)) (node (lf 4362575917) (lf 100063611633708) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 1044909887320457224) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 8707718984583891894322) (lf 3227943) (lf 3227943))) (node (node (lf 8191210140627843104918) (lf 123151745122320) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302198343) (lf 8855446061760190873654) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 1044916484390223892) (lf 132506789159081) (lf 132506789159081)) (lf 3211625)) (node (node (lf 128104984289445) (lf 900803493190008856) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912858267791) (lf 1080973869785677896) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312604388730732592) (lf 1062977066146562152) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 878301993096364056))) (node (node (node (lf 22541666230281) (lf 1008913531129298998) (lf 22541666230281) (lf 22541666230281)) (node (lf 4094058517) (lf 8265042151815214858270) (lf 4094058517) (lf 4094058517)) (node (lf 14564368585) (lf 17181696184) (lf 14564368585) (lf 14564368585)) (node (lf 9408965512754617893054) (lf 882798990016872490) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10268893319) (lf 1144037461594194016) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 1144019866924613676) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 87970460172302) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 140753059119208) (lf 3359035) (lf 3359035))) (node (node (lf 352291) (lf 131948912001040) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 1080973869248479290) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 1071946882005975076) (lf 16040943787) (lf 16040943787)) (lf 3506545)) (node (node (lf 10994736881380117200906) (lf 900803493190123544) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62127843385361) (lf 1080987063925211232) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419117745) (lf 1153014974101405732) (lf 141303419117745) (lf 141303419117745)) (lf 756694358199435294))) (node (node (node (lf 2885804043) (lf 123158389325882) (lf 2885804043) (lf 2885804043)) (node (lf 101717107957927) (lf 92362869407784) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 87970057519112) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3252619) (lf 9003074050948594499626) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462601) (lf 954846689523597328) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389105) (lf 123153356161068) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 1062927584633257998) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 1099005860212703292) (lf 3342661) (lf 3342661))) (node (node (lf 88859811120682653817520134) (lf 954876376337989648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595131529) (lf 1144046255204073530) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826572574827) (lf 96767761154096) (lf 69826572574827) (lf 69826572574827)) (lf 3473791)) (node (node (lf 12819243175) (lf 927825094175735832) (lf 12819243175) (lf 12819243175)) (node (lf 1728707) (lf 12349341791) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 1062950678135930916) (lf 2023543) (lf 2023543)) (lf 1008895937332641822)))) (node (node (node (node (lf 1204359) (lf 13086703660) (lf 1204359) (lf 1204359)) (node (lf 1071961176328683662) (lf 864777994169057310) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 103367511432038938879508502) (lf 140752454975524) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 1153049058962374692) (lf 8523833403) (lf 8523833403))) (node (node (lf 44533509398537) (lf 107215269593152) (lf 44533509398537) (lf 44533509398537)) (node (lf 105565532782744) (lf 7600959370658021179432) (lf 105565532782744) (lf 105565532782744)) (node (lf 12986944728738600517712) (lf 8707655911099364409352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408159) (lf 9003056039848619868208) (lf 3408159) (lf 3408159))) (node (node (lf 1269909) (lf 900812289282998288) (lf 1269909) (lf 1269909)) (node (lf 1663171) (lf 7822320307239519846454) (lf 1663171) (lf 1663171)) (node (lf 62129454227529) (lf 765693304540315668) (lf 62129454227529) (lf 62129454227529)) (lf 3318163)) (node (node (lf 97318121824421) (lf 8264852997332330070040) (lf 97318121824421) (lf 97318121824421)) (node (lf 1941713) (lf 7822347338732888768584) (lf 1941713) (lf 1941713)) (node (lf 62129856946281) (lf 127554087092284) (lf 62129856946281) (lf 62129856946281)) (lf 123156241842192))) (node (node (node (lf 4764852231) (lf 139651063988268) (lf 4764852231) (lf 4764852231)) (node (lf 16174686377) (lf 864777994169171998) (lf 16174686377) (lf 16174686377)) (node (lf 1777753) (lf 1071972721200316458) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 7010555475006696325162) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14295408787) (lf 1144027568137027662) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244511) (lf 113254932627500) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 140746615652360) (lf 1990885) (lf 1990885)) (node (lf 3195179) (lf 107764488110140) (lf 3195179) (lf 3195179))) (node (node (lf 10805829785) (lf 100059450884112) (lf 10805829785) (lf 10805829785)) (node (lf 13490512007) (lf 9372026953419035902006) (lf 13490512007) (lf 13490512007)) (node (lf 1049465172316979368) (lf 140747420958740) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178861)) (node (node (lf 101716705222793) (lf 1080947480969183256) (lf 101716705222793) (lf 101716705222793)) (node (lf 8781650092566125297806) (lf 954876378753957966) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363561) (lf 1099009161700474990) (lf 141303419363561) (lf 141303419363561)) (lf 878307490654584856))) (node (node (node (lf 79790579942186610048679940) (lf 107214598504502) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7852154901) (lf 8855364983772758523934) (lf 7852154901) (lf 7852154901)) (node (lf 14564270233) (lf 129756532932668) (lf 14564270233) (lf 14564270233)) (node (lf 141304358904033) (lf 1071950177185005610) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10671546503) (lf 1144046257687216240) (lf 10671546503) (lf 10671546503)) (node (lf 17114325175) (lf 109959216431148) (lf 17114325175) (lf 17114325175)) (node (lf 7852597349) (lf 1062937482520002574) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 140750239547452) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 927847081589604368) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 1008919572671742010) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13429734148749317144620) (lf 91270203015206) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3424633)) (node (node (lf 59926672416811) (lf 83570937249816) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101206735) (lf 1004392885984198664) (lf 15101206735) (lf 15101206735)) (node (lf 9445818464107209818288) (lf 8560081973902582349860) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 819744752982736926))) (node (node (node (lf 43431850270731) (lf 13087211578) (lf 43431850270731) (lf 43431850270731)) (node (lf 135802505322675) (lf 954855485616783400) (lf 135802505322675) (lf 135802505322675)) (node (lf 1728667) (lf 1071944681372106760) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 101166881407024) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007061) (lf 1143997876691730448) (lf 119309428007061) (lf 119309428007061)) (node (lf 141300197744817) (lf 139646433427500) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369543845) (lf 8560226076996030562318) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 140753326932028) (lf 3457353) (lf 3457353))) (node (node (lf 100616656707719) (lf 1144027563506122768) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906121) (lf 8265042170506912530496) (lf 128107668906121) (lf 128107668906121)) (node (lf 140203907735787) (lf 140749300826160) (lf 140203907735787) (lf 140203907735787)) (lf 89620398407696)) (node (node (lf 16040583345) (lf 954846691940007960) (lf 16040583345) (lf 16040583345)) (node (lf 64327135043605) (lf 129757338665068) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800679) (lf 855774093315112996) (lf 8523800679) (lf 8523800679)) (lf 89620801847326)))) (node (node (node (node (lf 1597587) (lf 107215269134380) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 1008893184392396830) (lf 62125695672361) (lf 62125695672361)) (node (lf 2023641) (lf 140752454991910) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 792724797909237798) (lf 17114816755) (lf 17114816755))) (node (node (lf 1225023082331250696) (lf 954873083104755784) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 34638576115755) (lf 8855446054063609479208) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622460577) (lf 101164197052424) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522847) (lf 101167015624754) (lf 3522847) (lf 3522847))) (node (node (lf 10551960965571011592206) (lf 1080956277062172688) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115941660810297348) (lf 9371846809433940754486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 828760197903564820) (lf 66527500509225) (lf 66527500509225)) (lf 3473761)) (node (node (lf 101716705222823) (lf 756688303235072024) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535523106831) (lf 9371873840927309676616) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129856913457) (lf 882809991307231294) (lf 62129856913457) (lf 62129856913457)) (lf 13087211536))) (node (node (node (lf 11208302727) (lf 878307492667850806) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 1080950779504181278) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 116010288382000) (lf 5973385241) (lf 5973385241)) (node (lf 115457101795695841518534718) (lf 1153018273038991402) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1677910035) (lf 116559172272212) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956063) (lf 8053538860) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887)) (node (lf 3211569) (lf 130854232637500) (lf 3211569) (lf 3211569))) (node (node (lf 123708011454623) (lf 1080963973643681808) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486430125394151096454) (lf 954868679756480570) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 792723705108496420) (lf 7449976939) (lf 7449976939)) (lf 3342701)) (node (node (lf 6789194545579406164104) (lf 7379517368183718068248) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412361) (lf 9372026966613175435342) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363505) (lf 6567806592340562624548) (lf 141303419363505) (lf 141303419363505)) (lf 1008895936929988632))) (node (node (node (lf 110511187370119) (lf 107215269134394) (lf 110511187370119) (lf 110511187370119)) (node (lf 7852040213) (lf 9371900839435329765406) (lf 7852040213) (lf 7852040213)) (node (lf 1007709) (lf 17181597756) (lf 1007709) (lf 1007709)) (node (lf 17248952513) (lf 7674728333653995716650) (lf 17248952513) (lf 17248952513))) (node (node (lf 1253401) (lf 711652306021711888) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 1080977167783411756) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605)) (node (lf 3473729) (lf 1071964470836232252) (lf 3473729) (lf 3473729))) (node (node (lf 125355601207458) (lf 105561169854480) (lf 125355601207458) (lf 125355601207458)) (node (lf 128106595147973) (lf 1008922871206674490) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177963) (lf 801734202898137130) (lf 16175177963) (lf 16175177963)) (lf 3539321)) (node (node (lf 33538393350181) (lf 9371810764144247308312) (lf 33538393350181) (lf 33538393350181)) (node (lf 132506252353743) (lf 116007604027400) (lf 132506252353743) (lf 132506252353743)) (node (lf 16846315699) (lf 801730897652367396) (lf 16846315699) (lf 16846315699)) (lf 864780749256523806))) (node (node (node (lf 9961376916589078724614) (lf 900825489529700416) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 9076626847213796245654) (lf 1144006672784916520) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021966727823514) (lf 738665109706276872) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3162383) (lf 855780690384879664) (lf 3162383) (lf 3162383))) (node (node (lf 6789122479188201341064) (lf 864777994168942608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197695649) (lf 954863182198292534) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047274535) (lf 801728704534691860) (lf 7047274535) (lf 7047274535)) (node (lf 3539279) (lf 8707800055974254477374) (lf 3539279) (lf 3539279))) (node (node (lf 8486322021408760414342) (lf 1144030862041055248) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262138234951729288) (lf 7822347334334842257472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058063) (lf 1098976176351641650) (lf 132507192058063) (lf 132507192058063)) (lf 10939105296)) (node (node (lf 12819193999) (lf 1080947481506611224) (lf 12819193999) (lf 12819193999)) (node (lf 1098997070630109380) (lf 950352990869733412) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114783975) (lf 1062939679261163556) (lf 17114783975) (lf 17114783975)) (lf 92369915838504)))) (node (node (node (node (lf 4630585349) (lf 123158389325868) (lf 4630585349) (lf 4630585349)) (node (lf 35737416572945) (lf 819741997492781086) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728663) (lf 116010826154026) (lf 1728663) (lf 1728663)) (node (lf 16846332141) (lf 882796790993616934) (lf 16846332141) (lf 16846332141))) (node (node (lf 7748434236364146507923) (lf 109962102505544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 927841584031383596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976446263456) (lf 1062950676256882696) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3309861) (lf 855781789896507442) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572064459407374) (lf 105557411594256) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608430249) (lf 101165002358804) (lf 128108608430249) (lf 128108608430249)) (lf 3195235)) (node (node (lf 128105521160359) (lf 9371702677753190219800) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929465358) (lf 9371900862525073948744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722499121) (lf 1062957274937262148) (lf 62129722499121) (lf 62129722499121)) (lf 878288798956634136))) (node (node (node (lf 13355835527) (lf 927841584031490102) (lf 13355835527) (lf 13355835527)) (node (lf 133053122240674) (lf 7600923336363444011038) (lf 133053122240674) (lf 133053122240674)) (node (lf 8120901705) (lf 140752455073840) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099734106334) (lf 101166478753834) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2080563219) (lf 1080987066810892384) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 954868679756480556) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 1153049057083326472) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 140750240546878) (lf 3408183) (lf 3408183))) (node (node (lf 123708011454617) (lf 109955995090960) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259986953) (lf 1144019866924613690) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 855774099891798052) (lf 15906726091) (lf 15906726091)) (lf 3375473)) (node (node (lf 8560118009301034107016) (lf 8855256894083166552088) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 53331750412305) (lf 9371954912317672259668) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347121) (lf 7674611236765148987428) (lf 141303419347121) (lf 141303419347121)) (lf 89620399194136))) (node (node (node (lf 109961364447366) (lf 113262784528442) (lf 109961364447366) (lf 109961364447366)) (node (lf 34638307581975) (lf 1080950780041494558) (lf 34638307581975) (lf 34638307581975)) (node (lf 679963) (lf 1152999579059339272) (lf 679963) (lf 679963)) (node (lf 3187075) (lf 8707908131370195288106) (lf 3187075) (lf 3187075))) (node (node (lf 10330573011789929414664) (lf 83566776221712) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926223028284) (lf 1080980466318344236) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 101164599705614) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 1098992666072973372) (lf 3178821) (lf 3178821))) (node (node (lf 1368103) (lf 1008916274136809488) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1080987063388209210) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177957) (lf 936842191719497770) (lf 16175177957) (lf 16175177957)) (lf 3359103)) (node (node (lf 11879669927) (lf 8855337958876459368472) (lf 11879669927) (lf 11879669927)) (node (lf 132506252353737) (lf 122606553661476) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121131093) (lf 1153019372147982372) (lf 8121131093) (lf 8121131093)) (lf 927831144039825438))) (node (node (node (lf 10671480967) (lf 927848738507571264) (lf 10671480967) (lf 10671480967)) (node (lf 106115288719513) (lf 954855485616898088) (lf 106115288719513) (lf 106115288719513)) (node (lf 1040479) (lf 7674593206973476683784) (lf 1040479) (lf 1040479)) (node (lf 3522833) (lf 1062946276330930224) (lf 3522833) (lf 3522833))) (node (node (lf 7969822190145161576584) (lf 1008893184392282128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1153027620231119008) (lf 1144014369366425654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040927463) (lf 1098966279941685268) (lf 16040927463) (lf 16040927463)) (node (lf 3539285) (lf 8707800059272789360708) (lf 3539285) (lf 3539285))) (node (node (lf 57727112241189) (lf 131949449314320) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 9371873836529263165504) (lf 5302214667) (lf 5302214667)) (node (lf 16175194319) (lf 127555698163816) (lf 16175194319) (lf 16175194319)) (lf 10939219984)) (node (node (lf 16040583335) (lf 756691602709479454) (lf 16040583335) (lf 16040583335)) (node (lf 1098995421161226388) (lf 116009483075620) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872496543863466164312) (lf 8707718976887310499876) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 927848736896958504))))) (node (node (node (node (node (lf 90117) (lf 100066497314860) (lf 90117) (lf 90117)) (node (lf 1071953479747289230) (lf 9371702681051725103134) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 974919) (lf 1062965521542905892) (lf 974919) (lf 974919)) (node (lf 1693419988130267224) (lf 9002947946860493013028) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 26939175854089) (lf 1080969474624847936) (lf 26939175854089) (lf 26939175854089)) (node (lf 105565532897432) (lf 8265006128515753967656) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826975) (lf 792708305234821128) (lf 1826975) (lf 1826975)) (node (lf 3490073) (lf 1153025970023153712) (lf 3490073) (lf 3490073))) (node (node (lf 1269907) (lf 819747494782369808) (lf 1269907) (lf 1269907)) (node (lf 581699) (lf 864791192066850870) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 9002749779680795328532) (lf 16577781927) (lf 16577781927)) (node (lf 3539287) (lf 9003074085033454960744) (lf 3539287) (lf 3539287))) (node (node (lf 57727649128485) (lf 7084261376612771282968) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663173) (lf 1080969471739166784) (lf 1663173) (lf 1663173)) (node (lf 17114718415) (lf 104464342564924) (lf 17114718415) (lf 17114718415)) (lf 113262784528400))) (node (node (node (lf 1006706695) (lf 8053612588) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161333661736) (lf 8855256897381701435422) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1630359) (lf 950373881993625642) (lf 1630359) (lf 1630359)) (node (lf 16779215084) (lf 6567833617236861780010) (lf 16779215084) (lf 16779215084))) (node (node (lf 5704458261) (lf 1008919579315667022) (lf 5704458261) (lf 5704458261)) (node (lf 1423172670715281452) (lf 1144014369366392876) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 106994141370981130044981282) (lf 1062924286098374664) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 9002866889763781591090) (lf 3309863) (lf 3309863))) (node (node (lf 8191210140627843104910) (lf 131948911886352) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 98531217785703672605851654) (lf 1008906380142968886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 1062930883168141332) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3228009)) (node (node (lf 101716168319113) (lf 927825091356885016) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967695) (lf 9372026963314640552008) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107241) (lf 1071984265401319528) (lf 132507192107241) (lf 132507192107241)) (lf 89620398686232))) (node (node (node (lf 40133852274697) (lf 1080963977066709046) (lf 40133852274697) (lf 40133852274697)) (node (lf 7852236851) (lf 8855337962174994251806) (lf 7852236851) (lf 7852236851)) (node (lf 14564368537) (lf 122608297689148) (lf 14564368537) (lf 14564368537)) (node (lf 17249067249) (lf 936842186350624810) (lf 17249067249) (lf 17249067249))) (node (node (lf 12282175639) (lf 1144037463741677664) (lf 12282175639) (lf 12282175639)) (node (lf 17114341567) (lf 927851479636181036) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 855771899660582926) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 140753327554668) (lf 3391803) (lf 3391803))) (node (node (lf 1351843) (lf 8053538832) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 109959216431162) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 1098968479770247204) (lf 15772246187) (lf 15772246187)) (lf 3252619)) (node (node (lf 15704875170) (lf 954846689523875864) (lf 15704875170) (lf 15704875170)) (node (lf 62128917192721) (lf 9372026976508780085344) (lf 62128917192721) (lf 62128917192721)) (node (lf 9445818464107210014928) (lf 792723698397610020) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 878294296917508126))) (node (node (node (lf 5033287691) (lf 131952334995514) (lf 5033287691) (lf 5033287691)) (node (lf 105015777091751) (lf 864783491727196200) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 855771899257929736) (lf 2056415) (lf 2056415)) (node (lf 3293443) (lf 1153051258388316202) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 1008889885857349648) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115691389089) (lf 1144037459110920236) (lf 106115691389089) (lf 106115691389089)) (node (lf 15906676901) (lf 1071934784022216718) (lf 15906676901) (lf 15906676901)) (node (lf 3342663) (lf 140753058463804) (lf 3342663) (lf 3342663))) (node (node (lf 12282306727) (lf 1008919572671741968) (lf 12282306727) (lf 12282306727)) (node (lf 128107668971721) (lf 139646433427514) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826572574799) (lf 936845490254381104) (lf 69826572574799) (lf 69826572574799)) (lf 3506559)) (node (node (lf 11879637135) (lf 9371873814539030609944) (lf 11879637135) (lf 11879637135)) (node (lf 1990867) (lf 14161281084) (lf 1990867) (lf 1990867)) (node (lf 8523817079) (lf 1071957877390688292) (lf 8523817079) (lf 8523817079)) (lf 1008913529518686238)))) (node (node (node (node (lf 1335431) (lf 105557411594275) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 900806791724892190) (lf 1450033) (lf 1450033)) (node (lf 1777875) (lf 950352991003951142) (lf 1777875) (lf 1777875)) (node (lf 2089211) (lf 8781713118765142343716) (lf 2089211) (lf 2089211))) (node (node (lf 1225023080250851336) (lf 1144019869408149568) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 34638710399027) (lf 9371846801737359360040) (lf 34638710399027) (lf 34638710399027)) (node (lf 1585320401457348696) (lf 1153018270757289992) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440927) (lf 1153049059767681072) (lf 3440927) (lf 3440927))) (node (node (lf 1319061) (lf 927833887449874448) (lf 1319061) (lf 1319061)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 8707628896098669903892) (lf 66528037642313) (lf 66528037642313)) (lf 3375457)) (node (node (lf 101716168335525) (lf 8855148807692109463576) (lf 101716168335525) (lf 101716168335525)) (node (lf 1941701) (lf 8265069196502723313736) (lf 1941701) (lf 1941701)) (node (lf 62129856946257) (lf 129753110380604) (lf 62129856946257) (lf 62129856946257)) (lf 123158389325840))) (node (node (node (lf 4765048839) (lf 100066497347638) (lf 4765048839) (lf 4765048839)) (node (lf 16174817457) (lf 900806791725006878) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 1098994318964588586) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902398014) (lf 7674638261661448142890) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14295441557) (lf 1008922877850550356) (lf 14295441557) (lf 14295441557)) (node (lf 69823350956091) (lf 116553870164012) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 7674701293364533772296) (lf 1876163) (lf 1876163)) (node (lf 3244331) (lf 114361557975100) (lf 3244331) (lf 3244331))) (node (node (lf 12953329823) (lf 864791188308672528) (lf 12953329823) (lf 12953329823)) (node (lf 15503843527) (lf 1144014369366933558) (lf 15503843527) (lf 15503843527)) (node (lf 1080992019110232232) (lf 1153025968144105492) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3195245)) (node (node (lf 128105521225897) (lf 83570937135128) (lf 128105521225897) (lf 128105521225897)) (node (lf 8781650092566125265038) (lf 9371900865823608832078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 6272640672762163413028) (lf 132507192074449) (lf 132507192074449)) (lf 900827138058944536))) (node (node (node (lf 79791760605864921497911300) (lf 1144014371850010678) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4093943829) (lf 8265096195010743402526) (lf 4093943829) (lf 4093943829)) (node (lf 1008925627771322520) (lf 129757338239036) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304358904001) (lf 1098971775351881770) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 12282224791) (lf 1144046259834699888) (lf 12282224791) (lf 12282224791)) (node (lf 140200551833759) (lf 1144024264971190316) (lf 140200551833759) (lf 140200551833759)) (node (lf 7047258181) (lf 140748226936846) (lf 7047258181) (lf 7047258181)) (node (lf 3375425) (lf 936856480001851452) (lf 3375425) (lf 3375425))) (node (node (lf 3020234789) (lf 954868679756480528) (lf 3020234789) (lf 3020234789)) (node (lf 99135754527527676485877768) (lf 1080977167783411770) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429734148749317144620) (lf 855775199403425830) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3449251)) (node (node (lf 33538124898341) (lf 1143997876692008984) (lf 33538124898341) (lf 33538124898341)) (node (lf 16174948559) (lf 1004393985495842824) (lf 16174948559) (lf 16174948559)) (node (lf 9445818463007429755056) (lf 8707655926492527198244) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 878301993499017246))) (node (node (node (lf 17043571204103) (lf 139648916504634) (lf 17043571204103) (lf 17043571204103)) (node (lf 7010591510958326464662) (lf 1008898681950535720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056395) (lf 140748226887688) (lf 2056395) (lf 2056395)) (node (lf 3178761) (lf 855785096081817648) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349897) (lf 756691601501437968) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197744801) (lf 864791188308705334) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003074085041038983332) (lf 8781695092272004923406) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359055) (lf 140753461166140) (lf 3359055) (lf 3359055))) (node (node (lf 12282290311) (lf 1008922871206674448) (lf 12282290311) (lf 12282290311)) (node (lf 8560262142083443769540) (lf 8855337980866691924032) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192090831) (lf 101167016443954) (lf 132507192090831) (lf 132507192090831)) (lf 107212584452112)) (node (node (lf 16040468623) (lf 9371900836136794882072) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726248130400632900) (lf 17181179987) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 882795691481989156) (lf 8523800631) (lf 8523800631)) (lf 107212987891742)))) (node (node (node (node (lf 106663500726406) (lf 109964249595948) (lf 106663500726406) (lf 106663500726406)) (node (lf 35737416605713) (lf 1080950779504066590) (lf 35737416605713) (lf 35737416605713)) (node (lf 1777815) (lf 950356289807319082) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 101166210318374) (lf 17114816747) (lf 17114816747))) (node (node (lf 1204243) (lf 954873085252239432) (lf 1204243) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 100059450884140) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 141302345441441) (lf 882806691161735176) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178789) (lf 1071957878330212402) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613777399830) (lf 1144006672784883728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940565910645915652) (lf 7822347328837284118582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108807456308923179341512744) (lf 801722101559345172) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490145)) (node (node (lf 97318121824393) (lf 756688304174596120) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806735) (lf 8265096218100487585864) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 1044939577892864062) (lf 62129856716849) (lf 62129856716849)) (lf 139648916504592))) (node (node (node (lf 13355786375) (lf 900819991971561526) (lf 13355786375) (lf 13355786375)) (node (lf 3959873587) (lf 86869472133150) (lf 3959873587) (lf 3959873587)) (node (lf 6510288969) (lf 122607358148656) (lf 6510288969) (lf 6510288969)) (node (lf 141304358985975) (lf 828760199379959850) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 2080579607) (lf 116561319755860) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 139646432919596) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 134152767569980) (lf 3309873) (lf 3309873))) (node (node (lf 12953329817) (lf 100063611633680) (lf 12953329817) (lf 12953329817)) (node (lf 1646665) (lf 1008911876090232890) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 801730904363253796) (lf 7315742763) (lf 7315742763)) (lf 3162479)) (node (node (lf 8560081976655523119240) (lf 7600878297068635340824) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843434569) (lf 1144027563506466894) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419347177) (lf 828755800930730020) (lf 141303419347177) (lf 141303419347177)) (lf 1008913529116033048))) (node (node (node (lf 110512261111943) (lf 109962102112314) (lf 110512261111943) (lf 110512261111943)) (node (lf 1387172460931465236) (lf 8855446048566051340318) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 761883) (lf 17180647484) (lf 761883) (lf 761883)) (node (lf 17248821441) (lf 8560226092389193351210) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261021641035644936) (lf 756688302966505488) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35738356260913) (lf 113257751363628) (lf 35738356260913) (lf 35738356260913)) (node (lf 7852564549) (lf 747675607495917582) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 140750642249788) (lf 3506497) (lf 3506497))) (node (node (lf 125355601207458) (lf 1144019866924613648) (lf 125355601207458) (lf 125355601207458)) (node (lf 110514274869385) (lf 1080980466318344250) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 101166479573034) (lf 16175177963) (lf 16175177963)) (lf 3187075)) (node (node (lf 59926672416805) (lf 7600959361861928157208) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 122604673794056) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 7674647265562168016932) (lf 2007157) (lf 2007157)) (lf 878307491057238046))) (node (node (node (lf 9961593089371192508422) (lf 900825483422752832) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9076653869361651826838) (lf 8855256902879259574312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321749) (lf 7674584199774221926408) (lf 6510321749) (lf 6510321749)) (node (lf 3293455) (lf 882802288551755824) (lf 3293455) (lf 3293455))) (node (node (lf 7969714099905612644488) (lf 900806791724777488) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197630113) (lf 1008906378532044854) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927719) (lf 101165808386068) (lf 7449927719) (lf 7449927719)) (node (lf 3244369) (lf 1153049060707205182) (lf 3244369) (lf 3244369))) (node (node (lf 1384489) (lf 1080987063388209168) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 8265069192104676802624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16175194343) (lf 140749435043890) (lf 16175194343) (lf 16175194343)) (lf 13086588944)) (node (node (lf 16040583339) (lf 9372026936926361485336) (lf 16040583339) (lf 16040583339)) (node (lf 972894631594852500) (lf 1004396186398179364) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114783927) (lf 1071946878650122276) (lf 17114783927) (lf 17114783927)) (lf 107213658357800)))) (node (node (node (node (lf 2483200005) (lf 131952334995500) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446953) (lf 7084369466302363254814) (lf 62126769446953) (lf 62126769446953)) (node (lf 1827015) (lf 116009885728810) (lf 1827015) (lf 1827015)) (node (lf 17248985325) (lf 1044926379994873894) (lf 17248985325) (lf 17248985325))) (node (node (lf 1220629) (lf 109964249989192) (lf 1220629) (lf 1220629)) (node (lf 4362575931) (lf 954863182198259756) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564909216) (lf 855758700152324104) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326245) (lf 1062947375842558002) (lf 3326245) (lf 3326245))) (node (node (lf 105014166282383) (lf 109955994976272) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369674949) (lf 8855392018564662329398) (lf 15369674949) (lf 15369674949)) (node (lf 132506789388489) (lf 1098979474081218580) (lf 132506789388489) (lf 132506789388489)) (lf 3228003)) (node (node (lf 128104447402121) (lf 819738698689380376) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929432590) (lf 8855446071655795523656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 1071964474192019524) (lf 62129454063665) (lf 62129454063665)) (lf 89620398571544))) (node (node (node (lf 7305658333200028598407) (lf 927848737836482614) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 8855301933377975222302) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973286937) (lf 14161477692) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 1062950678538584106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 3691241495) (lf 1080987068958376032) (lf 3691241495) (lf 3691241495)) (node (lf 12953575607) (lf 1008911876090232876) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 738678309348737038) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 1044949475108126800) (lf 3424567) (lf 3424567))) (node (node (lf 1008911880453079192) (lf 113254932627472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729796874309) (lf 927851479636181050) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 882795697656070180) (lf 15906726059) (lf 15906726059)) (lf 3441009)) (node (node (lf 1400875) (lf 819738703118647320) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 1080980466855444564) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419314385) (lf 8560054952304818077732) (lf 141303419314385) (lf 141303419314385)) (lf 107212585238552))) (node (node (node (lf 109962438189190) (lf 116559171977274) (lf 109962438189190) (lf 109962438189190)) (node (lf 11437512784544503578646) (lf 9372026940224896368670) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007691) (lf 666607515668217864) (lf 1007691) (lf 1007691)) (node (lf 3195139) (lf 9003056036550084984874) (lf 3195139) (lf 3195139))) (node (node (lf 1261056275853262856) (lf 864774695634010128) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1441187619047702576) (lf 116556286296108) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 140749837549582) (lf 15638241477) (lf 15638241477)) (node (lf 3195205) (lf 140751447654460) (lf 3195205) (lf 3195205))) (node (node (lf 10846928731713944436742) (lf 1080973869248479248) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 128107132035269) (lf 123153356161082) (lf 128107132035269) (lf 128107132035269)) (node (lf 1974509) (lf 1062942981286101034) (lf 1974509) (lf 1974509)) (lf 3383707)) (node (node (lf 12819243179) (lf 900803496411463704) (lf 12819243179) (lf 12819243179)) (node (lf 1080987069898670280) (lf 116009886548010) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662549) (lf 101166076100644) (lf 16443662549) (lf 16443662549)) (lf 927848736225869854))) (node (node (node (lf 113810124955783) (lf 954868685058244672) (lf 113810124955783) (lf 113810124955783)) (node (lf 101717107875993) (lf 92367030272040) (lf 101717107875993) (lf 101717107875993)) (node (lf 778271) (lf 828755799051681800) (lf 778271) (lf 778271)) (node (lf 3375385) (lf 1098975073886765104) (lf 3375385) (lf 3375385))) (node (node (lf 7969822190145161560200) (lf 1080950779503951888) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620231053472) (lf 7379562420672666271798) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16577798375) (lf 140748226986004) (lf 16577798375) (lf 16577798375)) (node (lf 3359063) (lf 8707908152260916215888) (lf 3359063) (lf 3359063))) (node (node (lf 26940786663433) (lf 1144046255204073488) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695947) (lf 8855392024062220468288) (lf 1695947) (lf 1695947)) (node (lf 17114718443) (lf 129754721419372) (lf 17114718443) (lf 17114718443)) (lf 13086703632)) (node (node (lf 16040386703) (lf 7084306415907579953182) (lf 16040386703) (lf 16040386703)) (node (lf 729159) (lf 122606552842276) (lf 729159) (lf 729159)) (node (lf 1693419988264583272) (lf 1153025969217847332) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008898686447255592))))) (node (node (node (node (node (lf 90119) (lf 107214597963820) (lf 90119) (lf 90119)) (node (lf 1071961176731369614) (lf 819741997224263710) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 581655) (lf 1062972118612672548) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 1153035864822644772) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898505) (lf 1080971125838446656) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717040758936) (lf 8855301938875533361192) (lf 101717040758936) (lf 101717040758936)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 1153035865627951152) (lf 3522841) (lf 3522841))) (node (node (lf 10671579283) (lf 92362869374992) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 9371810780636921724982) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 1153011674492731412) (lf 15503777959) (lf 15503777959)) (node (lf 3359067) (lf 1153052362060709992) (lf 3359067) (lf 3359067))) (node (node (lf 57727112224777) (lf 7379409281792660979736) (lf 57727112224777) (lf 57727112224777)) (node (lf 1941707) (lf 9372026958916594040896) (lf 1941707) (lf 1941707)) (node (lf 9372026984762366017742) (lf 107762877497404) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 116559171977232))) (node (node (node (lf 2617319431) (lf 13087211564) (lf 2617319431) (lf 2617319431)) (node (lf 11216124826914660876304) (lf 819742001653530654) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 2023575) (lf 1044951123436044330) (lf 2023575) (lf 2023575)) (node (lf 17181868268) (lf 828759099868315690) (lf 17181868268) (lf 17181868268))) (node (node (lf 10268876947) (lf 113262784872526) (lf 10268876947) (lf 10268876947)) (node (lf 1564735) (lf 105557411708972) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1071931485487333384) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1153055656971763762) (lf 3326247) (lf 3326247))) (node (node (lf 8191210140627843072142) (lf 8053424144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 9371954895824997842998) (lf 13893181639) (lf 13893181639)) (node (lf 1080992019110461608) (lf 1071938082557100052) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929)) (node (node (lf 128105521160357) (lf 954846689523761176) (lf 128105521160357) (lf 128105521160357)) (node (lf 8781650092566125297862) (lf 1144024264971583560) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107217) (lf 140753058922600) (lf 132507192107217) (lf 132507192107217)) (lf 107212584730648))) (node (node (node (lf 40134926016521) (lf 1080971125167358006) (lf 40134926016521) (lf 40134926016521)) (node (lf 3422855189) (lf 900806794946347038) (lf 3422855189) (lf 3422855189)) (node (lf 15101272265) (lf 116012436029500) (lf 15101272265) (lf 15101272265)) (node (lf 17249067233) (lf 1044928579018129450) (lf 17249067233) (lf 17249067233))) (node (node (lf 10671546515) (lf 131952335061104) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117023) (lf 954873077803057196) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 936836692953399310) (lf 1876069) (lf 1876069)) (node (lf 3195197) (lf 1044939574134423612) (lf 3195197) (lf 3195197))) (node (node (lf 1368227) (lf 139646432919568) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 1144024264971190330) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1941613) (lf 140748495519780) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 26941055131685) (lf 1008889885857628184) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226540187664) (lf 1144037459111116896) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107210014896) (lf 7010555471708161441828) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 89620801224734))) (node (node (node (lf 1171471) (lf 131954482479162) (lf 1171471) (lf 1171471)) (node (lf 105015777091735) (lf 900812289283031080) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 936836692550746120) (lf 1826971) (lf 1826971)) (node (lf 3326211) (lf 828760199782613040) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394325) (lf 1080947480969019408) (lf 119307817394325) (lf 119307817394325)) (node (lf 141300197744825) (lf 131949449314348) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443547845) (lf 140747018305550) (lf 16443547845) (lf 16443547845)) (node (lf 3375433) (lf 1071986461069115452) (lf 3375433) (lf 3375433))) (node (node (lf 11342766215) (lf 1080977167783411728) (lf 11342766215) (lf 11342766215)) (node (lf 119311039013001) (lf 7600959383852160712768) (lf 119311039013001) (lf 119311039013001)) (node (lf 69826438324303) (lf 1044931881311469616) (lf 69826438324303) (lf 69826438324303)) (lf 3539327)) (node (node (lf 16040468647) (lf 8265096191712208519192) (lf 16040468647) (lf 16040468647)) (node (lf 1728659) (lf 14966587452) (lf 1728659) (lf 1728659)) (node (lf 8121147447) (lf 1098979475154960420) (lf 8121147447) (lf 8121147447)) (lf 1080953531370700830)))) (node (node (node (node (lf 1597575) (lf 105564055535660) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 927828389891768350) (lf 35737416605737) (lf 35737416605737)) (node (lf 1827033) (lf 1004399485067329574) (lf 1827033) (lf 1827033)) (node (lf 2056435) (lf 1153051257985663012) (lf 2056435) (lf 2056435))) (node (node (lf 1225023082331250702) (lf 1144021520621748288) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 34638710399019) (lf 927833890268758056) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457348688) (lf 801715504489578504) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473695) (lf 9003074054247129382960) (lf 3473695) (lf 3473695))) (node (node (lf 10738679956) (lf 954855485616750608) (lf 10738679956) (lf 10738679956)) (node (lf 46734143692805) (lf 8855337975369133785142) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642281) (lf 792714902304587796) (lf 66528037642281) (lf 66528037642281)) (lf 3408225)) (node (node (lf 92919941079177) (lf 711652312061558808) (lf 92919941079177) (lf 92919941079177)) (node (lf 129756332376260) (lf 8855365006862502707272) (lf 129756332376260) (lf 129756332376260)) (node (lf 62129856946225) (lf 134151156957244) (lf 62129856946225) (lf 62129856946225)) (lf 131954482479120))) (node (node (node (lf 9597689991) (lf 107214597996598) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 954849988058759198) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973385289) (lf 140751649718314) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544365527102) (lf 8707655929791062081578) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 116558434312338) (lf 1080980469741125716) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356211743) (lf 123151745237036) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876131) (lf 8707718961494147710984) (lf 1876131) (lf 1876131)) (node (lf 3326251) (lf 127555697705020) (lf 3326251) (lf 3326251))) (node (node (lf 15100813471) (lf 900819985864507408) (lf 15100813471) (lf 15100813471)) (node (lf 13893165191) (lf 900825483422728250) (lf 13893165191) (lf 13893165191)) (node (lf 1080992018976014504) (lf 1153035863748902932) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3244397)) (node (node (lf 128104984289417) (lf 1143997876691894296) (lf 128104984289417) (lf 128104984289417)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074417) (lf 747687702123823140) (lf 132507192074417) (lf 132507192074417)) (lf 927831143637172248))) (node (node (node (lf 79791760605869319544422404) (lf 1144021519950659638) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7852236837) (lf 8855392005370522796062) (lf 7852236837) (lf 7852236837)) (node (lf 761939) (lf 134154579509308) (lf 761939) (lf 761939)) (node (lf 141304358772929) (lf 140748897353770) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12282159239) (lf 139648916504696) (lf 12282159239) (lf 12282159239)) (node (lf 17114325151) (lf 954876376337989676) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 6272631653468280750094) (lf 7047258149) (lf 7047258149)) (node (lf 3408193) (lf 1044942872669356092) (lf 3408193) (lf 3408193))) (node (node (lf 88255274378863047984037892) (lf 1008911876090232848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485861384) (lf 113257751363642) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1639370194860933164) (lf 1062940782262845478) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473785)) (node (node (lf 59926403964965) (lf 7379562404179991855128) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085573321) (lf 950352988990685192) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 1153018272636338212) (lf 16577896691) (lf 16577896691)) (lf 89620801339422))) (node (node (node (lf 43431850270727) (lf 139651063988282) (lf 43431850270727) (lf 43431850270727)) (node (lf 9076653869361651925158) (lf 1080956277062205480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1663131) (lf 6272631650169745866760) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1062950678941237296) (lf 3293449) (lf 3293449))) (node (node (lf 119307817394313) (lf 86864371630096) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115288670369) (lf 900819985864540214) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449944167) (lf 1153049057485979662) (lf 7449944167) (lf 7449944167)) (node (lf 3440975) (lf 140753863868476) (lf 3440975) (lf 3440975))) (node (node (lf 15503646887) (lf 1080980466318344208) (lf 15503646887) (lf 15503646887)) (node (lf 7969930299079227113608) (lf 900825486644019264) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175194347) (lf 97867272781874) (lf 16175194347) (lf 16175194347)) (lf 107212987154448)) (node (node (lf 11476983951) (lf 8855446045267516456984) (lf 11476983951) (lf 11476983951)) (node (lf 102762089264516544363790356) (lf 17181179999) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 936838887815741476) (lf 17114783987) (lf 17114783987)) (lf 1144003926154002462)))) (node (node (node (node (lf 1409359877) (lf 113260637044780) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 86869472018462) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728711) (lf 1004399485335765034) (lf 1728711) (lf 1728711)) (node (lf 17249034485) (lf 140749837746214) (lf 17249034485) (lf 17249034485))) (node (node (lf 10134659219) (lf 1008916280780783688) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665770) (lf 864791188308672556) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345375905) (lf 936849886690279432) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195173) (lf 1098979476094484530) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613777399822) (lf 100059182366736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 14295834821) (lf 8855364996966898057270) (lf 14295834821) (lf 14295834821)) (node (lf 132506789404873) (lf 9002812830075578630164) (lf 132506789404873) (lf 132506789404873)) (lf 3514795)) (node (node (lf 128104984289447) (lf 7084306412609045069848) (lf 128104984289447) (lf 128104984289447)) (node (lf 100949364644900102929465414) (lf 8855392028460266979400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 1098982773421408318) (lf 62129722695761) (lf 62129722695761)) (lf 139651063988240))) (node (node (node (lf 10134610055) (lf 900827140072210486) (lf 10134610055) (lf 10134610055)) (node (lf 7718002739) (lf 1144001175226892318) (lf 7718002739) (lf 7718002739)) (node (lf 8120967257) (lf 1062965522348212272) (lf 8120967257) (lf 8120967257)) (node (lf 141304358985967) (lf 801734196187250730) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1677910023) (lf 1144030864524427348) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705591) (lf 900825483422728236) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892515) (lf 9002947931467330224136) (lf 1892515) (lf 1892515)) (node (lf 3391797) (lf 17181376572) (lf 3391797) (lf 3391797))) (node (node (lf 15100813465) (lf 1144014369366392848) (lf 15100813465) (lf 15100813465)) (node (lf 40136939708425) (lf 1080969471201902650) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 101166076919844) (lf 7449960491) (lf 7449960491)) (lf 3211631)) (node (node (lf 8560118005452542083208) (lf 7822239225953552613400) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535523123217) (lf 8855446078252865290324) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057856689) (lf 765702100633337892) (lf 132507057856689) (lf 132507057856689)) (lf 1080953530968047640))) (node (node (node (lf 110512261243017) (lf 109964249595962) (lf 110512261243017) (lf 110512261243017)) (node (lf 1499191) (lf 1008893186003435550) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 17181696060) (lf 680011) (lf 680011)) (node (lf 141303419248833) (lf 8707800044979138199594) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10330573011789929414664) (lf 83565836697616) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702576) (lf 1144027563506122796) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6778560549) (lf 765690006005432334) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 1044949469739221052) (lf 3522881) (lf 3522881))) (node (node (lf 125355601207458) (lf 927851479636181008) (lf 125355601207458) (lf 125355601207458)) (node (lf 128107132035271) (lf 116556286296122) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941739) (lf 93469226270762) (lf 1941739) (lf 1941739)) (lf 3219847)) (node (node (lf 59927477755949) (lf 7822320290746845429784) (lf 59927477755949) (lf 59927477755949)) (node (lf 16174948553) (lf 1044957718224109576) (lf 16174948553) (lf 16174948553)) (node (lf 8121131123) (lf 8707664933691781955620) (lf 8121131123) (lf 8121131123)) (lf 900809546275553310))) (node (node (node (lf 9961593097067841052682) (lf 900827140743299136) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 9076653868811560468630) (lf 864783491727310888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 8707601867903835865096) (lf 794719) (lf 794719)) (node (lf 3375377) (lf 936845484885508144) (lf 3375377) (lf 3375377))) (node (node (lf 7969822190145161576596) (lf 927828389891653648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 869299194036617376) (lf 1080963973643714614) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7986798631) (lf 87970862825492) (lf 7986798631) (lf 7986798631)) (node (lf 3293521) (lf 8781713133058793504830) (lf 3293521) (lf 3293521))) (node (node (lf 26940786663461) (lf 123153356161040) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 8855365002464456196160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735759) (lf 12349341756) (lf 140203907735759) (lf 140203907735759)) (lf 100066497314832)) (node (node (lf 16040419471) (lf 1143997876692516888) (lf 16040419471) (lf 16040419471)) (node (lf 1098997070630109332) (lf 950356289404665892) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16577781943) (lf 1098968476816998436) (lf 16577781943) (lf 16577781943)) (lf 92369915953192)))) (node (node (node (node (lf 4630683653) (lf 131954482479148) (lf 4630683653) (lf 4630683653)) (node (lf 62125695639569) (lf 7379517371482252951582) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023647) (lf 122606955495466) (lf 2023647) (lf 2023647)) (node (lf 140754267570412) (lf 1062940778772791334) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 46730922074131) (lf 1144024267454660680) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738222026797) (lf 1008906378532012076) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564843680) (lf 882780298319200264) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3162407) (lf 1098976173398392882) (lf 3162407) (lf 3162407))) (node (node (lf 105014031999119) (lf 113254932512784) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026937276696404162) (lf 954863184614424630) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388457) (lf 855765297222090772) (lf 132506789388457) (lf 132506789388457)) (lf 3309923)) (node (node (lf 101716705222821) (lf 83566776385560) (lf 101716705222821) (lf 101716705222821)) (node (lf 100949364644899552838074382) (lf 1008916275747618888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510795824) (lf 1044949473497514064) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 107212584615960))) (node (node (node (lf 1122313) (lf 954863187500105782) (lf 1122313) (lf 1122313)) (node (lf 133052920774802) (lf 9371810767442782191646) (lf 133052920774802) (lf 133052920774802)) (node (lf 8120901657) (lf 14966784060) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099197104318) (lf 140749837778986) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10268893331) (lf 123156242038880) (lf 10268893331) (lf 10268893331)) (node (lf 106115691372703) (lf 1080969471201902636) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 801728704132038670) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 1062963873617641552) (lf 3506487) (lf 3506487))) (node (node (lf 303139) (lf 116553870163984) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 954873077803057210) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846282987) (lf 936838893184614436) (lf 16846282987) (lf 16846282987)) (lf 3457393)) (node (node (lf 10994736881380184383522) (lf 9371765728147973521432) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 62128917192777) (lf 9372026969911710318676) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419314353) (lf 8707628904894762926116) (lf 141303419314353) (lf 141303419314353)) (lf 1144003925751349272))) (node (node (node (lf 900812294652502150) (lf 116561319460922) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11437512784544503480342) (lf 1144001175227400222) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 614427) (lf 7674512142180183867400) (lf 614427) (lf 614427)) (node (lf 3219847) (lf 1153049059365027882) (lf 3219847) (lf 3219847))) (node (node (lf 1261056275853246472) (lf 900803493189845008) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 175926223028272) (lf 1144030862041055276) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 882783596854083598) (lf 15638241445) (lf 15638241445)) (node (lf 3227973) (lf 1062977062656868412) (lf 3227973) (lf 3227973))) (node (node (lf 10847144912192706764834) (lf 109959216431120) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 114912455598217) (lf 1144037459110920250) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 140748898172970) (lf 1941733) (lf 1941733)) (lf 3408255)) (node (node (lf 11879669903) (lf 9371846792941266337816) (lf 11879669903) (lf 11879669903)) (node (lf 696403) (lf 116010289201200) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 855785095276511268) (lf 16443547861) (lf 16443547861)) (lf 954852741804097566))) (node (node (node (lf 13892706439) (lf 954870336271843392) (lf 13892706439) (lf 13892706439)) (node (lf 106115288604825) (lf 1144006672785031208) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843423) (lf 765686707470549000) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 140749300006960) (lf 3408153) (lf 3408153))) (node (node (lf 1269787) (lf 86869471903760) (lf 1269787) (lf 1269787)) (node (lf 1153027619828400288) (lf 7600923349557583544374) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15638257863) (lf 6567779561946705330196) (lf 15638257863) (lf 15638257863)) (node (lf 3424599) (lf 1153049061915164752) (lf 3424599) (lf 3424599))) (node (node (lf 57727649128487) (lf 139646433427472) (lf 57727649128487) (lf 57727649128487)) (node (lf 1925323) (lf 954868682172563520) (lf 1925323) (lf 1925323)) (node (lf 16040943823) (lf 130854233047150) (lf 16040943823) (lf 16040943823)) (lf 105564055535632)) (node (node (lf 16040583311) (lf 7379454321087469649950) (lf 16040583311) (lf 16040583311)) (node (lf 974937) (lf 950367284521107492) (lf 974937) (lf 974937)) (node (lf 1693419988264583256) (lf 7674728330355460833316) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008913530189774888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 10939220012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176731336846) (lf 86865311268894) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974871) (lf 140751649669156) (lf 974871) (lf 974871)) (node (lf 8523833451) (lf 8707908128071660404772) (lf 8523833451) (lf 8523833451))) (node (node (lf 44533509398543) (lf 105564055994432) (lf 44533509398543) (lf 44533509398543)) (node (lf 864792845495894168) (lf 9371810772940340330536) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 12986944728738600517712) (lf 8560081958509419560968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 8707908134668730171440) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 864783491727163408) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 7600959378354602573878) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 6494019607249497178132) (lf 1908841) (lf 1908841)) (lf 3391835)) (node (node (lf 57727649128457) (lf 7822131139562495524888) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712325) (lf 1144019866925072448) (lf 1712325) (lf 1712325)) (node (lf 1974385) (lf 114359947362364) (lf 1974385) (lf 1974385)) (lf 116561319460880))) (node (node (node (lf 2617368583) (lf 139648916504620) (lf 2617368583) (lf 2617368583)) (node (lf 12953460905) (lf 9371765731446508404766) (lf 12953460905) (lf 12953460905)) (node (lf 9076798002143725928598) (lf 1062965521945559082) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089087) (lf 792726996932493354) (lf 2089087) (lf 2089087))) (node (node (lf 117108257235091) (lf 1144027565989544014) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244535) (lf 109955995090988) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 1098953083654209544) (lf 1925349) (lf 1925349)) (node (lf 3162411) (lf 104465953177660) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140077751713934) (lf 139646432804880) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 1080963974181027894) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 1098959680723976212) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342697)) (node (node (lf 128104447385737) (lf 1008889885857513496) (lf 128104447385737) (lf 128104447385737)) (node (lf 8191291231262545068174) (lf 8855392031758801862734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107185) (lf 140753327358060) (lf 132507192107185) (lf 132507192107185)) (lf 864780748853870616))) (node (node (node (lf 40134926082057) (lf 100066497855542) (lf 40134926082057) (lf 40134926082057)) (node (lf 7852154917) (lf 9371846796239801221150) (lf 7852154917) (lf 7852154917)) (node (lf 15101272217) (lf 122609505796156) (lf 15101272217) (lf 15101272217)) (node (lf 17249067201) (lf 1062942977796046890) (lf 17249067201) (lf 17249067201))) (node (node (lf 12282159251) (lf 131954482544752) (lf 12282159251) (lf 12282159251)) (node (lf 12819292319) (lf 1080973869248479276) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 1044923084010487822) (lf 7315726437) (lf 7315726437)) (node (lf 3326269) (lf 1062953972912341052) (lf 3326269) (lf 3326269))) (node (node (lf 1400995) (lf 900825483422728208) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 954876376337989690) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1639371844329750628) (lf 101166211137574) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408249)) (node (node (lf 33538393350187) (lf 1080947480969297944) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027448521) (lf 1144046255204139120) (lf 14027448521) (lf 14027448521)) (node (lf 8892402629997261095088) (lf 7674638258362913259556) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 107212987269150))) (node (node (node (lf 17043571204107) (lf 10939727930) (lf 17043571204107) (lf 17043571204107)) (node (lf 135802102669479) (lf 927833887449907240) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 1062937482117349384) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 801737494722134064) (lf 3350935) (lf 3350935))) (node (node (lf 101715094446217) (lf 83570936971280) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691323553) (lf 1144046255204073516) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 8707718964792682594318) (lf 16443547813) (lf 16443547813)) (node (lf 3424585) (lf 1099008059235991612) (lf 3424585) (lf 3424585))) (node (node (lf 15503532199) (lf 113257751363600) (lf 15503532199) (lf 15503532199)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 13503521126143666995278) (lf 1062946279820984368) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 123158389325859)) (node (node (lf 12819243151) (lf 8855392002071987912728) (lf 12819243151) (lf 12819243151)) (node (lf 1744981) (lf 129756533358700) (lf 1744981) (lf 1744981)) (node (lf 8523800691) (lf 140749837729828) (lf 8523800691) (lf 8523800691)) (lf 1080971123556745246)))) (node (node (node (node (lf 1335443) (lf 105557613084716) (lf 1335443) (lf 1335443)) (node (lf 26941055115281) (lf 954849988058644510) (lf 26941055115281) (lf 26941055115281)) (node (lf 1777863) (lf 1044957720237375526) (lf 1777863) (lf 1777863)) (node (lf 2056427) (lf 1153055656032239652) (lf 2056427) (lf 2056427))) (node (node (lf 10035389090457605750792) (lf 927851485340483656) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 33539064487979) (lf 9371900844932887904296) (lf 33539064487979) (lf 33539064487979)) (node (lf 1585320401457315920) (lf 7674647250169005228040) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490079) (lf 1153051258790969392) (lf 3490079) (lf 3490079))) (node (node (lf 1302559) (lf 1008898681950502928) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 900819989085880374) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129453998121) (lf 8707655917696434176020) (lf 62129453998121) (lf 62129453998121)) (lf 3440993)) (node (node (lf 128104447402149) (lf 9371657641756916432920) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 927851482454802504) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 17181179964) (lf 62129856913489) (lf 62129856913489)) (lf 10939727888))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 131954281685160) (lf 1008893184392511518) (lf 131954281685160) (lf 131954281685160)) (node (lf 8120901717) (lf 140752455024682) (lf 8120901717) (lf 8120901717)) (node (lf 14093884494345342271550) (lf 9002803834970951778346) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1237015) (lf 1080980471888609364) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 131948912001068) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (node (lf 3178801) (lf 129754720993340) (lf 3178801) (lf 3178801))) (node (node (lf 123705863954585) (lf 954863182198259728) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503777927) (lf 927847081589604410) (lf 15503777927) (lf 15503777927)) (node (lf 1925227) (lf 765702107344224292) (lf 1925227) (lf 1925227)) (lf 3309933)) (node (node (lf 128105521160329) (lf 819738698957897752) (lf 128105521160329) (lf 128105521160329)) (node (lf 1712209) (lf 1080977168320561230) (lf 1712209) (lf 1712209)) (node (lf 141303419363537) (lf 6494019616045590200356) (lf 141303419363537) (lf 141303419363537)) (lf 927848735823216664))) (node (node (node (lf 92919001325703) (lf 105564055535674) (lf 92919001325703) (lf 92919001325703)) (node (lf 7852236821) (lf 954849990474891294) (lf 7852236821) (lf 7852236821)) (node (lf 761931) (lf 17180549180) (lf 761931) (lf 761931)) (node (lf 17248952545) (lf 8707718980185845383210) (lf 17248952545) (lf 17248952545))) (node (node (lf 6715326495144419672198) (lf 139651063988344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1144019871287656606) (lf 1008919572671741996) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 738668408241160206) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 1062957271447273532) (lf 3440961) (lf 3440961))) (node (node (lf 11275640994) (lf 1080969471201902608) (lf 11275640994) (lf 11275640994)) (node (lf 114912455614661) (lf 1144027563506122810) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639371844329701420) (lf 792727003643379754) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3506553)) (node (node (lf 59927477723179) (lf 8855301930079440338968) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595529) (lf 1004399483054063624) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662515) (lf 828760198977306660) (lf 16443662515) (lf 16443662515)) (lf 107212987383838))) (node (node (node (lf 43432789811215) (lf 900825483422728227) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651925142) (lf 92367030157352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056347) (lf 6493992579054663139336) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 140749837828144) (lf 3326217) (lf 3326217))) (node (node (lf 119309428072601) (lf 86865311154192) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197695665) (lf 927841584031416374) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274567) (lf 738678309751390228) (lf 7047274567) (lf 7047274567)) (node (lf 3457359) (lf 8560226103384309628990) (lf 3457359) (lf 3457359))) (node (node (lf 127005875298439) (lf 116556286296080) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560226109437932765320) (lf 9371846814931498893376) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735783) (lf 855781796473192498) (lf 140203907735783) (lf 140203907735783)) (lf 92369915805712)) (node (node (lf 16040419495) (lf 1008889887468552216) (lf 16040419495) (lf 16040419495)) (node (lf 102762974726248130400632852) (lf 1004393987374891044) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 1044925280483246116) (lf 16577880247) (lf 16577880247)) (lf 1144021518340046878)))) (node (node (node (node (lf 2483101701) (lf 113262784528428) (lf 2483101701) (lf 2483101701)) (node (lf 62125695672337) (lf 1144001175226777630) (lf 62125695672337) (lf 62125695672337)) (node (lf 2023635) (lf 950357389318963242) (lf 2023635) (lf 2023635)) (node (lf 17249034477) (lf 855775192826740774) (lf 17249034477) (lf 17249034477))) (node (node (lf 12013707411) (lf 1080973874818842696) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 900819985864507436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564909264) (lf 1044936277747367944) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227941) (lf 140749837844530) (lf 3227941) (lf 3227941))) (node (node (lf 10551960982613777367054) (lf 3892674576) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369576645) (lf 927841586850152502) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 1153019371074240532) (lf 132506789404841) (lf 132506789404841)) (lf 3539297)) (node (node (lf 101716168335497) (lf 756688308335345688) (lf 101716168335497) (lf 101716168335497)) (node (lf 100948774286038799349235726) (lf 954873080219074632) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722695729) (lf 140750240350270) (lf 62129722695729) (lf 62129722695729)) (lf 734173610880778264))) (node (node (node (lf 11208351879) (lf 927841584031383587) (lf 11208351879) (lf 11208351879)) (node (lf 100067571941522) (lf 7379562407478526738462) (lf 100067571941522) (lf 100067571941522)) (node (lf 6510288921) (lf 1062972119417978928) (lf 6510288921) (lf 6510288921)) (node (lf 141304358887615) (lf 8707664936990316838954) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3691192343) (lf 1144030866671910996) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 927847081589604396) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990891) (lf 1153035862943596552) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1062953978012991550) (lf 3359031) (lf 3359031))) (node (node (lf 15101075617) (lf 105557411708944) (lf 15101075617) (lf 15101075617)) (node (lf 57729796874311) (lf 105561169854522) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040960235) (lf 90170691387428) (lf 16040960235) (lf 16040960235)) (lf 3342703)) (node (node (lf 8560118009301034123400) (lf 8264961083723387158552) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 62128917192783) (lf 1008922872817385556) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419347153) (lf 7010528450110397169700) (lf 141303419347153) (lf 141303419347153)) (lf 1080971123154092056))) (node (node (node (lf 92369178402950) (lf 113260637044794) (lf 92369178402950) (lf 92369178402950)) (node (lf 34638307680295) (lf 9371954882630858309662) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007699) (lf 950373883738456132) (lf 1007699) (lf 1007699)) (node (lf 1157564758318907584) (lf 1153035865225297962) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1261056275853262868) (lf 819738698689216528) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1441187619047702576) (lf 1008922871206674476) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906709733) (lf 8707628892800135020558) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 1062963868517138492) (lf 3547567) (lf 3547567))) (node (node (lf 15302172834) (lf 954873077803057168) (lf 15302172834) (lf 15302172834)) (node (lf 114912455614601) (lf 1144030862041055290) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177957) (lf 855777398426681386) (lf 16175177957) (lf 16175177957)) (lf 3416479)) (node (node (lf 59927477723173) (lf 8265042148516679974936) (lf 59927477723173) (lf 59927477723173)) (node (lf 16175079633) (lf 140752454746120) (lf 16175079633) (lf 16175079633)) (node (lf 8121131109) (lf 9002812838871671652388) (lf 8121131109) (lf 8121131109)) (lf 900827138461597726))) (node (node (node (lf 9961593097067841052678) (lf 927847087293972544) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 106115288719529) (lf 900812289283145768) (lf 106115288719529) (lf 106115288719529)) (node (lf 778319) (lf 747672308961034248) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1044931877553012784) (lf 3457297) (lf 3457297))) (node (node (lf 7969822186296669536392) (lf 954849988058529808) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231119024) (lf 100063611666486) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6912794663) (lf 855771900063236116) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 1153055657777070142) (lf 3391829) (lf 3391829))) (node (node (lf 22542605918217) (lf 1144037459110920208) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 927847084408291392) (lf 1663051) (lf 1663051)) (node (lf 17114734831) (lf 104465953980478) (lf 17114734831) (lf 17114734831)) (lf 107214597963792)) (node (node (lf 12819161231) (lf 756691601769955358) (lf 12819161231) (lf 12819161231)) (node (lf 9002984002601856041108) (lf 1004399484933111844) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1144050111280365750) (lf 140748494700580) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 878307491728326696)))) (node (node (node (node (lf 4630814725) (lf 8053424163) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446929) (lf 7822239229252087496734) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826967) (lf 950363986388828202) (lf 1826967) (lf 1826967)) (node (lf 17181917428) (lf 140748628918310) (lf 17181917428) (lf 17181917428))) (node (node (lf 5704425491) (lf 1144024269602144328) (lf 5704425491) (lf 5704425491)) (node (lf 4094124077) (lf 1080963973643681836) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 936823494652952584) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 140749434224690) (lf 3211559) (lf 3211559))) (node (node (lf 8191075032088930599054) (lf 116553870049296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 128108474212521) (lf 882786895388966932) (lf 128108474212521) (lf 128108474212521)) (lf 3178857)) (node (node (lf 97318121808009) (lf 864774695634173976) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912858300615) (lf 9371954905720602493000) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577312605488242360368) (lf 1062963872007028816) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 819744752580083736))) (node (node (node (lf 40133852209157) (lf 1008906383028650038) (lf 40133852209157) (lf 40133852209157)) (node (lf 4094058533) (lf 7600959365160463040542) (lf 4094058533) (lf 4094058533)) (node (lf 15101272277) (lf 129756533555308) (lf 15101272277) (lf 15101272277)) (node (lf 9445881518900173848766) (lf 855777391849996330) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10671562903) (lf 123158389522528) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117047) (lf 105561169854508) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 101165808336910) (lf 1990819) (lf 1990819)) (node (lf 3522871) (lf 140751448506448) (lf 3522871) (lf 3522871))) (node (node (lf 319523) (lf 123151745237008) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 1008916274136809530) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 1062939682751217700) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 10994736873683535806474) (lf 864774695634288664) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 53331750363153) (lf 1144030862041350228) (lf 53331750363153) (lf 53331750363153)) (node (lf 132506789224625) (lf 8781415881189735350308) (lf 132506789224625) (lf 132506789224625)) (lf 1144021517937393688))) (node (node (node (lf 109962438312073) (lf 123156241842234) (lf 109962438312073) (lf 109962438312073)) (node (lf 105015777091763) (lf 819747494782402600) (lf 105015777091763) (lf 105015777091763)) (node (lf 1007643) (lf 738678308946083848) (lf 1007643) (lf 1007643)) (node (lf 3227907) (lf 8781713122063677227050) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 927825091356721168) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223011888) (lf 1080987063388209196) (lf 175926223011888) (lf 175926223011888)) (node (lf 16443613413) (lf 1044913185855340558) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 1071984262045827132) (lf 3293509) (lf 3293509))) (node (node (lf 10847144904496058220550) (lf 1144024264971190288) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906181) (lf 131949449314362) (lf 128107668906181) (lf 128107668906181)) (node (lf 1957999) (lf 101166882226224) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 16040468651) (lf 8855364980474223640600) (lf 16040468651) (lf 16040468651)) (node (lf 1745107) (lf 122607358967856) (lf 1745107) (lf 1745107)) (node (lf 134706416615636) (lf 936849888569327652) (lf 134706416615636) (lf 134706416615636)) (lf 954870333990141982))) (node (node (node (lf 13892837519) (lf 1008911880586788928) (lf 13892837519) (lf 13892837519)) (node (lf 864792845495894168) (lf 7379562412976084877352) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827023) (lf 7674611221371986198536) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 7674701315354766327856) (lf 3424537) (lf 3424537))) (node (node (lf 3959676955) (lf 1144001175226662928) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 7822284278442500816950) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 828752501322055700) (lf 15638257831) (lf 15638257831)) (node (lf 3473751) (lf 1153051260938453072) (lf 3473751) (lf 3473751))) (node (node (lf 57727112241161) (lf 711652306961285144) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772278987) (lf 9371900858127027437632) (lf 15772278987) (lf 15772278987)) (node (lf 17114718439) (lf 134152767930484) (lf 17114718439) (lf 17114718439)) (lf 107215269134352)) (node (node (lf 855780697633505422) (lf 8855193846986918133790) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 729111) (lf 950373881590972452) (lf 729111) (lf 729111)) (node (lf 13872496543863466164312) (lf 8560226089090658467876) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 107213658980392))))))
set_option maxRecDepth 524288 in
private def p32261 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb1c789503b8c12298281cc2bb05f140de306861ea06b100c1a5503387ae125a810d0211e2140c638a87631f9540be21983bf09113fb636586d30eb61c5434387131fda044a7e4cfc901661c5c08986918dae1a42816c46f0c3d40ae1268dd8a053096c35dc74b0d75409e38790258e9619fa7dac75b1f69408e304900520433cac7e54fa99f52044a80fc6cb0da61d6c38a86870e26044c80ec4530915406e121875b0d6e096a7e2c2af1f8a3f4a7d2cfa50eb1406633d8fd101ad405e1bd90158aea0e92809c481058a0484237863aa02302dc159900ca01f12041628f129fcb3f94343500d886e11d407f8ff70225402e309861109853f6e3478fdb05b540261ef83f4a00f0c541f8500581761bda801c3f50136035a800c3df07e13ffe305861e9ffb1c543894fe78902182c7f34ffb81560fd27fcc097046d3fde79880d69feb02cc37b4ff38c161204166863a98bb13e426b8c5c9fe3087c2bb8a6c9fdf157c2cf4fed87fe122a7f5c2331d3d3fa62bd857f09853f9e2bb86388cfb11cc1ee80b3086e11ec33e4e998c1618ea2b7c2331d3115a62b4856f09853f8e23c8fe29fcb1d6c3854fb588f23ed215ec483057a032c0904fe389161c2c3ad8fb58d0e1d647da4fe1826a04327dbc43107ba3eda35fc6d70d7d3f7e78a82d91fbb1c4c7edc7150da53f663858fd78eb61d627eac55b0c413f4e23c85eb055e18aa7e8c09b02193f3e3858f149f9b02ac0864fcb88f217ac15c862a9f9310dc2454fc78c563f163ac875b0d960b627e1c0a500253f0623e849a9f7f0c941b94fb987ba11cc7dc4fbd9e860fba37bc47b055203fc089467d87de1bdc3ab86890cfa1c3408880d5010a12227dcc0a31f71094e11982529f770f742158fb987de3d0c78a4fb787de035c37b87570cf93ed608984070c553ece27c86389f631c543474faf846635aa7d6c5fd1f571c4c38a874e9f530b647d3c6871f4b1d6c365426f818617cc1374fa3855a35da7b7c47d1edd053600f814c9f4311041f94f9f862a0fca7cec43d01b51a76025866b8d3a1d4c33545058a0a140c2134f9b8be618ea7ccc6430c7d3e5e3a785298e2a1a0a1a8c4db06a214a229dc53b03853e562da84d709fe0654292473182921cc27c9c5351ec701840df4c6582ae31947b1423b8292173c11d46df8e121b7a7bdc6c50d253de61c284709eef0c9c1b94f71870611c2784c5330a9932d627d84c2996316242a44caf8652004a2a4c5310a9132560ab8f62991f11042134c7989ae149262ec5a30a4d1c8e3a187228d431d6c3a246618d5619847b6465b8cb6001a342c7430e59134e18084d307d20c4a334c6690d091976271815c899300e421342358e561d54358415d828605420abcf7d192a050c7bc865d028632d40ab8c8f193e31746558c7e82af069465884c9031631e427881730d4219740a182350466055c27184e9196632bc1808cab18fe14cc0ae84a30d3e1d5438c4cab9e16050c0e14c8582863dc262ec28d1956097c11c82370b9e025c65a824f18b91cc604b8f808a9f153c333c6670e611b163a9869c8d4304fc63c8f7d0316325232ec65d1ef905560a184e702a9196634e86590e52152232ec65d191e050c0ab84e7196a090c64f46618cc21a8232ecf77190a050c0ab84dd09c632c465985971e1219740ea8c9e8cbb05cc11186b10cba1b141518c9e9e133dec62e814302ae12a47848f77190a327c1698c9504be32aa357c69d0ea61aba0b7c4c3002605bc26180130bea03341394f7b9f223dea354c7550d513e462738f8f8286055a7c6c30509d20c727c5c14309ba0542353c7530d4d31960858c649eef050c7bb4f89882609ca7c3c009065202b422483729f0b11041fa4f838e861b727c0c5cf04793dfe0ce8f7d8286053a0a9c14309d2054a34bc7430d2d150e2a181c29ef732d41278c9e9ef3139c0ab4f77829e067464a471b8cc21c6c2514f758a963dce35387530e513dc611c84a902ad3dbe21f84989edb0504013815e9ed719d47b4c75b0d0d3d9e270861c9ecb1024345874b0df93d8e6398c9f049631727b0c149020608f27afc24d04a2316a690c2511a413d7601284f102bd3d6e537850f15913d660db81b109ba148a7abc5e30c023d5616e8f538e921d2c367449188fa124c248863908d60e924ffc9ff13fa29142868a429ea3180c1a68f4f8e9a280639f86e893ff3d3c500850b13fd3d3e287851114b114b62dd852b8a5a12942954f4d88fa0f7c21f8426875711f41e4837b074d047e080811e86bf11fc1d5435186be0d442134f4b8a7a16121bac10500250dbe1ba840f06dd14fe0a184e902ad14f629f853d08e13d2622480f69e8f040c0094f45889203e27a1c70d1e831d5c37b4f3f859a2d12200c407080218aa79ec47f064a0dec1e383a687570c941d54f3b88fa0f4c24b4f3986f60e3279bc5d104793cd623d843d0166045c799c0db1e631a1c3ad867a9e5f11ec07f8609022a3cb63158f2b8d1e03ee38a876281e303ec20980f09e5313b429a8566820b031408281269e4f13642914f2585360b62791c5550aba130a790c23304b53c7e05180d89e3b01541b84f1b887a17f278cc1291e253c5e1568f109e2b11d4215847309153c4e08081209e2302ec0894f0f88ea0f0c21b848e9e1b10dc2434f0b8976129c0ab4f09812e08ea783c13d0299) (ReplayFast.packedGroup 6 0x9ac212826ca06b02cc7db4f85a06a17e2534c3f501f60af44fb8a6101fe29ac23a8a6f1f0a29a44c880b31ff629c42f182b70c123cb679681129ff717cc5f04a699f0a0fd407d82bd13ee298407f8a6b14de10d413c82f90c8e29c415b86091fc611cc5348e9981563a627c2c3f5057603ea74cc0c3088603d25f0c4810c8e3a621facffb132229bc21e8f8513ee02cc5318a610dee1a1c3ad867b01ae0fd45f0843f014629a25f0cf8513ee3fec4c880b314c6298437b868f0e2a1d8c154847b07ea11f4537904517c13fee7c289f707ea298c537844714c20aa479286cb0d9e1d6c3a586870e921bdc1ff84070bfa174c2ec8ffa9f0b0fd423e903d01f50fd65358a6f14c610d423a8f8513ee0fd44c880b314c20aa437b901f05ba1a1c3ad867b0e16036c247808912010fd67c289f714c611d453082a901fe0fd42218a6908e63fb479243f581fe298c1548a6f086a11d479286cf203e3fb43a5840708e61d2453485fd07be02ac2e983f49f0b298c23a80fb0906032c7898a61054a3e1482dc7590eb641663658f24a097178c1558fc6a063044c810cfa705b93e8e7d282da9f0b03ec53782a505962f8653885e30c1218aa52fcf410e8d1fce2ec85fc8fe30f7c7c246c3852e1ae435bc7570d85046e3ad86b681f7046c5378a5f0bca1fc43f98be1026e04ac0998a6b13ee24044c88435017603ec53884810c8e182c30f86210ba6137c78d8fa3054a18ec31e8e6b8af6336a07dca5f14de046c5f08133132204ac4fb80bb026e29ac21a84751202179415c8fa30c024084178865105d60bcc5368e6b1e1e164438980fb0c5d40865378a5f0bca046c5f08133132204dc535812b13ee240421a80bb05723e8c78d85d308ea187c530860501fe40827d1c4750e8a1d243a7875b0e961c54343870f0d06045c247808501b52f8608d8be114d611f48238653088e0a146c04be182363e8c53886470c162f844fb811b14be298415982c31b2d3e8e537843508ea297c7d189f701760ae4818810d0136412c4c880d720c219ea825c10d013629bc21a8fcd14d23ef61ee84731e2a17647de503194be0ae407e8f1114c21a3c30490309f4729bc21a8a5f0fe21fcc24181011f4604344c8809b016e035c33d867f0eb61d2c3ac870f20963c541528a691e2602a4824c0c90025403e2fe86a18d421ada7d1c101090611e45378a5f0bca02fc7e68f1314d20a9453085d90c1217f43158eb99fae1d1237dc75b0df6102266dc5ed0be2130a5f0c12b0902403c16284250c75046e52f8a6317c2046c09689f72092297c5318be1023604b44fb82ad026a0a1c4c88a6f0bca3ae453090050d0e1d6c3a28f1b0ba6336a08dc11b14d529962ad86228237046c52f8fa3132202dc1438a6f086a298c2f2890114ca0abc538864314da08bc10f8f0f1cd240ee389870f0e2a1d2c3a7867f203b3c6c12780d694cb298c7d189911202046c5328a710c8629b410f8f0f1fba0b72532ca5f14c63e8c4c8890114ca1d6c3ac903b1fa5299605b8a6f086a17943a2867b0e163c6c7ce80d71e2a174c021809b14d240242208a648237297c7d18991050e29bc21a847514c6179408d89f7055a3ae466d85d31e361d143a4875b0e961a1c387901d1e21336e30f860b059d046e52f8fa3132202dc1438be114de298c2f2890114c20a9c75c811b059a336c53890590eb21d6c365867b05ba020c7ce4fa397c224045318a5f025227dc1568a6f08ea10d405d901f05ba087c5368fa30c8629c482d90618eb61a1c3ac8f1120bb117c7e5505b94de10d452f85e50e8a1c2c2fe8f150ba629a4829c3df0156408e22183f49f47298c52f8a6f17c204a44fb84350bca298480290230d0e29c43ad860b0e8a187c6bec5d30bf9357e23e83d9088a125a5f0d053050e36045f0864f1abd2f865358a5f14c62f844fb82ad14de11ec8298991087a02ec80f82dd050e36047d185e520b603f478b82cf0d0e190c31b875b14da35f43a285910c01416e156847b0176043480c809b0eb6035c343867f1e221d2c229870f0915414e8298a6b08fa111c24d8be113ee297c53190498c8a4124538505394be298c5f089f7055a29bc23d80bb086a407c16e85e520b6414c538864314da417407e8f170d0e1d6c3a2870b0c02166c247505d94c6297c5378be113ee0ab423d80bb086a407c16c85e50fe241743ad86b7029e0a0412d905f847e34d2829ca5f2093408c5304f19813635de23985d91f75357e4808a6314da08bc10f8d5e97c3297c5318f19050e26445f08a7114c20a9c1668d7697c3297c5378be1087a02dc08085e5055e40643ad875920911b5636b86d49e33120c82984471e32126a829ca6b090602fc789810114be29bc2f2905d0eb61d64829905988ea416282ec70b1e2a417282dc2811b01415e3b086ef8e7e1bba78cc0bf09063c64223849914be29bc08085e50c8a193c5388a6d20b61d643ad9057085e41767e68a68a0b711e482cc2a52091415e52f8a6f0bca1d14300850b07a6299282ac04301b5414e1668a709cdf08bc73750518aea0c941bd83a4a09f1794790504d88ea179430482b50c563f64245504b88f229bc2f29049a07618aa823c65309354116322849aa08710e4820c50b0c0140fe23e812d20793c7e0218f1e857b040415e448788660ef42434ffb94d20f7c7fd503d8196)) (q (ReplayFast.packedGroup 6 0x3a2c2228367092d0f3655f80fb157a14344cf8919045e010410e83cd00be14ac64343cd887a11f422290d30e921d3c3a587150e761a0c8288499075e167c1e690caa0a304b482880daa1a718042f190cb8c8a2b02864c0cb218f0b1c093c483024d43162398fb6a0a302cc50450178166403605180d6a00712048284f0d864e109a75dc11108ba0e5a737c0090159385621b847501b6409c7864713875e0ec480b8ab68cff10dc23a80d30e2619fa2d2c0b32019053e144814e89173ae42fe414f9576053c20684110916112c4cf80fb156a2afc2888e6f218a169470a8ac08b4b2034408860b0c7215d42b48ab70c3a0ec42d185a51d7539be4cf80fb156a011c55f85111c2a2b04321852b00be325a70ac511086e11d42f186010e921c4e3a5870f091e1ba61df891889172afc55d848b08822ae423986e9133d122e2208ab9157603ec4cf8abf086e3c5438987150e9e42fc5608643157a0d2628690c8829f267c55d834901f62afc0a78ab909162af428683df086e3854389870f0e2a1d2c3a7867f200538567878918891710dc23a8a710136122c24783af0ab60c541c6837b156e0ee448c448b8e1e1d2c33f80d3008224620a7c99f15760d240a78abf1c2a2afc07d8abd0a1a11cc21b84752196122a70ac6431582178c8308aba82a312c4292414f81f62afc40690c715720c640a8814f157a14347608de70a4a13fc70a81751cdd0c661ef85dd06313ece2f88fb2829f431c55c880d14e202a40a78eb51faa379c306823f047a3a5a868c61f0ad317742ed8568a19f178c2f28ac1152a43363058f9aa1971c4c38a874f2193176430150c788e61ba63748ac1217f178c83046e98c16028c2ec8fb7217e02cc54a8f9b14110d2607d899f157e2aec55a85110dd20d2455c46e9956a2afc4cf80fb0dd23c522a8c55119b5431655f80fb156a14442958ec0a18711fc1928426a18309446ed50bf816e3eda85cc47d07a612621e6c47d0ac62adc1e684988dbb08742cf46858d0a1b72819c47d2065297e26e85268dd31c4c38787150e961d3c33f909887e3297c301434987be011c21e90b9080e100c06d86810d061cfc38a86e90e9e0d24301830b0ba60fc285ec73f08061ba41a55099887a011c2889098a17711d424550b987be10f428890b70c0210143a6874f0e7e1c5437486830692034c185809b07e542de21e80470a2242d606d8f970c0142ce1e4838ca16315e41d250038c02180c20385d3200542be23d80b3022542b67a982d6a157409406d50a99f4a0b72853c09b2011429636582daa147183c30684c2a14311bc31146e78e961b9a84fd02701a5427633f874b0d9e0b6284dc55f0401426684280daa09711e48254fe78c863f9a530c60b059a2982825c6092095126e23e864f0935425e30087450eb31d6c23c87590c55422e2408577211542563048479056a17ac3154fe39fc6424e1ff83fd1e5912462ba8490a12317cc240855f05921902847c4350c120adc7f1508d8bca18027cdc48305963e6a845c2cd0c791a1e3048479090618ac31482a50ac61a1c09243ed87ba0fb2844c483088e04bc24d4fa99f520b7a287c50f190d421e2ec8fb6a06311ec8185085880e1802841c53719b542062868511158d41fe190834aa0fb0c8455b507b807a246410e808ea0f33cf455b4663800e1c243314fc988f63f2283bc0b301ad408e1ef9022a0eb010406d4f1188f60ae47885051875e0ee48288ab6a0e717842f2842701862a52838c0f101e6030c1405015864a40524fbc42301e51b5e300856313ee1d3233cc6d70cf1037607d805f01ba322a375c75b0dd5401e10d82191245037602080451341034e06e83ff01a53fc63278d5e94c312045304fa981ae3e7e81286ce9f330f7c8034a7187be3e7a536c5110872011419083b50695299e38b8a638daa0b7a530c6430aee18f24fbc59f0e7b1cfc39e49918ab61872480c50d0c010c6618c83f08d1f1b2c16e468780fe2ada1fac47b1f5103ee53383f5026e03ec3478a710be6299c23e83f514c62984096813513ee24044c882a901661bdc343875b0d960b747f8821f14da0b247cc506f855202cc7d3c2d91f4e1bda347ca6707ea04dc347506d8c1240f615b8f2d88f23cb2537c43d20791a3e53785e308f2299c1fa8a6314c21824155862b0ec61c54347812d026a27dc7fa89909f8f297c2fe4a6b88f23f1a533ca6701f629ac5388ffb857e3fea535ca6b14ce11d41fa8a6f0bc604ac09989f7132202cc5308609056e03fc796506b8a160d2a82dc65104560bda534c37b08e1299e535905b14d2299c530506780ca022a533c0fb0be61204531860b0c8218ec3218a6d20ce299c15489f70202032c093906983f60a241394a6794de10d423a858314ce0edc24787130e2a1b4c16e8ff11201419e537843508ea0fd4094890113ee0f0c15480ff091e1c2c2c1875b14ce1a1c0378114a0cb0ddc2384a6994de29ac531847514e2178c5308609055629a280ec7450cf64072831c0790025418621a8f150bb23eb282dc0fb20b60b24538505b854a29bc5358a6308ea178c530860914d3416c31543f594c20fd407d82bd13ee29a423e90470ca6111c4c880b320c23fec53882b71b2d41861fa80fb057a27dc07f847b14de0a9415f811314e21a3c2f186090e2a1d8c315503d81ae09b67cb85fc84d7) (ReplayFast.packedGroup 6 0x3da43759149025a282283ec5e320f94526059914780de1d5289fc6ef0d1944461e68919133e44fc55a83db0086444455f5145a14611c289fc99f15760f341d7913f133e2aec1e69145157d444655d83cd075e267c21b81bf0e1e40943858fd70276040403f9110a28b0ebc21b81bf0e1e409437f91411572450e5388f990136174c87f5141875e441a89fc441157e2ae4883c437220d44f67a0913b8bb20faa888d10122222a5287fc0d7218f101c2fe507d8ac618a2828c50706e10f36863812d218e43fc327911f15720f7424b840f133e24647f88ab500862afc21e8a0908f602cc83e8ac10bc60f34828513988d644de18e838ca0fb267c86390ff157e3fc455a89190086193c88f8ab907ba125c2078a0920fa2a54208860b224d44d67eb86e4a2670e54898c45b0c5144be22f862aa25b3da47eb905da0ba3c4287fd0c7025a282455e899f157e10f448c90ff156a010c285911b152a44ac56091251572447c8698f9720a144ae322860b225317cc893c2c90c7543fe863812d1412111489390ff1571449e55f814f0c8a2b04892c5e3133e448e0599120a0f301940379078a24317640518a6ea23f10fc24b507d887a02cc23d85e522020f3633d86fb079a41f288ec5e30c513f2e7e58eb91f25446e8808f972119446634586ed0ea9445620280daa18f2aec48c90c7156a0efc09d899f086e2afc88a81bea22f18741be85dd0ad2336c31c511592322ad41df899f0086040421b870b0e1e1c5c7eb90250cf2419e8808a9520ce44421a6c50b0699435e2028346869b0d341a5830b080a100c06a85f90136435a889c5450b3944460658127054a0b2c5528ac1221b1824882c5e30c55431e886813b1576440c55c90c707db11cc2ad899f086e24641dc8ab706f60e3485d870d1e820fb2863c47301ba1484080899f086e1224386870f1e824094882803d22022a54065911100ca431a888c473133e10dc24487170cf2022c48c50a78ba6429a887c325074d443688491031571442e3058656a2132aec48c8abd07863cba883c0a321c944161f6836ea207110487f5101816e036a87fc10b14e143f622d8396a1f7142c7c24757819a1d5a87cc57907513d0e78a8f4307d543de7988110a1eb3f6485d50e588e64392835c32120d543ce0628012a1e310dc0df50ef8826047a876c37b074943ae30482b31e5943a622e8396a1cf13347834f2f957e3cbc239899f086e4396244870d1e823eea871c4891e860fba870c5450c49437e305863c8947198c25150dd8c1218aa860c6452181436e0b18206a1b3058c13950158dfe4054826830b21af174c1fc50d582c606da865c0db204a411a860c5f32173182c31d50b19f5606fa847c5ff08060d12826c50b0c05411e38781bea05f3da480fc70b037d405637386ff0a160d142018600a00f182c31c4fed8ad218e27ddc5d907dd3d8e1bd83a69ebb0a940b1826a87db0c2c05183ec9e5f028c4cf4ebb864a0daa658c0cd0eb700cc2134757818e004a3aac4771d751d4e23a901e8e9711d47f6437589060dd23a4c0ff211d1d0e2398fba8e7f10d48264737856e3cba399c24f21811cae1e790148e4f0834803471d88ea40ba0a6c4d502991c662638cb08e2b04fc7b1448f82fe3d7208ac47b0229056e09f815a837f11d4247415f827e057a0a0c141037d06f60a081bc838305040e0430f86020c3a188c30106210c4e1808312872f11dc1cb43ef87ba0fba1f5c3dd07d5123623a848c8c5711e4315411988f60462088c47b0221045e23d81168c5b11e4316462988f218a2318c4790c610e7623b839c873711dc1cd439588ee0e521ccc4770731199638a86648cbf1d0c32f47018eaa1c0232dc7550cb51b6e3aa86da8d2b1d5434a47098eaa1caa33bc73f0ced1b8e3a586e28dff1d2c3a446c98eae1bfa35ac7570d6911863ad84608d831d6c36043238d920c8a383c6c90e6d1c1636487268dc31b2437046f58e121bd2339c7090ce519b6384866c8e071d4c39946718ea619c2251c71d09451c0638c84a288c31c1423046ff8e0e1182204c6ff08111bf638184088dc71bf420446658e021022191c6e30645001e33280068cbf197c00350458bc640f630480ff2079058609f8160890f11d42434ff98176044e23d8112891311d42444f9988823e627d9c10102523e8605f81208c5f11e43174f938bca3c6a78bc47b1e2d3e062408fb29e7705247fc4f3787be3e82789c4812089322e23e904689a700742694c8782823e4a08fc483023d31ce0a48f808e77052479b431d860a0c7204cc3e5013105c60a28170893b11f424e449988fa126224bc47d092d0fe61ef83f887e70f7c1f943f787be0fda1d3c47f074d0cc618383308387051c0e143a988fe0ea21d2c47f07490eb623f83ac8c8312043204639890218e231ec4810c79055e0ab8c72847b052411e4237829208da11cc1490471049624181248d07120c789412189060482091c483024518ee240863a8c7f120431f4543888a42e215ec12b057914ee0a3853a8923051c2a1414f888a3cea082c4830209037606e814e879b11f41bd90b081bb267c07d8abf01ba24640208ff100be193c635864f123201047f88ab508fa04b450480b307ae42dc24b8cb70bc2178c20783b51582124455b40dd957e11f44cf80fb157a14341e68919045e010410e80dd1916))) (q (q (ReplayFast.packedGroup 6 0xd2455a8abb157211cc215880f10163c54385870d0e1e1c5c7b486eb1e821bfc373867912320efc55f8f2f06160c342ad8f39156e29b419085d907de4494504806f013e1d5420385f9068201a2892c12901b93cbe55c8abb085611cc78a8f2f0e193ce61e58f389f0b01142888f84a233037430185fd0a22179407d827b15293d8e202832102222adc0328f62a2132aec55c8349156a2af48848abea22f059401d510988e6121c38786ff0856176482650dd8736020c2cf507980ca020c7f783ac9f0f179454a43518bca41821a4c34915762ae406e880d10220d4401e805500a241e47e1880d10223d1c06e8449002602f404c80f50502097c7d98f86a0f3037401e81291f0d41b6037808a9f0f282448c83d520f23e1c1dc91409f0f11cc21584890e2e19e404543519022203406e83510a422ae483683d51f0d41b606e844920da03cc21183d506e541b606e844908e610ac40688110252282448c83d520f20dcc1b7841b064a0c9c18b8ab721460ee424490dd07e31bbc3884351957211cc215835107e1400e202839687e32ae406e880d10220f54801809b1f0e141c55f85d907e20fba7c3cf871f85400e22490709e5f44f455f43519572037448c8129141241e42398abf06a2400c88b4351957e0f542ad80dd089211cc21584890e161c343758f4122120374224880d1022108c210831f082a106c1928327156e0e5c1bb838d062e0d4485190dc86932af406e844915762ae4239842b12320f0c8368abf09123cbc385870f1ed21bfc552911901e601541a480faa233037406180bf152a2824842c2b301fe3fe2836cab901ba04a45048abb157a24641e1842b08e6122438b86790e161bac7b480dd20f244648369084a2330f1c55b90d1158212043059119080a044408b80fd08ba0a941cc855f0c820e0420b8470a2334344560839b0eaa424405d8a94a10b2aec48c8abd07862afc215847309121c3c37f870d1e821c2c3758f69210a445e5608749154942168428ab7064a0dec2c183a4a10b182c240907901ba1124406881121ba141c842910986da0c2c89d5085863e42143aa50dd86e60c7c20a83291e8e41941cb50d18ac60e6c1cc840520f71174088506d80aa41ec07d50678566413a797c42b013643924cfc645219919fe21083ac8a07182c1a6c6432251088e165812081bb088c281834d01ba170e32783ed87ae127206ecabb12320fb406e8441156a0efc4cf80430a0606fc38790250d6624644cf8abb07da03742208ab5077e140c55f8811101a0d3420880430b862b040df870f204a1b9c37f85e320cd170e305864321a218e206ecabf07da267c55d8503069a088c406881101ba170c07e846f0202040c5048aa5016619fc56086430ab618742b48c730c7217cc54a82831f5d19fe2f1906c81bb246406e83af077e0ee455a8ab70a420c5475d45c3933e2afc1f689191576140c2e18ab500863cbc56085e3037e19fc387809b0dfe1b9c81290669e5f0fb41ef8503069a203440884810c16190c238855b222d170e4cf8abf07da2aec28182230b862b042f18a71037e026c385870f1fae409406b80af016628240908aa5054a43722e1c503069a037429083ed101a2044321855b07aa3e642b485c287db2aec55c8503069a3cbc1d783eca1a7176455f468788d6188a281c99f087a2afa1a6cabd069a140c1118f6f087e1a1a7a7c6ef0ec218ba343c2231f822afc88c8919133e150c1e48ab5156e010c285832121a63d3c1a5450395722af41a686870822140c0808a0908de2afc8848ab50a16267c48c80432236449454a8ac10c8a449a281cabd069a442455a899f1232010c1118abf0a161a1c209911b152a44ac56091250a062822343c99f04462afc8848ab50a162464021911b152a3c4c56085e30932446489283c914122adc0658321154a0d2c89a8686a213088c2a14fc79f8e0fba1a6cabd223224644cf8abb22122afc0df870f0dfe1b9c8129143156a010c1a651498136198a8a1c99f15762af488c9109157e06fc38790250dfe11048a15109a2122ae27a6c2b7215d0cbe1978f4ca2832adc192837b0af20e9288cc3af044624641e183c11576433c55a5115872a415c3145111a04a446203dc07b023d443e1e7910ea19f111424c50ab8202032c281c2c702410d3e190806f069e44621e6c0cb023d0d3e373834a8447267c1a78ab5087624640219111079a0ebc1118abb07a204b455b8a09064201bc05990ab2231088e4cf834f156a10ec1e683af037e088c55f84850276433c2818ab9133e0d3c55a843b1232010c1e683af0e1e1bfc373902501a6026c833c6630bf9140e88883cd0a060f5c55d45038a062afa359c09b01a5198e21d85d307f20c2c88a83468a07267c8a083cc869f44441ea83cc84470f341d78919133e125455d813b086e06fc080870b0e1e1c5c7eb90250cf22afc1118ab50086419a111d111157e190c56085e3079a12541118ab907be0ebc4cf8abb086e06fc38790250dfe04ec24185c10b7616dc06e880d1022110418c85fd14e2174c04d90010c46035c7c7834f06ba428c05784270a0606ca111c3cd092a2aec1d78f2e80db00f41b840698116024403680690446198c35950eb81fe43aa888c3cd22222af41d78919133e0f4c1e48ab5156e010c21d8321157e142c8a4514b805a01628a4c34b0dca) (ReplayFast.packedGroup 6 0x27944e15029886a45ca4f2c435016e27943af870f0c56297622890ba93cb10d48b546b98d6a08cc27e85eb0c1240a235ac0bb016e263227eca5d202227d2129ca5716ba02ec82786b90d6a094c5714363885e10f44f2435586c60d5421344fb89fa13ec213519fa33e0e9a8d1c47307dd094e14f825293af468c8d08435087a10e44eb51a3885610c421689d6a34327a421b8bb6a33f07f41d2518985ca46248ced0030c421894306919b89ce177a8ccc4511f8d462613b9188a32f2bdc51285a513752a9626c8aa4a3133cec8c2c2e51ae60b941529189230940ae0e581d11c61383e7078ea59d4a40ac74f4ea58486091c6fb4e0f9c1e3a947765175a2de45d28b9c5d9231d43868708488a2df45bc1219172a32b279421e8b1916a2463405b9164a327178c2f28934a32345f42fe87451fae463c4f590951369463e2398fc6a31b279458c918b816e413a8c4c23f1a89461e05b80d6a2eb36348ba8d709b2b46146ca82431add46166c182e51b1d460e245862aa303178c2f28b1ea2ff17f47d58488a2fb178c2f289bca2f7178c2f28b24a2f310f437f90250c02101c06b5177844e0bea8bac23f1a8545ce1268d32a2df45bc6b6517187a212728b7c2471a6d45b622984511e593a9611f8ea4a05340a431541218242031405646bf8d7e1d928b5d02501ad45a605b8a6ea2cf0ad482751658d7a14a406b5163888a3f028b0cf9322bf3ae484a515b96aa456c4f4515da12a17ac15a9028a2b72c745df9159a12a0ad48abc0b7046617ac814d0290ebd45562f2848b2129454e1e1848ca2a30ab405d875305b144e602a827b01863d1289ac6670a95449e7f883d70ab644e47ea50eb8ab63ce2870c7590e15435602080d2a0e3156c1c6500d80fe3cf27dcd0250e1e3c5248cc27712313ebe0a789a09ec7174c8704ab7844e4352003c6e1000d2ad6020808e954b135c312473f86f601fc1d645ff80d204dc2ff467da27e0e6a2ffc0690bfe04ac39f8ffb0cfa269c5088ae315c202cc2f18fae8cfb3fec095867d134a25fc4d689ab08e61d244ce467d9ff604ac33e8a0f15ba2b6c0599045155519f67b18ffb0cfa2adc85f8aa48cfb3fec33e8fe5016641c47dc467d95d22acc05185d901fe19f239fc12b0bfe449c39f89a714222a7457180b305722b84556913510191cfe095873f134a25fc4cd914d13591cfe095873f141e2a6c56e80b30bd643ac555473f825611cc8068ab7156a2a9439f8a06a01b02cc8068f14a29f19447ea514d9e2a450e896870aa283096c08d867aa27b0f2c1d4513b8062015a89ac68b22671aec82751279582191c305862109be177c25f84bd1e990bde1848470845b09dc11682f6a21311cc24450d78aea0e927f2cfe51e29423e16185830c7d420e2128126a0f7010c285911aa0e70acc07f870b1ed23fe27d7d03d15593d8e7b18faea01b1c3c812900ca0e3178c890504781fe0adc3048fe2a007138c7c74fff8bc617f27dccae9156e20345584faf9f72247a7c3c5190a3e130a7b1c91f0bb224927a6c2c31c2b2b0430586470c42137c5f090830c792b063238ffe957f137c2ef4abd8bc62b8255dc0411c292ae6037907b07312ade0958a14956b04ac5024aa58256285a54ac06f0221246611382f6901b03fc7a645ff8bfe269421b8ad68bff10c421589a68ad31b8434d40dd8bca17fa034c0dd101a02ac06e80690ad220342238f6f070e0fca408c0bb21d5203655c856901ba01a4223854309322ad41d783d7079210b455e8ab706423c4c55f8ac10a16178c2b187130dda1d7c89947138dfe1802332c6650e9d15a6034813501b9107e801811080d30374034841f088602ac8048aa50bb615a474c8a9504723eba2b4c06901ba110c05590090ba60fcc185841f154a41cc55a8abb102220348848919157e10d413d8f87152a1d143a685e50466046c7eb8a01212a2b04240860b0c8615a431c863d084a108415280f30e26096c01e90d69ea31a443a8491981ba01a420f8443157603ec05583f320122afc838830b0ba610d401e8f63156a144448c83bf1ea13d8e03480dd0886107c0559071101a20440288f471f9928267fe90ba883f0374034844307be2aec055812907e640245048919157e174c21a904701f641cc55a83bf037e1c2c3878f690dfe1b9c7c3841f156a0c2c06e80690156442422180f7007a0d1c18f8321156e0f2c7b180ff154941ce03480dd0156423a823cabb00d203740558abf086a110c80485d307e60c2c48c908f156a0efc2889046883f107c21190730bf9442606e8069015644227c3c0dd04f63e1c2fe5119864a0e92884c0dd00d22af42218abb07e6402455f830b0ba610d48478ab5077a142c823c557208d434e02780c101e5423e03480dd088629c2407c50d0c05202e80483f30ba60c2c84745578dfe1b9c84745518aae15423aac411084a03ca374c42501e90c76272831c869301bc08a406986922ad455d8ab908e610ac034809b157e1d541f78f410e1a1ba424447558bb22ae2186d063024d01a61a48ab515761ba4884855b0eaa161c1a48ab515762ae4239842b01ba1224386870f1e821bfc37390d307d60fbc185830d1e722adc1908abf223203c401e834b0a22246455b842b08e6122438b8679101e202c04f8068a1a7434c55c512587960dec87c4f2f9e8e04323aad1090b0e)) (q (ReplayFast.packedGroup 6 0x4e464549878c8e182c310898717c2105c208848107163de408483f2a0930484142503b84662ac2808c2331d2d3d9e2ee8f672001402e02780129ff3067c7be4fed8c8e35ca7f2c43f1f813ede21a90ba9cd70b047354f4d87323c4622784889cd704ac17d4e1588260b043414d95886e0efc02181bf204e4402699c0bb0bca10d415c916d19f7450c85d4a4f8c42293c30f4cf787aa156c2e54cf1875e06fa579c6ff204a2bca5dbc435077a42c48204a7188823e6453885d301362afa5adc73d0b39115634686ef0d1611ec03783210dc611541cb4b51887a035a591c43d20f52bce21e8af31f252c7622d839496331bfc8214af3a14e035a55fc5e522d1295e824868294ab17f475c8628820b0414824812706ea11b419683a694a311045384a4f8c1615447f64a3399b618fa50fc683018a41224f7d00b137b18ec735863c931310dc85d49818c12438237cc46b07191ad6209842306e113f67f28ff882431ad427e827d15e646b44c481210bb211cc05183ef1e821d1c37c866921fd048627e898908e61ad42ec827d15e646b409082771466191c328917d0bfa1d3c7fe8489149e287c4f789bd145e0adc4c04a4f938e0f0c46c4a339466262413e86b509fa09dc4c38a4e9467262413e86b509fa048413b8a330586293e8be906094670b941719010943f45f42ec85fd0e8a046c7eb8fb9212a28bc4c749efa2fa26f44d78609230527a625b85de931b178c8c74989824209dc4c6898893cb27a44f28245048234da4f4ccf11ada092c699498d85ca0b8c0868103233a08dc8c2498984ee1ad413e8af309fa04844c446bfa12a1afc8b3498993d228bc4c691ad13de35f44c449ef8e8a1d3c7b48fd71ffa42ec22989ef136a2bc458f880d143d27be4f78a2d1e222d5a4f7cbc5212a29424f4c647130d26362f08be1230126268d68ac1230217f44c482f10c3e183411c919d1c1d26260868abf0206092412782371ad91ae681d90ba8d6b048413e82770d6a27a458e80b7116222cc5178b55149e08cc84282b30d161aec12d85eb1e9a2efa35ac4fd15e6048413e82770d7226ec4e48233145e1ad44c682b313120b8c1789085130e1a2c4fa86bb0bd6096a4c4c27d04ee26ec4e481210466043408182371ada0a7c4d546b98146262451788471092441c35c82a51c29262651780b7014611cc215898905c60bc47db80d7130e19ec51991a502363474121825a931304346ca80a319ea02dc05190c5048633c227ecaf3024209f413b8989164627bc5db80a3086228bc52a84fd16b5292e2b4830e944338d44e2c1c51ccd26de15980bb1f7203fc35e8fb102312626579812104fa09dc51089b7145e26245e289c494432bcc090827d04ee2c645108a4b145f04ac59240c5818a1a0a510ca2105ca44845a84a21814646b48798cfb2242035c33d811b157e04ac5108a2f14ae413a55fccf7164a2afa890c0af016e2884095868299f70b8c67d50f38146261c15282c5144228bc05b9165209d2c6613e8af3235a09dc08780b3163217640518fb701ae114c33d8b511ed242bc1528987157d2d4617291210bc22f848bd4b1996322f145a850878a26012c833c66d0e4941762e98a6e978b3ee45e2908495e704dc579501b88d618f2809d01b0cf53fde06490f28d8708cc15986c31f712756217843913a919363268ff6a023028c67d4ff79f82104420990128ccb19943004fcb80fe048a7dcc0bb20cd36560818236978b3ec435e4bb98cfa04625aec2c30c7d2cae081810c964b04040864af38242194c086849d08de0e2431049e599ea08fc67744fd81fe0acc05d8ff71ff1094e0e181f50c261902090c27d013609dc09082e305e204dc0958987157e13f48d489e509fa2afc8ca85d904a52afe52b8a330d722c8a519d133056a0ae45194a5794ae46b455f8b1f137a289c59284730166421a52bc5e515e6295c8308bb894af295c5ae4af38bca0ad415c8af320c228b255fc5e31f964042512c1c503a6074472343638396073473c412184fa462409083630ca645da090c10102410d8e1138362930f2b043058be10c42173455f4363a31209f404d827705f6191c1b184fd930e1ae427e915a8d732bdc5958a25056e465a27ec42b0d6a13f47dc89c889fb13f415a86b8930f2c8c5ad8bc504661ad48ae436384fa462417d864704ee0d8c13b8f3b013609f421a8d95130e40448c8905d163e289c81ac4732069417621a85e30b4a45ca808caf90bc646aa4c3c4350bca17f48c787451772261c7b48fd720ba28b27dccfb901ad36562e984350bb246045dc8d95235645cc4da85a5856e16926cac987145a0ae46ca4987a12a0ad43af916b0d76261c05d916697732c7c5ab8a51202227aa1b1c09b04a60d8c2ec8bb886c746bc04d8af322f60d8c30491990ebe1aec15a85d9231946be2ec8b1884a72bcc8bd83630bfa1d147eb82530c124662129cb2504a6295e1598a56a33318ac84a8fcb856e45ca579d17b06c62bcc4e28b51145e2d742ec91991f9546b621a8362a2e728848b98a1ea3572bcc8b98af0a35317948be917b0bc62be42d28a26a34f02cc7fb90aea34b441c2f59133978a13f45b15107a32e2c8a814c3b7220d279681489e5143e26d42d28af093cb40a44f2916b13d6261c84a80bb22661d7a8b5c0b70b4a413c52886bb0ebe42524f2d02916ae) (ReplayFast.packedGroup 6 0xcb41d642e385c6363a926cff91bed492e2f18a34a49311fc1928c8ea48f01f4009523d8bca48f2922c24b1c09490e0b18200a4832bb40218928938741844e1523f807a141c55b523d886a17f24d9d14313653e262088f88a4770adc8864eff9db6395c0e78efea4730a9491bc22b05f548d62a88620a3df0f3c8f75233816e1afa04ac0950d0543fe21a90bb0e1e1bfc81290fea46317942fe419385ea09cc0c9922f8062016a916c5e3056e1824915c62b0ebe1bfc36b52298ba6414a913c0ff15e92ade13b8ab6a44b139c3115027a04e2622911c29b209528d6059903c944f0ab41548af8943328645138a34a4431c9c10980faa43f086c10a80faa0df0a6c837501d8166178c158901d24233da47eb9210a43b0a8410982dea4370ac41fa845f14d5486607f82a92061485e9048d8aa42b08f413a501d8d96407416c52138152004a80ec43d20391d662f182b105ba40c4365845f0eb14846158920fa20a117c857520d8556482e85491d4a4133ba424a8ed69e630aa405991b31e623e72903cf691fae045422f9104981b10f4606520581fe0aa414e91d0a407285c56a806f124d42e632290b8a40315dc16482069e0702b40864e2d9b960d8c7164cd78bca178c5824cd199c233440e58cd69d433c0c7278ea1051e3b1a781cf031c8e0a2c71b4f0385220a3474d4e89860e0f8421341e183ca07843204e5b9d123c0c0e48e5aa3ff02f404c51fd8816106407a46e988221ba28fdc0c10075445e1949116a3f305240a28270a3ef105c1f1823d04e127de20789f6a3eb0ca401d4a278552289a8f9c02d00b547c622480f301ea015414046d7885e1fca301c5e30dad17ee2fd83fd0c0547be2bc9118a3db3f5c8ea500f8bca403c7dc51eb859217cc061827b21b147a63e487cb0025479e15482ad12514796060805101e53fce7e084111fe527a625389e8a3c70a7410a82d6a3c3103c24c4bcf979e25141578928a3bf084c14e82d6819311e47eb86fb08ae441204ac0c9012a004a8eec4b5028a051c25d858504012f3e15382ab1269289e15382ab144d2f265e48bce931b10d44c646c381fe1b0a893c64f224d46b621e9074a08310cc820511b887a446a826c4332099037621e80dc94530abc514507b88e641ea1b1c1c506c546868d691a0a20310f48464323887a4402181c3030645476e0c9913aa1c713e487149d5887a2752111c0cb04451cae240872a829b04f40a651d9887e0fca8ebc13522c904e622381388c9b04c4326431988820c628eac609055644128e9c563163a18b28e8cfdb0229473e08081290219168624383bd0e221cf42d04c8f87be323a8e6c423082614842d78372a397194c7f251c98586261a859c305061242ca8e3c43f2001207640b88290ac620728e2c50b19d5439621a90e49303178c4c051c3833e05728e0c46f021933ae2b1806f19d546fe3dd850b0f5542c685888baa3770adc8afc62b2103101c08949c5938a374278ec449060a0c1c2908f1ca0e312041f08307185f17cc6174349856e0d227e4c3cb1d770c1418490709d63113c1cc4e93888642026f1c60b090232f618483e1020211c261cc1a11f1530de80189e4985f030c2134c1d80de32f260ac2331ad930467498de3047e3ac214ac3cf1d750a4e14a845f0525303e2238f12980b3f6484a4c01a05e045a5fdc43522852fde228845f1f912fce21e915f21192fbe09985fe97d30ae415b8a9297cb2f945f48c1d03a22fca5f4c1c717f52f966198bf7039630525efd1bb17be07440eb8c3697bf2fdc0ea8c0497b3302462a81d1187115b62b9856d09852f5e0b1827097ab2f7c5f281d517d12f2e61781cb18a91abe5f28be903ae2f62247c0270d5d04fe09f848e97932f242de8c11181205dc5eb4bc997962fbc600817f17912f2e6078bcb02f22f52607c177030a303a8dec147038612e40094bfb838a2fea8ddcc4b1866074c5fd51b9890211f42dc8656a36f06642e351b594ce3c528d9c0ff215d46c626e81a702b946660cd9198a35f06b42df822e98f316d411745b389fe16cc63c51ab86ce016a8d4c8ff23230aa44a24a3da32228f28d2c2b715d5466627f803102e142d629981408e9311cc3a44c0d816642d25e7d199181a2f3c0bb8bf6a33346640ba817b179146665e5818117dd3ca61c98f28902317ac4084a1985620abc1558a18a32f11cc823517b8902120c8bd84810906465c4fd82b7150d465e240848305520aac5014a2985720ad45145195804a45b28c8c2b3167146360308140a31316448c2c4ed0a25460e0448224a303009c8b6517b94ea27e48bbc2b114f945ce013815ea2db13cc0af516b891a06fc22783fb072d44262159108a2d3057c28987058e0a1a928b3c02d010145962238fc0a2bb005c78346af844a1abc0af449f893e12842a5515b80961b843374d11a2b634441258dcea2b7090411f8cfea28701bc1dc902f022915c619083b1072d0cae2b8832b074915661bd83cb0ab244ce18d838ca24310cc1d88488a20f10cc0df45578872142c2ab50f38bc62952840c0ab07e52d6e21a81bf16b61c42270c4e109ca18927adc55d0c41397607d90811eb62b92704cee31cba072c70450e38b4631e2862c60b0c4142c645f850b112937167148dc5039639c2853c8bb112a0ecc451507b8856438a827c6790e2d2f861e484968273)))) (q (q (q (ReplayFast.packedGroup 6 0x42145ab4b1f95e2203458f5371884200ea8add15b061d4dbe4b8904512794d969b28ab8a6db144c187936b8db61c8255cc3b915714da60379366a1f7010c87d536795724d96202839aa4c33dac3089260a6c70a34715536186f60f1c88c535f84a6080248cc2bb12314d762ad837b07963ce41958fd509c2428a788c68d1ed21bbc3858f11072d41ee2e980b3128a03fc21a935d00ca4d7c4b880a320f54d7e11587930f2a17742b68bc5040a0aec49a535d82221a347b486ef0e161224884844f12e215c4528895e96bb156c1dc84350d161a347b48b5d26ba409437786770e16157c04684890416113c2e485c5072e15c41ea8517080a27748d68a8aa6bb0ee43468f6916ba1bbc33b870b0abe0234244820b089e15c42ad85c90b8a0f54552889f113a428a91ac851109e182c91a535988a6122286bc31b26b13d3603290f88aeb435c210857496bb1a347b486ef0e163d322bac57516b9435e1bd83cb21ad4d6e1bd872aa6b30df466d4b39978a2ce281ac0a320694d5e2ec91091f564c222d0c50b0b414d469a8875ca6ab03040094f2b9e560462846c50d21194d4e30586431fa943fe23980a30bb243fa9a8c6b705314d3e0e68d54a69b110c8698012a697174c91853499f0218769588f270c394d1e27c8f58a68b195c6c75179a2f21b3a9a1c3bd037d4c5e2fe92118e8a4c5c3a75027a34e41dc22990268e0f1c1c3525177855245da504ca090da5425e55990bf15553e762f19096867302cc21c847b0bc648441588f2d0e8a19ec85784570c023e7419c868aa6833c8c311533f968a2f14588533b886a4cea99ecfdd1e294cee36586d3262f3f5c7fe9316a67305240a28274a66f0a845655335880e1b5a807c42f0bb2403a998c1eb1ed5289e1588a26a593177c8ba4b47886a29e45a38b5315e20edc7b581bf0abe4cc43884b09a592174c2ec905316114cce15482b116894cc639e9324a65f1764245c5e309164752996c5210cad4cae0bd9194a653086c2869304a5fb484c3f851518e2e1b5497746bd886a0ab48a892fd04861af20b4c16923e94c9e0328f3ca64b143410d859e968f2bc497a8b46a647176c98649918c86182c4c853218de21a44088531f80ca0e9a332c43d0bca199298ec50b0a222a1298dd31b077a0ec45a5531b96760edc5a053198ebe1bfc2fc52a18a564a82799c0b31e66044298bca5d220940c615680bb206108c61188296a403058c9004c0d981a045298ac3bf0121488604d9178a43f1b5416d47278e4e488490f8910a62703fc1a4531184260b6a7cfcf9f05bd3596117921f1ac94c3e7ed8112a61b3fa47b5530b886a0ac42f180b324222fdc97dc70b25f63cb2984c5110bf54c1e18a8e929cdf39bc02c5305a15a17ea78bcf1714a147861e491e121d94c0e10f930180de474297fc3831d254a7e1e484989e2f4a7c90946bd8bca02ec12d86bd1ffa3ec478b52fda4621d143a78f691ffa3c5e78b92fb88a642ea8bfc43522fd4be696192f78436298e5318750a18f0ffc86352f58b063daa979c3ff25814bc610d82dea5df0aa479252ed81fe0aa48a152eb84320b72974c43522a14b9e04d8fbaa5cb10e494852e3855a2bd2970cbc51279469615c91a4a5bf48ec59652dd85360b5a968c2b125a14b6e32291d6a5b329dc2868b40a5af182c7b552d58cf20232969c5d907e94b462f1875907fe3d52786c5f51e1903de061827b01ed4b3e8ea8fa59f4a478a7a4c0c300aa09ec7a452cd841a243a965c5d307eb03fc154829b25920ffc1fa52c9855203fc14d8f2507ea4b0436746c986ee1b22963c16303654b1636a8f24a04303fc154902102294b0e28685fa9eab3d542fe52c18dfe431a95fc5e30e6d4af621f9008995f0c1c65752bb842a0a8416f433986721b8a95cc67501194ade3a29042a437178c90d50bd8d9e0b727b5c5f30592190262cc06f18b130367b5808c8d03303485e8680a56b058c114920086531d5c2f98328a56707146fb52b189ae148a957c0bb07e94ab62018394a5571774804520f9ed23f5c90752a98bca10f436586cf02361bfc812825b1f26092406b52a78c16190c91ad2351fcd15463058fe70c86154430e52a58bb63fa2951c00902d203346398274a54314446bc529f8eae0ca26f2ceb304963792688cd111bb63a441228d188a0b3da408941718a0a05c294ec4ab0966149294dc4b3097a17dc7445299895a12d42915297895612cc2914cb189f6148a234c469018647e47448cb11f8540e613c90389f8f10bc7e35295833e055286cd0d9014a058c949c27304d617bc11e50d981861ba486c528b844e4a2a948c50b25114a3e2869288a51b011c65c44a380be31aa04ec09d09454a2e09b865305f94a262f18609056e425a943c04118194a161b3852aa507025c11e52818c1e070a8e5c137239549fe084847086530ca4647527d9d2a3acc801927b847e379293cc6470c4149de7c98f51210949d67c785dd09d20fe277ec50b1df949ce75c9042a4df04849375271856e245a937c22705e949b6194805306e149ae0598a6ea4d305940d9526780de0e5a932c02d00ad498e217843d13cd49862f98163018f09ac13980c70479497e0598a94a4bb1034238525b98e6279292cc22b05f92e4e21784391725495e1948372a4ab157c1035253841e052c6e152519c9a38c40e88dc0a49f) (ReplayFast.packedGroup 6 0x26bc35e89af0172044c49a892925962642089c0b9135e031c087935315460b3c5138af9053a084c7388ea704520a0205cc9af05624cec05c8f25125102e62f189af021e1214063813b086a02e47499053070e0e0c2e981130e8a17f2089c2b11fae481c8ea806500de43e457740b9817224a48cb892e81734d4c513933b0ab610d40898f150e1602e47eb85d3220a1814311411395e2477c54d40b98e1602e403592068173178c2c3870b0e1a1c3c7b48fd7240e3d0437f91050c5e019403780670bf2117c22886070abe13b42b381130e6a02e44f18b13106e20e41f583ef003a196a4d7c0c7135e34cc59c8643178a48d24d7c0c7135e17847f38cd6935f031c575892b086a26bc9a98b04935f03fc15b8737228601948928afc89c34d2c829422d8426086407d416d87be3dc474940c7818e19442ad86250ba63f54306846b045a178c21a816d0bbe13841c683af04db3eb40df416d935e031c3288fd50ab6189430781c30c1a1814136822d026617740b686510c4a174c2f184350456431c52a874f0abe3ff467885c882db41143d187a5214608ac15d856d02da08024d7c0c70ca209b41168d330c4e04cc21a93770f421e7c4d7935d01fe0adc4d94aa59ffa06fa136c22d0c4e031c328855b1faa183c08581c316ba3b0c9b786510ab618942e98fd50c1a0aec82d82ed0bbe09b45528cf69d8708b406386510ab63f54312810b0c1e070c5ae85d30166411469985e3105a20ac4948af126ba11cc57783b922fd2d7631285d30166411469985e30c4e29445ae826d122e24e485b8b1f04ee4dca136c0b30bc610d4761826d23593b0e0598435208a26d448c8a7696bb10d449489b515d92a3e290836a93c70dec89e422d8266031c21a822d0ca2472447487bf0f7a156c7ea935d0c4a278c2e989cb077201bc07f81bf16ba0444960870e92d311fc534441f877201bc3758f6908be116c20f422d818e19444b491c9016610d42ad8fd50c4a11ac306810b045a26d499f83d514a20e3427085de845b031c328855b0c4a3f5430781c3021625a48e480b3086a08b452885dd1f1e26d45658b45053e2c7c7268df705da0d8a116c6511faa1834235855b0c4a02cc21a85df09c20e341d781bf0e1e0aec812822d235a2a3a58fceb51d86073c71e4a8fa1fe2a3a53cc37b23dd27ae1dc906c92d3472406384350f261e54328855b1faa4d74312846b0c1e18344b485d30216070c83d83af07620e344af830b14a225c42398f42818f04cc8e480c713d627cc47289c7086a411c91d84730ec6279c7fe9103037e0efc4ec49eb818e27ac05985e3208a29e458f8435136a409c5a04b1f8166411487f8b5294f302cc822894093d702cc06391c9086a25ec87f8bbd136a440c5d149b5877e010c86540c7886a2c7c1e181bf0e163f5c53c8133018e34cc91d89b5135d270e03790d0936b10d458f83c3037e1c2c7eb80c72476178c53c870f0dfe04cc4e18f5904ee0aec0b18227136a27ac4e0850b0bf2174c7c490089eb324044c949b58576058c82e826a818f472453c8b1f086a0f0c0df870f0dfe04cc063917d20c22edc2fe89b513ba35f62e98f98818f10d458f83c3037e1c4439e870f0dce1c2c7b48a79239204cc4e580ff0576031c4ee850b1afa101c20181110696019402280831332167c0b1822724a935f65db89dc93d709ac0549293047a033425880591eb1031e09991c914f22c7c21a83c3037e1c2c7b480c707be1ef43df86eb088227ac2f084070806451c4f18757218527ae58f8435078606fc38786ff1afa04cc8e48a79163e031c3f8c10b0fe1031e15d8435078606fc38786e70dfe27ac2ec92c3133204840b182271eba277428585f90bc2100c063834b096200f47ac4f5d886a0f0c0df89eb0e163da44e580ff0dd6418420384030222451c0328f3d13c52c7e09991c914f223a42f1843511b2182415b873725124414032850b0ec623747fe8f3d037e0edc46f4a798166472421a8a79163e3d741e18f0f0e1e1bfc37390251f2e41dc04d91490bc634cc82285fd0ba61fc457651499e1e1c3c812843520ee026c05983c30dfe1b9c7cb8a51267d3d760599193202a409c9bf4b1f94f247247ae8f0f0e163da487f8b1ea1f7400c3114f5da1fe4df253cd1c91eba29e27cbc04321f6452406a4f5d81663d747cb85e3208a3c3c38790250dfe10d480a80db0c02409c01e8507156e4b6282eca510e623e627cbcf5d01663c3c3879025235a1c2c15d8f69086a405406d9077007a026c5288b45151603fc13b811100ca089c0b18ab7268e081a7aec0b320ba3d749b9901512be10d45288f990136174c83b8f972585417605985e3208a405449c902794a23e6404d905c9ebb09dc21a901512be29447cc809b0e623d748135015886a142c9a183bd0e1e488480a4a79a3924de49b780b31e1e1c3c81291ad0dfe1c2c7b4843521fe29e42fd923f01b54de68e4936f01663c3c3879025235a1bfc3858f6926f2178c059843521fe036c300923f14f14de68e4936f1e1e1c3c812870b1ed243fc05991ad086a2d5c9bc80ff05e20bcc08880db20ee020c1278e68a6df02cc87f936e936b26d469989eaa6ff24b4699895ea6fb24bc6998970a6f70e241c283a4a6f3246453c537791d234cc46b5375870211c253cca79101a2a3a9b9c913208a241258fcb1f1a66)) (q (ReplayFast.packedGroup 6 0x8c48f582c905523df41fa829b1a3a09446f4416d817203b4118810f090a031c09d816d1e2a10d40df860b04aa140c8f58f6b0b064c6c9838b4682db08c405c860b1ed6160c2af810f090a031c09d91eb0a061c5c36a870f0dfe12040768255020e05b45a385d9218e202c4a092bb122d202e38b86d50e161bac7b4921d15722aa217bc3e105ed196e05992188aaf47ac116423181da02e4405855714aa08c453e843515de3c5438787170dfe1b549778b6107861764872904d2586026c32d423194aa155c076823114fb25c49698944846303b4405855714aa08c478a87170daa4bbc076880b0aae29542ad82311e2a1c5c33c870d1e8210d42ec83eb06162a92118c43516ae29f407f82a925de0a6c08180a50d961d2c8ff86c108a208c2578c21f0b412bbe5de8b5707860aa40df87170daa478c56e4aa59e722d3c55983b900de084c0464a7d916e22d45ab80ff0552450c5d5837b0796004c56e832d04264c7c9024a75954a1d8a52ac0ed05624cec2ab8a550bb23c9416e893d0426425a52ac2b10bc610d41fa92d120c217f449e87450e9e481c7fe8087037d196e5a28f4914f9155e40580ed086a4c1c32d8a5514ea155c0df9343077e25ea2abd30720a6174c52a8a751d260c2c38787170aae1b544bd921d15cd29d621a8ba312be29d4543c3c3037d155e1de85568cb7202c82985d301da10d452a865b037e2a1c1df83f512892a1e52a90530ba64c1c1fa8b448cb702e4076880b14aa3a4c185830520a613942e9930701560f7c385870f0e2e3da437586d514ea196c543847f06f60f2c1958107228a4bbc4354a8787ea2d3a32dc6e70dfe110c21a83b10642196c1a38511007a03dc48990c7228d29d638b86d512be48745654a55a0a6174c4f1c4350bc60ac498b45b38ba6468a20fc2b105b103b6063843501da3c540df841f10164d4c28e93070b65203e1dc8b64883f10d407681bf1e2a031c242810f0216041c09d841f0a3a29442d9c94b07862dea28ec5b3128e0f0c5b5441f875e3aec20f83bf15e21df44a5847f06f60cac2ac83df2289107e20f8b6712960ee453c8b70883f0ebc7498a510706251c5b78b2d0772178c39b8f4d16c903b6076860b0902107c405870f0dfe02e4063810726a601a42d9851d0ba6188c80183891ef214ec5ff8c450396308a28ec06926a6182c8f58f7d045e203a076c80b0172031c3858fd7083e1c3c37f8a8713c617649848a5504f610d43868f4123460fac38b86790dd61214083806901da195c2d98ebf07121884307851c81db01a4185855b1e722bc407686250c4611ac307838d038616ec2e08e5b068229a414f893720da2cba534cee71c96072473d40ed8ab601a413d80ed0c1e185428ec1c3163d03b61858f3915e201a404d8333086a2bbc4d98c730b9e3e4400483e50bbe129428e833114ea1034076847106ee0e045344a75818629d42134af1877e0ec44a44a69992a0cd41a08a69053e3b52577c5e10bf92a1e063870b1fae107c405870f0dfe02e482985d32612295413d8e93063612141c38f8f150e195c2d98ebe950f01a474983870716041c182905314ea05b4307861503863bfc1df83b10efa4d744a44a7584522f7a52aca7524762a1a4d9c0c304f62f5a4d7c4ab097a177a2d9c3bf077a253a20fc41f0c1602e42f98481018e1c2c7eb880b1366030c38786ff086a042c083935300d229542248f491efa08bc40785d30c46187c1c583891ef210541f283e306d60db411e85b301d609c2407c481086a26bc14f8aef101e241c1e1821718624dd473a4aef929e494c5424a5596ce2dac2ec880f23d629fa20fc435018e1c2c7eb80b9101626cc4f1870d1e8217641f5830b14aa112438786ff0216041c7a48f7d083e11ac57589af24762e144078a86935f26bc59a4aeb8ab60f541c649e396fe48ec598441f80d2121420f8657045e18847ad861f17b23de4230c3e30bbd107e7eb86eb086a11ec2ad83d50c46174c2fd89e30a0e0f7423983eb06163ce41c6836b06ee0c7c53480ff2476107c2304a69926e2cbc03783b9072d295696f8b6e93c73ffc5bf49b3a0a63a4c2ed84e5060a0c544388b2d24762dbc305930c935f203c53a441f92a6107c5bc480b818e1214087813a8cb71b9c37f8443101513861bd83a88173196c35e80b9018e10d42708f15037e4d0c1e189472206252a270c10f090a031c09d865b086a1c3c37f84e10e163da48428b311073176491840b98cb602e40638bc5166909b62e9826c906f11cc7dd4735886a3ef458d465b8cb6043c24280c7027602e421a87351262245495d86d31ffa3c549a1892f260e24b239ac65b021e1214063813b0172042c21a8837078606fc38b86790e1e181c046806500de1cd421a83c3037e1c5c36a870f0dfe487454d8a991e7a17648268a96906f181c21a8a9f05420b7c3698ffd1e2a06fc58d83bf14a22c3239ace9320a6294418585d30aae2c24576465b818e02e408784850276041c495843516020f0c0df870b15d63f5c91d8b050c1612044958b0100d2085c21a83c3037e1c5c33c882f106205b432d43eb88e60faa32dc08d0cb601bc0098afd07ca29a232dcb01125601a457f83c3042e3c5438b87110cf21cf4048808d00ca01bc57e837b065a3cf483c850b15f5181e10f8213153d0fbe1e183b91629044e0b291fa8173) (ReplayFast.packedGroup 6 0x345c68282411bb1345e125823f1a2d33fe6fb8d29048a3a7a678cca906823b4a2fcc56316a90236827808c890f10d428584871f5617e266bc5cf047132f607f80bb0566046264ac60b0c863e6a04ac10b0129308e0958bff812a28ba5ecc4c709e20d0c2ca8512977f132c09f8bbb861e2ece36d869e975703ac02b4ba99a6e07146aa4b8787fe10141a54b7d843e3d5a5bcce9524f63aca5bbc48319792d8e5ae8fd923a92d7621a81be96ab1bac7eb845c969f04cc13c8e98824704040914b4d8c16191430f425d8bd6097259bc21f01191d0639c87410dd63ff424681bf089e0fec1ca463f8be6190222ec39b0732100c898445788ae18ac3af87630dc63ec422c811888af117c22b8f6502310e761dc871d0e16325431f4115822e0454202840708ba117c1ce90570c612a363858a8c965f04dc7e04683825a1a0a58fc341061d2c0e28e8b6907822e024e4cd191a36093467f49bb843e299c8a94997816e4aa416c450f855203fc21a8f31215e196c7b48089203d0ae607f82a90229087605c821d057204cc5b88f1516f9087610e81330e163da408880b9166e4214581850f0aeb160c96b450f81722cdc7588b86843b1c2c7b48111172602e4242810f02760ae44e49085058615d44dd89f10be6160c847936105e60bc44ed9261132e017c295821d008a143a4e4cb930172272258bc2a919ed2c4e07f8609212606fa57bcaf7056e0aa45bc4af7965e0ac45a74a8d822e04541ff93588e3b1bac7b493688c7f12340df844f18450fc60378f690dd62ae4152863f0abe4d9a088c0b916ba04441dc93531625044658f80b907e204448848ba9260e441c5c7411182222c7c09980b916ee0aa45ae870b0e2e3da436a9085162e47ac546821925b90fc65ae860b02222c7c67b813301720acc1548b030be63dac2af8bff07e2335a088cb5d163e04cc05c8b37169a0ee4037811115721c2c8848b55260e2d0c38e851f08a60452088c60b00de0ee41568af70be63dac2af8bff17b21bc437584530d221c2c08883ff037d2d7658f813301722d8c5d583b916b92eae05c8b1f02662d8c5dd80ff16ee2ecc3048fe3175611cc3858ba916e233c25aec0b902662eec5df8b5c96c72d8c59b8b4d056233ee1dc8cf795722d763858b5c97770adc5dd4bbf9ed24c4c55c8bbb85522e1a58fc485021e2c7a5c9c485021e034458fc13b23920ae2584d02f23652aee824828294f7014c88b4a278c8a3fca50cca27143129de21591a287d710ac1f549f5886a2e4a4f5c44923c91c4e21c87128d7310dc35c49e1877643724ebc4391f0911561da84548cff10bc8c7457d8cfe18fa2bac64b0ae9147e21983bf00de2eea1a4c04114ed0ae60878485027602e44f082b90e163c545aa88b111662efc8d082b7163e2d74328935d17510ae64f080b91ed227ac4eb82b906924c9c67d42b98172043c242813b13c227ac4eb86eb1ed22724433886905722d545af8ebf1cb602cc23983c30e2e11fc1bd8f3d26c219e4032808b157604442be8581007a29ec07e8ab70a3e3e1c1f1914493af3da424289d71a5a2c7c387902516123ac44fa8bbf01663c7a584c48513ae2c7c387902513922d540518d1c93d73da44f0810f090a04ec16880b9229e156c328860f0bfe070c4f583d51d763bfc1dc8b091d620d24466935c9613219c9ae8b4c93c302e458489e10e162dc48818cf69d7f27247878b5e99ef2e8478789da93c3440c67b43498692278272dcb6316be2d341e189c299ef3da405c8d2d0866396c7588cf713e93ac607f8fd71ed218248dd4e5b81723da46968433139233de05989b49613043c242813b017219440858a5113d63da43858b7111362e945a18899056e4d745ae8b8e93d7043c242813b0ca2042c05c8d2d077e2dc438b867913d60d244f083cb161127865d9880d13c127ae08784850276194405c886710d233dc9ae89eb169934b65d289db101a2d0a67dc0ff022a044415b8cfa9a3b272467b80b3086e03521a4c06f01fe0d240888cfb816627d267bcb430086272215cc9c915ee0ae45b14cf1a60e2e3a5aec06f07722d740df8453089e0fec08a913f24cd308e1ff8c2299af3c548838b7d96fa4c1c5b64c9588a61232611c06f26420e625ffc06f1d622f625fbc6d505b92f6603783b916ba1234152870b0c823da4375855f26c92f5e90f871697770c847884bab85623ed25bfc3b915712dc61df910696bb0ee42468ab90e150c9e193836a96af3da47eb862d0c5e117c8404b4785621b2c36987531fae3ff459cca5d08012cc67c890fa963f3c540df8bbb078625ba589cbaf0786259a584cd2d1db62c241278f911e012c269228eda95ff18bc20191d294eb0edc53a45b38cf640947b4870f0b652bf679e81eb26c12be61bd924e93133ff47d885b39312114c85742b9886e02cc15c85eb19f62fdc2298f2c814310ac2d9403f807e028406a4aef89ca0e3255dc0b315752ae63758f6900de045c08a840521d12a96059811694fb0f0c28d4837886a20da52acfdd2575202e2f982c926724c3228dcfdd037d09ce21a921084632fdc05984350bc6483c97d416d889241c2072c51b01c903b621a907681cb145426140c7855a0b7205cc0b90462031c242810f027603b405280e301ca41c406185f323f20b24139816b002503b6076816d0172043c24280c70276))) (q (q (ReplayFast.packedGroup 6 0x435c80041b79fe60b0c14181b705862c0457a8f5905363a9a0dbc2c30c72140414184110c8a125c58089b912622c9c21e82a51ece2c6c57a80ff1fea3cc414d91a71ed200f4021804101361b2c5868a7323b20b541ad820b010606dc0fb8cd88a032ca42808a23186e3f8c0328b210c721084498806f07562c527f1c6390bc21cdc57a45018a0240245904501964e2ca428082c316022d8c57a45018a020fbc4984501875e040431c8421082e43b44b485010c1a17da31cc63912612a7e02193148c730b0c580904d0c720a0c7f186571d6a0a8454f4fe38c722c8482689b905862c0459390ff16360f7c8178a230202182c4b483ef16ba1c5c36a8fe2a0ab02fc72881e71f6541368178a2310862114824d1cf017e39440529062873f4cf414d839ea06b028c8d3502f8c723fce61b8b208c730b0c5808ff3137240245118639165240745934f679fe63d9c4dc46399fe626e48048a2321720a9431c8b1b1ecf028c2189227234d18e6322860b0c72210c422843f0c3e3d9c9525009a01211dc594500995ea2c9c161922316013fce4218845026a3fcc5118101017e394403c8fc302193fce1618b0125b62ca409a894b075e0ac449883c9162a2ae43658fe3a43a2a7a7e5c0b30eb13ef681290bc85870b0c7de8b2885870b0c7de898716513ef67de89b917fe288c0598b27208a2bd25ffc2c10256210c4228bfe9f7b04e45908fcb0156473c5119307161a2bd44988433077e06fc7de870a9f972c6c4868a2302722c8478a870b15ea3ef675891c9165130de593873592622bd461b80b90e6a04342378103046e3eee59889e49f6b3e443114c3781fe02e421a89b90166143c8228b011652182c560898724f2174c1529035234e2c6c04d85db021a3d8461b4735813602ac39a4b1f88420db229ac149028a09aa27dc4cb163d050627985350281128636286a71eda128438a44238836103c211841509f606b41ac85269ca304a408f462f8bc618ba63fce51068231fa6fec3411bf93eb66a78d61039634c27d3c31507193e96166807f0c8211ac23783ad0846049a03dc0c100f53e5e0b192010aee4d7a7c4d09f21751b7628686dc8c070eec3014f87817648627c2c3e304793d9608082229ebb084c3c64a858e4e01a47ad8a85042e241a7adc20f0422253a7acc2a925c530be2408c2e9e9b04043e987d11e8d3d2608080809e8b176413640bd817a4d5279cc5e30dad396e28692869c4f087c6b44de5a6760b6a1b1cde5144a0d8c7134de59b8637c40e48db49393178c98c923a8e6727243998de48e7709346e7463b84862de215fcddb048e3a42137c2bf0be609bc39d863a8ad715ac88c4bb986420ed40378bb88e3b0eec38e4b47858248da4d9c65507d925c650482da873f0aac16c4331818626cc89c804f047a12c41f185d1084e11c41cf833092df0f24270496d825a3f024b5c29b1f4d25861668fb29297111c24c493d96aa1c2a48fc43521ea4752361c6cb168e1d2c7eb851b87fa44ba136c26d12e2247c28d896d0d86252c10a896f241a24f24abc0cb0d0524be1508f3891ef0b1c72d47879f4a4252361c96f0a3625b413689710f0e04e44b58435127a04cc48f829f0d8623dc486c2c11f651b0e30492890d861434285892f12ae44e448648e18c424a043c24051818201447a2478791c225841368971127a0ad415b878692c309b44b8896f127a10f43048961220a19ec3b18fb1101a23dc15e8a2f125e2c4e04d918692c33f5c75890950f0f23dc15e892e8a37156c13689710a36189449e86511296488c4b7451b8ab6247c7c8851b0c2a4a0449e829f0f0b3ba46fb863d839a393228dc5d315de453c4b7894b12d610d413689710bc617f43a28fd723aa24f2282cb131d621c2a22cc4370a360b62136c26d2392252a136c96f04da160c4b0857712da116447b82cd1f66238421e847712d60edc0df87170daa4aec48f4477825a289a22cc26d0aee25b42c1896108ee18f44b58645029e475c895895711c224bc190850b016e0ab488086650e8a1164282463d84da15dc4b6858312c2157c21a83b7037e1d0435e870b264a24bc7b4890d23d6238405986f7127909b630587870f0a3d244a58f6b125e18f4322896b12de09b435e88f684db1e143c3860b1ed624bc31e864512d625bc2f284350c8625b408082cd0c823d0c2f685f100fe3c8c4b08623076e09b231ec60b1ed624bc31e896f059a4b8447b4f498c16191c7a485550c413d2630586471eb6336c8034f43a1061902577c3d70ab6193c3108625224e11ac5774f3985622d5c85246618cc21c526fac38b07f1355e6ba8cf3049e35fa693c5332319345619e830e878b162c1c983c49a2709141248d429a0734046c1828b05223552680c28b051e355a67ec4f302ea123a2c6ccfd0b1a344c126823f1a2933f667e8d011bea09246e84d018482093c6eb4cfd99fa34041218d029a27163468982471a4d1636128824b048a3a722a4c58d0a913cb62c585489e3f3c7c00d801f1a3d3c7e680801d1bd53c46932802d1f660202352c6a50d5a05060af800502813c2622284969e0310ec82a4eff889232bc009805106d9128e02184a29d870b047e54ebf858a261a72dc0cb00fe376608081269a5b193c8b84d1d80de1c7495c4d1b8472279268cc2c71f65345e0e68f089a0b097c11b4cff99fe) (ReplayFast.packedGroup 6 0x170c54a89191cba03ec295804700be32e2214c3210766158c58e911c880701fc89243ed8086142c1e090430e9a1d3c50085290d1109a610f920c807f09a401f840300d2194c09b8b2f057612741f6845d13560bec21483c91352142c10588d50c06268a201c269007e26ac134803f0663488c4ce41178c9e40ca01fc3310a5a01a415881170b86117421d803f124a248c285833906bf117c7ce403f8a5a01a419881170b86117401f8f6f203a0f241af403f856202cc2348609146a20348228eb10806179c2f48691103e208c5728adb0dca19d433d87650782087c01f85610c5914b608b845d06660cc41348653057624646cb84a324e1045e08b864f0a5a447c577452d87ae045a1afcf7315a5045e09b806906620d7c09b806906624074198813700d22b948048ad30792045a234caaf1562245c10f8fca86bf40744924117856202cc80e8ae52012087c569891f05ba157c36586cf1ed2409408b8f0100ca0d7c5644331866204dc096806911da11a4509821f142a483450344eb995e0dca234c64f066204b42348a0f087e40ca234c3e715dd0cc62e190ab04d20cc421f8a070c12283c50a897f1426117421d85d921e6157c2b191e114190cc68558a150bc61174645849b00d20cc450942698272111c03481352156117424d8269142a284c2f18331a0861d147eb91d5140d09a6134813508ba0ccc223849b1cba04e403482b1066210e43938f56866304d422e83331cba019c8eb852d00d235945724269888e04d4061827b01f2013c07a80a502c6126c22e90ab00ce11f494991f7066217842fa826909d611bc59883c90c4e3d242348f47102a2082234c4b90b0a11a240ac3330c4e12ec94c881b102a1dc42c291c489d7013c0528135088e126c03391d7027201a4158845d0c4e11f49ba86050c2e1854315875f0dce11f49ba846b007a0ebc1e4838701022d5c8de8203235e067c2758469228a208440d8815087241aa234c81d18210cc6061827b01ea029407c8469066141363278ae48c5f178c939862ea06b44b495b4f21816e3c8233fc5d90bca19fa7e7c06b1f9d19562238655165d40be33d8f00848302dc21b81bf08b21c2c387811b204a096c1209186a0373ac4852500987763f8a7bdcf7b23292bfe7eb86eb0ac60eec57f4ff3843e1d6222ec54308b93f8e1588114958702fc728464d9f82475222ec64d08ba04e4034445d8c9a111c22e849b158d11763268067075e4b6c5658ac908ba282c05f8663023e2b141e4806515863ce42b18b550e8911763268067075e4b6c56582b112360f2456181158ac6117403781148c9b150c32685c3158d289e28482dc8c9b150c4d08a2714161934034891b043e196c5534a27944e1934034854312362b2c564821f241a2a9a7e0c75f0dfe3ce27bdcf7b22b9193654a864c9f5b0b040914a95888a322a326c9a115922a54505864d057a2b2c54b9233154d2a560598a949f03158c8794a9595922a9c82291c9159519f6190856300de19f454a4f7380de0ed419080b322223c0230ec60b1f023f048b18411200e16ac30e4f67942628542858a0a951b284c7f88a0a8a3f01bc28f8b7f15193d666b5905f1ae913ee00c84fa819f003400880cf1d113d3e0958f4b8582287a799c99b017625fa6adc0a3106d354e01e8f309a9f010407f8f328adf0a9c2b74d2f935a2b745598d178862027266cc121026e3f92527c60b149d2e1e19086fc9603009c7b680710ce61a8a133cb0104ce151458d4b5788e2182c7a54267970e2d5c0e7853f1b0905c6213826702e130de276851315e61c7a5dfc7030acd2c9e8f981eb26c22c9a5c3cb570392073c5808545163635845c3819f034206246308d891a922ea61a08019177d2e1e2a28b011efa2c6a5abcb011a5e354c6aa81d51efe353a0b0c02509e205fc0b04b2989ba3e3a070c02f01c2015a593c1e71e212c860bc84f1004e45a2026c6e10cde013258dcd2f1a7e073c69b4b1588fa120432b4b0d83d2401a57acaf51603075c9a74af59ab6072c6c54af38d8a04fa511ca2314e729cc7d681c7175129ce5118d4f1a5e07446aa4a23a00626e64b789b91ab6071c6c549b983aa07246aa496f9a9e359c0e78d608d0302cc21e850b0782010c3408f0092971424063493d89a23dcc68b493180860f0428582dd0d9e1b9c8128689970e3c02284c0b725510dd6831837481ab02dc579409d855203fc81a406b85622d5a033c135129500fe21880b3008600fc047834b01aa019c03585090139117634887650d1a1bbc037856308b910063ae86890c12100437b45698ad2053248fc2b116ae1a3a422c043076a022a421c321076a0e6a39acf4f073515c649e910888b710d41d8845b0ae21bac377870b0ec21224228910488b710d42f1845b089e4382359c473123d198e09481011f9918e624190ab253515f609480bf00fe047a280d01b0af91236329849c883b04c464543ef8d66198a1adc55f0c590b56046848c858701942c1896e836f140459381b725b62c84161873514450b0e2808961036f140431c8411036e288c161812d1e250b0e31c84170a02182c20e81b71446040423889b912622c9c21e85e11086211459090ff16360b0c2e985dd1e36336c3a7837f1ffa0fbc0df42c3964226e431c8501164e43fc58d84170c1610740db8a23020211c42088843108a)) (q (ReplayFast.packedGroup 6 0x3f5c1148163213618a2324c305060e11141ec8a8e87af1924063800d23ae1ea46af887500b20ed402183d7196d205e15e8bfe902b360c6808d6e8ff30af48ac88408fb703fc92f47af8eee0af43b6428f9b1e35741478d728e772de439d82be8d0303fc12a88110d011e0e3c688bb19ee1f9a3acc3b9076e256a3a6c011001a06dc3bb91e9077633da39acdcf1cca0714719472784360b5a344c2ab0d111a3e063800d077201bc28f811101024424662889307aa22ba344c6090ac618b2340c8c3116e13f4426467b81fe13f2332d06f0fc5180e18283090719031e06388790cca21643018de30fb5180e30187af018e41bc43c467587ae3aea301c0c710f2180c332c8a9114a488c42c412f888e04bc31cc0bf0c71180e30192db1145180e0638879060a3a4c45084730c0622a42408de30c161f6c17b885901fa0aa43c184fd0e964bac41d91eb0ff1180e1828e93114211cc30187db208e2162301c8a50bc60c1474988a11f662ddc152860524550fce22183f2818f216433288a1018e20ec7fd88a9060a180c45285e3057a28d43ed40c7914a2f143ed8ebf018e22a2332c011097a08f442c88a509560f9c2ec89af0cca20ec1198e9502421fe40ae8dd70296205a332c011097a08f442c83e7135e00442558665024209e40ae80ad0b1919967fd88a907ce26bc45285d9057a19943ed8653232e228a332d27d0c49187657a8b1a8c0f0c1474940c7860a0ad406386039d261eba2fcc48301963a222f3c46708c6109a2b8c2a916c115862f986568143026c050452d93c241fa294c609220a3f647db445d885e425475c883887db052c6e7435f813619fa161c3b70ac615c206bc43705b21b2c36786d31fae40947fe8b3901ad031e8ab9094807f00fc06382c306be04b4322865300d2193c22e83ed088e1264294852d15d22b9c7d98663043e142c1528add0bb24c1414d8ab28a5b194c03482af088e12641d780bf08ba191419c864f1ca201942968ae507922b4c19085630e6914b63298069017e39440328663055e111c24c83af08ba193c2968ad91e720f243a28ad10dd63f5c19090fd1fa514b622e8439043e142c3018f9d0c1201fc5544529875e02fc19c8925124e248c7289043079201943a285f912390fb622e865300d21914327852907da24944938923055e18bc2af856323c22472294c45d135626b44d48439055e142c7ce860913390d7e01f835f018d128e20e846988260b043414455816e18721afc12d06bd0fb622a8339016e3c041f685610cf647b4557445593562b9457480b7043e0abc30e40c9855e02dc78080c90cf50d7e7f290890a590ce62f585e515d10b0e063803f058601a40968aa106721914551922315250ce68b28454858700fc3298139026e1152063c339026e128c19c803f00d204d4063835f058624945e28916858701a409a80c706be0b0c4d4864f00d240cc208843f133a3f9c4088d2e858701a41568529203a0b0c32784691fce104481942c395ce19140a78ac700863dcc79a82c315a114a6826852915ca3fc456445298176179c780867b1ed24214294855b15c914a6310860b15650d7e09a8915036e266c7f88a9700862a847988a92818f01a42c38665018e24544cd86070d023f2c54b847b1545031e2c380690cea1914063814f0a52246c28582831d81031e156835f043e031c2848fae8ceb0ab405d8675043e031c3ac8509135919d646a901d124d1996492821f154202ec15689ab0c3a0b74365912d15d211ec564461d808610ec7de80da89470ce401f8a0511da128c09b8069026a25fc021843b016e036c33d811b142a179450382a71e41128e2518a148bd3087c15785c395fe1a3a251c339094604d44bf44a3867200fc09b8a05151a282c4768069043e117c50b847b8c8a053a22fc2af144d11567f2852c867300fc19c84470936303c22e8455124a23b448a8927232640d44914455888e12641d7849b027201a46078455140a06dc5518fe307922a6222ac447093604e40348c0f08ba0ccc22a8a15142e284c7b38439055e2df222ac44709320ebc24d813900d2303c22e845f08aa2b945748fe307922b4a22ac0bb08f610e42f2835f15ce0f24568832100de115a1afc5e5043e410c7a980c6867300fc19c835f135625fc4cd8f3308aa194c327864500d226a47f989ac88ab26ac2f2845d087212741e489a3133a1154842435f86721174199843b00860d7c50a8a05016e0c8c88d85e50cd23d9c3278d2d17da2fac5c38a0c86bf0ce422e804306660d7c7f284a318d6170c2f48ae51b0204840d48e2700d117a619c835f08ba127402185e90ac218748e48da500d2142c7988aae8bd317a422e435f88ba193c32285e90ac10ce622e892511da235448a84390cca1274329864f0c8a01a449185610672117c285835e8ccb02cc23d89250bca11741eb83c912462474285904306421d14332912d17d6191449345e98bce06dc3408aa08bcf02cc896902e8ac32ba45518927135a2c8c573452d9576360222fc2ad05622a8a01fc03f08bd14a6305934888bf44ac81f8ae908be01a48958a1708d2193c573852908ba249c10f8681135a019c1e4920320422aca294d12b08be285c234864f15ce01a409a89ad124e087c32d8ab288d301a48eb814f135a2b2c49380431e622aca22fd12b0ca604e409b89ad08ba) (q (ReplayFast.packedGroup 6 0x1c2c7b48ff5069d086606488b3117e11cc215844905ee231c78e87ff0f2208641dc84890e2e0de497687ea86f33ecc1528bf685ef22fc1db91090e163f5c34488cf20e2212417b834f9bc61faa17bc2a70cf5047e08c80071fe21e4406388c7043e047c32288cf0556170a08fc14f000d032606488bf060a471c2208ff1118e1e4414d821f01fa1fac15480ff260103f64b6861516ed03261828e930f76032404d829b20de1fac6f188cf01af0aac06b40c9860a3cda003c119018e001c06480fd023e0bdc45f889b0866181c3dd93430e163da47eb8ff50d121fac6f188ce85ef03f43038119000e032407e82f7018e047c21a83b7037e031c08f870b0e1e3da47eb86ff23aa0d3c3d587bf06f2101c82043798dee378c3cc434f9fea40541a2c34f0fad047e44b88c7117610e41d886070f6e2d8c0df88cb0e163da47fa8de30fcd03f608c8007019203f494b80c7097212cc1a28893115e142c1bc85850cae047c45b4379818e0464064800701fa27d41a28de311561f7c15480ff228609b21a2c119000e032407e80c7068a225444b83b707ae0de43eb43d7a2121c2c7eb91d5069f378c44f43458192046400380fd13ea031c17b8473076212243858fd723aa0d3c1a2439b9bc6232a1a7d29707b6378c32b8efd11950d1608c8007019203f406382f7076227d424487170daa0c1418483db071a15141a282a901fe450c3c191e30ee50d163f38af10ed90bde0648007252e42c41a28de30902182c3f182f7214e031c006878b1e920f6c0378ce8868b12e425988bb018e230c2c28657023f158c78240fd818e22fc46388b3076e44243858fd70d12233c6f183d70f210326003811901fa0d14064834f025a031c44d88cf06420ecc34485630ebe1d8481286ef0736019408f8791025e02bc78087ba869f032409680c7215604bc1a782ab0ac618bc41a85e90f010d3e44f8795109a1efc10f82a71261032644b88c71196178c21c80c7064204b4855878d036e03243db84470c710d1607e80070232031c1a287e7118e232c8ea87631f624c4c3c6434581fa046406383451136233c3f5832107661a242b187610dde0e6c0378790868b03f408c80c7068a1f5c3f791d50ac61d7c3b086e70dde1cf4296876c868b046425c8007096603f42c29297018e0d3c21c850b0b220d1494487948b23142c063800d010216443df8ceb0ed5164628581351b46331c2b1806f0f290d3e44f91d50ec21d8c3778fb1101a1eac0338781075e270a07ec11925b603f43d58de320de1f5a07ec119000e378c96d800d018e020407e43459fea1a3433b80b301fe0aa41da804300de2ee4798834f011e164446340fd801a016423e929706120f84305864508e203f41a2876b0f321edc03791bf19d90d161908305087619d41548ff50d161bfc37387670f221e348d3850b0766026c1a285fb23b20fa413647678086316233ac7eb0eda1f9c021850b1971101691187ee800f19d408c80c7000e226c44a83790fae378c44f82ab23aa1d9436a878123be204a1bcc435055203fc8a1878085ff378c3ca40b58196376200ec2c90be608a47cb40078972070c0638119000e0ec42558ebb0ab64d4c00e829d016a17047c78362816b031c1d8801d053a12ac470815d045212e40e1801d053a02c67268e7d03923ba200ec82516c620a2003c8bf0872031c08c878b000e007436586cf1fae1bfc37391d514da230c3fe91eb108248c42e98990803b1e2c05887e305520072058c40505560072003c8bf0ece0bfc3d980431e621f8c05886cb0d9e001c7eb86e7204a01948ea8a6d0646230c3fe92b5108102c600e82ab14c2230a00ed1df1031001e02183b508720c8436586cf0dd61bfc3739025072e0d1c78080d306f202d405890c709a60074003440592c2230a1ebc8bf0fd6226c1dc82a90a3d0a1e02b836c8233207c3bf84051112031c143888107720f5c44681190fee206c3858fd7221a0a947d947f78efe0ee43fb800d0f52015c0208b5d0e1e1b9c536887507aa31921ebcde3103d0a1e41192db104610143fb877f0f520104444800d00ae207c25984ab07ae04b47b288850a4a0a1c2868c9690471dfc33a8118903f1dfc20287f71112031c3e9806f103e1ea4411888125b64afc446482380de207c3d483e1060e0ee467b881b056e0acc387888d10621b9c6178a6d089221d240fc43d1a9d1016202877e90370c148848e9310f9101640d8119080a182c322811909020c241f08471110a222406384b30956003440f8f4d1e9201bc676814f0a45207e285814f10e9101640d8885110204640638305103e21f474987a91e1e1c2c7b48404903f221444083bb22121c2c7b4881f0f5210163ed8404903f47ac4b088310fa601bc65e44059bc61f4a08cc0c7110a0eec444888d0c12158c88e87631ffa04645ae8880823322140638889111a158c304911d0ebe1b9c3b086ef0e7a14b443a87631f620eec4118405103e03fc15b806f0231207e0638889111a158c304911d0ebe1b9c3b086ef0e7a14b440f887490470e6c037881f8a8604b43e9452d877610e428583210a59206e06393530cea222444685e30c120c1425c8881077210d40e1881d10ea0c8440d844f08e6445443e855f1d2608a43d48d95146a20c43e982c724852076182830915d5206e30490e122420a9415a870b1062) (ReplayFast.packedGroup 6 0x5668e488ce823b0c1418482b71d762bac3c883af0a3e226a064c05d01921faa06ec11f000d01760b680dd023a001c08f87b326a60174059800701ba05b408784b9001a230c30485e3056e203434586910d761d94318855f045602040e18203040a056415d825d108105b606e805d000e194405c84b9097a00440e1823d051d037608e805d000e03740b687b70166411432388ca82db031c0b683b700ba037408e800716ba1c2c758826f0c8e1efa137c3b716ba1c2c7588f690fb6191c3ca416d82da037402e811d0f6602cc00390450c8e230a06ec16d023a017400380c704de037414287b3051702cc82288c315823fec2e9927710810a1605c82851b4a05cc94e40dd8f6e02cc82288cb15823fec2e981b7210a3d4406e426f82da047402e8007018e09bc28682850f6602cc3c590450fb6230c3458ac11ff61bfc2e98f9310810a1607f80b9076e2d743858f691d62421414282a5215e1e847fd87be850b261c17c880104ee2132137c7b7016641148e488ca82db047400391cb002226bc09b86530c3e11bc781411d82da0c14749805d021e001c063800d01020a141378139023a01bc13c8133197d047608e879484df04e414283051d2609bc159868084df043c3bb828b0e9a21020b6c00702da09bc142879484df05b4003865500ba031c008806f05fe230c325826f136e2102137c27904dd0bfe006805d021e02042c383051d26001c06382ff051701bc09984bd002208f460e828b19810bfe063810f16fe1c2c347416d800e19541828e9300ba03fc08780c7001a0adc040811d17f601bc32a81330972070c40c855b04ce332208ec78b0e9209b202ec007018e017408e816d0caa1f8c06c87ef0646194417f432387721db217fc3051d261f7c32a87e308e610bc09986090bc648e48704285860a3a4c25e84ab0bbe2b020b6c0072392047402e8007018e1fbc32885e30f3210f425e8011095600343b6811f0fc60ee40df870b0e1e3f5c37f909523d2246411e815d1d4a17f208fc13713650476064805c8233390c71581d11b710326003865102562d1a02ec007019204dc02e8469191501763f38007019204dc3299163252e017466c928a80bb04dc32991630fae142c09c8799001a1f0c02e928c8193001c06380c90fc61f9c1db81190f862d7428684350022003438786ff211a18048f485e31ff61fba08cc0c9023a04643cc411d818e03243f187e7076e10d400383051d2604cc3ef91090e1e1bfc08e87d7252e0f6c2858d9c823b0c1474987df0022003489c883923d1046606380c90fc61f9c06c87ef0c12158c88e87631ffa3c3c3b640d9a392001a064c09d1bc6001c15e8119050a001c18282bd0906032494d84ab09660464292800d00ae1ad41ed8b7702560c2406c811d05f2185c1c640d981b2001a08cc007023203245bb8305200218541138e6a8233001c008812b02023c0a06cc12b1f590326003812b1c290276486800680db01b406c400786f210e406480070232031c08f82ff0646043c03782b90d221d948ea839b013a05b4461439b860a0c1c2228543026a0e6c3db8f31007a0f4c1b6439b80de0ae4348876523aa087c32d847b0f7d0c8e08f80c9000e04641918445073642ac789840487370c8c17f811f0872032408c812d0fce087c906912b0fdd0c8e17f83790872032408c88bb0fc6087c906839a85ff047c1bc80c9000e046417f878b207e1db217fc305060e1e2c222854307a604d41b68d530ed5047e1bc84390192001c08c80c7023e0bfc3c58777102211ec3ca42ff85fe2f140db42ff80de03fc15483bb043e303208fc4390192046408f81b70eee087c9068606823f0de421c80c9000e04642f282a7023e1f9c45d8101088a04b424487b7087a02dc80c811b1e41047e08c800701920de417f82a7018e17a432486cf0dfe409408f839b088a04b42448b771bc61efc8e0843d1625047e18283070fc61fbc22292db0f32440408f832285ff1db417b86cb1fae475417f439b9bc6230a1bcc4390192001c08c80c7086a0de42c883d9089212240df870b0e2e1b5431c839b0fce1db4324c21f05b918e67b482a9210a2dfc3bb43d98b2210d40df870b1ed20f647fa90850f410f665b183d90c0f004400691e91bc621321cdc011001a0a941538fb323d10de621c80c9000e0464063839b089241c421a8591037e2d8c38b88cb0f2a087c1bc8b170fdd0e6e06481190872031c2c88b6307360f5c58b876a8737032421a8119018e10e42c881bf0e163da45b18ff5073516461dc83b70f190e6e21c859107361f9a2c8c0c9086a046406383b7037e1c5c36a85910eda17e610f85c385360b7a2c8c0cb019210d408c80c7076e06fc38b8679058e37640328de3166e1e52296d22311850276003852d088222ac08c87b3019210f404e87e28a5b04643c580c9018e003491188c3090217cc2fc8e890fc604ec04082a900de32fc1328cc28913120c05f8fb3059a4a6a21cc81d000d0f6615385e5086a06fc5b1870b0e1e3da408d86ff204a421491883d7016e461c124825a87af1e646f187be869f110480042f7854e3c92143c7951bc61db210cc305060e0034222864907b20a1a08fc03d20a1032608c811f117e031c00380c911663c5438b86d50432233c155879123be209210cc119023e22fc063800704321eec06488b31e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dc3af8763204a3ff406d8089037d1fde2288a088fcf2a1c3edcfdd0c911f5e096849c81a72c6406947c3843e2f5a3dbc21f14cd1e8632b8ec88ecf42a47e945698ad204723b2c1490286163208cc1190ece072c3b247678ece37b23ccc5df1c1d1e360558cfe8f07400c7c886248f03009427890868eef1ddc1228a208eef34340e28d088edb072c0e8824b1a0d1d9e08c81c71b8d1d9672181c51ce91d36928874d256639f23a6d02b038e37321d2c30706120e94003436386c61d343b281c703aa36f23b2cdcb039e36ba3a6c363144a075c716474b8a764a0431047498c1a176c30f456d8af2001c2b6473b88d60cac851472f896217d490a46f788861bda383c0c321b11bde29f8f9120011bce6d08d990676367a376c58307b51b0e6a38d7902f234d2308c3c9093902361e1808d1e1d173630885cd0c8102b67f291d701591a36361868d0d1e1cc4348468d8d1a1b0e6ba8d6b1eb2090c0aa8d7e8d6b1ce42ce46919aea34d41258cf28d1f35d46bf824d1a691a3625481551aad12a694184a902b918e640a8d030c720a346a84631874a0e9c2af80651e5618c2340c27d201603c233ec0ff05521d2c16c467581960b1c186466b809219ac8ca4185899a06147834655800e27bc2c24015804a04fc1a180150d39192e23591328c2718443098fe9146518ee3999283073518e66818d6c8c5f3b243178e9e8c6705140a382008c5f0a4472645918b2231da303c2a71d9116462c88e1a8bd31b043654591830a36b22b5c3e51f09159e1198e908a3f068c5d545058dbe1cbc392849f0a251406051826c89cb4dac28944b9834a3e2a11dcc1b07c60f9411e8c1704762fc41ef8243233630aa251c4cd02f213c4289423b8476093460d443b81ce02b211dcc2b0476186c616423b847610ec60d448987c60f7c1bf423b985608ec60c8c2d05de309c26883e307be177c26c84e5184a1224610801f184a08ec60c80fb1e0e06a40c88693179a2bcc6054489983205cc0c28289179a03ac5ed423b982630641ef8c1b03a21224612818301f6048403482d3183e30641f2823f049a305c615825f0475122660d81d1185a30641f183df0912302c0ba80fb035e04845e68069002e0b4c60f84a318524cac34f86951e0e093426285df1855128e2d48637007e195a244cc1b03a230640cc80fb03022f348cc8261047e305a23dc0230106012a234c43b1806073c5f8443b83ae072c61344398816497212ec08504b910ce27991810e0e159a039d1810d4619cc039441d87be11c2202cb6916da02e451b43f78dfe409484c43d98b1a1ccc12f828087370e6c15f8b78873718ec39d437f89b2177a12ec25d067a3e0c37983c486f317bc65a4371867603621a3c34119650c461a083108647052c548431385621b0a17fc2a90a090a3e21d89b481b3007c06c4285887a461a089c04f022509be1068f5a84bb133c68a411d89aa047210cc1c91a4d01ee094807a82630dfc2b540cd819a04c2101d0b3000d05be7e4800682db14d40b74169885e20e20a8c433268504e621b90768263014c0b4412f8562469208ec01f0625045610f930f05b60ffc53e40dd843e40c416e84530da63ff48a940d989aa292c0a640c989a23c1a063c4d122b90276254815080db160c7d2405d859a160c03f85011f4a18cc7a14007800e0324436809d00ba01b406386530ca221844328563073a1dea064c09d0c8e017204ec00710a2017403680c70ef6027443083b919ee0e7415882ad0abe21b496b882c813b1dec428809d0f4a3dcc42a821910ca4024322886c813b111c09a92db10da126c804886480bb001c02e806d018e21848eb87a5029e21547b9877a80bb017403680b9013902be2228b2e813b01b40878007018e0034040877b00de332a036c09d16ee182c02e80d9000e1e9406e8851013a03244308b770c0a04b421e80c7060a0c1c4368115082602bc065849b105a470443282af1fa6026c2b18f9d0ebe18bc283902500da215208ac09d000e0324430805d01b21e944368b770c0a1a0c15291050ebe1bfc182843d0bc617f42e991c71e72217206ec09d000e0324251886081b30274064800710c24b6c09740d38dda1d7c21440c9813a017421a8007018e0c1418380c90f4a034c06e803d022a42ec38780d90ba6047442e844106e20fdc2839220823b001c3d290ff00b9036602e8435018e001c08a90bb0e1e1bfc241830724623c6c41685e10196323c06c4115886a0c14184811481bb10d4182830901ba0456228847310ba3e645758de30ba621947c0886c81bb10d41828f8901363cdc06cd0ff10b9034e3d288550762441c38790250dce1bfc19084350ef6010c4da834701a6431c1f483ef10b90326003809d00ba031c05f8fb31ca20a9403280c910aa116c6f1886c8193027422481292156122204ec0070f9d01ae883806b0e1501764348007800e017406488c701b21fac06e88bf0f22045404e87ba822b3afc4678f0f0e163f5c84a82bd10910376063805d0192231c00380d90fd63afc4678563097212cc2c28139083a04c4222929711360c140068d9b1b460d0402c8c6881b3017406488c7000e031c07f80d9117e04dc09c8653093a458c3dd83af113602cc8e488cf0cfa1e4206cc05d0192231c06383b701b2233c15b81150f21032602e80c7000e032406e88bf023a) (ReplayFast.packedGroup 6 0x13e41c58ed301b20ccc95841fd8b4613e426b8537028a066c62e81fb03f9039600180e52006069e29d874c81cb069c0f98edb000639f46fb80e51dc6060c102c38b06e23b4a072cdf703e63b6c73e8eeb0b2603946728087040a33f470f42059bee03940319199043208141318eb4843314ec00140e59cfa018c0728e1f02ea03ec0d78eb481cb07cc1d2800300c6314462a819b233213fc0a284d723e61d5c1ac83690a4a109c2a985ef01c907ce1c480038006069e0318eb5031f068c7be415ba362018a015c367034d000e6fb8e7d00063b8c0c1802b1dd23b6c2cc81d309a2056c70f84f1031e07cc7758ce503ea39340fbc533226a1a920adcdf71cfa000c77181831dd2018c0e980fb032e3ad2001cee91cfa00ac76d85991bee074c268815b1c3e05d40c78eeb03e633940fa8e4d0a66152c394872d0d4e1a5c85a8003019107ce2cc8087091e089411a849e831f05d40e984d11e5a1ca439686c50d2e45b400080c882b73ba473e802b1db616646fb81d309a2018c0cd815b03f607bc6728e4d0a663dd410c415b80c63ba473e802b1db616646fb81d30b92056c8f981f726c23c420adcedb19ca021c491402b9dd239f46fb81d309a2018c1c38ed3003e00ac77185970306153c064402b9bee007c7748e7d03a6134428381b11c3e05d406480d90ad21a4c34d842d0d8a199c2a48eeb0056063c726402b875e00f46278c5303ea339401391730056056c27a834b0dca1bec12c81f31d9106c6018819b2355018e73e8ca900c606c41c48edb01120e2c32e8ed302e6006419e83351dc6166c26587811c3e062c75a41fd9e7a07e432a41b19dd2018c6548e7d036202c41108edb03fa07bc70f8b291dc604fc38283ce83fb32a41108edb01123bac0fe815302e60cd477184c70686293c38f87250d8a1bd499583c506ad0cd625c8eb4844332a41c38ed303fa3bac0f78e1f175228220feced3099e32a45948ee3030e06f667884fb26d6293a0d8cee9195239f40d88edb0b32022449185cb1652018a0d8cee900c632a473e83871da6133c5948ee30b2e061c678850509f5063e29984cf0d36199c2a64071831e3e2a031cca900c639f46fb8181002e0e241c58edb1da6022426a833d01b20c3c3a686e10cde11ec0258ce5004a295a031ce7d1dd237dc0e98ca9002e060406486950d62297c73e8ee91bee13440e98ca9002e0604064869b0cce152477586950d621a6436f86930ce21a9c3628c4f18a60ebc1c38ed3061e047419f833507ce06c467280830046086472681ef1c3e07cc8b9815b04423b2427a8259055a102403880770dde018c1ca41b19bee39f40e98ca9030203ec00b80c90d261a9c36281f503f6393470f81b10a66009409081bd02b601a40fe860686cb246451941a78b56069a1abca251c3d05c600c84cb08f6419c8c440e181c2016c1ab836502e1153e2a7869a94c705cc7be4a5f9db616648c14a5783da387a527c5892309292e27191c29467078c6724a2786760c3a0d3c4f9034e297a512c1ed19c928860f58ce494133ad425c8ee2940708b49668920940314fc76944f78862405a015c4f70056057a4fac10100b927be059921a808f24e40238904932b236c4e680451329265e1568996914303fc45049e1a25227461418eb493970b240db49bf855623ba4c1c2b1232122be4df898313960aac50188ff008222ba4e5ca2b123623ba4c1c9c3130526fe4df917726660ac402388ae937f270c4e882b7137d15c64f089cb0ae22e124f0ca3b14b60aac51849cb85620adc59a463d9dd21d2c31e480d8c464a041b142eb84ce362a108c14b04223722171c2eb101a0b9417142eb9aea3ad41758ea69387270c4838047128d270e021804114fd26f61bd8fa6901b203476440d38bc6034a4dbc2e505d239a24dac757249126ce2ee9322934714840d9493185b224c43678407204a2d424ccd223127d1ffe0e290031a6d10a62b187fe87670ecc28584288e4f42347a98726931f17944b6ca630bf91ce67798eef092a364a2cfc43f060a001c10190010c362f82214c5630b3e1ce43758fd7085124c616c8f531e35247e02180451331246e02180451325097600c825c8623132c18849198b1e3ca21e7c17f17b1094e0f88252830b005c0c24131879e04c222bc47908ad23860bf8c36916f018458048b3899a2c82200c2b7080117d616882831ae90cbe2fa832e915f272c154898e88670e4c21948ab8a1a45e497848a98be601b2053ca51062a0f540538efe914b190c52748a3843e2252309c61313792286154930e86a70d4c02d489f9fb642ba06ec2ad01b91d9e1578766912f0e9c00348958562406a449c3c921d921e603f84e08a4f301478a44db89b6149a42cc215043e2492426cf9f230d21061538970824b0b3409280c5000e295a092c2cd00da01fc21281249077182c32048398b06001c7f44835a3d606da411d31b16b24c6c59f931b07662d2207cd09d230d023e02183b5011d030606080f88c6303fc30482b70c61207e75781d31bb517a6153829b046617a416b481d886a1f9a40dc9bb05b2114c22885e8903341cc54343ff9d621c2c54383ff07fa40f22f4c5e9052d1f0e3e19152902b22dc45a801290270454136480d85e2360a400c24f1ffd0eb61d680068fff0edc5aa47f7855e10dc16c87f71f891ff621b8fd30ece)) (q (ReplayFast.packedGroup 6 0x169e05b8285202629ba02dc2f11a910026004805a813f12ac04f45a1936e3ad2243c4871ec616822d1c5df0b19166e3218d8e8b330ee45ba45978e961d322c8c3df12d1127e8278a9e8827001c9b0885482df127c20941418b1e0502064c1970191029e0b780a68b170abc3fe410586d204121cac3e50729024e0c380928b13063489d456f8eda1dda0bfc17f0f0115a613d8706802b05fc00a4553853615ba2a7c07f000e418a06ac44101a90c4e21b884c84b70ac41894249a04a1aec12d824916a1153687a90948a9715b42e34549842625ca189c6cb06263da47eb845308a2457a299c2cb1f65141e02183ee8a0b0a9c16c44ff859602d227cc5f302c64d7c86d44f5a44623ba251c7050945139668b8ba689b708a4144412f943204ba0b8c58302e10eae01983aa8533182414c40f5818609ec07a44d7a3d624aa269d03f125513463049350825f04bc51e8b048993104c4a944a99e8a2542209c41311e104be0978a291435128615692ae893f0ac44df447ba0de2512216c16904d9109e81f81b6884b0aac967440985561022211c0b31141104e15b8936882340fc58744099f4647521f4c12d0d06104c24c43cf825a43bc24c43cd923e2a2a1e2c3e916cd0dc611a8370875b31c462d824519190c4600c8310872b040c23843719daa327c1a08eca86d30c1c184889686cf31841b2cd491b0a2ea46c44361a6c202021accfc31e5d0d5e212937081c303846b0402f805e1d6a1a5c1e721bd0cfe57c83da813f12f41848839013d0cd671c8eaf039a376a180c2e70c39098e085861c84b337cc0e68e48846b08d47668343193908d619d833d194105e60bc8edc844b31c465181cd18f907ce0f98ed6844338fc6f481cd1d8d08662088b1e82ef05dc2c841799bde0734722417782ee05e40bf8c70840b333c0e68cd482ef37bc65081771c3507f60bb843283e7390c0e68dec83df038c09d41c195ee28e20decd37198236244598d48834f3fdc0934185825a0f32070c0e1198105c6449840f17c100d604080350991057e7ae888482b7105c0314035806a020209ec0891b0d03860418c6081b3074c76e40c980620382063c4ed09e6386a04fc3070759024e1a0817080c7041c238404b9d36091469140038006024c025865d033a3ad2025c0630006024c6fb804b02e6079470f817921c63b8a025c09300c6000c0258ca90192031c72681e51c3e37dc1c281eb19ca027c77184f101b22ecc7b6409f8a6e169c26b84f9035a31e421191c9074e1612025cdf700c6000c049809f1c3e032476d8025002e0e2c76984d5067a0c3c370866f0096021451040c98712024e03180031dd2024c77180c91bee298c0648df703be3934299813d1952079470f84f1033e054c76992951dda079470f81df1c9a2c9c0f48ce500c23db434f86a90db60704269862f095234a209ec0c91bee079470f815b027a3b6a0adc38717523b4a09ec3cf0e421b6c27d8a008193079470f817903ca387c27881df1c9a073429986611441024e0318003013e024c70f40c78006077c031409389f216b47748c391bee077c7268533039a031c0b98eb502ee32a40f58ce5004e018438a86ab012603247694093803e024a063cc391bee077c72681cd09f216b40f58ce509421a4c063814d19523b4c0d680c986c2136a04fc06303ca000a031c0031dd603240318a4b1952027c771813d1c3e05fc2768ca907120e2c76d8ed319e2163c26584e509f504f600180c900c6062432e409f800630e4031c0c91dd637dc04f8ee300c6387c1c4838b01b23b6c76986df0b1e0cec39284a281b313341c4838b1db63b4c00f8a2680c73bac04f8ee31bee1334064800300c639341c4838b1db63b4c00f833b061e1b643818364813f37dc0648eeb000616d47ca8e1f013e0e241c58edb1da6039465481ad01b23ad2072c4d5003e05dc012833d177645b206cc22f164e0b84104409f8a760322049cf83027a0c0408e865f07ce024c04f843b1a5103260018ee9019203643a58e4d039a493206cceeb1dd2000c65480e518723b8c263858902b6298c06c415b98723b8c0a9838703123b6c70f814186862382072cdf70c7a032206ccca9037a3b4a064cee90006036477180c901ca3fe465440e581923bac38c872d1f061ca436284fb1da6039409f8e1e81cb000c0c4815281933bac38c87290d4e1b140018df7019239346438ce503c6387c0bc814081931c6439686971bee061465487230e521b142c4814700c6387c0bc84a3019246040a68333003633947698d29005a0c147e1805881b30cd47748eeb0006036465481ad1bee134429880e51c9a056c6728c870d5a199c796854b1db6161c942415b89a200b48f991ab06660d8476d8ed31e5a007c342830e81cb37dc268853103ba07646728e1f09e6039476d858b1e5a0e4c5df872881cb06b42df928481b337dc2688eeb0006039472680d903c6339449e8c8681cb134403180d99c3e05dc7bd406383b2000e0f98edb01ca3b8c06c800300c639f42cd838b0cba3b4c0b9818d09960cec70f800189e2144c38f87210d8a1b6c0af8001061d03960ad80d981ca07cc76d80031cfa37dc06c8ee30b36069c3a681ef03ea0e2c70f8ce51da60cec45941a79bee39f406c8ee3030607cc76d8205000503666fb8003034e018c00180e51cfa07f470f81750b46) (ReplayFast.packedGroup 6 0xd6c055809b0262029c01f841f0ba60934014845b0ca21e0c6a240298bc610d423a80b301da492c35c90250cd20a8c229844d0e1e1d4437e86c702722d7430084ef00520e4419b830288b700fc2f180c506b626a45db8f991341107e2f1803f086a03141ad80ab013604c49358fff0e8a3ac44ce437f85fe03141ad80ab014e363c3288d7505c604c415b8be9122e2674557827706fe03ea17fc0c506b60bfc93a80a713c90de612d841e85ff029c062835b021a040c6398df5214104c6053845b018a0d6c098897f20a602ac37b8a150bb6281c9118069169e346a098c45b11da03141ad803f0262282c1f78a148263116c50a80c506b600fc21b813116ba1c3c37f8d7d1ffd0a569419174826303141ad844108b623b43e287c7007e0f0c1dc8a13141a29c418a8559052a04c450283791369029e22d80c506b600fc05388ed05fe25fc21b8a1507de282c35085d31ffe1d3c7fe8f0f16ba284c1dc831521d62832350c0c506b6029c22d803f11da0bfc4bf8a1507de3e6450543ef886e010c1df8b710e1e1bfc373902507de3ffa17fc45b014e04cc0348a0708b6488c50a40a788b603141ad803f090a02e449288210d4201a409d8ab107fe0bfc57283bf014e2b22350c03f0172249431382d1043918c637b89e488b718c4034845b018a0d6c35586630d411aae22d8d19133a116c68c863100d2488c4d546a193361c1c4ce463188b603141ad86630d41116e22d82bd0c62141a2c5c55b0cc1141e09581011d86001c7a7445b807e10dc062835b00d2162c2f1845b054a0aac15789171012201c54980cb11ee37645548079077206fc38786ff0dce409478d85070ba61afa22dc58b00d2178c01f8437018a0d6c99d827305b23c6c2e992231012201c3558a93019623dc1638aa91bb2019403c845b0d7f4bf4553458b956201a424182ab0c1203141ad803f124a2084412858b053611645508a6b077e178478b8ac88c63201c8ac88028b0310d44c045278bc61fca27bc42b08e61f6c85d40c5807e031403490bf073e2ac2093d02509ed03161f382d117de00fc85f80c5007e11cc09340c5818a0af42c08a14858318242f58630818b1afc293803f229a281c08083e7058224340628f028a4f149c35f4631817603fc36486308a4f149c01f46bf952600fc2399047140a20144018f4a8143383c0508cfe8b03178c830803e824f411c558403f807e049a162c5811125048e062854f0245049e49086bf058a01a455682a7024e2a7235fc2c500d22ab414d86bf134e049c54e82d90a122b8235fc70512c21afa093c705058a01a40938aac8e0b0b140348aad14220a6c38a8a9d155a0b1403482a901fe1c1435f82c923d6280c8e8806f159e160c305863e8e2b2ab41628069055202ec4b546bf95c62ab435f8a9d058a01a4383c60905363f1235fc2c500d22ab435f812714211afe55682c500d22b8c1558eb120b10b1655682c5026604ac4d38a1123921c1a162c2c5134e2ab435f82bd1ff62844383cae3157a28d235fca9d058a269c5569159046608dc7f68ae2858b2ab435f8a110cc60af4162835b153a2b8c84a875f0dfe05a457046bf95c22ab435f8a9d169e3fec1ad922d15c51c0e7e0910c8d7f2ab405d86bf0e0507ee829835a824f2b8409381291eca07ea093cae10e0a28440938c9503f7488c571412795c21c1450880cb0202120c56f8707241a2b8c2f982cb0c164b5c09389210abe019402e81fb159e09d41dd829b05be1b2c375839906ee15ac238470795be087c4904705934e41bc5564703a3922b8a268c2b709a2443237dc45308a20a5a37ac3b9086e2d5480f46e5995e323a350c79d0f363d3a2becf6f070e47621adc35b007e2b5a1adcaab04da15f44d286a1141e0d6c03482bd15361b948ac8adc8dcb1a84507835b1d7e01a21adc57d134a10dc3508a0f06b60a9415382ab15362b7406588f71bb22b3403283b90dc206fc38b86790dbe00742fc8ad88dbf03ec1168ab486b715f44d284371e4a1b2c3698fd71ffa3c3c5b881bf21762b6456283b908a22b349ad936106b62b722bec6a1141e2b0c7d98065054a1b7c034826d0afa2b341dc86e105b21b7c14d80688dc31b2c36986eb1ffa45aa2bec6a10afa283a36fc6a1121a283a350cadb0dbe1a8403482a915551b7e37086a18d421b7a370c6df00d209b455583f5103a174c4c88ad88dbf2b7455585e3056e44343b18ffd04da0adc67d83ff0e6e2dc45668ad900ca2b141bd910e8d432aac7fd8ac11536174c7dc86a124791ac60ea81c91c711ab605881c703aa398a355c0b7049e090c8a091868d531e143548e0d039e3702354c1cb03ae398a353c88b10ee158c44146a587760ed45b5469b85363ad234cc43512d91a5e0e78ccc8ad30aec2b446858d0a07440eb8d668d0b34c40ea8d3e8d07207c734457b86c6070c940857b1ed50f361e689128ce3335c81b82388cbf47fc77f411795de10fc08b45ef8bde197a337c43d1201199e3e7810d02061f3434089f88cc30f1c4de465f978e20445af40c1888e03047e145b58b6a3f32162c2c51f6519561cd8f3b0e6518f6183830506d5181e02992568183013c0604139816643dc09c45ef9a662f145b045cb9f562a1a2dfd0a10cba16322dac0ab13d63d1a11bcf3b165608da1bfc5e31cb5027604e837e8b5b4bcc38745ab85c6))) (q (q (ReplayFast.packedGroup 6 0x44447680ff0c1600fc0348915056613f41ad80ab046e3eea034c08b003a23540148927022223b448b803f1ff6249403484350552036c3a98f2481b7022c00e88d5080e03ec05280da81f7101c086810301b7022c0148927003a2354492860b007e058c639906103f50316239829b0cf9022e01f801d011603ec088816906b626ac21a879b1bc622944d48a870e2e1b5406d8069043e031416f4169811603ec08880db00d2007411689a9043e05a2116c069192a190c14180c51d6905a60b4803f011603ec0888f150e1e1bfc2158473003a0f0c16a8065135648c427f899a82d300fc04580fb0222036c239860b00d2040400e85d30c3e188c3218545135626a41e1821f05aa2d6c032855f103a0a947a141118c1600fc0948663239e3d941ad809b166208dc8b7874281f7022c00e80291052209c82489ac81b7022c014812b1d7e20a44138f4a814f0a9c324408b81b6022c240803f01f6281c0888a050be63fec034829b02d21b4c7fe8f1516e2029c1ad41698aae0b7a088c03f142a10d43e387c501161794830835b20a622942e98a130b9648f207dc0db01f60444045803f02d22a8484282b30cf63da41ad870b20a602ac37b8b7119ae27948818ac882d3182c01f80b9046e058e01f8fbb013602ac6bb835a822300fc5498ab10bca02e4830835b046e02ac31840fb81b6022c0888ab10c163fec03480fb0a062aba07dc03f086a0f0c543881d0e220a9439e863f0abe47ac36e80fa8223022c01f80ff02223fec03482a905360452088c08b1ff601a42818ae507ea174c2ec81fa81b7022c00e803f12fe26ac4ce80b9178a266c7fd80690552031440e8d8f0c8626a2062c29b1339029e3e287c71e2e282a045c029142e00a400e89ad01161c347a0870b1ed2209c414803f018a0d6c23980db014e2b2c076809b106e2ba2076c9eb06b1029e014801d135a022c3858f69007e03141ad847301b61c3c37f83bf15d243940b485d926ae026c55180a701f63e4413d8d5681b700a401f821d02222acc14d82a905721f0c032912515cd0316014801d135a414c055930724ea174c5658ae9014f00fc1df8029003a26b4045870f0dce1bfc05c923d13ae1a44551827b01f5022e014803f1e2a2dc41ad930715950076062801d00d23fec0148927005200740348ab3005200fc21b808b1e2a0bda045c029018a0af450b80b3007e10dc385870f1ed240948d982a520ea03ec13b8227014e0bd200ec02901da007406d8163011641bc50b408b8536031406582d1005200fc16388f70116376456a822d00ca0ee437082da85ef0d6c0df8f0f16e20ee45738acb0b162b52045c0c5007e1214163808b0f41058e06d801d01da41bc062816305ee4b1438b42f7818a00fc21b8f15037e3c3c1ad83b90c160bdc5098ad10202164217bcc950f8a22920b1c00711521f1a06dc01d01da0bdc151829b007e0b643698ffd02c60f7c30588ed01b604044b4891c85ef00a449342a3816625aa0b1cfdf06b5036e3b88773007e10dc78a81bf06b60edc4528922803b036c05980ed007e10dc3a980c5003a0b7206dc0291566031406d82cb140d03b6062803f00520a9407682a9156617cc48b883b0abe160c1ce8aa881db0a9406d803f086e03b4476816314262a1c38b86d50bf2284a0b1c029142e140c06240ed818a00a40768927192a03b4062803f11ee247415280cb1bb2019421b8923076e06fc370870b0dd6058c07d829b25e1058e48e803f12460edc01489270be6032c080848302c609d441d856b0263157c2bf839906ee2d5a076c2a5007e03140658dd900ca10dc01480ed11ee2b541dc86e1037e1c5c33c86df011617e4573408b805203145748163007e10dc47b8ad5077206fc3868f410196376403c8827105201941148d5b06b6484c01f8437077206fc38b8679005249d4422808b159600f44d140ed818a3254152803f018a032c6ec85f300ca03b4105822d043e23dc27c816315a2157c13a82f7077243fc5ae835b0e1641743758843158d03b6152803f0196376403280ed11ee2b441dc86e10b8503b601f8437150e1c5c36a85c281b7031450380db003b245c0148ab3045a087c00e8aae81b7031448b803f0196376403280db011a2aba06dc029192a2aca062c0c500d204c415180db055a0a9c50340db818a03b409882a300d200fc21b80db0f8a1f1c47692a70fce284a06dc0b7007e10dc2d9875301b60b7417f80830112300217fc96b122d0bde42c8ae48547040415180ed018a01a40988a6105ee02dc01f8917155e2ac41478f0f21fe2a9c38780d506b50a8e076860b018a04c4240803f086e034436786d3204a3ff48c38f1501360d6c1ef8f7107f23e441418cd71a2104c654980c500d204c48378a04826303b45308915007e06dc78787170daa03142fc806881db00a45518ae9007e03b487f835a81db00a44938029007e36545388aca818b00a406280ed23922a8c559802902622f1450b4131867200a44138829145e287c04d82a50b5503b60148ae9018a2a843238671207635ca062c2d101a204ac2ff80c501da24945c9803e81db04ac06882d10bfe2854062c03f017223b45028d9514e2282a053c0b915d100a609880c506b60bfc05580291356026c01f85a5156100a6062835b05fe02ac098803f005201a4985833080530dfc17f82d1018a) (ReplayFast.packedGroup 6 0x4440958dd1039a3a8431782ef02bf186c1cd4159826e1232095c111003a0a7c1488ea705de3b22088c01d053e051c0a48e3905de18ba07ec01d053e051c0a1814906c603f471a8db50ade091c0858e4b0c360bea07ec147028603141488dc5038a37a2062c1430292271205ec12d024902860968b24813f1b3c81286cb1fae3da4857851b20ed004600e8de70b42072c71e400d80223a4c008800d086a48c43a28fd7212a1d3c7fe87471e82095400391cf021a1f3411b8a2d0206442434083af08da28b47be85bf0142186c1c64011801a10d491887451fae42543a38f4106160fac00891cf14590046003853f001a10d491887451fae425400e825507be110c95590230bb6198c08682390f9a33fc2328d110b6a194405e866705de32c4518850d04210036055843524621d1c7a0809b14ee243421a92310e8a3f5c84a8a2c800f12ac0628f8f001a00448de801d0652027c182800708fe0c2407e861b0c2e0fe4084841c81fb12ac7c7801d03f6165a062c12b01fa044404f83051d260314003830910a21ea43e980b30efe0a3c8228875111a182c39583368257044404f83051d26001c6f1812b10a21ea4446915905e903f6088809f060a3a4c0ac8de301fa230c3d988610ff222020acc111013e0c1474980c502b21ecc43087e3051622020acc59f013d044604f811102b2167c430415982b204440af8665060a027c8e385d323b2026c0628011001a41bc14d922312621fbc15282a7218247a20afc111018a378c29680fd813e0c1421f80fd238d0566088809f060a3a4c2cf87b28223044404f83051d261dac0ac8111018a41bc911828682b31dec088c09f000e0c1408885d302b2057c0cd8855082643ac33083c71e7a21940f5821f05ed066e06281110ba610d42458305013e04442e98159018a057c28783451e6e026c22084bd002208f47498307001a0a6c03482db16ba3c3c1d7836d0c7a015c0d7893103361484152826b036d0b6e38b86d502c7487400e415f818a2dc42d6828e82b3027c1828e93018a1e9491183f507ad044604f83051d2603141a781110f4a1eac9118b7122a20f5a088c09f060a0fe404d834f018a033c42a92230a1e0d12067cb710086427a062c09f060a033c45f843f238e03144448e9301fa21a43dd906f0fd5033e04f800708fe0c1400884c11d2621a43dd8437019e222414d906f007e1fac4248de316ee032c4678605055629ac3c884590bc20efc372889a819f056404f83051d261eec21b88690c12044442482bd0fd60adc75889890e161d8c0df80cf0c59044604f83051d2645643dd40cf875e157c1d240c5a396027e00380c5013e0f44088409f82be0314067809f000e058c446886d0f2a232c10f865b0792019c3df416382be0314067800702c6222442885e3146a1ea4101c3c900cd058e0af80c5000e058c434877b10ca087c7e583c900ce1e920b1c15f018a058c91188c70536228a0b1c0070f2248ec3b18fb107923fd4033876a82bf033c0b1809f0fd61f4c3ef87cf0c9a1fba062c0cf02c6027c06287eb0fa61f7c3e787ef0d661f8a062c0cf013e0044006815f1186223443680c51029057e067815f10fa21448cb888082bf033c04f8007060a0ac40af90eb05b6007410a82030f16218414e88a284070ac412d82dc82bf001c1848307075e0da41d2919f0af207ac32b8e8302be0072067c163013e001c23f8305097a12cc255800d21d60bfc1018603078e148c198815d069604cc067434b801a00448de801d044e26e2198c00d002246f417f801d06531aa41b182f30c390bfe0fd8011000e007423f8309097a0f841838389233e0bfc2cb86170c3611c4031810924de08f42df42ff89563e3a067c05908962adc2fb80ce82c7043c04f81630f221e54136877b085e0bfc88683038ebe1bfc29342ff85560ad43d7877e85b7231c43288bb16c6232a0b1cb77000e058c10183c90c2e1f5a0b1c4ab09660c1400390eb013e0bfc291801d060e058c43088bb118642c410b812b0cae220474582ab0e7e07a4779412b820204ac0034163800e0404095816285ab46743544163803a0c1400390eb02be027c32b82ff05aa058c16d829d00050bfe806800685ab0c1400390eb013e21a4436885d10ca178c23983c305aa121c0328f3d10a9027e8e483031bc6182c1948643098200740af82ff0662027c998806506961fac3e987df0f9e1f2c21a8473053a21021a5c01d02be0cdc90288650ef6037441642ff8982220443087e305fe481219cc06314450cc600e800d002246f4305833114450cde00e815f001a00448de8889110a21443bf8435017220641e18267106242445ad43298c16001c8e4830521d600740af83291ad20cc6003847f06120f840314329800e13042c1834b013d0c0e4d78b4c85ff019404f42f7800e11fc18483e10786358c742861700c50bd647b883085b71dfc3d48885110221d424f8f0e845b23dc09d412b82563b0a0fdc007060e0e249bd81eb06d1057e0af8217042a1dfa058c6ad016238c40e78e8e82d304d494f4163802213042a78ac2822315e41d240fb8712125a06dc2671b1635543ff8d60811712041944069886a00fe153850504661b2c36986c11ffa1bec85d40298f6e3c3a00ec08b003a00a401f892711aa0444476806901722492034c08b122e007446a8029124e)) (q (ReplayFast.packedGroup 6 0x1e8c43586630bc6418442d4247815a091c135814302921e8c43380ab01722792135c247015a12fc0a184ad0292177c42d88670bb235dc05c82579a2635c2123c24705520a6c05687b904ae233412d8f2484af002c0a181490c861e340568fdf1161091e005922307ea17642e98247132222d2123c0ad07ea03fc14d867d08a20aa497786cb0d820a5c12385d32446002c0a180b920a6351432187bc84830a7400e4115a4521f72062c2a5054e0aac0628fb30f79031610889610f3d002e08a80c5001602b4431886b0f9a07ee12d815fa5760072062c11510c6002c056886b02be20ac06287a31586198c032807f10b60b0c42b40c5855e17ac24280c50481057e08a800b10d6218c056815f1a321e8a0afc0cb058e23dc3bc8dd910ae01942b186f4822b045414d800b015a233430482ab05b229ac36983fd118a3ff4543878e822b0a6c00580ad086a488c464879301fb1edc54340d5897e050c25681490cc61e62005c0ad022a07ec06a800b053603f43f2821100d206da07ed06f07ea48a43da400b81aa07ec08a80ad002203f4005826b02be095a135c2a920de20743b442578f2e40547cc87d482bf0a6c24281470292174c1fa8797202a1f540af82a5027618e20afc93101362942005c11503f6035407e829b028a052482985d307ea002c2f980c304e24ce413d82a526521f02005c0ad022a03542e983f5053610d4007800b007e47a207ec29b0c1612041088101083a4bfc008828302be042c6ba40d583f602b408a860b0c4e218c12b87cd01fa1de42f28435103a2a1c1528bb70e1e3ecc42980d50f45095e3bc881d01ba0a94415863f0abe160c1ce885683f704540fd84bf095a177c31380ad10b608fc3e6835101f908fe0a18149017245d20fdc4bf095a177c0568115029207ec456829b08e6176433e87e5042206dc1538233059a3a8a0fdc0ad053607ec229845108e6007410a85e9107a08443ee82a9102507ee14d84bf095a177c0568435137607ec1088257047e00fc41e4257854e1dd211fcfdf015907ee14d867d0c16003c0a4800b0fba17640fd91e904663a720fdc29b0cfa001c25f84ad1ed6202c2c180c30fb240a43cb4115815a231408a8867053626ec3c7411590ce0a6c22981150fd2084442382a70466206c3c7411590ce0a6c15481150f1d066e150801c81fb21ac108882a815b066c05680fd10be07ec41f82c904221f842f98145029209d4061906f0f6108462f9814502920b2c065827483f700740cd801101fa217c1198255015a050c0a4821103f61fec14083ec8423066c00880fd10be08cc12a88bd028e050c0a48735050625845e287e083f722f42f2885f054e08a445c91e30d96046c7908fb90f6225843f0419b81fa2d3432290c5097e12b42ef8389223d057e0a181491a2102b6008887f01fa004444380ad109e2f14895882e815b004400787d1014204b432280ac81fb00440cd80fd02be07ec10887d10416213c44385e3146a1e9c2238067026a05a424d83d310ee220c1d9887084230044427905500221e9c8ac903f105d066e07e815f033607ec108820b047e1fa490587cc847f057c0fd819b01fa082c11f826b0416193c8eb8256847f07ec07e820b047e09ae32d901d10cd08fe0fd819b02be03f4105823f00ce095e3dc920b0f4508fe0fd819b01fa082c11f878f24161de211fc1fb02be08fc3da900907921eb211fc4bf028612b40a4813522ea08f64f280ab0bbd0846108812d1ede10fc00780a1015a040423e823d083a18541c39000847b04b41c08f6e8423003c096810120aa3c0a0fdc15f002207ec108886b111604b4425814905363052108c84b0022222c0a4886b059e154a0fdc0110336057c07e903f0fda21ac445820b053603fc44f87bd088e019c8eb85c111921e4c0b49303114d066e0af801102920a940cd888b10d6154c154884b12ae1fb20cdc15f0022066c42782b5056e20bc81f87d083370ac415782ab0f9a40fc415415f802221fc460815f0556217a0afc01110fe03f410588c102be0a6c42f415f83360b5c3658fd702bd066e304885e82bf441445e40fd81fa051c0a18041002221fc42f829b02be186c095801d04261e220afc147028605663a6801c829710e424c40fd8286051c02081110216042407e81188257050c0a48e671b86091c73d4119828605248ba41118286051c02081110c361d92088c143029233fa07ec00f021a186c056404186c60072008c041028e050c07e820b05d20b8400840fd803a051c0a183630e9a050c0a482e502bd03163bc885f0786218a020c041028e00740a1855b04560d8a020c01d01fa010408881cf03960314121812b10be04643bc412b897e050c00784ad0292194c8e58137015a168a08cc86302860f0c08c8389003a051c0a183630d520bbc6f041199c02380c30d8e04818b218c0a181491baa0e240ac8dd3018a1de2088c01d028e050c0a481191b6207440a581111c45046643181470286051425a84ad047e36cc6db8dab04ae20ac13b87f510ce14942868dba8083051c4318987003a050c0a2804123ba07fc31983a30ef204640ac80c58786217a020c0c5003a050c0a2800b044e1de43fa814b1bd236b412b882b0a6a09e43d18057008231c2062c147029200740a18e351ba203140a58111844e1fd207ec01d028e050c0a4829f01fa) (q (ReplayFast.packedGroup 6 0x253c4bd8979038a25048ea875f0dfe0a1c1ac8f3904d90a1e4a7897b128247543b18fb10ebe1aec15588e51fea23ec8c584268403003484441c580d204b409a88fb203a23920c9c069026f04dc32991cb091a00743a5838905a903b61138f7c811f070c100406980d2007445c8b59053e023c143898714a62f0c15b80ff1d922f0426880ed1ce20bbc75340ed8392071476390031bd1023e034801d16b20a7c152808f0006191c1728bc1178644343ae86b701da064c0dd8293053208cc07f881714a5064e172801d015a2f9419b86170c360cc439940ed803a400c65580bf86161ac4757408f80d200745ac829f05d2000a034c01d17020a840478a5300d225cc10980bf01da47ac5e1889516b103b65c0897304260a8411783231efa370a05fcb81011e294c4b98213054227b42118b58811f01a45c088b9019634641638dd913da25cc03c821316b20a7490e86cf0dfe023c04d8211176a10c47d493351781023e0348d1911ee2eb416380cb1bb201944b98b81042627b45ac829d243a1b4433b808f173629445da80a3000634342b081eb1076195a034cb59036e2e0414e80bf13da0a9c0348a5312e6084c22a91df0d963f5c84a8bc3059a3a9c738822f035606a40c8819d1d8a326c70b8de9094604fa05fc06914a62e047d98ac3001a079c2a48e7c80d306dc05d8b8112e62d64109829d114100360068d1900d200344868b83036e17947d982a50cc62dec36b85d90e8a3f5c05f92db01422e1404d862b08a23f1a05fc00d00d224345c181b70bca198c5bd86d70e9e3ff405f8129170219fc884809b23e21472006c069147600343298a52801b01a451d81330c8e296c52c80ed036e00342e985d906d103b65a78a4d032603b45184193813617644c640ed969e29342398279018623ec09987e501e203b43748a4303260efc152858080d30d3c4b088fb069e296403482db149901a696d8a5320a628c43f2860b053601a417d81b686eb084c14e82de85b70d3c96d8a5305b63c521b4d05314990d3e1a78a5b158623241b1d1cf014a153a1a7c2d10c4e0d3c32b435b958601e400583518232473a1a7c34f1586028403c800b02310d3e1a7835906a229321acc0ab0af90d4652c8f390e8a3f5c8ea8a30869f189c16881350cad0d2e14e8894868b27645d18b6b17423f2c521433784760cdc0e381c517f10cde61881cb17e90c460338135003a15f41c4880d008209de4f481c284870284097412186de0f54885937480b706940d1818b0242090c29f878305e236241788c6105e20f9c6c283110db21b1409f805a8487067413b878305e2321419b81c703aa3e448018f0b038638dc1218e60866f400c78581c312dd0cc60848f78808b23644c9804513810c360e78e28861739b471281cf1cd1022e3428d8b1a6e074c6b04007800e022a076c00701d9030600380c08613001c2da4307800e197a182c007248d0c06003934085ff001c1ac41a7800e069a17dc00713650bde003837485eb001c39d42bf800e19d214bc00706190a460038612851f001c452428b800e3fda143c007184509ae0038f1684af001c9864247800e4d3211fc007254d08f60038550812b001c04a4211800e484a0b6c0070ead052600391448273001c797412b800e428a08cc0071f8504560038cda8223001c7a340db800e3c8a06cc0070985004e003801281ab071c71d40cf819e381c0e58e58819f075c0e78dba818b03146f780d91ced031606281d103ae3a1a062ce0703aa3722056c04106020072008c51d16062532007cd8f1a8a072c6ae400b801600444438011001602b406287a7001e43fc43d400f8016004406287a7015a050c007823f0fa2033c3be80d504220a0c32a40d591160fbc3f88870819f0464007c00b0022213c06287a7015a050c0a485d301aa003c3e880b901fe27943be809b019e04e4438806500de3cf443b400f800e004400580c5015a10d425f84bb028e003c0a284ad0422222c2f186091ffe43cc3a2855f1fae18ac152816d11ee080414482290d4d03562e98011001603143d380ad086a051c0a4882f050648c41198e330e8a046c8c5828d1d210316008800b097e12b406280d50cc6177a06ad05310f63ecc152884f12c21c0c44540c58022002c3e880ad0172035406290530bb221ea06ac4bf028612b40a4823c818b050c0a480b920a621ec12b87428017007415081470016082c088810b01b5002e08a80d510ce178c00880ad0016031400e82a101a2050c0a486990ba60afc26d812a822b0354056800b003a0a8408a88670f9a21ac05c859a822b007415080d5018a0344005801110d6190c64a89d081ab02b406280d5048e41bc3f68437053600fc08a80d1001600440a381430ab60b1c02084db0a69091e05680c5086e0a6c01f80d5022a41bc0a281492446182415587e914d6032c2f082c704e90456423922310950356062829b01a2002c00886430a062742062c247097e050c2568149018a1fa43dc81290cc64b22062c2470016031406a8a610f99035600580c50c8600440a48115192a03543cf828320210356062800b022a190c06a4115818a02b421a82470016066c056803f0a061f22062c0ad086a091c13580c50f2e1fb42f191d50ebe1bfc36b81151ffd0316056824704d60a6c06292230f7a198c7ef88b484e3414c136426b8f9a) (ReplayFast.packedGroup 6 0x4a3c46943dd891a4b9446842c19f32186c33042bb815e10d407a848d11a20adc53a910c823f0adc88687631ffa10d423c826d24de0f74239910905760ebc1db88d70582237a057c49911b6123446888e30ca6472c05788e711ba275408f80f52522236224cc48d11a2007446c849911c6045c07a82150695126600e88d9053a12341bc88d0891b123446c449785423792246c769091a141c46d448da446239a036c8e701ea238c2408769020201b416688df10760edc2af88390afe2d741f185db16ae1c2c387826d06ee1bac37f92ad0dad121e3a1826c884b109400e402f805e0442138c5d904e10e7e1cf826c84773fe400e8143090e12340e7823b03b2077401d448da0063dfc61f44879efe30ea23ac4c709e207da238c53f02860f942058f7d1f1e1374936801288d3301c604847088b7194492c405b80b63df213cd00304f111560838a22883f107c30d845488af185c7bc445585de007419b8be5083e1154399839b06621744941445585e2114e1778a230039107e17780408757002c17f43a786da06b41b542f387563242026c34109f6006402642ef844e3df400e82ef05e6109c11382f305de3df420f432d865a01f41d344519ab2361c0e58d3c889b37fc0eb8efa889734f46cf81d71b0d10e694084708077106420a83e50075109e69a8d7b03ae35d21feceab1d7a075c6ef405180a20bfa110c3fd04410816668820503ae109a0f9c1f30872073c0eb8db8887339540e58e00886331b40e78c74884f1a5c668441f8c361a3a209ce5f1dca072c7054179812a0282067c0cf02f1101e21c8496816302c43a643fd87fa073c0e58df887fb36dc0eb8e4e84bb097469f40b1a00602c21f7c2af05ba1b2c3698fd71ffa29747e943ed9b1e369c0eb8d44878f32ac045437d866e400c1e342d1862a3e6457583190bb60df406c41938b1e064a0bfc4a705a1051600c817e80b7016c00e4037828a00da1f0c11108e107de0e481f685f7182c17d43d7a44628aa1acc13506b10f460058094878f08ec1e381c7039e30d21e3cc31039231221dec21114a100ee01d80128767070c24884a7226d0eae64c81cf18f50e964e18994866b0cd41d28db303ae38ea1d2c1cb039e37821c8c1d117ea074e60181d517f107460e981d103ae30d20e9cc4903a630c20e6c469047631240e68bf883734b1c14181b8871b0e441d2838d18dd0e960e981d518e10e466448c7503a2328a1c6c1d7190509f6271827c806f00dc009437f804a1a74995403f853600fa039c02700e50da602c802d07550d3e140828301ce06ca197c5f304e90c9677b8dfb04a234aa190c01106424d84191c30d0b32253a190c06926c20c3218fc31f07860efc521431f91e60ef447d430d861a2dcc1dd894c861b0f0c1db894884bb350469d8cbb18be097469e4303859a0bf60808483092211c420c841704a63762160c5eb01761d74160875e85f310dc58442f78132004a174d22904d90b962a081c285c70b8c1728e81038e393a172c1d506190b8e7638e3f039239c216cc01d00b60bf2168c4af06fa052215ec15302ba1be4912427d89ba171a13cc53f0719064e265833b09da4db20bfc4cb068205fa07ac01d0326262c07a89f30c1609e4322862107121f5a13cc06901ea27cc0c9898b1d7e273c080827900ba23944ef89f104260ee421a8a67037d09e600e8193131603d44f98ebf0542273a0c9c0f513e6064c8e489ce8327064c0db80f513e60b4413c80690c8a0a0c4e386710536159a13cc193036e1af44f8419381ea27cc3058f6b2256160c2af806913be0e7447240f5938e03d400e89c7032606dc15a829f05c5064e15e898b13e209e42ec862704fa064c16889f10cae121400e82d903890b868ef801c8327064c13c427d84f209f40c9c9cf032611cc82389c684fb23944f882b104fa4414302861f003a174c16cc21325a109f613c83e724c60c0a13cc627015a279c13e8627015a09e4472427d8c4e064c05689cf13e2488c4e342798c4e02b413e8279131509f631380ad138e189c05682bd01eb03d44e742798c4e02b400589c71d620adc3858cfb16e2277c4ec83c7064a110452883151e7a0db4016821084b70a84988420184b60ac40cd82d881eb488c4f840ad81ea064c056800d040217bc0db420181ea09e409985690d1902b607a8133207203d40c9813304020be405682fc840319c40db801d04fa3df467f809b0156000c14f8b5f0cfe2d4a056c67105c2089c0ed8f7d015a33fc7078c410156137c30c81698bbe0f8c19840f585ca03d403481690252253c10e8a3a82d30b9459a82e5129e03d403482e5170a05a451d81011f42198c1528b7b170611cc2944169a08e11cc7588b7b0e164c1c5b88b6a81eb0b945c2848500ce111c1008135038a2e0c1d7810f06b2178c5bd816907a610bc5ba8b6b00de0c842b88b3508ae443405d875d0ebe1d840db8f410e261bbc98e926701ea113c97342e585ca0d3c08782e9026a0d642b882f7053625ac16c84070d961b3c75886ff178e1b5c5de42f780ce0ebc24281c5088e2d7c5b08b531e721d140b48ab916950ba632b82e58006007416dc2a1053e2cd216ac2a100050b06371831f05810a4e06582c702460a5c2a782f7205a42840b58495020a0a4c29b832f0b090a4e29d82088403080451d4287a0de23ea0e2c19300d2))))) (q (q (q (ReplayFast.packedGroup 6 0xf544a3841d0c1a24dc0bf9159125607f41fb8907001215b40b382c7011d092649b89530bba0c6c1fc810b22b242ac49542358906040420e855b0c960f7c08084830efa08d40a4409581a625441048117129a016c21e89530bc611ac53285d30bfa1bfc4a8895303fa09cc4a3809514a108d6258877d090604041ef817f0ab63e9c4a3801d046a070c0f982bd0a2e00242a5423187be0f2c118423587be1df41d783b1129208c61bd8559065605220fec70f16ba0ec42018948812b1df41528094833725440cd90ab0411034e4a7895312a2178c0698177037a016c114826d025a23c405990270462251a069c94f12a2254c3be81fd01a6092417f89eb046a251a0fec94f12a6016c1148543128e142c0fe88f1126e2fcc269424992a625444a780d3129a026c05584a9131a09b2069c17701a508d64a985e3176e2532118c95325ca24da069c447253e150c4a480d3128d08ae5a685d30456026c05088f104621d147c942319ed2421449b422b969a174c55f4229929e2534114892b0bca4184136894d00b617945db8a71128d08a61148953090225344a785f300b61df487f826d202a09ac4a34229929a253c02d86270bc6195c49b8229045623c42648230845725343be8483020242ac06581bd04da0f7c3a48bb7128e0c642208f0d025603643108539083908a62f1892b016e425415a916104921d7a104c05b11e207f64a985e3146a24da0dec95312a2178c02d81bd224623c20dec95100b604b487f894c83372544495895308ba24da0bbc129026a23c405c894c82d7254c4a690470a9a23c468c892a80bf1914862400984523df4004404582020afa01ac41304b2073c0eb8dbe8013066c2dc8009003a08ac114803505020cd201ac19b0b72007400485c10b7a011408b822b0452082c82a803503ce0b24102861d054a042c1ec861500be03ac19a405f820e033c0e681f3044a0d0c042805f080a25644ae849712bd017e224836f06e6106c7b84035808a41540b58009033616e400e85bd019e07342e081f30b62045c11582290442082459384ab0686017c30e864302ee11247df8373084200d20bbc40505424ccc0bb89fc82df05bc8d484c882d7011400e8009033616e400581e302d616c40888013023247fc0d383348337156c0cd41a784be0984104419b8012123202fcbc922f5002608b8349008a140c82a853b001207640ed801d045608a49408623250212440e184b700be066c05589e88337030c3aa810d1ec209d202fc10713d210745e4830122f60a8462140098692070c257822903b607649408a65008a030c0a389e905a202ac004929318e603ac4f24045822e00741158045033604ec1f6853b00bd066e1a480cb08f2017e022801d0ab61aa2022c22b008a08a400e85b905120cd2022c0450456007408b85b900be066c01e814703b607740ec803b034e04ec35792811ee101160cd805f007a16f42dc85c10b62045c00e822b0452161c022814703b607740ec9125034e04ec0de404580be08ac114803d0b8216f41b783a5003a045c2dc819b0c3a04ec1a490c9058e078c11086f9069a011414e82ab02ee0f320dec36f089609740de8235198106f625181d70de5066e237805f007a16e42e085b1003a08ac1148587020e0404084861d028e076c0ee81d9038614bc1a4834d033622bc0fe8d82833704e40b691f480bf16f42dc85c10b62007411582290b0e190c0cd84ab07a211b40838101075210c4225861d23b6017c0ed8333037a128c6a08d3919760e4c0e043d1845200742dc84ab0456045c0cd83490b7a1704864813b089618741e881d90d8608a4115828889570774255419b869216e400e82290336040406590c908f212ae5938224833716f42dc8117003a08ac1148587027618740ee81d90862017c199819b0379128e0eb8cc91a9a22cc6d0443198be31840eb8c66844b089421881d70396320211ac177046a02ba0fecd3903ae3bd47108ce7195a07f4778449f8c4604bc167860f0386088224ccee31da6387c5d48ca8869308ac114828106911236354801c88f3076c0ee8dd887a308ac1148a83120e0ee41df8a8114f229fa12cc25908250d26005801d045608a41a481170ab60f442e082bd066a076c0ee83dd08b704ec21343dd851637621e8c55b0c4a05543a58334869308fc82a801d045608a42ad812f059e3a9c75b81d71efa3772180c907150608744fd42d9877e203a160cedd17523b3a0c9cd1f0326349215dcdeb032637ca023cdef1a423b82022c047008906fe7398c831cee2ea4708411f8a8214dc0204047808e246c1a440af921227f40378a8880db0f44050405b803a02bc46d805b11d2047c32180f5042a239c32288e30c1601b4468813b0d7a235c7b592f50abe237c1db8b5b0a8a099c31181df1f22022a036c01d015e236c02d88e9023e190c07a821511ce191447184350c161da408082cd00ba237c1db81bf0e1e1bfc11385d30c3648c446b85f3219201b417e933109ce0102113c2cd0c16188c2a28b5b0abe20ec2f685f10601047e05788db00b623a4305801d05422782057c05b239223a202dc48d11a202bc02d80b911cd016e24c88db003a047c328845b00b608ac2cb411f91b203d4057849911b61234468801d11ce10d423c8227023e0b6415d83dd11be0b0446e42d985b2165a23cc48d11a2) (ReplayFast.packedGroup 6 0x9c0208c4918960e047748439020e01d200fcdf1007a39e400d80311c3a05d4010916d0d3e1a540028041070e3b3c0a6880d1d2609da00dc005003e00f4670855f04e63b742e284ed07aa01640b581111cf237c40c180130232348c8ff801b0066439c074880c8067312462586930d8a45cc0394005803e00f473c816b19c2157c76b85c7010e0e4c270811712c60014025896705fe2b0c05c88f4800b338401e8e791dae021c2af8df10082007c2708393022e258c2e48587004200c40198e1d02ea45b4279890b0d46123c089867312ce01d405c8004809701642908056803f00f473c8ce10abe007c76b80870726164c2708964803f007c02581971d5d012e01e80411be2157c6248c4b0702081c21c8eaf0212040c682804a803f032400f4027829a0e1c767401f9be200f473c8e1d02ea3384013916d0d3e1b6c020816b0abe31246258a85070e0e04767801f09aa10e41878111066604dc19f40c9807a39e46f881b1245e3b74199835d099a060c8c48ecf0e42007c6c58695012e3c1a039ce1d01923aba01ec03d194601860bd804982ca3aba01ec03d02f600e402481ab1d5d01266708ca302f601240428d8b007201840858d23052e37c42af81b5048a06e474d8ee7034e335a030ced7070e076470e8eaf03560b02024cdf1002e3384774828b007205cc03080730046076470e91810d4619b43398049000a0344087813b1b1501ce00b802300e501860b98df1002e33840118e4700c201ce1c783931dae17041c383db1d9e0ccc26a915a80c301840b98073056b387414bc1911d5d0a2e01c8d8b021648246918eaf0356064476e80151c3909d601c817b85de3ba2012c17b004a19aa139c5bb1dd1098e70e826183163aba0a2cedd028a14fc767425d83da387212cca491f962ec212bcbe5066e0cc20a5c1090216052a124c49d020e101a123c41b072a32ba0e5ce051db6072c72b42359efa2ca411a819d1d5908d659490031dba39dc0e48cab1c8908ae1a1822484130bc40de41ff801220320e9c0e7011506a607581a30511055e09b802e814b084409c40779bfa055a03ac075037a01dc0ed81d280ef051c09c80a50072067c0d4869080eb14ec0a381bd00ea076c09180390352067c03b845a83a3124421c4077821211f42a184912502107473740758a762f540458f910a76042403a8687087101d60e88bdc800b01d4002807683fb013c1d540d98bb6177406c41d583aa073c68341f183fa07c20e3cd0b038e343a06ac30b0d62035475741f194d207c474641fd94d207540e38e6083e3073c71741e19b4236646338ba91a99074e29d83c683a32f9c0ea8be2837b114c177801d037a14ec04541bd9956114a0dcc24f04a237c20d9cb67014627320d7c945007e24d20cdc00b024905a6191830d00d103ce06183df01563a4c74c8443185e09ec079803306a500fe21b803e82cf0a0c99890c882cb06a401c401980320d040b0c0250d3a058209ac3d508820b4418a8515064d04be1ef846081e316f40d5822e81d3173c7b0861b003a3e44086804117be0e4407340978416025c0208bdf01cf1244071d28100c5037e1458296812f07440e940818102025c0ce801d0c16037c14191291ed6186c0ef826281bf020404b819d0016038c05589e9018a070c0b340c589be186c14881151619025e040860b05120a0406f85f305920784398832e8103182c040815505120a0407191290c36022c00e4081818a186c0408f91008102063058081012e07c40fa8f6b0b9a0a0c05585df233613641a740978016031404086430c16120404b84d9091206bc073828301be03a408c91f51961039e164825702da173c197409780160204073828305f60b247c881b3087605b404b832e81cf02040738f91036502060058199032e02040b281190371031630591290506120486280ab09be05a2052c02d006207fc17282068103062c0aa4039801208ba017c067010200bc1c4816a805f0074040802f23ae019c09a80d108fa0d640788fe1014a10ec01c8389101a0e3430a9375070e0bfc24481d1004203145fa8bfd030e013201cc02f01e23f8406f80a506b210ec00e8081088e4b6c78590031efa2cc47c781c304f6183425285f70bce00e4561812f059e0b8a078c10901e2040c0178447026a0a04869801281e30204017827b1efa0424188408181020e240334081826a111c24d822f005e4b6c13d819d01e2415400e81e703ba04bc110403980ce04d44fb8039074202942a7808081e300bc0ce81a904f603c400e813513ee105456191d700ce4b6c23e8109093e05de30a937481e300bc0058191035204d48fd82fe805f002c01740c1842e0854047402f805e04d4060868c805f04d4223847d021a47f4374802f01e105ae0a181470081059e30e801c82931a945ba83c116c9046e0b588f1125625440a48167126e25447dc811b0e8a253421a85e5201e0ba42fe416b92a224ac0a4816712c2023a0b3c08f0c1608a43218937178a422c47841499256023c96d822b00b5023e0a4826d012a25344a9877d12a2023c21a81770cc63f34055830920a623c408189470ba624dc12389c90a22241a0a4c08f012a2534215847302d624da069c17712a1025608b80d2811f023c13681bd0335023e4a880d3041204043be809507be120c02d8117049205244a9894d046a)) (q (ReplayFast.packedGroup 6 0x7400d820b004a07cc010802b06f60cb40088059044a0d0c00a83450442163c0b78035010a07ac1024011815a165400082a104060042015c02b015a165400082a100630524047402b805604ec30e402b8056052404a402b8082082c1508001066a16540b2822b0689009600e802b004a12541c4861c8057156c2e08040804b006c010865680370074194801d0036185c2cb801b004a1864306863a804b006c23786190c1a0bb414a810c8037006c02082ef0c41006e00e83850036107c011c465179611a200dc55d070a0e5400d82ef0c3e008c097927e804731cc1778cfe80370e1400e83370671003e00d800f130d008600d89870042003e00e864705ce003a010c01b0c8e056200dc01d0036010419b84810c1611547bc401b803600949a9800b003a00e401081650356064430e85550aba0e241c5811508a200ac0b482a106cd008600e801b001618742aa80c50d1d006e010801b0046182c240800b003a0b341418101066a0e14016c39501bd0086094801b804a008c105860b26a61204005801d007204ec0b980d10216041c00d8623039a43142e98cd726ea25a47b891ff060e07cc1f980130022208c010804f05363444112800105be03c436680cf06e23d042ca804d172a0fac034401b8072182c240800b0aaa03147bc83e3003500ae2c184e103ce20ea012c00b00be2d342aa80c48047182c9a984810016007401c82c926624bd489591291ed647ac2bf80b50276187430d80db07120f8c228833102d20a8400fcd8d19ea094469b401b8e66163413d8238802b195c1e481e703d21382006c00900810016240815b0c8100060068117000a3b9400a81e91cf20034242800100be071477486530182007200ac00d00be3b1c006800100ae362c096816e801b015c6c58001000a3b9400a800d011e23c42bb812904522542006c0251cf2007477480051dca003431a86231f22025a006c001001a25dc4ba904b127d003600e80251cf20854106801502d63ba400080051dca006c02d800d0b5e16a42bc8ed7025223ac47a83b111e6112402a8607239a0dbc08c84eb022203dc04c853f19ae127a00dc0051dca312462580d10276040429e801d004a05ac77486570002001477285af0ae6006c0ff8623025613a437c401b8ba603640118486802b00147728ee9021e04ec00f8ec70c6e00740128e79018202b40028ee5003e3b1c0008ee903f23874087810b1a4604ec2d785a91dae3b7400a801a803f043c09d80251cf200747748001000a3b94015802d003e034c1588eaf0aee07bc07580ef122603dc49a402b800200aa016ca85005a0854158883512f500967748001000a3b9401c81e91d8e0094087813b021e00ac016816f23d6479a016c4d7011d00ae15982ad126d00960028ee503d633840ef8e4703ca387401c8173000222dc2788edd01e23aba00fc0051dca16c42d48e791dba061c0be8183003e328c70e85891be1008e06c8500803f061c00dc01f1945000600e8031004639e40168ce10106328c02b80051dca009400d8ee90b5e2a140c68e1d042e083c0158edd070e3b3c265800106661bb432b4031804600147728041023e070a016c0051dca006c0128ee90b5e0e8c0328057004639e46248c4b003a085c109806916ea0e7451d800d020203d49ba86f50c6a2e1200dc01b004b001477280231cf23b5c0438ce10112328c6c5802d1d5e147c0fa8040804705ec7578023035600e2011c0491946008c70e80051dca07ac67082c1010a0e1c76b4023800a07947724005800a009401180310095008e0128005004600c60c48274804700c40118e788063009401880050abe01c42e3402380623b5c2c98025004600141308910804b00c476b80051c3a009473c8593007a012c0198ca31d5e06940a240339c3a00f40198004809739e400e80311dae00142af80870112084c6708ca31b1600b48d8804b0b8e0c84033812d06c2452a01ec0251cf200c476b8593004600140a98ecf007a021c0448ce1194605748f98f8b098a0ccc0008edc807b00140188ed7004a39e42c980230abe244413e815c806300140188263007a328c002838716520b0202bcee904123aba025c14300964d842839166809747cc8a5813303f900f600280310067068c75740319efa0012012c00504ea0674757402394c6001200fc0eb1d5d00166c580050082312462580e680370ebc90b40059d5e0184651800503c6387400d83871dd20bbc07882c08037006c6518eaf003e05ec0b2401f800a006c651804102d600b46248c4b0222074200dc01b1cf2007c75781ab04e9007e00d8e791be23b5c76e84cd02f600e40a082b480370014105804104ba082c0208df103023b5c04480171892312c1bf833d1d9e0e0c0718d8a800b37c401e8e79008200146518181003639e476b859319c23abc00f8e1d086614bc0e1401f9cf23b5c2c98ce10726020c2af84e112ca46dc485401b99c200f473c80051946020c6f88017003e03440128e1d00363aba00fcce1007a39e40028ca3010637c40c0802300823124625805b070e3abc00d8e1d22da1a7c36d801f0212009e1c08438803f3b3c69180a30239006e01e8e7919c2001465183871d9e024c76e80831be206040cc801b04e6244200dc587150a08247744005807a39e46f88005003600840188e1d02ea45b434f8695003e) (ReplayFast.packedGroup 6 0x8c02a8899003a2d0c155829d012229142418101025225744ed821323be10dc4b886d308e63ff45cb90f10462015a048c02316860a7415580ff0696100435b82990ab60724000408d843e24e2039c02320de2d0a016c023043e174c016809500aa0f0c046809101361d0c4ed8ac30cc60194448807325710246046802d239e276a046c02d012a01541e18023043e10dc78787170daa19e4046809105ba0fbc1559240811b0404864802d012a0154011821f00ca023204acb430046087c3048767082100b6011821f005a4834429402d80460164096821f02460a9404a83df00590256010802300b200bc2f185d313aa3d52016c12d0202120c7f281771edd008e010802300aa02540168b6f012e2d9c33189cd128e10dc04c8b6b150e1c3c37f80a30ba63ffc5b640a380422db401080230132015404a8871012e2d9c4a38663139a10dc5b58a870e163f5c0168b6f0cae187c3028b2d220a41f484a82a500662bec116812281330084438809716ce2db40168b6f0046015404a8663139a10dc2418101128e0264878870f0dfe3ffc2ea85d70ba6178c30090250e163f5c2c3887310de08c42ad8a650066181431484ed0aca1c6c380872d0e42151c28980011002435204cc02104620b6204bc02116da008c02a8f150e1a3d0441b802107ce025404d91cf036501160548044805b0084016809510e20492016c02116da008404b8095004602641ed80330c16015428e8129139a43c438586eb0202120c43880a315f60b2c27f92d700ca157c1cc83770059028e010802300aa025409489cd21e21c3c81286ff0202120c7c982850ba6026c311838b1ef237d41e28c56813327d404a409794c202560108947146e008c02a8871165a02545b783ff208e0adc5b5847319f62d9c01983df0ab2156c10e837b079643ac23f82f50c460e5429f927f24b502560108b2d128e28dc011805510e2182c11f8b6b16da10d440c8afb1ed64bd42af839d0065008e0108023012a28dc01789cd01662db404b8b6f208a2cb204bc64502e1008e0108095146e251c08b8b6b10e200cc0a4802316de007410b805f0c8a15142ae8555022a401c1f8855f0d69008e0108095146e045c5b58947006605242b1802300390256010802f139a04b404a8b6f165a45648558afa812b0084017812d1eca2bec1418b2d046e08cc3228e9680e72b0c0308072812714ec008405980b20f5c100805480e70194039408787de01ee10a801c80b3040402a9223127201641578aed11ee4324019806507721b840b1405992724cec02c4073885200ca033c35f04d9018603d835080b3096c00e4057877200ca02acb3f00422da44ac829b004201545208b6900ae2e7c30580ff05521284585850325ea01a4981803280ab00844ac8057173e182c5b4810105360164321806912c2017410f803307b6015475581671ce901660108b690536015c5cf860b1f3619c47f58b0a80af00845b49223173901563ac806907762562027c53309fe019459f89391382087c046404b842608544ad4033971e00840198b8b005e274c0258a3f16ca255408b8b8d043e196c59d404b804200cc5c5802f13a62d944aa888f022e02840bc8b8d01360a9410f86490d9e40941428b07133e2cec9068b90806700845c78b65086a223c4aa804b1712013c14780331719013e0108b8f16ca2e449118b3a8097012c4e990ff171d012e5c7804b147e198c8e78f19171101361b18ac2809700845b28b3b05520a6c0258b91171e02e44aa8d8f103a190c5c6404b80422d9459d9223171d012620c839103ba29ea023c1c3008100f6010813b0d1900d608882f680672a1c018c7170daa057a015c02104fd009605c8d608047085c68e402180421d2c00880ed00420074058874b004300741778021083e14ec00d4021837a0824177801d2006042c7c78f91094e070c0f88015049e02fa00dc04107222f7c0e94015802a000468481c91a1900560ea81c6801b156c00640118036002c00e8011002a18847ea8389070a072c0118249072a004c19682d502d1005600d801d002a00e400880210016183401285870056053c354861901b603ec1c583890c76383c2078447039605940d582832506097c16280311c12028419282a119e205bc99983bb147d00ae01280110036008400e800305420a7c0478b330786072c1c486a8804b004400d801d0d52156c16d8002802b0564008c01d0022185c00a8be5066e0e140318a72802b005400886170c3615542ad802500360084005801d041600e40b280f102e606441c2838b06de195c23e802b04f6052c1ca903f002605b42c6832d04be15ac39780630b0a114401882a11e3e0dc4023819305760d142c782511b5100ae0178282802b0074008861b0c2e1ccc1cd801b04ae46e42b5833080230074020801b0022033c0788334802301040048041004a006c010800b003a004400a807f10f207a4082401583e6010400a858f0b2a00d400081e905420fa41864015815a00540bc8656802b03d402081f303ce07a41638205079e00d40db839302d201a401f8b4a8023010400e801b004a07cc010801115fa005405680210082007400d8afd007200940f9800b01ea15c411081e703d20b3c1028035019a0e4c1de8b751696139452440158082163c2ca8035000207a41508221011e0eec0e040118082))) (q (q (ReplayFast.packedGroup 6 0x3cf44b340db8e1643c2010c02102c9036601081a881af008416d40d380424cb2067c02101a5033601080f081030084040408f8042023a064c02104510316010822c8183008408d40bf8042048205dc021048502de01081688167008454240b1804241a2057c021162902b6010826e814f008411740a380420a0204cc0211105025e010877c8073008401c4095804204ea046c02112a101ce010893680df0084483405d8042253a02cc02116e9015e010828880ab008432b404f80420a0a025c38b001214fc00d403387be11c47c64031821a27940818c72803f007c0188d43049e33ba018c24d049633e2017cb4d00be191426f8290805b0a9c753402980160a3a011c031005e00b40148a430046258407a4023805200bc521802d08ee008c0148033036e2d0401f8054806700a4011802f148600b4080822309fe04b402a8b41009601944ad805d00ae00cc37082e0809700b42f98029004600bc5218101044604b4165883b0abe015429980f509fe01945a0848100ae0174878803307b61c2c02786eb05a6182c1cc8c4520c900be010802900622d04011804b005e2e8407a8ff50d161aec02c8fb9036d0166025912b0059012e01480311742008c02a802900622d04154802d01720a6c5e289cb1b0500c6005823f005b00c402a802d0052045c5d14031805a2d14011803126660a6c0258fdf1731012e016803100462d1483789dd20a6174c1fa8ba4806300b44af8023005a291c5a280310e2e1b541ba801c806300b45d2802917462d741dc8403006500a60188029003900c60258852805300c40148059009628aa014c02925b601540258663167a10ac0118099127100c602580591456008c037812d00aa00c410a804b00522d0c4e08939086a0f0c787870f0dfe4d2c113406f809600b479f8122809700a4025806f08ee0152037c04b004600c4014806f043e258401f88dc80df008c0258031054e0a6c11982d710361b3c4ae803f00b61bfc331842c8097008c01882a700b223cc0258055103a2912025c02300b223cc01882a700524b6c4c28a450a12029a018c06f00aa008c0258031125901be0258059143a20cc05e802880b3012c02c892d00b2008c03786bd12b901be014805525b6016402d8073004601644cb8241127101660148023043e016403780bb011a015496d92191381023601180dd00df01640118029009626c496d805500630f0c587803116b90166011821f009601645a18f87161d0166011821f0096196c57682ad129500a600e802d00962c440118029148e016402a86bd17490166011802d266e008401680230052291c01789dd042a108c5a24029804200b4011821500962c440148055005e02844ee809b174a02dc21e8fa9005a4cdc0114029805a008c99b8023020200b410a804b162222740148123021a0a9404d831313ba01bc4af4029805a008c094895f00522772025c02d00962d14025802d12be01645d2406f804600b433184f717310166037805500b2008a037c04b005a008c037821f12bd01be010806f005a012c01789dd0cb6008a037c02d009640fc523404b804644ac02a804b00de02344ae8a4507862d0c15482f8811b44ac02580550046025404688f2812b008c037906f2256015421a860b12722a1c97a8f6b0e1600cc2af871c80df44ac0258095012e012c30580a3148a01bc4ae40a38c16012c01180550b0e10d405188f3063e087c54387110e7a161c8f58f6b13fe3fba051c60b009601542c380b923d64bd429580af00660f6c28683b71b39025e4c2860b11ba01be03792f500650256025809511ba01544ae809711e63c5405c80f304d9025e3858f69004623cc15c8938812b01541e180950de21c5c543915307f6113c1cb85750065025602a83c30046087c96a408d9456016621a829b01f9012e27f80650a66040424080550b0e22a402b803307b6012c46e90f10e161bac02c8c4502624b5a02cc0591271012e011821f0b0e22a41ed805709fe0b2c3059331009639fa02cc29b0045013e0f581f526c639d2025c023043e161c45483db00ae13fc2f992d704a607ac7158e75051a013a016c02100b20154056802d12ba0254017807313b500b601080ad0b0e016402a804b004600bc016808d1382025c22f80a2805b0084016805900aa00bc4ea80ad004602c4997826c816309a401140ad805a008c05680b1085e4cbc02c8055022e2d02058c05900aa045c5ca40ad80b2015408b8ba0805b012c02c8055004610fc24d802d1742488c5a0402d8042012c02c8055087e126c3138023001602b45a18939011a00bc04b89c1005a028422f80a905262bb2056c023015a087c911829b112a025602c8055012a2912056c02324462572048c3b70d123f6487840598046121402c8b430122012c0398a450536035c0808fd08123008c242805913b602c4011848500b2189c05680b301220072059c35b0046121402c8a448163161c011848500b202c414d8b428163008402584850c4e4d12051d0ab15d90236011808d1681026615080fc80af01543ac88f70065012e0108023003a015c02c8117025a00bc0258097053a102204bc02314563f2c4e0405780420074313802300ae045c0968ba10182026202bc01d0046015c5d08215012e0266522834b1685025e011801d00ae2e8402a812912ba276c52a8f0e80af) (ReplayFast.packedGroup 6 0x17402d803505360fd47ef82e8807b023c0ab805b007a011c23d405da0de023a023c08f02ae016c01e901d006900f60238035007a40fc27a808e807b023c01a804709ea023c5e78047006a178c0ab805b087a121408b81c50142026c02e803d125101762128034808f055c02d808f0f2623fc0bc80a1054a00d404d843d207e464c49a803d8b4e03e2018c00b0bea0096055844321a604e200fc485004a09b42ec8485004a09b4018805712c2007a018c0311afd00960cd8024806300c478a401f8c1600941368f150e1a00c47a0862314ee026c32e801e80631c347a08a7701360554018402b91d6240c35e890e804b00940158057007a00ae8298e9302aa00741c580390d090096023802b004a174c02e82710129017601285d31aea3d148298056808f00942e98b4d02ae016c08b84850056023c0e2804711d623fc2f192f70cdd011e0478117090a07140ab805b004a174c4f789131156026c95e8f44805701ac036802b00fe0024015808f008e018402b805c8057011c035806f004a174c3058623005630ec08084831ef101be080807c80c301ac023805b00de1dbc0bc890f00c227d4485807b12220edc87887170daa02cc16f407d81964b5c86485f3016101ee030876f004a174c11e406180c201ba035c2cd011e018416382cd2326023c02382a500b601ac2428117038a086c856866e80d70b1c01582cd1d6a0154004805d80f639a2023c0250cc63d12012c02500fa011c0ab896100fd011e023806b004a0174043805d00b6011c012843d003a02b44c7407d808e0174035802500fa00ac04392f911f61af41568069038a00fc753407d808e01ac012805d00fa021e97c81b680fb055c023802500ba01f403488f9055a4ca203ec047004a017421a92e911f61c9c15388ee808f011c489806b120601f40ab890f120a10d48aa407d80d6240c023891300b64584482404780ba0094488806b12061dbc03e88eb008e25844fa890f00b6242c1db8f931f5643c203ec9030d7a0ab44878157007e00ac753406b804a0174035815700fa244400e80a7042a015c734407d80ba01ac242802500fa4be40e2407da25601ae012805d00d601f403f85f31076021c08080cb12c202c48644087804a017403592f911f60fd44a0407f80aa000a03ec2a5058e0b2499481c512f6278c47d406b80d6243c005802500b6015c75a8eb321fe015417d826c80d7017468c88eb07ea2412030c9052096244a012c02501463ad4759861b001200747be8682804b01740058009004a015c7348061244608fc03e406180ae0024734807b12090096005823f00c23464477806100ba002403589e3004a01f6489807b841a0072035c117127d018668c805d022e4d4c1fa88f911fe10d4245405d811e025c11f80c1011e17cc037805d0a1a12040308c4d1d663b8402b852b0186055c22490c306aa02dc76c406180de023c02e850d012e01847568057019e3622030c2fb0139011e0bc803f807e0b24060403f82ae11dc322803f11de0b24027869a807f00fc03082a5008d018608b807b1281011e0ab82a300b500fe23b82a5022e00d416480c1007e23ec0db8bc5128100fe0ab805b006a10f402f8545169a174c3228f5505ba178436786d1200e1bfc39e855f0bf6167428583af1e12008a01ac01d006a055c02d808d007e25f408b89790f1e08544a1829d084602f447e403f806a045c4bc808d003a011c01f89330f0e250a01fc035207e00d408b8979008e00fc4b38563011a007410a892f11f9011e01a878f011a0a94158817911f900fe01a803f030a023401a811712f2007410a80470542055c02d82d70136027c47e403f8f1e00fc02380a90609011e01a811712f2023400e8215014223f41a58942807f019401a815700b609b401f80a111fa2a94093868a807f00d423e878f06f60f240a5810b0212119c8f0861102fe07ac30b8279008d00d600e89430f1e00d44bc808d047e25f44ba829d007e24cc3fb909500b61d8c0268fb1200a23f201fc78f006a25e411f897d12ea00fc02d8d1911fa465c136804b1d2500fe3c7803512f2023411f897d12ea0e7c4ba808d0f1e00d44bc823f12fa0aac14e8135009643ac01189670762116201ac08d003a0a8401f803500b60234499801d042a25d418982df236a026c369826d1ffa29440a88022806b023400e8215007e016c2c3803512ea250c14e842311fa040496b84ff0c16157c0fa81eb186225a400889671f220edc3a091130c4500fe00e8975007e1c5c36a92bb011900fe0a88f15007d00d64be897512f21e3c046803500b601ac4b3806103f623f2035c06b11fa2b0c3318065058609b2035c563076e02347e7806b007f09b49838022806b25f44ba8979011a00d44b38091128500d602a80d1007e25f40468087006a0ac403f88fc806b034402a8087007e25d421b878f11ee031403e88fd1b2e36042d9907704be099404d8034816b0edc21480da80ff02344ba8979128643344be809100fe259a01fc05b011a25d4499803f1285021e4bc897500b603743858fd71ed202d44998087054a037c4fa897d212a250a043c05b011a25d421b80e913ea021c4be40e9811a025447e82ad1b2d02d602d897912ea03743858f69011a03a405a809511fa365c154894281d3016c15288f701bf23f48d9894281bb05448788023076e)) (q (ReplayFast.packedGroup 6 0xcec1c58c92803f005c011800707820efc0048068802f0ebc01c800f0022051c00b801f004a0dbc0298111004e0dac20681d0804f0ebc0078011028e00e400b802506de014c088801f08360742012c039001e004494081df028e06b410c81db0c8200941b68491048d009622280d30e95007e2058415074d005e1d7800f00220c54940801e801f14fc01c819f03420dba002cc7f039e0012006c36f0046113400281d700ed00161a38ef88007190402a4001801a005c000800318723dfc01c81890009003600080031efe3242002cead1d522ea470940038002000c0ef801080070004008800503ba000a002c00103b20042001c001002e00940068039002206d401383890002005c006800f03b6051c00180292502015441d862306ae02041c08005027100a600b800d0006125400b8364801f000400b803902e6003c24c402798e22f4c5e88011004e3d7c1d68ca70b9e3d84073810c804f042c6304025800200e40d58c910002004400b8039035606540ee80250712109c01c81ab187630f40734025800e3aac0428ccf19c633740728cd2802f0e2c000800907060e1c29f802b004a008c00b8027001611f401481d903ba00ec0314029800e08940f98043078200a2012c025002f4a0400b4025804a00ae0008387000e00ac0ee8c611b0e0214660402b87160baa012c3830a7e00940008009004f000c00881df03b6001402a40258a7e0e1c1c1800100720e2c23e90cf004a018c1f281cd009246f2012c3870002000c18b8039219e002c0128519025500962498f770255005e29f80108003005c0038003000200ac0138c33186200946b0402b80022f445e9802518c1009e044813d188e3114012c10708ad005e1c48001806a00c40128001005a00ac0388033002e008c013803707a6040c05f8002806b00c40198025000200b40158071002e008c013800701c20f4c0018107017d00ce29f8024805b00940038c31006600b2000c025000e30cc594853f000100c60128027000e0e1c016cb29000100ae0128027000e0e1c5948001037d0096013804117be0e441c08024804f006c29f8b2900190096940806301150066940862280030064107800d004a2f445e98ca9001e16dc00081c918fa07b40708107004d0096107800d0106000c00785b70002072401283d503da00b4011402599ba337c1a083d5004500660068213042e000c059801907020e2404c80af004a18541ca80131f2249a200cc00d092a00641e980228053055c07a400f805616dc2e0800f00360072007c02b001e0e1c1ea8023003331846c483411b09003e01585c1070e0f54011800f002f320c00c8e76801f00ac2d7838707aa008c00b800f070216dc2c3802900622f445e980e318f900c6000853126561a7c384801d046a131c2a3402d9c8a0d04720402980560e1c1ea8023001e16bc00b80c70b6e00042e08587037607240fb8029005a133c766402d8a62131c32c813e80570034025801c8053320c63b8ca108ea31f2012c0550c16188a00cc3411ce5005e6528ed106823b7a007cc771c320d0470d400d86de0dc40114007801e016c0148035000e005c0678129001a026c055826d0bb235dc1fa88f8801b005c00684810c160064008810703a20f7c00f4019801a182c012802b003a00647bf9275003e0df2015c107002d0096007805b002e033c003829b001a30ec08380198c1612047bc8fb4802f0034007805b004a005c30580c101e60062012c00b0c16009400cc019003f14ec0e189e90c45005e00b801d001a3df401c80110a7615ea00bc00b001e016c0069353006a005c05180512542008a00bc00f00b600a401a800d12c200aa007c01d001a00a400f8643001e01a400b8101006a182c24090ff04da1074248801996620042007c0d1006a00a4006801f0c860324003829d002e04042408215006230ec734803903a205cc166800f005a067c0d081890a7e32447568e1300323aa2018c0d1006a00a4006801f0c86032410a8031000e0a7400b860b009e00f402b82cb05fa004406c84b90a7e062c0df403d802e00343058039033a0c0c0084031801a002c0928017806a0344014800d003e190c0648007012a0a1c83788f9003a0a7410a8d75236a35841368039004206440d5819d202a05cc0188c611a92362469b8255002e0582014c00d001600f200fc0d1003e0034305800705363ad40278f9b012a363a00fc00d006a025c11f80c8800f00d400f805b001a1de401e893f000e43fc494826d0052250480a8a710045001e0068779007a24fc00f805b090217cc00390ff11de09b464a8941202a09ac0114007801a1de401e893f003e016c087809521fe09b40148941202a008c00380a4807b00fc017401f801a055c49f8035007a24a429988ef017247ac00f403d80e6055c49f80350d7a23bc8e7866300cd003601a801d008e1de401e8045011e0a841bc88ef09060404026805b21fe1fdc136892907be432447b806500f224ec10881d1016a250493a800c809b011c01e808f008a0a841bc88ef0ef20132023c047008900f6022803d1332023a023d223011d011602388ff00c209b402e8793008a011c47f810100c209b41ef8483021a49d4073801080bb017402d808f007a06bc4bb406180ba016c01a803d21fe25da02ec04711fe1e4c0264047807a25144bb808f1306) (q (ReplayFast.packedGroup 4 0x1400180410002063c002800301a9001629d90030021000600080030036024c000ccab20063e4400181f10002093c00a810b1445000e002814703be4a0401c800907021d2c2e081d903b607740578395000e004c20a803b0006044c24a8074800f001400483890e9607741c0928103b607642e08019070e00e40ef8147000e018c1f0927f038612bc001815700be0f4c03a8f2706ae4a8c05d873918c6352c5d48d9080070cfc029835700050026002874b000a14ec00280191f22001c00480cd07f900260028009015e00640ed814703ba0f7401c9281000e0034007800b0706005c2a18f6f0765005e0a39281072a004c0838063083a012418e400f812a112a006c00903b6055c0ef8039028e02bc02a81dd0c82105c210811302223dc4005c00b00020084755400b801a00841fe40058072002c00881a1033e003c80180230022001c00b853f000a0002005c389070e004401c823b0342067c0c4801f0902182c9ba81070015007e004801f0072067c0c481a100aa1254005401f8c4a3e4435440179ca63bec0e78ed48017099c0f04007803e045c00b8023000e0f040ab800b06d2035c000400b802e008c00383c1003e045c0ab80f50086002c1da820b175e016401281db005e05e412c40258072005c0118011034206740cf82f3192e) (ReplayFast.packedGroup 1 0x3a00040028003000e2f7a000c005000600241c881d3000100266558000800f00142318fb48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32261 : (runProg 6 (evenMask 217) (s32261,get4 s32261 0) p32261).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h70 h78 h87 h90 h93 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32261 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4312,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1196 87),(R Z5205 u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2221 43),Z6332,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7475,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4572,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5375,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6814,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3436,Z7663,Z3436,Z3436⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4784 u72 72) u86 86),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5668,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),(R Z7193 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3722,(R Z7842 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1001,Z4925,Z1001,Z1001⟩,⟨(R u102 (R u70 Z1973 70) 102),Z5779,(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,⟨(R u87 Z2832 87),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u87 Z2832 87),(R u87 Z2832 87)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z4358 u86 86) u124 124),Z88,Z88⟩,⟨(R Z1222 u23 23),Z5253,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2238 107),Z6422,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7542,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨Z474,Z4652,Z474,Z474⟩,⟨(R u26 Z1530 26),(R (R Z5451 u86 86) u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2495 49),(R Z6851 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3501,Z7708,Z3501,Z3501⟩⟩,⟨⟨Z773,(R (R Z4808 u72 72) u86 86),Z773,Z773⟩,⟨(R u43 Z1789 43),Z5698,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,(R Z7260 u94 94),Z2673,Z2673⟩,Z3794⟩,⟨⟨Z1028,(R Z4957 u86 86),Z1028,Z1028⟩,⟨Z2029,(R Z5811 u124 124),Z2029,Z2029⟩,⟨(R Z2866 u64 64),(R Z7388 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4076⟩⟩,⟨⟨⟨Z158,Z4496,Z158,Z158⟩,⟨(R u26 Z1313 26),Z5280,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2270 107),(R (R Z6568 u28 28) u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3263,(R Z7598 u94 94),Z3263,Z3263⟩⟩,⟨⟨(R u107 Z547 107),Z4706,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1606 87),(R Z5472 u86 86),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2520 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,(R (R Z7762 u28 28) u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4855 u72 72) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R Z5721 u93 93),Z1853,Z1853⟩,⟨(R u113 Z2720 113),(R Z7304 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3831⟩,⟨⟨(R Z1068 u23 23),(R Z5003 u93 93),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2068,(R Z5863 u124 124),Z2068,Z2068⟩,⟨Z2886,(R Z7422 u64 64),Z2886,Z2886⟩,Z4190⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4536 u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1388,(R (R Z5316 u86 86) u93 93),Z1388,Z1388⟩,⟨(R u45 Z2312 45),(R (R Z6770 u16 16) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3322,Z7628,Z3322,Z3322⟩⟩,⟨⟨Z599,(R Z4745 u72 72),Z599,Z599⟩,⟨Z1656,(R (R Z5500 u86 86) u124 124),Z1656,Z1656⟩,⟨(R u113 Z2554 113),(R Z7141 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R Z7789 u94 94),Z3641,Z3641⟩⟩,⟨⟨Z960,(R Z4883 u72 72),Z960,Z960⟩,⟨Z1879,(R Z5749 u93 93),Z1879,Z1879⟩,⟨Z2789,(R (R Z7334 u16 16) u94 94),Z2789,Z2789⟩,Z3884⟩,⟨⟨(R u87 Z1179 87),(R Z5039 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6255 u16 16) u28 28),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2999,(R Z7449 u28 28),Z2999,Z2999⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4328 u86 86) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1200 87),(R Z5212 u86 86),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2225 43),(R Z6348 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),(R Z7482 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z372,(R Z4580 u124 124),Z372,Z372⟩,⟨(R (R Z1465 u90 90) u124 124),Z5383,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R Z2457 u16 16),Z6825,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3462,Z7680,Z3462,Z3462⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4790 u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5674,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2640,(R Z7218 u94 94),Z2640,Z2640⟩,Z3756⟩,⟨⟨Z1016,Z4932,Z1016,Z1016⟩,⟨(R u102 (R u70 Z1985 70) 102),Z5796,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,⟨Z2841,(R (R Z7365 u16 16) u94 94),Z2841,Z2841⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4368 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1234 87),(R Z5258 u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2242,Z6438,Z2242,Z2242⟩,⟨(R Z3232 u64 64),Z7570,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),Z4672,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1575,(R (R Z5457 u86 86) u93 93),Z1575,Z1575⟩,⟨(R u113 Z2508 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3519,(R (R Z7734 u28 28) u94 94),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4838 u72 72) u93 93),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u107 Z1819 107),Z5704,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2678 u124 124),(R (R Z7264 u64 64) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3810⟩,⟨⟨Z1032,(R Z4962 u86 86),Z1032,Z1032⟩,⟨Z2046,(R Z5840 u124 124),Z2046,Z2046⟩,⟨Z2871,(R Z7395 u16 16),Z2871,Z2871⟩,Z4084⟩⟩,⟨⟨⟨Z162,(R Z4504 u124 124),Z162,Z162⟩,⟨(R u26 Z1317 26),Z5294,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2277 107),(R Z6586 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3298,(R Z7602 u94 94),Z3298,Z3298⟩⟩,⟨⟨(R u107 Z556 107),Z4718,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1616 87),(R (R Z5478 u86 86) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2524 49),(R Z7064 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3613,(R (R Z7775 u64 64) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4861 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,(R Z5733 u93 93),Z1861,Z1861⟩,⟨(R Z2756 u62 62),(R (R Z7311 u16 16) u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3860⟩,⟨⟨Z1099,(R (R Z5009 u93 93) u124 124),Z1099,Z1099⟩,⟨(R u102 Z2077 102),Z5972,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2890,Z7429,Z2890,Z2890⟩,Z4206⟩⟩,⟨⟨⟨Z304,(R (R Z4544 u93 93) u124 124),Z304,Z304⟩,⟨Z1399,(R Z5321 u86 86),Z1399,Z1399⟩,⟨(R u109 Z2324 109),(R Z6776 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3339,(R (R Z7643 u28 28) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z607,(R Z4750 u72 72),Z607,Z607⟩,⟨Z1660,(R (R Z5507 u86 86) u124 124),Z1660,Z1660⟩,⟨(R u113 Z2558 113),Z7158,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3656,(R (R Z7793 u64 64) u94 94),Z3656,Z3656⟩⟩,⟨⟨Z970,(R Z4888 u72 72),Z970,Z970⟩,⟨Z1883,Z5756,Z1883,Z1883⟩,⟨Z2815,(R (R Z7342 u16 16) u64 64),Z2815,Z2815⟩,(R Z3974 u72 72)⟩,⟨⟨(R u87 Z1183 87),(R Z5044 u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2175,(R Z6280 u16 16),Z2175,Z2175⟩,⟨(R u43 Z3016 43),(R Z7453 u94 94),(R u43 Z3016 43),(R u43 Z3016 43)⟩,(R Z4242 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4332 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1214,(R Z5217 u86 86),Z1214,Z1214⟩,⟨(R u107 Z2229 107),(R Z6400 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R Z7503 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4598,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1477,Z5408,Z1477,Z1477⟩,⟨Z2479,(R (R Z6839 u28 28) u94 94),Z2479,Z2479⟩,⟨Z3467,(R (R Z7688 u28 28) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R Z746 u16 16),(R Z4795 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1755,Z5679,Z1755,Z1755⟩,⟨Z2648,(R Z7238 u28 28),Z2648,Z2648⟩,Z3761⟩,⟨⟨Z1020,(R Z4937 u86 86),Z1020,Z1020⟩,⟨Z2003,Z5801,Z2003,Z2003⟩,⟨Z2847,(R Z7370 u16 16),Z2847,Z2847⟩,(R (R Z4040 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4476,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,(R Z5264 u93 93),Z1254,Z1254⟩,⟨(R u43 Z2246 43),(R Z6458 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3237,(R Z7577 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u43 Z516 43),(R Z4682 u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1582,(R (R (R Z5461 u86 86) u93 93) u124 124),Z1582,Z1582⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3546,(R (R Z7738 u28 28) u94 94),Z3546,Z3546⟩⟩,⟨⟨Z813,(R Z4845 u72 72),Z813,Z813⟩,⟨Z1833,(R Z5711 u93 93),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R Z7295 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩,⟨⟨Z1036,Z4993,Z1036,Z1036⟩,⟨Z2054,Z5849,Z2054,Z2054⟩,⟨Z2875,Z7412,Z2875,Z2875⟩,Z4102⟩⟩,⟨⟨⟨Z176,(R Z4516 u93 93),Z176,Z176⟩,⟨(R u26 Z1327 26),Z5302,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 Z2300 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3305 126),Z7612,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z565,(R Z4734 u72 72),Z565,Z565⟩,⟨Z1625,(R Z5490 u86 86),Z1625,Z1625⟩,⟨(R u49 Z2529 49),Z7078,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3617,(R Z7779 u94 94),Z3617,Z3617⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4865 u72 72) u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1866,(R Z5738 u93 93),Z1866,Z1866⟩,⟨(R u126 Z2762 126),(R Z7321 u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3864⟩,⟨⟨Z1106,Z5020,Z1106,Z1106⟩,⟨Z2083,(R Z5994 u94 94),Z2083,Z2083⟩,⟨(R u113 Z2937 113),(R Z7435 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4214⟩⟩,⟨⟨⟨(R Z321 u23 23),Z4554,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1410,(R Z5326 u86 86),Z1410,Z1410⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6784 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3382,(R Z7652 u94 94),Z3382,Z3382⟩⟩,⟨⟨Z612,(R Z4774 u72 72),Z612,Z612⟩,⟨Z1670,(R Z5657 u93 93),Z1670,Z1670⟩,⟨(R u49 Z2579 49),(R Z7177 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3688,Z7804,Z3688,Z3688⟩⟩,⟨⟨Z986,(R Z4893 u72 72),Z986,Z986⟩,⟨Z1887,Z5768,Z1887,Z1887⟩,⟨Z2819,(R Z7351 u16 16),Z2819,Z2819⟩,(R (R Z3990 u72 72) u86 86)⟩,⟨⟨(R u87 Z1188 87),(R Z5051 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2202 u110 110),Z6298,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u107 Z3042 107),(R Z7457 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4352 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1218,(R Z5247 u93 93),Z1218,Z1218⟩,⟨(R u107 Z2234 107),(R Z6410 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3189 126),(R Z7532 u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z455,(R Z4610 u124 124),Z455,Z455⟩,⟨Z1490,(R Z5447 u86 86),Z1490,Z1490⟩,⟨(R Z2483 u110 110),(R Z6844 u28 28),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3495,(R Z7697 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z750,(R (R Z4803 u72 72) u86 86),Z750,Z750⟩,⟨Z1771,Z5693,Z1771,Z1771⟩,⟨Z2664,(R (R Z7248 u28 28) u94 94),Z2664,Z2664⟩,Z3767⟩,⟨⟨Z1024,Z4951,Z1024,Z1024⟩,⟨Z2020,Z5806,Z2020,Z2020⟩,⟨Z2856,(R Z7379 u16 16),Z2856,Z2856⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4487,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1302 u90 90) u93 93),Z5270,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2250 43),(R Z6492 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3258,(R (R Z7588 u28 28) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u43 Z525 43),Z4694,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,(R Z5467 u86 86),Z1591,Z1591⟩,⟨(R u113 Z2516 113),(R Z6877 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R (R Z7747 u28 28) u64 64),Z3574,Z3574⟩⟩,⟨⟨Z822,(R (R Z4850 u72 72) u93 93),Z822,Z822⟩,⟨Z1847,(R Z5716 u93 93),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7299 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3826⟩,⟨⟨Z1041,Z4998,Z1041,Z1041⟩,⟨Z2058,Z5856,Z2058,Z2058⟩,⟨Z2881,Z7417,Z2881,Z2881⟩,(R Z4110 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),(R Z4528 u93 93),(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1377,(R Z5307 u124 124),Z1377,Z1377⟩,⟨(R u45 Z2308 45),(R Z6747 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3318,Z7623,Z3318,Z3318⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4740 u72 72) u93 93),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z5495 u86 86),(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),(R (R Z7128 u28 28) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3632,(R Z7785 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z936,(R Z4871 u72 72),Z936,Z936⟩,⟨Z1873,(R Z5743 u93 93),Z1873,Z1873⟩,⟨(R u102 Z2772 102),(R Z7326 u16 16),(R u102 Z2772 102),(R u102 Z2772 102)⟩,Z3880⟩,⟨⟨(R u87 Z1175 87),Z5025,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2092,(R Z6236 u16 16),Z2092,Z2092⟩,⟨(R u26 Z2962 26),(R Z7443 u64 64),(R u26 Z2962 26),(R u26 Z2962 26)⟩,Z4226⟩⟩,⟨⟨⟨(R u87 Z343 87),Z4564,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1445,(R Z5367 u93 93),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6800,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3399,(R Z7656 u94 94),Z3399,Z3399⟩⟩,⟨⟨Z616,(R Z4779 u72 72),Z616,Z616⟩,⟨(R Z1674 u94 94),(R Z5662 u93 93),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2602 113),(R Z7186 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3715,Z7819,Z3715,Z3715⟩⟩,⟨⟨Z993,(R (R Z4898 u72 72) u124 124),Z993,Z993⟩,⟨(R u45 Z1905 45),Z5773,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u87 Z2823 87),(R (R Z7357 u16 16) u28 28),(R u87 Z2823 87),(R u87 Z2823 87)⟩,(R (R Z4006 u72 72) u93 93)⟩,⟨⟨(R u87 Z1192 87),(R Z5197 u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2206 u110 110),(R Z6314 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R Z3073 u64 64),Z7464,(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1197 87),Z5207,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2222 43),Z6334,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7477,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z359,Z4574,Z359,Z359⟩,⟨(R (R Z1462 u90 90) u124 124),Z5377,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6820 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3437,(R Z7666 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4787 u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5669 u124 124),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2616 113),Z7200,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3724,Z7844,Z3724,Z3724⟩⟩,⟨⟨Z1002,Z4927,Z1002,Z1002⟩,⟨(R u102 (R u70 Z1976 70) 102),(R Z5783 u124 124),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,⟨(R u87 Z2833 87),(R (R Z7362 u16 16) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4359 u86 86) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1223 u23 23),Z5254,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2239 107),Z6426,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7567,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u26 Z475 26),Z4656,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5453 u86 86),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2505 49),(R Z6852 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,Z7710,Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z4809 u72 72) u86 86),Z774,Z774⟩,⟨Z1807,(R Z5699 u124 124),Z1807,Z1807⟩,⟨(R Z2675 u124 124),(R Z7261 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3795⟩,⟨⟨Z1029,(R Z4959 u86 86),Z1029,Z1029⟩,⟨Z2032,Z5813,Z2032,Z2032⟩,⟨Z2867,(R Z7389 u16 16),Z2867,Z2867⟩,(R Z4078 u93 93)⟩⟩,⟨⟨⟨Z159,Z4498,Z159,Z159⟩,⟨(R u26 Z1314 26),Z5281,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2272 107),(R Z6572 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3292 126),(R Z7599 u94 94),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u107 Z548 107),Z4708,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u87 Z1607 87),(R Z5474 u86 86),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2521 113),(R Z7060 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R (R Z7765 u28 28) u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4856 u72 72) u93 93) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,(R (R Z5722 u93 93) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2726 113),(R Z7305 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3854⟩,⟨⟨(R (R (R Z1093 u69 69) u86 86) u93 93),(R Z5006 u93 93),(R (R (R Z1093 u69 69) u86 86) u93 93),(R (R (R Z1093 u69 69) u86 86) u93 93)⟩,⟨Z2069,Z5865,Z2069,Z2069⟩,⟨Z2887,(R Z7425 u94 94),Z2887,Z2887⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4538 u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1391,(R Z5317 u86 86),Z1391,Z1391⟩,⟨(R u109 Z2320 109),(R Z6771 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3325,(R Z7629 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z603,(R Z4746 u72 72),Z603,Z603⟩,⟨Z1657,(R Z5502 u86 86),Z1657,Z1657⟩,⟨(R u113 Z2555 113),(R Z7142 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3651,(R (R Z7790 u64 64) u94 94),Z3651,Z3651⟩⟩,⟨⟨(R u87 Z967 87),(R Z4884 u72 72),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1880,(R (R Z5751 u93 93) u124 124),Z1880,Z1880⟩,⟨Z2795,(R Z7337 u16 16),Z2795,Z2795⟩,Z3885⟩,⟨⟨(R u87 Z1180 87),Z5041,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6258 u16 16) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3005 43),(R Z7450 u28 28),(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4329 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R Z5213 u86 86),Z1201,Z1201⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7483,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4586,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1467,Z5389,Z1467,Z1467⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6828 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3463,(R Z7681 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z4792 u72 72),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1731,Z5675,Z1731,Z1731⟩,⟨Z2645,Z7223,Z2645,Z2645⟩,Z3758⟩,⟨⟨Z1017,Z4933,Z1017,Z1017⟩,⟨(R u102 (R u70 Z1988 70) 102),Z5797,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,⟨Z2843,(R (R Z7366 u16 16) u94 94),Z2843,Z2843⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4470 u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1236 87),(R Z5259 u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u43 Z2243 43),Z6442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3234 u64 64),Z7572,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z498 78),Z4676,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1576,(R (R Z5458 u86 86) u93 93),Z1576,Z1576⟩,⟨(R u113 Z2509 113),Z6857,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3521,(R (R Z7735 u28 28) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z806 78),(R Z4839 u72 72),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u107 Z1827 107),(R Z5706 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2679 u124 124),(R Z7271 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3811⟩,⟨⟨Z1033,(R (R Z4963 u86 86) u124 124),Z1033,Z1033⟩,⟨Z2047,Z5842,Z2047,Z2047⟩,⟨Z2872,Z7398,Z2872,Z2872⟩,Z4088⟩⟩,⟨⟨⟨Z164,Z4510,Z164,Z164⟩,⟨(R u26 Z1324 26),Z5298,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R Z2294 u124 124),(R Z6588 u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3299,(R Z7603 u94 94),Z3299,Z3299⟩⟩,⟨⟨(R u107 Z557 107),Z4720,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1617,(R Z5480 u86 86),Z1617,Z1617⟩,⟨(R u49 Z2525 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3614,(R Z7776 u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u26 Z894 26),(R Z4862 u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1862,(R Z5734 u93 93),Z1862,Z1862⟩,⟨(R Z2757 u38 38),(R Z7312 u16 16),(R Z2757 u38 38),(R Z2757 u38 38)⟩,Z3861⟩,⟨⟨Z1100,(R Z5011 u93 93),Z1100,Z1100⟩,⟨(R u102 Z2078 102),Z5976,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2892,Z7430,Z2892,Z2892⟩,Z4208⟩⟩,⟨⟨⟨Z305,(R Z4550 u93 93),Z305,Z305⟩,⟨Z1407,(R Z5322 u86 86),Z1407,Z1407⟩,⟨(R u109 Z2325 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3351,(R Z7644 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z608,(R Z4768 u72 72),Z608,Z608⟩,⟨Z1661,(R Z5653 u93 93),Z1661,Z1661⟩,⟨Z2574,Z7164,Z2574,Z2574⟩,⟨Z3680,(R (R Z7795 u64 64) u94 94),Z3680,Z3680⟩⟩,⟨⟨(R u87 Z979 87),(R Z4889 u72 72),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1884,Z5757,Z1884,Z1884⟩,⟨Z2816,(R (R Z7343 u16 16) u28 28),Z2816,Z2816⟩,(R Z3976 u72 72)⟩,⟨⟨(R u87 Z1184 87),Z5046,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2176,(R (R Z6289 u16 16) u64 64),Z2176,Z2176⟩,⟨(R u43 Z3018 43),(R Z7454 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩,(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4336 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1215,(R Z5218 u86 86),Z1215,Z1215⟩,⟨(R u107 Z2230 107),Z6402,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R (R Z7522 u28 28) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z406,Z4600,Z406,Z406⟩,⟨Z1487,(R (R Z5443 u86 86) u93 93),Z1487,Z1487⟩,⟨Z2480,(R Z6841 u28 28),Z2480,Z2480⟩,⟨Z3488,(R Z7694 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z747 u16 16),(R Z4798 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1756 u38 38),Z5687,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2651,(R Z7239 u94 94),Z2651,Z2651⟩,Z3762⟩,⟨⟨Z1021,(R Z4941 u93 93),Z1021,Z1021⟩,⟨Z2006,Z5802,Z2006,Z2006⟩,⟨Z2850,(R Z7372 u16 16),Z2850,Z2850⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4478,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1255 26),(R (R Z5265 u93 93) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2247 43),(R Z6460 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3238,(R Z7578 u28 28),Z3238,Z3238⟩⟩,⟨⟨(R u43 Z519 43),(R Z4684 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,(R (R Z5463 u86 86) u93 93),Z1584,Z1584⟩,⟨(R u113 Z2513 113),Z6870,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,(R (R Z7739 u28 28) u94 94),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4846 u72 72) u124 124),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1837,(R Z5712 u93 93),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7296 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3818⟩,⟨⟨Z1038,Z4995,Z1038,Z1038⟩,⟨Z2055,(R Z5851 u124 124),Z2055,Z2055⟩,⟨Z2877,(R Z7413 u28 28),Z2877,Z2877⟩,Z4104⟩⟩,⟨⟨⟨Z177,(R Z4518 u93 93),Z177,Z177⟩,⟨(R (R u26 Z1330 26) u28 28),Z5303,(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R u45 Z2301 45),(R (R Z6599 u64 64) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3306 126),Z7618,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4735 u72 72),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1627,(R (R Z5491 u86 86) u124 124),Z1627,Z1627⟩,⟨(R u49 Z2530 49),(R Z7086 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3618,(R (R Z7781 u64 64) u94 94),Z3618,Z3618⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z4867 u72 72),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1867,(R Z5739 u93 93),Z1867,Z1867⟩,⟨(R u102 Z2763 102),(R (R Z7322 u16 16) u28 28),(R u102 Z2763 102),(R u102 Z2763 102)⟩,Z3866⟩,⟨⟨Z1108,Z5022,Z1108,Z1108⟩,⟨(R u102 Z2086 102),(R Z5996 u94 94),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2946,Z7438,Z2946,Z2946⟩,Z4216⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4555,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1411,Z5359,Z1411,Z1411⟩,⟨(R u45 Z2330 45),Z6787,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3388,(R Z7653 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z613,(R Z4775 u72 72),Z613,Z613⟩,⟨Z1671,(R Z5658 u93 93),Z1671,Z1671⟩,⟨(R u49 Z2588 49),(R (R Z7178 u16 16) u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3691,(R Z7811 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z989,(R Z4894 u72 72),Z989,Z989⟩,⟨Z1888,Z5769,Z1888,Z1888⟩,⟨(R u87 Z2820 87),(R (R Z7352 u16 16) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(R (R Z3992 u72 72) u86 86)⟩,⟨⟨(R u87 Z1189 87),Z5053,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2203 u110 110),Z6300,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u107 Z3044 107),(R Z7458 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4256 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4354 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1219,Z5248,Z1219,Z1219⟩,⟨(R u107 Z2235 107),(R Z6414 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3195 126),(R Z7534 u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z459,(R Z4612 u124 124),Z459,Z459⟩,⟨(R u26 Z1520 26),(R Z5448 u86 86),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R Z2484 u110 110),(R Z6848 u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3496,(R Z7701 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z758,(R (R Z4804 u72 72) u86 86),Z758,Z758⟩,⟨(R u102 Z1774 102),Z5694,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2666,(R Z7255 u28 28),Z2666,Z2666⟩,Z3769⟩,⟨⟨Z1025,(R Z4954 u86 86),Z1025,Z1025⟩,⟨Z2021,Z5807,Z2021,Z2021⟩,⟨Z2859,(R Z7380 u16 16),Z2859,Z2859⟩,(R Z4062 u86 86)⟩⟩,⟨⟨⟨Z139,Z4488,Z139,Z139⟩,⟨(R Z1304 u90 90),Z5273,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2251 43),(R (R Z6534 u28 28) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3260,(R Z7593 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u43 Z531 43),Z4696,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1603 87),(R Z5468 u86 86),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2517 113),(R Z7053 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,(R Z7754 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4852 u72 72) u93 93),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1849,(R Z5718 u93 93),Z1849,Z1849⟩,⟨(R u113 Z2714 113),(R Z7300 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3828⟩,⟨⟨Z1042,(R Z4999 u124 124),Z1042,Z1042⟩,⟨Z2059,(R Z5857 u124 124),Z2059,Z2059⟩,⟨Z2883,Z7418,Z2883,Z2883⟩,(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4530 u93 93),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨(R Z1383 u28 28),Z5309,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2309 45),(R Z6755 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3319,Z7625,Z3319,Z3319⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4741 u72 72),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5496 u86 86) u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),(R (R Z7136 u28 28) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3633,(R (R Z7786 u64 64) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R Z957 u23 23),(R Z4872 u72 72),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1875,(R (R Z5744 u93 93) u124 124),Z1875,Z1875⟩,⟨(R u126 (R u102 Z2774 102) 126),(R Z7328 u16 16),(R u126 (R u102 Z2774 102) 126),(R u126 (R u102 Z2774 102) 126)⟩,Z3881⟩,⟨⟨(R u87 Z1176 87),(R Z5026 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2100 u72 72),(R Z6242 u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u126 Z2978 126),(R (R Z7444 u28 28) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4228⟩⟩,⟨⟨⟨Z344,Z4566,Z344,Z344⟩,⟨Z1447,(R (R Z5370 u93 93) u124 124),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6808 u28 28),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3432,(R Z7658 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z617,(R Z4780 u72 72),Z617,Z617⟩,⟨(R Z1675 u94 94),Z5663,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u113 Z2603 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3716,Z7833,Z3716,Z3716⟩⟩,⟨⟨Z995,(R Z4900 u72 72),Z995,Z995⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5775,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u87 Z2828 87),(R (R Z7358 u16 16) u28 28),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R (R Z4008 u72 72) u93 93)⟩,⟨⟨(R u87 Z1193 87),Z5198,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2212 43),(R Z6316 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7467 u64 64),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4324 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1198 87),(R Z5210 u86 86),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2223 43),Z6336,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R Z7478 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z360,Z4576,Z360,Z360⟩,⟨(R (R Z1463 u90 90) u124 124),Z5378,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2435,Z6823,Z2435,Z2435⟩,⟨Z3439,(R Z7677 u64 64),Z3439,Z3439⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4788 u72 72) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5671,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7201 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3733,(R Z7847 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1005,Z4928,Z1005,Z1005⟩,⟨(R u102 (R u70 Z1979 70) 102),Z5785,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,⟨Z2834,(R (R Z7363 u16 16) u94 94),Z2834,Z2834⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4360 u86 86) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1224 u23 23),(R Z5255 u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2240 107),Z6430,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7568 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4664 u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1572,(R (R Z5454 u86 86) u93 93),Z1572,Z1572⟩,⟨(R u113 Z2506 113),(R Z6853 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R Z7732 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z775,(R (R (R Z4810 u72 72) u86 86) u124 124),Z775,Z775⟩,⟨(R u107 Z1815 107),Z5701,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2676 u124 124),(R Z7262 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3799⟩,⟨⟨Z1030,(R Z4960 u86 86),Z1030,Z1030⟩,⟨Z2043,(R Z5815 u124 124),Z2043,Z2043⟩,⟨Z2869,(R (R Z7391 u16 16) u64 64),Z2869,Z2869⟩,(R Z4080 u93 93)⟩⟩,⟨⟨⟨Z160,Z4500,Z160,Z160⟩,⟨(R u26 Z1315 26),(R Z5282 u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2273 107),(R Z6578 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3293 126),(R Z7600 u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4710 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1608,(R Z5475 u86 86),Z1608,Z1608⟩,⟨Z2522,(R Z7062 u16 16),Z2522,Z2522⟩,⟨Z3599,(R Z7771 u94 94),Z3599,Z3599⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4858 u72 72) u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z5724 u93 93),Z1858,Z1858⟩,⟨Z2734,(R (R Z7306 u16 16) u64 64),Z2734,Z2734⟩,Z3858⟩,⟨⟨Z1096,(R Z5007 u93 93),Z1096,Z1096⟩,⟨(R Z2072 u38 38),(R Z5867 u124 124),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨Z2888,Z7426,Z2888,Z2888⟩,(R Z4194 u86 86)⟩⟩,⟨⟨⟨Z300,(R Z4540 u93 93),Z300,Z300⟩,⟨Z1392,(R Z5318 u86 86),Z1392,Z1392⟩,⟨(R u109 Z2321 109),(R Z6773 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3327,(R Z7633 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z604,(R Z4747 u72 72),Z604,Z604⟩,⟨Z1658,(R (R Z5503 u86 86) u124 124),Z1658,Z1658⟩,⟨(R u113 Z2556 113),(R (R Z7144 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3652,(R Z7791 u94 94),Z3652,Z3652⟩⟩,⟨⟨(R u87 Z968 87),(R Z4885 u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1881,Z5754,Z1881,Z1881⟩,⟨Z2801,(R Z7338 u16 16),Z2801,Z2801⟩,Z3886⟩,⟨⟨(R u87 Z1181 87),Z5042,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6260 u16 16) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7451 u28 28),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4330 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,(R Z5215 u86 86),Z1212,Z1212⟩,⟨(R u107 Z2227 107),Z6356,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7485 u64 64),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4588,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1468,(R Z5400 u124 124),Z1468,Z1468⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6830 u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3464,Z7683,Z3464,Z3464⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R Z4793 u72 72),(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1746,Z5676,Z1746,Z1746⟩,⟨Z2646,(R Z7229 u94 94),Z2646,Z2646⟩,Z3759⟩,⟨⟨Z1018,(R Z4934 u124 124),Z1018,Z1018⟩,⟨(R (R u102 Z1990 102) u110 110),Z5798,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2844,(R (R Z7368 u16 16) u94 94),Z2844,Z2844⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4472 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,(R Z5262 u93 93),Z1245,Z1245⟩,⟨(R u43 Z2244 43),(R Z6446 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3235 u64 64),Z7574,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z4678,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨Z1578,(R (R Z5459 u86 86) u93 93),Z1578,Z1578⟩,⟨(R u113 Z2510 113),Z6859,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3525,(R (R Z7736 u28 28) u94 94),Z3525,Z3525⟩⟩,⟨⟨(R u78 Z807 78),(R Z4840 u72 72),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u107 Z1828 107),(R Z5708 u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2680 u124 124),(R Z7282 u64 64),(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3813⟩,⟨⟨Z1034,(R Z4965 u86 86),Z1034,Z1034⟩,⟨Z2048,Z5843,Z2048,Z2048⟩,⟨Z2873,(R Z7402 u94 94),Z2873,Z2873⟩,Z4094⟩⟩,⟨⟨⟨Z165,Z4512,Z165,Z165⟩,⟨(R u26 Z1325 26),Z5299,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2298 45),(R Z6594 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3300,(R (R Z7604 u64 64) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R u107 Z558 107),(R Z4726 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1618 87),(R Z5488 u86 86),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2526 49),Z7069,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3615,(R Z7777 u94 94),Z3615,Z3615⟩⟩,⟨⟨Z906,(R Z4863 u72 72),Z906,Z906⟩,⟨Z1863,(R (R Z5735 u93 93) u124 124),Z1863,Z1863⟩,⟨(R (R Z2759 u38 38) u62 62),(R Z7316 u16 16),(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩,Z3862⟩,⟨⟨Z1102,Z5012,Z1102,Z1102⟩,⟨Z2080,Z5978,Z2080,Z2080⟩,⟨(R u113 Z2921 113),(R Z7433 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4210 u93 93)⟩⟩,⟨⟨⟨Z307,(R Z4552 u93 93),Z307,Z307⟩,⟨Z1408,(R Z5323 u86 86),Z1408,Z1408⟩,⟨(R u109 Z2326 109),Z6780,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7648 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z609,(R (R Z4769 u72 72) u86 86),Z609,Z609⟩,⟨Z1668,(R Z5654 u93 93),Z1668,Z1668⟩,⟨(R u49 Z2576 49),(R Z7166 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3683,(R (R Z7796 u64 64) u94 94),Z3683,Z3683⟩⟩,⟨⟨(R u87 Z980 87),(R Z4890 u72 72),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1885,(R Z5758 u124 124),Z1885,Z1885⟩,⟨(R u87 Z2817 87),(R (R Z7344 u16 16) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(R Z3984 u72 72)⟩,⟨⟨(R u87 Z1186 87),Z5047,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2177,(R (R Z6291 u16 16) u64 64),Z2177,Z2177⟩,⟨(R u107 Z3037 107),(R Z7455 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4342 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1216,(R (R Z5219 u86 86) u124 124),Z1216,Z1216⟩,⟨(R u107 Z2232 107),Z6404,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3185 126),(R (R Z7530 u28 28) u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4604,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1488,(R Z5444 u86 86),Z1488,Z1488⟩,⟨Z2481,(R Z6842 u28 28),Z2481,Z2481⟩,⟨Z3489,(R Z7695 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4801 u72 72) u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1768 102),Z5689,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2660,Z7246,Z2660,Z2660⟩,Z3763⟩,⟨⟨Z1022,Z4942,Z1022,Z1022⟩,⟨Z2017,Z5803,Z2017,Z2017⟩,⟨Z2852,(R Z7375 u16 16),Z2852,Z2852⟩,(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4480,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u26 Z1261 26),(R Z5267 u93 93),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u43 Z2248 43),Z6478,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3239,(R Z7579 u94 94),Z3239,Z3239⟩⟩,⟨⟨(R u43 Z521 43),Z4690,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1585,(R Z5464 u86 86),Z1585,Z1585⟩,⟨(R u113 Z2514 113),Z6872,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3564,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z816 78),(R Z4848 u72 72),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1841,(R Z5713 u93 93),Z1841,Z1841⟩,⟨(R u49 Z2694 49),(R (R Z7297 u16 16) u28 28),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3820⟩,⟨⟨Z1039,Z4996,Z1039,Z1039⟩,⟨Z2056,Z5853,Z2056,Z2056⟩,⟨Z2879,(R Z7414 u94 94),Z2879,Z2879⟩,Z4106⟩⟩,⟨⟨⟨Z187,(R Z4520 u93 93),Z187,Z187⟩,⟨Z1360,(R Z5304 u124 124),Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3310,Z7619,Z3310,Z3310⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4736 u72 72) u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5493 u86 86),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2532 49),(R Z7098 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3619,(R Z7782 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z4869 u72 72),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1869,(R (R Z5740 u93 93) u124 124),Z1869,Z1869⟩,⟨(R u126 (R u102 Z2768 102) 126),(R (R Z7323 u16 16) u94 94),(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩,Z3868⟩,⟨⟨Z1110,Z5023,Z1110,Z1110⟩,⟨(R u102 Z2087 102),Z6012,(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨(R u26 Z2950 26),Z7440,(R u26 Z2950 26),(R u26 Z2950 26)⟩,Z4218⟩⟩,⟨⟨⟨(R Z324 u23 23),Z4556,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1412,(R Z5363 u93 93),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6789,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3392,(R Z7654 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z614,(R Z4777 u72 72),Z614,Z614⟩,⟨(R Z1672 u94 94),(R Z5659 u93 93),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u49 Z2590 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3694,Z7812,Z3694,Z3694⟩⟩,⟨⟨Z990,(R (R Z4895 u72 72) u124 124),Z990,Z990⟩,⟨Z1889,Z5770,Z1889,Z1889⟩,⟨Z2821,(R (R (R Z7353 u16 16) u28 28) u94 94),Z2821,Z2821⟩,(R Z4002 u72 72)⟩,⟨⟨(R u87 Z1190 87),(R Z5055 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2204 u110 110),Z6302,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u107 Z3045 107),(R Z7459 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4270 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4356 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1220,Z5249,Z1220,Z1220⟩,⟨(R u107 Z2236 107),(R Z6416 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R Z7535 u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z463,Z4618,Z463,Z463⟩,⟨Z1521,(R Z5449 u86 86),Z1521,Z1521⟩,⟨(R Z2485 u110 110),(R Z6849 u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3498,(R Z7703 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z767,(R (R Z4806 u72 72) u86 86),Z767,Z767⟩,⟨(R Z1781 u66 66),(R Z5695 u124 124),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2667,(R Z7257 u94 94),Z2667,Z2667⟩,Z3773⟩,⟨⟨Z1026,(R (R Z4955 u86 86) u93 93),Z1026,Z1026⟩,⟨Z2022,(R Z5808 u124 124),Z2022,Z2022⟩,⟨(R Z2864 u64 64),(R Z7383 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4064 u86 86)⟩⟩,⟨⟨⟨Z141,Z4490,Z141,Z141⟩,⟨(R (R Z1305 u90 90) u93 93),Z5276,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2252 43),(R (R Z6536 u28 28) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3261,(R (R Z7596 u28 28) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u107 Z542 107),(R Z4698 u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1604,(R Z5469 u86 86),Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R Z7057 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,(R Z7755 u28 28),Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4853 u72 72) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R Z5719 u93 93),Z1850,Z1850⟩,⟨(R u113 Z2718 113),(R Z7301 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3829⟩,⟨⟨(R Z1064 u23 23),Z5001,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2066,Z5859,Z2066,Z2066⟩,⟨Z2884,Z7419,Z2884,Z2884⟩,Z4118⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4532 u93 93),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1385 u28 28),(R Z5311 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2310 45),Z6758,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3320,(R Z7626 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4742 u72 72),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5498 u86 86),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2552 113),(R Z7138 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3635,(R Z7787 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4873 u72 72) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1876,(R Z5746 u93 93),Z1876,Z1876⟩,⟨(R u126 (R u102 Z2777 102) 126),(R (R Z7331 u16 16) u64 64),(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩,Z3882⟩,⟨⟨(R u87 Z1177 87),Z5028,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6246 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2989 126),(R Z7445 u28 28),(R u126 Z2989 126),(R u126 Z2989 126)⟩,Z4230⟩⟩,⟨⟨⟨(R u87 Z345 87),Z4568,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1456,(R Z5372 u93 93),Z1456,Z1456⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6809 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3433,(R (R Z7659 u64 64) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z618,(R (R Z4781 u72 72) u124 124),Z618,Z618⟩,⟨(R Z1677 u94 94),Z5665,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2604 113),Z7191,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3719,(R Z7836 u64 64),Z3719,Z3719⟩⟩,⟨⟨Z996,(R (R Z4902 u72 72) u124 124),Z996,Z996⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z5776 u124 124),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u87 Z2829 87),(R (R Z7359 u16 16) u28 28),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R Z4010 u72 72)⟩,⟨⟨(R u87 Z1194 87),Z5199,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2213 43),Z6322,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7468,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4326 u86 86) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1199 87),(R (R Z5211 u86 86) u93 93),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2224 43),(R Z6346 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3119 45),Z7479,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z363,(R Z4578 u124 124),Z363,Z363⟩,⟨(R Z1464 u124 124),Z5381,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2456 u64 64),Z6824,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3460,Z7678,Z3460,Z3460⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R Z4789 u72 72),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5673,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,Z7215,Z2628,Z2628⟩,Z3735⟩,⟨⟨Z1008,Z4931,Z1008,Z1008⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z5787 u124 124),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,⟨Z2840,(R (R Z7364 u16 16) u94 94),Z2840,Z2840⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4366 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1232 87),Z5257,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2241 107),Z6434,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3211,(R Z7569 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z489,Z4670,Z489,Z489⟩,⟨Z1573,(R (R Z5455 u86 86) u93 93),Z1573,Z1573⟩,⟨(R u113 Z2507 113),(R Z6854 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3517,(R (R Z7733 u28 28) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z776,(R (R Z4812 u72 72) u86 86),Z776,Z776⟩,⟨(R u107 Z1818 107),(R Z5702 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2677,(R Z7263 u94 94),Z2677,Z2677⟩,Z3800⟩,⟨⟨Z1031,(R Z4961 u86 86),Z1031,Z1031⟩,⟨Z2044,Z5839,Z2044,Z2044⟩,⟨Z2870,(R (R Z7394 u16 16) u64 64),Z2870,Z2870⟩,Z4082⟩⟩,⟨⟨⟨Z161,(R Z4502 u124 124),Z161,Z161⟩,⟨(R u26 Z1316 26),Z5284,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2275 107),(R Z6580 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3294 126),(R Z7601 u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4712 u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1615 87),(R Z5477 u86 86),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2523 49),(R Z7063 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3604,(R Z7772 u94 94),Z3604,Z3604⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z5732 u93 93),Z1859,Z1859⟩,⟨(R (R Z2755 u38 38) u62 62),(R (R Z7310 u16 16) u28 28),(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩,Z3859⟩,⟨⟨Z1097,(R Z5008 u93 93),Z1097,Z1097⟩,⟨(R u102 Z2076 102),(R Z5870 u124 124),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2889,Z7428,Z2889,Z2889⟩,(R Z4196 u86 86)⟩⟩,⟨⟨⟨Z302,(R (R Z4542 u93 93) u124 124),Z302,Z302⟩,⟨Z1395,(R Z5320 u86 86),Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R Z6775 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,(R Z7634 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z605,(R (R Z4748 u72 72) u124 124),Z605,Z605⟩,⟨Z1659,(R Z5505 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z7148,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3654,(R Z7792 u94 94),Z3654,Z3654⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4886 u72 72) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1882,Z5755,Z1882,Z1882⟩,⟨(R Z2810 u23 23),(R Z7339 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3954⟩,⟨⟨(R u87 Z1182 87),Z5043,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2155,(R Z6278 u16 16),Z2155,Z2155⟩,⟨(R u43 Z3011 43),(R (R Z7452 u28 28) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4331 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1213,(R Z5216 u86 86),Z1213,Z1213⟩,⟨(R u107 Z2228 107),Z6384,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7488 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z378 u16 16),Z4594,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1471,Z5407,Z1471,Z1471⟩,⟨(R (R Z2460 u16 16) u64 64),Z6833,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3465,(R Z7684 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z724,(R Z4794 u72 72),Z724,Z724⟩,⟨(R Z1754 u38 38),(R Z5677 u124 124),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2647,Z7234,Z2647,Z2647⟩,Z3760⟩,⟨⟨Z1019,Z4936,Z1019,Z1019⟩,⟨Z1996,(R Z5799 u124 124),Z1996,Z1996⟩,⟨Z2846,(R (R (R Z7369 u16 16) u64 64) u94 94),Z2846,Z2846⟩,(R (R Z4038 u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4474,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5263 u93 93),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2245 43),(R Z6448 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3236 u64 64),Z7576,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z512,Z4680,Z512,Z512⟩,⟨Z1579,(R (R Z5460 u86 86) u93 93),Z1579,Z1579⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3545,(R (R Z7737 u28 28) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z810,(R Z4843 u72 72),Z810,Z810⟩,⟨(R u107 Z1830 107),(R Z5710 u93 93),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2681,(R Z7294 u16 16),Z2681,Z2681⟩,Z3816⟩,⟨⟨Z1035,(R Z4991 u93 93),Z1035,Z1035⟩,⟨Z2049,(R Z5847 u124 124),Z2049,Z2049⟩,⟨Z2874,Z7411,Z2874,Z2874⟩,Z4096⟩⟩,⟨⟨⟨Z175,(R Z4514 u93 93),Z175,Z175⟩,⟨(R u26 Z1326 26),(R Z5300 u124 124),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2299 45),(R (R Z6597 u64 64) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3304 126),Z7608,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z559,(R Z4728 u124 124),Z559,Z559⟩,⟨(R Z1621 u93 93),(R Z5489 u86 86),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2528 49),(R Z7073 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3616,(R Z7778 u94 94),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z4864 u72 72),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1864,(R Z5737 u93 93),Z1864,Z1864⟩,⟨(R (R Z2760 u38 38) u62 62),(R Z7320 u16 16),(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩,Z3863⟩,⟨⟨Z1104,Z5017,Z1104,Z1104⟩,⟨Z2081,Z5984,Z2081,Z2081⟩,⟨(R u113 Z2928 113),(R Z7434 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4212 u93 93)⟩⟩,⟨⟨⟨Z309,Z4553,Z309,Z309⟩,⟨Z1409,(R (R Z5324 u86 86) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2327 109),Z6781,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,(R (R Z7651 u28 28) u64 64),Z3359,Z3359⟩⟩,⟨⟨Z610,(R (R Z4773 u72 72) u93 93),Z610,Z610⟩,⟨Z1669,(R Z5656 u93 93),Z1669,Z1669⟩,⟨(R u49 Z2578 49),(R Z7173 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3684,Z7803,Z3684,Z3684⟩⟩,⟨⟨Z982,(R (R Z4891 u72 72) u124 124),Z982,Z982⟩,⟨Z1886,Z5760,Z1886,Z1886⟩,⟨Z2818,(R Z7345 u16 16),Z2818,Z2818⟩,(R Z3986 u72 72)⟩,⟨⟨(R u87 Z1187 87),(R Z5048 u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2178,Z6296,Z2178,Z2178⟩,⟨(R u107 Z3041 107),(R Z7456 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4344 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1217,(R Z5221 u86 86),Z1217,Z1217⟩,⟨(R u107 Z2233 107),Z6406,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3186 126),(R Z7531 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4608,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1489,(R Z5445 u86 86),Z1489,Z1489⟩,⟨(R Z2482 u110 110),(R Z6843 u28 28),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3491,(R (R Z7696 u28 28) u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4802 u72 72) u86 86) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u102 Z1769 102),(R Z5690 u124 124),(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨Z2661,(R Z7247 u64 64),Z2661,Z2661⟩,Z3764⟩,⟨⟨Z1023,(R Z4949 u124 124),Z1023,Z1023⟩,⟨Z2018,(R Z5804 u124 124),Z2018,Z2018⟩,⟨Z2853,(R (R Z7376 u16 16) u64 64),Z2853,Z2853⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4485,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1301 u90 90) u93 93),Z5268,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u43 Z2249 43),Z6480,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3246,Z7584,Z3246,Z3246⟩⟩,⟨⟨(R u43 Z522 43),Z4692,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,(R Z5466 u86 86),Z1588,Z1588⟩,⟨(R u113 Z2515 113),(R Z6873 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7744 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u78 Z819 78),(R (R Z4849 u72 72) u93 93),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1843,(R (R Z5714 u93 93) u124 124),Z1843,Z1843⟩,⟨(R u113 Z2708 113),(R (R Z7298 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3825⟩,⟨⟨Z1040,Z4997,Z1040,Z1040⟩,⟨Z2057,(R Z5854 u124 124),Z2057,Z2057⟩,⟨Z2880,Z7415,Z2880,Z2880⟩,Z4108⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),(R Z4526 u93 93),(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1371,Z5306,Z1371,Z1371⟩,⟨(R u45 Z2307 45),Z6630,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3315 u124 124),(R Z7622 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4739 u72 72),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5494 u86 86),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u113 Z2549 113),Z7103,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3620,(R Z7783 u94 94),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z4870 u72 72),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1870,(R Z5742 u93 93),Z1870,Z1870⟩,⟨(R u126 Z2771 126),(R Z7324 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3875⟩,⟨⟨Z1113,Z5024,Z1113,Z1113⟩,⟨(R u102 Z2089 102),(R Z6028 u64 64),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R u26 Z2961 26),Z7442,(R u26 Z2961 26),(R u26 Z2961 26)⟩,Z4220⟩⟩,⟨⟨⟨(R Z325 u23 23),Z4562,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1444,(R Z5364 u93 93),Z1444,Z1444⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6797 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3395,(R Z7655 u94 94),Z3395,Z3395⟩⟩,⟨⟨Z615,(R Z4778 u72 72),Z615,Z615⟩,⟨(R Z1673 u94 94),(R (R Z5660 u93 93) u124 124),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u49 Z2591 49),(R Z7180 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3708,(R Z7817 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z992,(R Z4897 u72 72),Z992,Z992⟩,⟨Z1890,(R Z5771 u124 124),Z1890,Z1890⟩,⟨(R u87 Z2822 87),(R (R Z7354 u16 16) u28 28),(R u87 Z2822 87),(R u87 Z2822 87)⟩,(R Z4004 u72 72)⟩,⟨⟨(R u87 Z1191 87),(R Z5193 u86 86),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2205,Z6304,Z2205,Z2205⟩,⟨(R Z3047 u124 124),(R (R Z7460 u64 64) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4357 u86 86) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1221,Z5252,Z1221,Z1221⟩,⟨(R u107 Z2237 107),Z6418,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7538 u64 64) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u26 Z469 26),Z4620,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u26 Z1524 26),(R Z5450 u86 86),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2490 49),(R Z6850 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R (R Z7704 u64 64) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z772,(R (R Z4807 u72 72) u86 86),Z772,Z772⟩,⟨Z1784,Z5697,Z1784,Z1784⟩,⟨Z2670,(R Z7258 u94 94),Z2670,Z2670⟩,Z3793⟩,⟨⟨Z1027,(R Z4956 u86 86),Z1027,Z1027⟩,⟨Z2023,Z5810,Z2023,Z2023⟩,⟨(R Z2865 u64 64),(R Z7384 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4074⟩⟩,⟨⟨⟨Z156,Z4494,Z156,Z156⟩,⟨(R u26 Z1312 26),Z5278,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2269 107),(R Z6554 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3262,(R Z7597 u94 94),Z3262,Z3262⟩⟩,⟨⟨(R u107 Z545 107),(R Z4700 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1605,(R (R Z5470 u86 86) u124 124),Z1605,Z1605⟩,⟨(R u113 Z2519 113),(R (R Z7058 u16 16) u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3579,(R (R Z7758 u28 28) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4854 u72 72) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1852,(R Z5720 u93 93),Z1852,Z1852⟩,⟨(R u113 Z2719 113),(R Z7303 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨(R Z1065 u23 23),(R Z5002 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2067,(R Z5861 u124 124),Z2067,Z2067⟩,⟨Z2885,Z7420,Z2885,Z2885⟩,Z4120⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z4534 u93 93),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1387,(R Z5315 u86 86),Z1387,Z1387⟩,⟨(R u45 Z2311 45),(R Z6764 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3321,Z7627,Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4744 u72 72),Z594,Z594⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R Z5499 u86 86),(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2553 113),(R Z7140 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R Z7788 u94 94),Z3639,Z3639⟩⟩,⟨⟨(R Z959 u23 23),(R Z4875 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1877,(R (R Z5747 u93 93) u124 124),Z1877,Z1877⟩,⟨Z2787,(R (R Z7333 u16 16) u28 28),Z2787,Z2787⟩,Z3883⟩,⟨⟨(R u87 Z1178 87),Z5038,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7447 u28 28),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩,Z4232⟩⟩,⟨⟨⟨(R u87 Z346 87),Z4570,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1460 u90 90),Z5373,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6812,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3434,Z7661,Z3434,Z3434⟩⟩,⟨⟨(R u45 Z634 45),(R Z4783 u72 72),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,Z5666,Z1678,Z1678⟩,⟨(R u113 Z2605 113),(R Z7192 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3721,(R Z7839 u64 64),Z3721,Z3721⟩⟩,⟨⟨Z999,(R Z4922 u86 86),Z999,Z999⟩,⟨(R u109 Z1930 109),Z5778,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2831 87),(R (R Z7360 u16 16) u28 28),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u87 Z1195 87),Z5204,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2214 43),Z6326,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3076 u28 28),Z7474,(R Z3076 u28 28),(R Z3076 u28 28)⟩,(R Z4304 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32261 ok32261)
