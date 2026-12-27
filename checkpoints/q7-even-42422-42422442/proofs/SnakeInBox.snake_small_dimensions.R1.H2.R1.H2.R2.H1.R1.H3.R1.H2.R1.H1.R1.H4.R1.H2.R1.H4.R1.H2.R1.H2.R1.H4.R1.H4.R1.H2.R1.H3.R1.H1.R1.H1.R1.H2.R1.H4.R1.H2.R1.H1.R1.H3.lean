import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s30237 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 1466531) (lf 837753102030815256) (lf 1466531) (lf 1466531)) (node (lf 8634004080183119200394) (lf 954873080621727816) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577847527) (lf 7674647265562168016932) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490069641) (lf 878288798956634136) (lf 13490069641) (lf 13490069641)) (node (lf 1369155863667154960) (lf 1080969471201902620) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 114912858317001) (lf 5239505895649074839560) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 1071986461069115448) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 79724190736521) (lf 900827140072210486) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543129) (lf 918836590108311610) (lf 4362543129) (lf 4362543129)) (node (lf 1826967) (lf 792721504743063564) (lf 1826967) (lf 1826967)) (lf 16577781943)) (node (node (lf 88520954929289) (lf 9664708624) (lf 88520954929289) (lf 88520954929289)) (node (lf 97926681079912863791333380) (lf 7379535399074901999670) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 7010564470111323176980) (lf 794719) (lf 794719)) (lf 3473689))) (node (node (node (lf 1335443) (lf 3211625) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 819741997224149020) (lf 11208532105) (lf 11208532105)) (node (lf 130306155323533) (lf 122604673761288) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016101) (lf 792726996664057898) (lf 16712016101) (lf 16712016101))) (node (node (lf 1155085) (lf 107214597963804) (lf 1155085) (lf 1155085)) (node (lf 133603213598867) (lf 1080987063388209180) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 87970057486344) (lf 123709085524113) (lf 123709085524113)) (lf 62129722695761)) (node (node (lf 7674638247921714299016) (lf 954870336271843392) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1126004372998078634) (lf 116560447045686) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368585) (lf 1044912086343680012) (lf 14564368585) (lf 14564368585)) (lf 2056315)) (node (node (lf 10671579283) (lf 8265042144118633463824) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 9150503894947532996662) (lf 5302198343) (lf 5302198343)) (node (lf 15101272225) (lf 90170691354660) (lf 15101272225) (lf 15101272225)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3375481) (lf 11074183301) (lf 11074183301)) (node (lf 1342104577679573002) (lf 12482723868) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912858300559) (lf 122606687879206) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943787) (lf 7674728336952530599984) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 7852204069) (lf 136350046027806) (lf 7852204069) (lf 7852204069)) (node (lf 64327135043605) (lf 7674638242969750470664) (lf 64327135043605) (lf 64327135043605)) (lf 16175177937)) (node (node (lf 117108257235091) (lf 112163273293900) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576148511) (lf 113262583201856) (lf 34638576148511) (lf 34638576148511)) (node (lf 1007691) (lf 792711603501269006) (lf 1007691) (lf 1007691)) (lf 14093884496544902398014)) (node (node (lf 88521357615247) (lf 954846689523630104) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877828) (lf 7600959383852160712768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 882802294725836848) (lf 1925315) (lf 1925315)) (lf 3506487))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 1008906378532012060) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 950357388916310052) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823949) (lf 8707908135768241799218) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927828394254614662) (lf 12885426211) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 100617327796375) (lf 12215222326) (lf 100617327796375) (lf 100617327796375)) (node (lf 680007) (lf 8707800026287440527368) (lf 680007) (lf 680007)) (lf 16712114419)) (node (node (lf 10268893319) (lf 927820693310242832) (lf 10268893319) (lf 10268893319)) (node (lf 4362592305) (lf 13691240524) (lf 4362592305) (lf 4362592305)) (node (lf 1663131) (lf 1071944682177413140) (lf 1663131) (lf 1663131)) (lf 3293443)) (node (node (lf 123708011454623) (lf 100065759117336) (lf 123708011454623) (lf 123708011454623)) (node (lf 128107668971721) (lf 8265096213702441074752) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 134151156957240) (lf 15638241445) (lf 15638241445)) (lf 3490121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 7822284261949826400280) (lf 15369347237) (lf 15369347237)) (node (lf 59928820162573) (lf 1117002667207360584) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 936838887815708708) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885787659) (lf 900827138058944536) (lf 2885787659) (lf 2885787659)) (node (lf 106114751766673) (lf 109959619084316) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085573321) (lf 7674476113383164837896) (lf 123709085573321) (lf 123709085573321)) (node (lf 131957436268774) (lf 8707800055974254477374) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 114908697059465) (lf 900827140340645946) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 1080973873275338824) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 936836692819181580) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466164312)) (node (node (lf 119307817394313) (lf 7379535378184181071888) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840344261) (lf 837769594705231926) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 936830091722686484) (lf 1843423) (lf 1843423)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 15637733513) (lf 918821190502694940) (lf 15637733513) (lf 15637733513)) (node (lf 8707854109071898132620) (lf 950373879980359692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016073) (lf 801737494453698608) (lf 16712016073) (lf 16712016073))) (node (node (lf 9887797112474236461066) (lf 109964249595932) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1089973376418857106) (lf 136347898544156) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8855378520966094717072) (lf 1044923083607834632) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 12214845494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 8560226075896518934540) (lf 15101272217) (lf 15101272217)) (lf 2056435)) (node (node (lf 12550627467) (lf 8855355968876922372112) (lf 12550627467) (lf 12550627467)) (node (lf 15503794375) (lf 8265006138411358617658) (lf 15503794375) (lf 15503794375)) (node (lf 876645) (lf 1062939682751217700) (lf 876645) (lf 876645)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3473785) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 13825064988) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 113813078204559) (lf 97867272970290) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 8781587024572645507120) (lf 1941613) (lf 1941613))) (node (node (lf 87420906365067) (lf 1008913529518686238) (lf 87420906365067) (lf 87420906365067)) (node (lf 958485) (lf 819742002056183838) (lf 958485) (lf 958485)) (node (lf 134704738771141) (lf 855758700152291336) (lf 134704738771141) (lf 134704738771141)) (lf 16174948529)) (node (node (lf 116558434312338) (lf 1080987068958376032) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691405495) (lf 136352327729216) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827037) (lf 1044913185855307790) (lf 1827037) (lf 1827037)) (lf 2040049)) (node (node (lf 105014032031887) (lf 83571339657240) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485861384) (lf 9150485886046581620800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 1071953479075741744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 13087408144) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304007577741) (lf 864793387331960860) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412305) (lf 1044951123838697520) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057627309) (lf 1044939574134423608) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898509) (lf 13423370312) (lf 44531361898509) (lf 44531361898509)) (node (lf 855784546461073558) (lf 13691617356) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 974871) (lf 8781695088973470040072) (lf 974871) (lf 974871)) (lf 136905641205973)) (node (node (lf 10671546503) (lf 79173293146128) (lf 10671546503) (lf 10671546503)) (node (lf 12953575601) (lf 136353267253326) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 7010501419716539875348) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 864779649745617040) (lf 112160387203096) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8560262138234951729288) (lf 8855446067257749012544) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 1071961175657136190) (lf 16443547845) (lf 16443547845)) (lf 3457357)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1324114369164140578) (lf 864774699795087384) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 100344827939109294114947084) (lf 1117004866230616140) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 8707800041680603316260) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476770955) (lf 107212585287704) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 1080976068271767580) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595473) (lf 720657313366704136) (lf 132505178595473) (lf 132505178595473)) (node (lf 131407344877774) (lf 8781713142954398154832) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 88520417976457) (lf 1080971125435793466) (lf 88520417976457) (lf 88520417976457)) (node (lf 34638576115755) (lf 123156846067808) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 1098966279404814348) (lf 5973385241) (lf 5973385241)) (lf 13872496542763149099064)) (node (node (lf 972861642219094152) (lf 7379562399781945344016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 9002893894868871446548) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440927))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 15637815433) (lf 1116979577059786780) (lf 15637815433) (lf 15637815433)) (node (lf 61028331806735) (lf 116009215361044) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 8781451916583824146480) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787531) (lf 123156241842204) (lf 112709673787531) (lf 112709673787531)) (node (lf 3825623061) (lf 1116987276192055326) (lf 3825623061) (lf 3825623061)) (node (lf 696403) (lf 738665109437841416) (lf 696403) (lf 696403)) (lf 16175194349)) (node (node (lf 12013723795) (lf 918844288233209928) (lf 12013723795) (lf 12013723795)) (node (lf 532509) (lf 113262180548666) (lf 532509) (lf 532509)) (node (lf 9150593986187708924056) (lf 792721504877281294) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 16846250171)) (node (node (lf 1302559) (lf 711652306021744664) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 8265042167208377647162) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 792727003643379754) (lf 1990885) (lf 1990885)) (lf 3326251))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 837764100167843978) (lf 16643981340) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297806) (lf 104464342736958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639370194860933196) (lf 9003056039848619868208) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 113810124972175) (lf 89620801896478) (lf 113810124972175) (lf 113810124972175)) (node (lf 93694038668630720082395158) (lf 837756400565698590) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1062924286098341896) (lf 134704470204565) (lf 134704470204565)) (lf 16846332147)) (node (node (lf 1237015) (lf 83572547584016) (lf 1237015) (lf 1237015)) (node (lf 864796144299327646) (lf 116561655005256) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810587) (lf 8781505941087655018510) (lf 1810587) (lf 1810587)) (lf 1974465)) (node (node (lf 8191210140627843104910) (lf 711652312464211992) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128107132035271) (lf 8265060184905422045248) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 936846589766008882) (lf 7852630117) (lf 7852630117)) (lf 3547567))) (node (node (node (lf 13490004103) (lf 864780748316999696) (lf 13490004103) (lf 13490004103)) (node (lf 1062946280693907596) (lf 1080966172666970140) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388905489) (lf 122609505796152) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855504637150434525356) (lf 936856480001851448) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175837705) (lf 13826023502) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 16107536496) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777863) (lf 7674485122781442850828) (lf 1777863) (lf 1777863)) (lf 8523817079)) (node (node (lf 10330428896601853558792) (lf 1116987275252531216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 565315) (lf 14228111444) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 6567833605142233874452) (lf 6241820701) (lf 6241820701)) (lf 3244301)) (node (node (lf 1008911880453030032) (lf 131951596797976) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5302231115) (lf 1116998269160849472) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 1071971071261786192) (lf 1892455) (lf 1892455)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 9150666008041444212760) (lf 15503515783) (lf 15503515783)) (node (lf 121510062301381) (lf 1080980467258097748) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175145191) (lf 8781713118765142343716) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624270987) (lf 286748) (lf 13624270987) (lf 13624270987)) (node (lf 3959873587) (lf 113258154016796) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353741) (lf 747685508200841224) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946225)) (node (node (lf 114909770817673) (lf 918841539252813888) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001528610987) (lf 105565330604086) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901705) (lf 7674647252368028483596) (lf 8120901705) (lf 8120901705)) (lf 16712114393)) (node (node (lf 2080612379) (lf 8855301925681393827856) (lf 2080612379) (lf 2080612379)) (node (lf 8412634141899923931268) (lf 864791192469504054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1585320401457315920) (lf 8781695095570539806740) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178789))) (node (node (node (lf 13221568645) (lf 3457393) (lf 13221568645) (lf 13221568645)) (node (lf 127554490237064) (lf 131952938975260) (lf 127554490237064) (lf 127554490237064)) (node (lf 100949364644900102929465358) (lf 116008409301012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 1062946276330897456) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 13087260700) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852154901) (lf 112160789856286) (lf 7852154901) (lf 7852154901)) (node (lf 1728707) (lf 765686707202113544) (lf 1728707) (lf 1728707)) (lf 16175194321)) (node (node (lf 1946361877) (lf 109964250038344) (lf 1946361877) (lf 1946361877)) (node (lf 69823350956091) (lf 136351925076026) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 1044923084010487822) (lf 761883) (lf 761883)) (lf 2007261)) (node (node (lf 10551960982613777399822) (lf 864774695634042904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 1008908579568877626) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990887) (lf 1044928582776586282) (lf 1990887) (lf 1990887)) (lf 3326257))) (node (node (node (lf 13355835527) (lf 3408255) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 900819985864507420) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523156041) (lf 122609506451536) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 1044932977064607794) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7600770206283894702214) (lf 136350985551907) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407757334) (lf 8855301933377975222302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002017000365523092) (lf 7674701293364533772296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846315699)) (node (node (lf 3691192343) (lf 837748699420655632) (lf 3691192343) (lf 3691192343)) (node (lf 105565935550622) (lf 116561923440716) (lf 105565935550622) (lf 105565935550622)) (node (lf 1728715) (lf 801728704534691860) (lf 1728715) (lf 1728715)) (lf 136355549806784)) (node (node (lf 106113677910169) (lf 954857689203769368) (lf 106113677910169) (lf 106113677910169)) (node (lf 114912455598217) (lf 8265069192104676802624) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 114359947362360) (lf 6778560549) (lf 6778560549)) (lf 3342661))) (node (node (node (lf 10268778629) (lf 1008913528579162128) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446929) (lf 918839882200645660) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 1062977069569114216) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 1071971067906097208) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10035389073414974177288) (lf 16107724912) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120639543) (lf 1008906383632629814) (lf 8120639543) (lf 8120639543)) (node (lf 2023635) (lf 7674512144379207122956) (lf 2023635) (lf 2023635)) (lf 16712130803)) (node (node (lf 10330573028832560988168) (lf 109960827043856) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (node (lf 1843421) (lf 8707655917696434176020) (lf 1843421) (lf 1843421)) (lf 3522833)) (node (node (lf 417827) (lf 9150404799263056248856) (lf 417827) (lf 417827)) (node (lf 13758980235) (lf 9150503904843137646664) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1071986464424575084) (lf 16040927463) (lf 16040927463)) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 8855446071655795523656) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 8781451909986754379812) (lf 16040911047) (lf 16040911047))) (node (node (lf 13490135177) (lf 13087473688) (lf 13490135177) (lf 13490135177)) (node (lf 12953460909) (lf 1116998268757737500) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573325) (lf 720652915320127496) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192090831) (lf 7674728344649111994430) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88520417992845) (lf 918841538581725238) (lf 88520417992845) (lf 88520417992845)) (node (lf 8120705081) (lf 1080966176693944378) (lf 8120705081) (lf 8120705081)) (node (lf 2023623) (lf 801728703997820940) (lf 2023623) (lf 2023623)) (lf 1117028513516142774)) (node (node (lf 88520954912905) (lf 6863008529720864587792) (lf 88520954912905) (lf 88520954912905)) (node (lf 97926681115941660810297348) (lf 7527109351664846848054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 7674647256766074994708) (lf 778319) (lf 778319)) (lf 3490073))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 15637733541) (lf 837756396002066460) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 950373879711924232) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 936842186350592042) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 107214866432028) (lf 15944059559947) (lf 15944059559947)) (node (lf 837769598262853778) (lf 1117015860944044060) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178546321) (lf 855771899257929736) (lf 132505178546321) (lf 132505178546321)) (lf 62129722695729)) (node (node (lf 7674638256168252850316) (lf 1008911880586788928) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126004372998078618) (lf 123157516910646) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711885013) (lf 1062926485121597452) (lf 16711885013) (lf 16711885013)) (lf 8523833459)) (node (node (lf 10671579275) (lf 8855337954478412857360) (lf 10671579275) (lf 10671579275)) (node (lf 6912811079) (lf 1008906380545622070) (lf 6912811079) (lf 6912811079)) (node (lf 15101206689) (lf 855774099891798052) (lf 15101206689) (lf 15101206689)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3408249) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965346338) (lf 12885426204) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 131405666967751) (lf 122606956314666) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 8560172052492199690288) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 900827138461597726) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852204053) (lf 10604232734) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632900) (lf 8560081958509419560968) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057660081)) (node (node (lf 117108257235077) (lf 1008922877850550356) (lf 117108257235077) (lf 117108257235077)) (node (lf 69823216705591) (lf 116561118134336) (lf 69823216705591) (lf 69823216705591)) (node (lf 614427) (lf 7674638246268285353998) (lf 614427) (lf 614427)) (lf 14093884496544365527102)) (node (node (lf 105014166282395) (lf 1008889885857382424) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135164195684672269221896) (lf 7822320312737077985344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 936845490254381104) (lf 1925283) (lf 1925283)) (lf 3522871))) (node (node (node (lf 13745036271621) (lf 878285499884830736) (lf 13745036271621) (lf 13745036271621)) (node (lf 130303739125901) (lf 1080963973643681820) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434569) (lf 1044951123033391140) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 8781695112063214223410) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 12483657786) (lf 135801968418983) (lf 135801968418983)) (node (lf 778263) (lf 8781587002582412951560) (lf 778263) (lf 778263)) (lf 16443662549)) (node (node (lf 12282175639) (lf 1008885487810871312) (lf 12282175639) (lf 12282175639)) (node (lf 4362543153) (lf 116562057658446) (lf 4362543153) (lf 4362543153)) (node (lf 2056347) (lf 1098966279941685268) (lf 2056347) (lf 2056347)) (lf 3326211)) (node (node (lf 106113677861009) (lf 102264782405656) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769540) (lf 8855392024062220468288) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 936853186835775550) (lf 16443613413) (lf 16443613413)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 8265006119719660945432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 59928551661581) (lf 8265069198701746569292) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 1071946878650089508) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885804043) (lf 918841536568459288) (lf 2885804043) (lf 2885804043)) (node (lf 132503030833297) (lf 927853678659469340) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178595529) (lf 720654014831771656) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 8781695118660283990078) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97317584773263) (lf 918841538850160698) (lf 97317584773263) (lf 97317584773263)) (node (lf 4228341811) (lf 1008922876307046484) (lf 4228341811) (lf 4228341811)) (node (lf 6510288981) (lf 1044923083876270092) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466164280)) (node (node (lf 720660063086346376) (lf 8855274904083629555728) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 112713432342661) (lf 7379562420672666271798) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827023) (lf 1044916484390191124) (lf 1827023) (lf 1827023)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 954849988058529820) (lf 11879620745) (lf 11879620745)) (node (lf 8707854107422429315212) (lf 122606285078542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 7674647272159237783600) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9887797112474035109892) (lf 112163272884252) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273685835922) (lf 11544018974) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8855446076609906966672) (lf 1062937482117349384) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13577312605488510795824)) (node (node (lf 10403094675) (lf 105561572507683) (lf 10403094675) (lf 10403094675)) (node (lf 532539) (lf 105565599039546) (lf 532539) (lf 532539)) (node (lf 16711885001) (lf 8781587004781436207116) (lf 16711885001) (lf 16711885001)) (lf 2056427)) (node (node (lf 837756402512576650) (lf 8265069165716397735952) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13490512007) (lf 8855301948771138011194) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 1098968479770247204) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195179))) (node (node (node (lf 2617368583) (lf 3506553) (lf 2617368583) (lf 2617368583)) (node (lf 102815948431499) (lf 14227767324) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532717199) (lf 122607493185586) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722662989) (lf 9002947953457562779696) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113809185431691) (lf 1080971123556745246) (lf 113809185431691) (lf 113809185431691)) (node (lf 1499191) (lf 7084387480700872769566) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 882780298319167496) (lf 134704738771093) (lf 134704738771093)) (lf 8892402629997261095088)) (node (node (lf 954846693886673028) (lf 123158389571680) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691405471) (lf 12885934144) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 1062927584633225230) (lf 1810643) (lf 1810643)) (lf 2040033)) (node (node (lf 105014031999119) (lf 774706007527112728) (lf 105014031999119) (lf 105014031999119)) (node (lf 114912455614661) (lf 900825487046672448) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 1098975076840013872) (lf 7315726437) (lf 7315726437)) (lf 3473729))) (node (node (node (lf 9731907719) (lf 878301992559493136) (lf 9731907719) (lf 9731907719)) (node (lf 130303739076749) (lf 900822184887795740) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434513) (lf 1062965522348212272) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906676941) (lf 1062953972912341048) (lf 15906676941) (lf 15906676941))) (node (node (lf 26939175854089) (lf 13691543628) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220161190) (lf 13825835086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 103367511432038938879508502) (lf 720654015100207116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16443547861)) (node (node (lf 12282224791) (lf 86871082516496) (lf 12282224791) (lf 12282224791)) (node (lf 12953575585) (lf 123159530176596) (lf 12953575585) (lf 12953575585)) (node (lf 6510321741) (lf 7674584206371291693076) (lf 6510321741) (lf 6510321741)) (lf 3547567)) (node (node (lf 1008894837821472912) (lf 113259898847256) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8560262142083443769480) (lf 1008911878103760960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 936856485370658884) (lf 16443547813) (lf 16443547813)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 1138823) (lf 1138823)) (node (lf 1324114368157466630) (lf 900803496814116888) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 114912724082885) (lf 9150539936938691559502) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960349040712) (lf 8781587017975575740452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 89620801110044) (lf 13624254603) (lf 13624254603)) (node (lf 132504104607889) (lf 112158642372636) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085556937) (lf 666607515399782408) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 8781713156148537688168) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 107214866989114) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 1117024660526923888) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 7674584201973245181964) (lf 6510288969) (lf 6510288969)) (lf 16712130805)) (node (node (lf 972865490711134344) (lf 7527136352371890192400) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111747289221) (lf 8265006136212335362102) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 8560226080294565445652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473695))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 96768164659336) (lf 86869874556956) (lf 96768164659336) (lf 96768164659336)) (node (lf 61028197556295) (lf 122606285127700) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960491) (lf 855780690384846896) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835723) (lf 123158389325852) (lf 112711552835723) (lf 112711552835723)) (node (lf 417829) (lf 100066161770526) (lf 417829) (lf 417829)) (node (lf 942163) (lf 7674584199774221926408) (lf 942163) (lf 942163)) (lf 132507192107217)) (node (node (lf 12013756563) (lf 927851487487967304) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 116560715481146) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 87970460139534) (lf 761939) (lf 761939)) (lf 2056437)) (node (node (lf 34636696838159) (lf 10200776728) (lf 34636696838159) (lf 34636696838159)) (node (lf 8486430125394151096454) (lf 9150503897146556252218) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 801734202898137130) (lf 1876163) (lf 1876163)) (lf 3178801))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 1053944578930204834) (lf 1032220) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125265038) (lf 116011228725310) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639371844329701452) (lf 8781713125362212110384) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 113810124955787) (lf 107212987940894) (lf 113810124955787) (lf 113810124955787)) (node (lf 93696104730989123407855654) (lf 7527136360068471586846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 1071931485487300616) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 1677910035) (lf 711647907975233552) (lf 1677910035) (lf 1677910035)) (node (lf 105565935583414) (lf 123158724870216) (lf 105565935583414) (lf 105565935583414)) (node (lf 1827019) (lf 8560226076996030562318) (lf 1827019) (lf 1827019)) (lf 1843393)) (node (node (lf 8191210140627843072142) (lf 11543969816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614601) (lf 8855355995265201438784) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 1062947379332612146) (lf 7315693637) (lf 7315693637)) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 878307490117713936) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062944631225090188) (lf 1116994970222805020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 134154579509304) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1062957271447273528) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 14228676692) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 16644407416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 8781289767206029213708) (lf 2023641) (lf 2023641)) (lf 8121147447)) (node (node (lf 10330573011789929414664) (lf 100065222246416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1614019) (lf 131956428636256) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 792714902036152340) (lf 6241755165) (lf 6241755165)) (lf 3293453)) (node (node (lf 303139) (lf 136349643374616) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 7600977402648716738632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449944167) (lf 1098992669026058320) (lf 7449944167) (lf 7449944167)) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 1080947481909264408) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323589) (lf 1117009264277127252) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 855775192826708006) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476885643) (lf 1335324) (lf 11476885643) (lf 11476885643)) (node (lf 102816619585683) (lf 1008922871206674460) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556881) (lf 765699906710355976) (lf 123709085556881) (lf 123709085556881)) (lf 62129856913489)) (node (node (lf 114910844690577) (lf 927847081589604387) (lf 114910844690577) (lf 114910844690577)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973286937) (lf 9002812825677532119052) (lf 5973286937) (lf 5973286937)) (lf 136905641238745)) (node (node (lf 3959660571) (lf 9150449830861283524624) (lf 3959660571) (lf 3959660571)) (node (lf 8412670170696942895236) (lf 8265042165009354391606) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101305041) (lf 9003056024455457079316) (lf 15101305041) (lf 15101305041)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3482023) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342088) (lf 136350985551900) (lf 127555161342088) (lf 127555161342088)) (node (lf 100949364644900102929432590) (lf 1044951121959649300) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 1071953475719856176) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 13087522846) (lf 112711552835717) (lf 112711552835717)) (node (lf 466981) (lf 116558836432926) (lf 466981) (lf 466981)) (node (lf 1990867) (lf 7674611221371986198536) (lf 1990867) (lf 1990867)) (lf 16175194289)) (node (node (lf 46731190542357) (lf 927853686511222860) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356211743) (lf 12483280954) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1071944681774759950) (lf 680011) (lf 680011)) (lf 1941725)) (node (node (lf 10551960982613777367054) (lf 900803493189877784) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 9150666026733141884986) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892547) (lf 801737501433020464) (lf 1892547) (lf 1892547)) (lf 3359031))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 918834384642424860) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412365) (lf 127557510103144) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726093) (lf 1062947375842525234) (lf 15906726093) (lf 15906726093))) (node (node (lf 927820697673220230) (lf 13087719478) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841255) (lf 9150449838557864919070) (lf 105015642841255) (lf 105015642841255)) (node (lf 729159) (lf 8560145008904202862600) (lf 729159) (lf 729159)) (lf 9224480056519836713138)) (node (node (lf 3691241495) (lf 864770297587531792) (lf 3691241495) (lf 3691241495)) (node (lf 105015844192414) (lf 123158993305676) (lf 105015844192414) (lf 105015844192414)) (node (lf 2056403) (lf 87970862792724) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 123705863954585) (lf 1008900884732313624) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107668906181) (lf 8855365002464456196160) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 127554087092280) (lf 15906709733) (lf 15906709733)) (lf 3408201))) (node (node (node (lf 13490004101) (lf 1080971122617221136) (lf 13490004101) (lf 13490004101)) (node (lf 167130062790672) (lf 927847081589604380) (lf 167130062790672) (lf 167130062790672)) (node (lf 53331750363153) (lf 1071984262045827155) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 1098992666072973368) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090457605750796) (lf 16644595832) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35737953558553) (lf 1116992774689718326) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728663) (lf 9002677717688710758412) (lf 1728663) (lf 1728663)) (lf 16712130791)) (node (node (lf 10330573028832560971784) (lf 116557896908816) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 46734412161093) (lf 16107159664) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 8781442893991406600212) (lf 14832804045) (lf 14832804045)) (lf 3375385)) (node (node (lf 1351843) (lf 819738703521300504) (lf 1351843) (lf 1351843)) (node (lf 15772278987) (lf 8265069196502723313736) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 7674638258362913259556) (lf 16577798375) (lf 16577798375)) (lf 3424597))))) (node (node (node (node (node (lf 90119) (lf 3490135) (lf 90119) (lf 90119)) (node (lf 1315106069256880132) (lf 7527136356769936703512) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59928820162629) (lf 9150666034429723279432) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 9002812838871671652388) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379382255801213173892) (lf 878304192119652376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686289) (lf 105561572507676) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595533) (lf 6493884492663606050824) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 8560172060188781084734) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 114908697059469) (lf 954870335600754742) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 1116994973712973882) (lf 8120639513) (lf 8120639513)) (node (lf 1630359) (lf 87970325921804) (lf 1630359) (lf 1630359)) (lf 2039929)) (node (node (lf 119307817394325) (lf 7084369458605781860368) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681115943859833552900) (lf 8264979114614571089974) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 9002812830075578630164) (lf 1040479) (lf 1040479)) (lf 3522841))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 864777994168942620) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898132676) (lf 1004417075240370184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 1062942977796014122) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42333143965709) (lf 105564055535644) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376620322978) (lf 1117024657037197340) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8855446076609906966728) (lf 882793497022201864) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129722499121)) (node (node (lf 7674638256168252850312) (lf 1008913531800387648) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1126004372998013082) (lf 131953610063926) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 1098955282677432332) (lf 14564368537) (lf 14564368537)) (lf 8523833451)) (node (node (lf 12550660251) (lf 7600977371862391160848) (lf 12550660251) (lf 12550660251)) (node (lf 4899528711) (lf 7600923351756606799930) (lf 4899528711) (lf 4899528711)) (node (lf 8302034753247350751392) (lf 882795697656070180) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (node (lf 1342130965958639626) (lf 13422362652) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 114912858267791) (lf 116010289201200) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 8560226095687728234544) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789794827) (lf 918841536971112478) (lf 43432789794827) (lf 43432789794827)) (node (lf 303125) (lf 6863008537417445982238) (lf 303125) (lf 303125)) (node (lf 102762089264516544363790356) (lf 801715504221143048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175145169)) (node (node (lf 83572884127876) (lf 1080980471888609364) (lf 83572884127876) (lf 83572884127876)) (node (lf 69823216705567) (lf 123158187999296) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007643) (lf 855761998687174670) (lf 1007643) (lf 1007643)) (lf 14093884494345342271550)) (node (node (lf 88521357582479) (lf 1080947480969052184) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754491495030974873608) (lf 8265042170506912530496) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1990851) (lf 1044931881311469616) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 107212047613968) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 1116992771199516700) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523123217) (lf 950373882396278832) (lf 44535523123217) (lf 44535523123217)) (node (lf 16175177933) (lf 8781713126461723738162) (lf 16175177933) (lf 16175177933))) (node (node (lf 9346855575561) (lf 13087801408) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 12886310976) (lf 105015642742935) (lf 105015642742935)) (node (lf 974919) (lf 9002947931467330224136) (lf 974919) (lf 974919)) (lf 16712114405)) (node (node (lf 10671546515) (lf 1080943082922541072) (lf 10671546515) (lf 10671546515)) (node (lf 1441187619047669808) (lf 123159127523406) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9224371956932425629850) (lf 6567779561946705330196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3350935)) (node (node (lf 123705863905425) (lf 105563317338136) (lf 123705863905425) (lf 123705863905425)) (node (lf 7969930299079227113608) (lf 9150539929242110165056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 1044939577892864062) (lf 15906676933) (lf 15906676933)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8855301930079440338968) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 8855365009061525962828) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1098968476816965668) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 954870333587488792) (lf 9597722763) (lf 9597722763)) (node (lf 12953460881) (lf 954875276826345500) (lf 12953460881) (lf 12953460881)) (node (lf 114912858284177) (lf 6493893499862860808200) (lf 114912858284177) (lf 114912858284177)) (node (lf 131957436268750) (lf 8707908152260916215888) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 114909770817679) (lf 954870335869190202) (lf 114909770817679) (lf 114909770817679)) (node (lf 4228341803) (lf 1080987067414872160) (lf 4228341803) (lf 4228341803)) (node (lf 5973385289) (lf 1062937482385784844) (lf 5973385289) (lf 5973385289)) (lf 13872496543863466033208)) (node (node (lf 7969714099905612644488) (lf 9150422809263519252496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377215173) (lf 7527136373262611120182) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826975) (lf 1098959680723943444) (lf 1826975) (lf 1826975)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 15637815461) (lf 1008893184392282140) (lf 15637815461) (lf 15637815461)) (node (lf 8707854109071898083468) (lf 1004407180038225934) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 8560090987698906873904) (lf 1925227) (lf 1925227))) (node (node (lf 9887797112474236461060) (lf 116559171977244) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 466995) (lf 819749700785061918) (lf 466995) (lf 466995)) (node (lf 8855446076609906933904) (lf 1071944681372106760) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13577312605488242360368)) (node (node (lf 12013707411) (lf 105561572532288) (lf 12013707411) (lf 12013707411)) (node (lf 4362559517) (lf 109963645616186) (lf 4362559517) (lf 4362559517)) (node (lf 14564270233) (lf 9002947933666353479692) (lf 14564270233) (lf 14564270233)) (lf 2056379)) (node (node (lf 1946329101) (lf 8855364976076177129488) (lf 1946329101) (lf 1946329101)) (node (lf 15503843527) (lf 9150449853951027707962) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 792724804620124198) (lf 1892581) (lf 1892581)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3539321) (lf 9597689991) (lf 9597689991)) (node (lf 129205167038635) (lf 15033171996) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 14161281080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639371844329750628) (lf 8707908134668730171440) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 87420906365063) (lf 1116982328389730334) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339772796967) (lf 8264979101420431556638) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330671253) (lf 936823494652919816) (lf 121510330671253) (lf 121510330671253)) (lf 1990771)) (node (node (lf 116558232961156) (lf 131954482593904) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691372703) (lf 112163608428616) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 1071934784022183950) (lf 1810635) (lf 1810635)) (lf 2040001)) (node (node (lf 8191075032088930599054) (lf 86871619387416) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128106595147973) (lf 7600977398250670227520) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 97867272749106) (lf 7047258181) (lf 7047258181)) (lf 3506497))) (node (node (node (lf 10268778631) (lf 837759150552727568) (lf 10268778631) (lf 10268778631)) (node (lf 792728653582860428) (lf 927843783054671900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 1071972721602969648) (lf 53331750395977) (lf 53331750395977)) (node (lf 15906676909) (lf 1071961172301299768) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361898505) (lf 13691805772) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 14228488276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777875) (lf 6493893502061884063756) (lf 1777875) (lf 1777875)) (lf 1117027414004498644)) (node (node (lf 12282159239) (lf 11543904272) (lf 12282159239) (lf 12282159239)) (node (lf 12953460897) (lf 131955623329876) (lf 12953460897) (lf 12953460897)) (node (lf 6510321693) (lf 8560027921910960783380) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 1008911880453079192) (lf 116558433779736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262142083443753096) (lf 9150666030031676768320) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 1044949473497514064) (lf 15369543845) (lf 15369543845)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 9150503878454858579992) (lf 12282290311) (lf 12282290311)) (node (lf 114912724082829) (lf 8855446074954330406990) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196222757368004680) (lf 9002947946860493013028) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10403045515) (lf 107212987154460) (lf 10403045515) (lf 10403045515)) (node (lf 1080969475564863632) (lf 1008919572671741980) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178579145) (lf 7674512142180183867400) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946281) (lf 9003083092232709718120) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817677) (lf 900825489529700416) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911276699) (lf 136350985601144) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967257) (lf 792710503989641228) (lf 8120967257) (lf 8120967257)) (lf 16712130793)) (node (node (lf 972865490711117960) (lf 7600923328666862616592) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8412670172896167502018) (lf 8855301946572114755638) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457348696) (lf 8781587009179482718228) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490079))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342116) (lf 1409052) (lf 127555161342116) (lf 127555161342116)) (node (lf 100949364644900102929465414) (lf 950349691261059092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 936845484885475376) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 131954482479132) (lf 95117487743109) (lf 95117487743109)) (node (lf 417813) (lf 102265185058846) (lf 417813) (lf 417813)) (node (lf 679955) (lf 747672308692598792) (lf 679955) (lf 679955)) (lf 16175194345)) (node (node (lf 7748434236364146507923) (lf 954873085252239432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 123157785346106) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 855771899660582926) (lf 761931) (lf 761931)) (lf 2056429)) (node (node (lf 10551960965571011592206) (lf 819738698689249304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 8855446063959214129210) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 855777398426681386) (lf 1876131) (lf 1876131)) (lf 3211569))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 1053936882281627786) (lf 837769590141796380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 122608298491966) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 9003074054247129382960) (lf 16175177963) (lf 16175177963))) (node (node (lf 113810124955783) (lf 1409187) (lf 113810124955783) (lf 113810124955783)) (node (lf 93696104730989123407855638) (lf 7822284265248361283614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 1098953083654176776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16846348531)) (node (node (lf 2080579607) (lf 94567663894544) (lf 2080579607) (lf 2080579607)) (node (lf 864796144299327646) (lf 131954818023496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056415) (lf 8781587005880947834894) (lf 2056415) (lf 2056415)) (lf 16712081601)) (node (node (lf 8191210140077751713934) (lf 819749700382408728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 119311039013061) (lf 918839885556187200) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315693605) (lf 104464342564920) (lf 7315693605) (lf 7315693605)) (lf 3227973))) (node (node (node (lf 9731907717) (lf 900827137522073616) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693858444) (lf 102263037575196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 1071979319612260414) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574827) (lf 1044949469739221048) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 44533509398541) (lf 15033720928) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362543159) (lf 1409150) (lf 4362543159) (lf 4362543159)) (node (lf 1777815) (lf 720657313635139596) (lf 1777815) (lf 1777815)) (lf 8523800691)) (node (node (lf 10330573028832560988180) (lf 102264245534736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1630403) (lf 136354475212896) (lf 1630403) (lf 1630403)) (node (lf 15101305045) (lf 7674638249566820237332) (lf 15101305045) (lf 15101305045)) (lf 3375377)) (node (node (lf 319523) (lf 10201579544) (lf 319523) (lf 319523)) (node (lf 13893214411) (lf 8265060189303468556360) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 1062977066146562152) (lf 7047274535) (lf 7047274535)) (lf 3539279)))) (node (node (node (node (lf 1335435) (lf 3228003) (lf 1335435) (lf 1335435)) (node (lf 1035927981061849222) (lf 1116976278928293912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 9150666047623862812768) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 936839987327336486) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 1597468) (lf 13624500363) (lf 13624500363)) (node (lf 133603213631667) (lf 1117009263874179100) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579089) (lf 792721504474628104) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913457)) (node (node (lf 6493974569610265067656) (lf 927847087293972544) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138001260109995) (lf 112162400469046) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 882782497342423052) (lf 8120901657) (lf 8120901657)) (lf 16712016089)) (node (node (lf 2080595987) (lf 7527172381168909221904) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172895966150788) (lf 9150485880549023481910) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101304993) (lf 8781713109969049321492) (lf 15101304993) (lf 15101304993)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3506545) (lf 11074117765) (lf 11074117765)) (node (lf 127555161325704) (lf 11543756828) (lf 127555161325704) (lf 127555161325704)) (node (lf 100949364644899552838074382) (lf 1098994317488193556) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 1098975073886732336) (lf 16846282987) (lf 16846282987))) (node (node (lf 774698310208405636) (lf 819744752982736926) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 466965) (lf 123155906297886) (lf 466965) (lf 466965)) (node (lf 1728659) (lf 792708304966385672) (lf 1728659) (lf 1728659)) (lf 16175177961)) (node (node (lf 5704458261) (lf 954875284275494988) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956087) (lf 109964048269376) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 7674593210272011567118) (lf 1007699) (lf 1007699)) (lf 137455329968348)) (node (node (lf 86441664369572064459407374) (lf 918817891967795224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 1116994970625966138) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 96767761121328) (lf 1892515) (lf 1892515)) (lf 3408183))) (node (node (node (lf 13356032135) (lf 3473791) (lf 13356032135) (lf 13356032135)) (node (lf 130304007577771) (lf 927841584031383580) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434573) (lf 129756533358700) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726061) (lf 1071954575231483954) (lf 15906726061) (lf 15906726061))) (node (node (lf 927828394321764490) (lf 12483584058) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642841239) (lf 864777998329970718) (lf 105015642841239) (lf 105015642841239)) (node (lf 974937) (lf 7674728314962298044424) (lf 974937) (lf 974937)) (lf 2007157)) (node (node (lf 10268893331) (lf 900799095143366672) (lf 10268893331) (lf 10268893331)) (node (lf 1581121) (lf 131955086458956) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 936836693356052500) (lf 1728667) (lf 1728667)) (lf 3219847)) (node (node (lf 106113677910161) (lf 1080958478770372632) (lf 106113677910161) (lf 106113677910161)) (node (lf 119310502109321) (lf 9150512907644345892928) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 129753110380600) (lf 16443580645) (lf 16443580645)) (lf 3424585))) (node (node (node (lf 10268844169) (lf 107212048416784) (lf 10268844169) (lf 10268844169)) (node (lf 167133284139057) (lf 954868679756480540) (lf 167133284139057) (lf 167133284139057)) (node (lf 62127843385361) (lf 1071984268823871592) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438324303) (lf 1062977062656868408) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10035389090457605750792) (lf 1597566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524816023607) (lf 100067101884470) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827015) (lf 738678309214519308) (lf 1827015) (lf 1827015)) (lf 16712130743)) (node (node (lf 88520954929301) (lf 123154966773776) (lf 88520954929301) (lf 88520954929301)) (node (lf 55530505183301) (lf 16644030584) (lf 55530505183301) (lf 55530505183301)) (node (lf 1810645) (lf 9002803822876323872788) (lf 1810645) (lf 1810645)) (lf 3408153)) (node (node (lf 1368227) (lf 7084387477402337886232) (lf 1368227) (lf 1368227)) (node (lf 13893197963) (lf 8855365006862502707272) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 801730897383931940) (lf 15638257863) (lf 15638257863)) (lf 3473749))))) (node (node (node (node (node (lf 548871) (lf 3359067) (lf 548871) (lf 548871)) (node (lf 11611185285) (lf 7600923333064909127704) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 1080973870188331080) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 855774093315080228) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 878307490654584856) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 918844280247222300) (lf 16174686381) (lf 16174686381)) (node (lf 114912858316945) (lf 630578718380752904) (lf 114912858316945) (lf 114912858316945)) (node (lf 1080995317913796814) (lf 8560226103384309628990) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520417992841) (lf 107214598553654) (lf 88520417992841) (lf 88520417992841)) (node (lf 66524816023577) (lf 102266125140026) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 855771899526365196) (lf 2023575) (lf 2023575)) (lf 66528306077753)) (node (node (lf 119307280490633) (lf 7084387473004291375120) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111747322053) (lf 9150422830154240180278) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 855765297222058004) (lf 778271) (lf 778271)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3178861) (lf 1089541) (lf 1089541)) (node (lf 15637815463) (lf 900806791724777500) (lf 15637815463) (lf 15637815463)) (node (lf 8117504253868195217548) (lf 116009215295500) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145161) (lf 1071950177184972842) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887580933094851559428) (lf 107215269134364) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 131949851967516) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8265082710607389065360) (lf 936836692550746120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129454063665)) (node (node (lf 7674638256168252833928) (lf 1080969474624847936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1126002723126591642) (lf 136351656640566) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272265) (lf 7674701295563557027852) (lf 15101272265) (lf 15101272265)) (lf 8523833403)) (node (node (lf 12550627475) (lf 8265060158517142978576) (lf 12550627475) (lf 12550627475)) (node (lf 13893181639) (lf 7822284280641524072506) (lf 13893181639) (lf 13893181639)) (node (lf 843877) (lf 936838893184614436) (lf 843877) (lf 843877)) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736881380117200906) (lf 13690830876) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405666967695) (lf 122607358967856) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 8707800048277673082928) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43432789794823) (lf 954870333990141982) (lf 43432789794823) (lf 43432789794823)) (node (lf 958501) (lf 9150404802561591132190) (lf 958501) (lf 958501)) (node (lf 102762974726248130400632852) (lf 7674647250169005228040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16175145137)) (node (node (lf 954846693886673028) (lf 116561319805012) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216672799) (lf 131954281152576) (lf 69823216672799) (lf 69823216672799)) (node (lf 104576584825608356753915930) (lf 936826793187803150) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457101795695841518534718)) (node (node (lf 105014166282383) (lf 1116976278524887064) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135754527527676485877768) (lf 8855337980866691924032) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 1062946279820984368) (lf 1990819) (lf 1990819)) (lf 3375425))) (node (node (node (lf 9739988966106397196292) (lf 878288798419763216) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577765) (lf 100064014286876) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 1004417077924724784) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 936853181466918968) (lf 16175177901) (lf 16175177901))) (node (node (lf 26939175854093) (lf 13423108168) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322663) (lf 13423181896) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 8707908112678497615880) (lf 581655) (lf 581655)) (lf 16712114389)) (node (node (lf 12282159251) (lf 1116971880478375952) (lf 12282159251) (lf 12282159251)) (node (lf 106115691323553) (lf 131955220676686) (lf 106115691323553) (lf 106115691323553)) (node (lf 1810525) (lf 738671706507608084) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 123708011454617) (lf 109961363914776) (lf 123708011454617) (lf 123708011454617)) (node (lf 8560226109437932765320) (lf 954868682575216704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 1062953976402378814) (lf 15906676901) (lf 15906676901)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 1324087979878400006) (lf 9150449835259330035736) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 100344237589254090412032012) (lf 8855446073854818779212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642343) (lf 8560226089090658467876) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10403029131) (lf 1080971123154092056) (lf 10403029131) (lf 10403029131)) (node (lf 16174817457) (lf 1008918473160097820) (lf 16174817457) (lf 16174817457)) (node (lf 123709085573265) (lf 639585917635510280) (lf 123709085573265) (lf 123709085573265)) (node (lf 131957436235982) (lf 8781695128555888640080) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 114910844559503) (lf 1008913531397734458) (lf 114910844559503) (lf 114910844559503)) (node (lf 3959840811) (lf 1117015864433901664) (lf 3959840811) (lf 3959840811)) (node (lf 8120901717) (lf 1071944681640542220) (lf 8120901717) (lf 8120901717)) (lf 13872496543862660726840)) (node (node (lf 972865490711134356) (lf 837748703984304144) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 117111478853765) (lf 7600923349557583544374) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 7674728321559367811092) (lf 1843297) (lf 1843297)) (lf 3408159))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 15637717129) (lf 1080950779503951900) (lf 15637717129) (lf 15637717129)) (node (lf 1695823) (lf 1004417075643023374) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 8707664940288851722288) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 116561319460892) (lf 95117487743115) (lf 95117487743115)) (node (lf 3825623077) (lf 1008900885134966814) (lf 3825623077) (lf 3825623077)) (node (lf 8855446076609772716176) (lf 1098966279136378888) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 13577312604388730732592)) (node (node (lf 10403111059) (lf 107215269642304) (lf 10403111059) (lf 10403111059)) (node (lf 483357) (lf 112162668904506) (lf 483357) (lf 483357)) (node (lf 16711884953) (lf 747685508603494414) (lf 16711884953) (lf 16711884953)) (lf 16846315707)) (node (node (lf 10478164980977407000588) (lf 8855446040869469945872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 864793391492759610) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 936839992696242214) (lf 1925349) (lf 1925349)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 16107044892) (lf 129205167022219) (lf 129205167022219)) (node (lf 8191291231262545068174) (lf 14966587448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329750604) (lf 8781695110963702595632) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 113809185431687) (lf 1116999920575774750) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638441930791) (lf 9150422816960100646942) (lf 34638441930791) (lf 34638441930791)) (node (lf 134705007206549) (lf 1044909887320424456) (lf 134705007206549) (lf 134705007206549)) (lf 16577896691)) (node (node (lf 116558434312324) (lf 684626310076760080) (lf 116558434312324) (lf 116558434312324)) (node (lf 105015911309471) (lf 113263120072776) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056413) (lf 7674701296663068655630) (lf 2056413) (lf 2056413)) (lf 1974497)) (node (node (lf 8191210140627843104918) (lf 9150296712871999160344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 110514274869385) (lf 7822338327135587500096) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 855781796473192498) (lf 7047258149) (lf 7047258149)) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 878304191582781456) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062946280693907620) (lf 1008908577555300380) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 122608297689144) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906480301) (lf 1098982770468175928) (lf 15906480301) (lf 15906480301))) (node (node (lf 44533509398543) (lf 13825761358) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107986125593821334) (lf 15033794656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 639588116658765836) (lf 1827033) (lf 1827033)) (lf 2023543)) (node (node (lf 1253401) (lf 819749699845537808) (lf 1253401) (lf 1253401)) (node (lf 106115624206496) (lf 136353669906516) (lf 106115624206496) (lf 106115624206496)) (node (lf 6241820749) (lf 9002749779680795328532) (lf 6241820749) (lf 6241820749)) (lf 3178765)) (node (node (lf 1008911880453079184) (lf 123155503644696) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1663051) (lf 1080969472141819968) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 1062963872007028816) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 1008889887871205400) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 9003056033251550101540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 13087637532) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 1080977167783411740) (lf 1466419) (lf 1466419)) (node (lf 114912724066449) (lf 8781316786604770230280) (lf 114912724066449) (lf 114912724066449)) (lf 62129856946257)) (node (node (lf 114910844559501) (lf 900827140743299136) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015911211163) (lf 102266795671606) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288921) (lf 7674638245168773726220) (lf 6510288921) (lf 6510288921)) (lf 16712114409)) (node (node (lf 1269787) (lf 8265006115321614434320) (lf 1269787) (lf 1269787)) (node (lf 7822338331541218279556) (lf 9150449851752004452406) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1585320401457348688) (lf 8707908119275567382548) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522847))) (node (node (node (lf 11074084997) (lf 3441009) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 109962706092060) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 100948774286038799349235726) (lf 950357387842568212) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 1044931877552980016) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787525) (lf 10939777052) (lf 112709673787525) (lf 112709673787525)) (node (lf 958515) (lf 105563719991326) (lf 958515) (lf 958515)) (node (lf 1745107) (lf 7674593206973476683784) (lf 1745107) (lf 1745107)) (lf 132507192074449)) (node (node (lf 1220629) (lf 1080973874818842696) (lf 1220629) (lf 1220629)) (node (lf 35738356244511) (lf 131953878499386) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 936836692953399310) (lf 1007709) (lf 1007709)) (lf 2007277)) (node (node (lf 10551960982613777399830) (lf 837753097467166744) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259986953) (lf 9150593969139103825978) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 936842191719497770) (lf 1925351) (lf 1925351)) (lf 3244337))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1053944578863022218) (lf 864791188308672540) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712209) (lf 116012436684880) (lf 1712209) (lf 1712209)) (node (lf 132507057873101) (lf 855781789896474674) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 711647915559436422) (lf 100067101294627) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93696104703966975552176150) (lf 8265006123018195828766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 7231979435594699227144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577880243)) (node (node (lf 1677910023) (lf 9663905808) (lf 1677910023) (lf 1677910023)) (node (lf 105565935583390) (lf 136352864600136) (lf 105565935583390) (lf 105565935583390)) (node (lf 1826971) (lf 738678309751390228) (lf 1826971) (lf 1826971)) (lf 16711950529)) (node (node (lf 88521357598865) (lf 900814493675225112) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107132035269) (lf 7822347334334842257472) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564549) (lf 107762877497400) (lf 7852564549) (lf 7852564549)) (lf 3293509))) (node (node (node (lf 110510650499205) (lf 918841536031588368) (lf 110510650499205) (lf 110510650499205)) (node (lf 1450033) (lf 900825483422728220) (lf 1450033) (lf 1450033)) (node (lf 62127843418129) (lf 1071972723750453328) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856929871) (lf 1062963868517138488) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 44533509398537) (lf 15033983072) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655833) (lf 837769597792239670) (lf 3825655833) (lf 3825655833)) (node (lf 1728711) (lf 666609714423037964) (lf 1728711) (lf 1728711)) (lf 8523800631)) (node (node (lf 84628054252196339615170568) (lf 105562780467216) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1663171) (lf 15033417824) (lf 1663171) (lf 1663171)) (node (lf 15101305037) (lf 8560081965106489327636) (lf 15101305037) (lf 15101305037)) (lf 3457297)) (node (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 15772262603) (lf 8855355999663247949896) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 1071984265401319528) (lf 7449927719) (lf 7449927719)) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3309923) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 10603446300) (lf 11879637157) (lf 11879637157)) (node (lf 121510062301325) (lf 116007603994632) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257865) (lf 1071947978161717286) (lf 15638257865) (lf 15638257865))) (node (node (lf 7453250302387237781643) (lf 100066497314844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 116556688949276) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353737) (lf 801728703729385480) (lf 132506252353737) (lf 132506252353737)) (lf 62129856716849)) (node (node (lf 7674566190327676371080) (lf 927847081589628992) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 855786745484361882) (lf 113261912113206) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101272277) (lf 936825693676175372) (lf 15101272277) (lf 15101272277)) (lf 1121531563521933528)) (node (node (lf 3959676955) (lf 7600959357463881646096) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 8265060179407863906358) (lf 1630279) (lf 1630279)) (node (lf 15101272273) (lf 801730904363253796) (lf 15101272273) (lf 15101272273)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 12214255644) (lf 1400875) (lf 1400875)) (node (lf 131405666967755) (lf 122606553661476) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 7674701315354766327856) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 878301993499017246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 958521) (lf 131951999451166) (lf 958521) (lf 958521)) (node (lf 1744981) (lf 7231916385199915925512) (lf 1744981) (lf 1744981)) (lf 132507057856721)) (node (node (lf 5704491029) (lf 1080976073842098252) (lf 5704491029) (lf 5704491029)) (node (lf 69823350956063) (lf 112163071557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 7674611224670521081870) (lf 679963) (lf 679963)) (lf 14093884496544902529118)) (node (node (lf 88521357615255) (lf 927825091356753944) (lf 88521357615255) (lf 88521357615255)) (node (lf 57729796874249) (lf 7527172407557188288576) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 855780696961564720) (lf 1990891) (lf 1990891)) (lf 3424567))) (node (node (node (lf 7305658333200028598407) (lf 3506559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119232770189) (lf 954863182198259740) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523155985) (lf 130856850292846) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177957) (lf 1098976173398360114) (lf 16175177957) (lf 16175177957))) (node (node (lf 927828394321764486) (lf 13087752250) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322675) (lf 1116979577463177246) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 8560226073697495678984) (lf 729111) (lf 729111)) (lf 8121131093)) (node (node (lf 10671562903) (lf 918813493921284112) (lf 10671562903) (lf 10671562903)) (node (lf 4362592313) (lf 136353133035596) (lf 4362592313) (lf 4362592313)) (node (lf 2056395) (lf 1062937482922655764) (lf 2056395) (lf 2056395)) (lf 3252619)) (node (node (lf 123705863954577) (lf 94568201568280) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595131529) (lf 927847084810944576) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 130852622024760) (lf 15638241477) (lf 15638241477)) (lf 3457353))) (node (node (node (lf 110511187435657) (lf 107212584484888) (lf 110511187435657) (lf 110511187435657)) (node (lf 167133284016144) (lf 1008911876090232860) (lf 167133284016144) (lf 167133284016144)) (node (lf 62128917192721) (lf 1071986467847127148) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 1071984262045827128) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389090457605734408) (lf 878307492667850806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 66524279136281) (lf 900822191598796858) (lf 66524279136281) (lf 66524279136281)) (node (lf 2023647) (lf 747685508469276684) (lf 2023647) (lf 2023647)) (lf 16577880247)) (node (node (lf 84122774184073) (lf 136349106503696) (lf 84122774184073) (lf 84122774184073)) (node (lf 42336097181701) (lf 7084387493895012302902) (lf 42336097181701) (lf 42336097181701)) (node (lf 1810637) (lf 801722101290909716) (lf 1810637) (lf 1810637)) (lf 3424537)) (node (node (lf 1400995) (lf 8264979098121896673304) (lf 1400995) (lf 1400995)) (node (lf 15772246155) (lf 9150539933640156676168) (lf 15772246155) (lf 15772246155)) (node (lf 15638257831) (lf 7010564478907416199204) (lf 15638257831) (lf 15638257831)) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p30237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d6a7bbc52f1eb13dd60d180c903993d7628884b11eb91f0e3e887c29ee7205440b87cc9ee320347b7c85710a93db60d2858d1d560c8c0b2816b054d3d8609f8f609ed720345cb4f698b0a1bdc1a387409ecf0d3c0b58eaa9ecb145c2ca4f63874e0faa3fcc3c90fb71fe442987da9ec315c47afc4b10a16131c7688b969ebb131c0ba87f910a61df27adc1b709d21d027acc163031d3d5e37086e50b911e5640b87948f13214c3c44f558e1a3d4e40a881710953d463c68f4f90ae1f1a7a6c15f1d553d2e0d483ff0ac93bf62c48efc9e93068c0e74205806208127a3c57b070e13527a2c3070a3a05e2304c6090c0e14227a1c6410d113d062df85c302660aa279fc84b0f07205c3c1479b8c821e8231cc6390f351f4e2ff87d29e7b026c2b24f3b999a3ce600082bb19653cde2fd86d705be1c543814f1f84023c7a79ac6331e2d3cce04c844901ae3cc602a85089e3f04b47824f1781160912788c57509ad3c0e37e8ed98a5618a438f4ea1812e09523ebc80b0fad1e66267879899cb0ea41f54ce18076051266fc6310ca133762fd85c8992b1a5464a4cc78756009265dc08901550e0e1b884c107050aae10085b70b7e087400a82aa996f0804009801b043a16e41554c958c5e1932644c5210a11309602184d10299308e01485cf1d3120be0218ed8904720fc411481b8352069c01247d380ae08723d9c5bf0d111eae0e383568f53015c12a85b704391e960d383228f4317e435a86888f0b190c2b2439d86e6108c1ce476b8ed61e123b2c55f08511d7e02c85088ebb0dcc1ce475b80ba142231cc8510f6918de2d587a310a2206a000c0010c6d07e63b2882e800300040968f11192900060fc800106123cc2267c84f0f4107e60fd81f703f232ec6638ccd0c72082415e82bf192a33940968f050da6092c1268313063a0c6c2674639999a07ec7888c9500823c5a000c0010c6f331c1568ccc8b4f1d7c3d2400183f63c4464a80410002082c2f58c22848718c412140018002333213ec6930d1100067888c9503f6000474d86d31e05000600082bf1e3d091e31b86390ac900066128cbb19121eac3ae87a30f521d6c3e987b305963c4464a8ce10412091c66082bf06c6339413e86930d463a8466f85f904461c5c65b8eb31346083c10883b5097e134400080070b4e0e0c66e4f3183f63cc2612cf11192a04b40fd8c251e633c146114c2584120c4c18e831b0496093461286d318453cbe13e87a1109e1eca612c4cf1847339415f8ccc899f07ec74d812d0082308c6128f2d06ee1594267814c9e5b1724012821b0b9200943808f2b82da0bc2794c01b04960aa2793c7b304fd32267938243191218c41358ce09e4f02241204247999a091c15e8c949e4b1e8c791c8510f553c8631d8254851f0a3c5724f1f8e6e339277dc7ab0eba1e8c77d476f9e321dba78ec373008a17b41cc4f1b86e601142f6839a9e33213c3d442478082091c66681fb1e2f082c2f58f029e0f13d4178442d8afe10b2123c26704ca09646708c891976091c7838cdd199a3c4464a8f17029a13447814f17825a0ab46634f1587f210a2789c0150756052c29683ea9e230af46664f0f8ca202ac786c82d0ee7202c3b94f0b8afa135a784c7710fab20fc3ea4f0784ca32241338ce10816174c12c8cbb0c623c1c3ad88270ca13c1e6708c89011218c40fb87a90489091e044863103ee07ec0078027008a010466e8c9506e2174c20581ad01561dbc3b8875b0ebe1ea43ea8247070a0c2418784c1198e3394782c6d305511e7641f879c9e070afc672481d8ebe20742d54f018c82095277fc7a9109e209a77ec5750a3e169277dc1f70096084a77cc7751def215c3c640df8bbe18aa06ec0dd0026037a4d1c6d30dd9267e4cf8ef91dee11bc22c89ac933f3bec77b89a308ba267a77dcefb17ee117c5fe4efb88ee11ac5f94ef988fa11c42328c0c9def26944d48463133935b616382c91ad93bd602485f504253bce11d82330bc218aa778c09d0ac93bbe04b863b04ad1f7e378870f0ed30d9442288470f911d9e424884b0ece1da43ef8783078e139c0bb4eed90761f7a775c5890a4e12842d24ee98b1212dc28f850887b70f6c1e685089dcf19043454ee58c860952771cee30d4e1a9473e4ee39c6e1a8471c4ee1864e3b7e398872f0b913b7675a81d51db7068c01243ed87520eac10e43e787da13c41f34ed986e613442f4839c9daf18fc31e85649dab14b40c84ed38a5a064a768c80f1d9f214c3fc47fb835e1e2e3fd88470f153b362b681af0b263b2e3c48853101d3b261f8840e9d8f07ec0fe82388fe71da43f944e389d2138c3a04ec58b160e9c1fa8481089d3b0e396873c9d830fd421242cd994232641668c9e8d1f190412b468d8d1e16dc3464ebf8f1a215c3bd4ebd8a5e064a75dc587033e1c9c0dc8eb98e820c863ca881710bd065632285648317065427a818a863f0c842b1831e9d6f17cc31986809d6b05940d081d49d671774315465b8cb619ac2e44eb184f211dc05280fa9d5f161c0cc8ea49d5b197433685c89d5706940e74ea985320b52753c51d05fe1c32752c33b1d452e5e2c0850b0ad21652507ca0f06020bdc5cb4a0f941e0bd44fc4ea382b606da750cce319c21a646604e9f8b0211fc28b85989d3b023c04985649d3704b41534e9983e6081274bc03b017d) (ReplayFast.packedGroup 6 0x40de1fa844c8c731c9c1a08eb8850318e4140503587e210da819c543086d40c62c98ed1098d1d860b281348b571d842d5502f8bbe0e62816c69508693f863bf87e70a3a3f847d7502b820e01d44284f2b842a3caa806d00d0e113f9e3f38fe720060de436e84d8a05301142f6820aa02b3d4c2cc500d89ca0f02801c6110e213f9e3ee87e70c220f04272870e9f5b0fc421a4fab8ada408a7d0c04307313e7633d84349f2b177c1ca419d833a3fda7afc6fd0e3d3ca61d383e29e2f00d401c84d49e27014c2844edd87223e1a766c16700493aee2c19014992b149480648578b023e523b3c51b0ecd214e0058f1290a3163476e484f8b023b32423c52d200521160cf8fe6907f15a47af483b8a2a3eaa419c3451d7520c62c58fa0905316047ce42058bb20812412c5811f591ea60ff87a8903f172c64a481783ea3c5a00ec01d1e51090e0fb82428373161c0dc420f83ea083a2ccc5810b31084e0fa8212842307d4108424583ee0912120c1f7048109260fb824887030dc41c0438586e20e1221bc583086d131e25884c6898712c426145978b02165a3a0c5850e8106f62c381bc836b161c0da41bb8b0e06ea3a1c5850e851cfe2c2873e8e8f16143a3443d8b0610f221dc583087510d62c184348873160c21c4763902e1d8a3f0c8170fc11db641f876c9013214441447e990761fa23bbc83b0eed13ae42384ea8fcf211c42247e390a61f8a3e2c8530fcd151e42b854687e71f141f948078f8a20ca402c7c510491f663e287d89007213c41845ab903e16aa2a3c8070a8d1f8e404854689d7200c2754763900a13aa1f9c7e307e500263b18008a04f1bc47ecc727033e3f622c8c5810b2140960ad81b78b0e06da811c5170b2716042c94f478a4215ec7a3502182be073a3a2c5850e893a9e3798ea69d4b161c752438d8afa0e327cbc5891f2d3d262c68f489f0b08047c24f4d8b1a3d323e9c1fd0fa53cd60fb8f349d4307fc7504eef83fe3bba4d1c5eb13453c161008f0487db07f41f6501f8c0a3b9a772c1ff1dc91a3e0ff868e841707ec105439586e60e521cdc37307351b6e25d86da826b12f409a421d83fa0872128c1ff04a116962c485a489b312dc26c44d5896e1352200c37708010e5e1b98396a03b023c74b439986e60e62227c58b089d0ece1ba83b284af07fc12b425383fe094a12ac1ff04a911462c58450889b162c22644538b16114a22ac58b08a932ce0008cb28553080415442a784020a9a151c20105450a9610082a49d37080474d501b82c63af20e9c58d03a507362c681cc9d57163475541cf8b1a073a0e8c58d03a1402629390089fab0d3c7ea4eb58b1a3ad280cc15d031907562c681d4a02f0ea42845015836a150c21b501387ea10a2808cf7500490e3625b86eb07193d7609e8f5ca01f162c1d38508a01b063c0c981411f813dd62c68f74a0170d3c0b582eca01316242bb84930b49401e0b181908fb71f6c1e04f658b023d92802c0c9019a00922cac5810b29400e251807f031a400628283ea9fff05e479f870e9ffb076c0c74ffb87ea15dc24184249ff3076c7b34ff78b0e05540db4f4f9e9e0d927fac1371f193fce39587290b913fc62a885630e791f7642387dc9fdf3e4c0b846558cbe19542e44fed8e1e210442ac8570b0a21543a04feb8e4e16141a186f70e813fa62b6872703360d147adcf5b09be137475c4fe78a2a1c9c1a28f5a9fcb1bcc38740b7816e0092262c4b109893f8e09c85711ebb1b7c7ae4f518b0e3d427f0c4e90e1d3f7e1d083c69fa715cc7e94f0b8d5e211442388369017148c78547618012202c3b04fdd8ada06647ccc5871f313c060ff8f009fb705540ba44d7896e15f426b4ea383520fe42b247d18b0e0d1c75147819dda1e023bcc7d10ef11fae42b87ea9e4317e4343417b83fe3c820b8c17b09be05c2785c4b71e153e2e258850f027e1b7c2b884c69e8f12dc7c54839896e3d1a269c83b10710e361c684d29e171b9c7854faf8a223eba7ecc3451d73161475c42eb8a3a0baa7ebcfc30e193f562c6816b034a07527e9c0a5035d3f461fa85649f9f1c3416481749f9b14545cb86df1ea90bae0ba8f3f0e190ba6174850705d53ae675c81b69f97058c292818e9f93153c2a883229ecf16347b34f51836e3d441b24fc7888e03727bcc5510a923de27e2c07f1da53f0e76788429f8301cc03480249f7f1b7c38647bb90ae1eea7decf6f10813eee1d0880190ae20042754fb99ee60d927dbc5451ed1135e29284d69f6b18446ed47cf8fa21f3a7d9c85d0fe320ec3f84fb180ca05e27d7c13b02e93aa637982f91d513eb628a856d0b293eae2c086f30e4e0d0c3a08f710b293ea628c8fa78c221c3a2c8c51308f216427d2c4bb0ac93e8e74e80249f4312442294f9f89ce05ca7cdc58d1f353e76289847b0b253e6e1a58eaa9ecb15b47b24f11896e3c427cccf6502aa20640db87978fa21e5a7cbc577093616923dfc8470f7d3e562b685171eca05d47c9c8110eff211c3bf4f7d8df61be42e44f4f9e9e21523c6cf7d0f193e46223868a9f1f12dc2bd84d69f1b12dc26b4f8b870e134a7c4cdd506c636fa7c3c4b709a5205640b88149f0b04b41514ebf9d7e05d27c1c6730d593e06297818e9eff0bdc16a4f5b8b0a3d6a7bec85710193dee2c6834d1ef305ac0e74f5b8b2a203442b878d10aa)) (q (ReplayFast.packedGroup 6 0x41ea754cea9226242aa8a0c72d064544fe33d8744a08f1b64153504182d241027cec46f07e20e847ce502d88de0fc481690469f77056c7dd513d8566360289dc15902aa288289cc6f30de2299a877d0ef0e1d44de29384a107d544d62c18fbaa2671284040852707d53aa60ad8ea8a2631e543e0512f8566355a754c3411d511dc63ce8770a25b09b47778274a257199c13a51298c56449e2dc86eca24b0104891c5eb04153afe0aa8ebf1fed4486021875ca23f1bdc4fc511d8a6e165288dc7451ee2164a88cc56f098d0f461f083d10a11445e2fe85fb0a1141162b78411208a131a46cc8d90b2544562f3826b041544462b48fd69fc305647544fb782b205d2791c6df0ade3f5a772c37b098933de3868b139ea6164a588c6f10de627ea587c51d0fce1dfc38784e902e92c3636b8e9a95fb0c8c772831e82f7098c0bd4af98a7214dc75c4af7849a17223e1c7c310c12ac61a18ea88f6b3c8c3da4aaf99d6322c0788d30955b0e9c24583ea93b711fc2cb49d9810627560b18ed28013002457649cb8272215a4b8c139222125be3328ec080132b943a9800891b32154406414f8afe19942124149829e003c0a448d788ea029442746758276215a2c0c52b0c4a0f8a0b8c5ff0439002651a800915ca1d443a68b0d1626055e5cb8153901e3b3c7c540a3801a0212004cae50ea60024576406382720c1442b400993a62bbc51a8b97101e3b3c7c58a35027627642b88b97101e3b3c2628371098e2b9488a80a30cea0afc0ee8971162a23645cb88110efe203c3c4880d0b020d3409d885702e213a40a9815700c60024582872d034a3f541928323012e0a6c0a4836d058e35cc6b380f119ee00f405e4675946a44544ec8aef027615c45cb880f1d9e131c7c58ab102aa0afc42b40a3a22a276451a89cb0146274a2a3c0970049028e5728aef01462b8417f8af2814707745cb88110efe25bc09d8afd0ae2203c76784c506e21e24406858102ea05c40a884e902b2054c0ab806100c6235c57d8fe10c1a002457b834b13aa0db411d40099ede15c4258819b0e4e06bc2a3873f014a028c33d86750011275639681a5064a07543d4c0970f5125be4b7909d12e1272e0f589cb13b62abc57c8b0f213a1dec77b8f6f1f6e2c424e5cb97101a3dbc77b8aad139627547db89de955b2e5c408877f01c62b945568afd172e04ec4078ecf10ae203488b8f8b15f5445e7b78ef705fe3edc5584afd962a427457e51158e9a2b92889c3051f99444617b8174a21f41bc406510d86ee1592885c5690b2544263c68b9686430c843a251078c1a1ab2882c3f50855415e032861120ad440e322809d04a944063e087bf0f2a43fe42d8fb69eb7067c1a287271eb543f6378870c8c47187c31185c8a14b030c8528438a1f706c40f54b0b818606d2556c15902aa25bc0ee8aac93b343ec4ec8517161543ee288850b13b51f663ec879ea1f317941cc50f78346034c0e650f58c221464378858507e20e8433d84350fde1fc4870885d0a7a1cfa3e8c1990fa143ce0cc81b6a1e30ecc284463982b618e27e1cfc30e1141d63f7885b20e943863ee84eb078e054487050ef8ec6212a876c4eb10b542be85781b49a270b1468942c19a3e0b0468950eb87f210aa765cecb0b2943a642588150b29439e0618d368cbf199432f8398a1cb0be438650e38a060faa870c0610325437e0b18192a1bb0e9c22650db80da05840c650d98fce1f7480650d7902a165a86ac06d02c242e2869c507031d43462b08428a19f00fc2f4839aa19b030c0dc50cb87423eb2864c5690a1611b41bd87f2a18f033c0125049a092131a862d08f0e793b062428ec0a1871e342c950c180fa062a85fc07d032542f614e86da87e713c4282819080130fcc00446218c4217227c1c0c101d63e0c22a50bb87ea115285cc52f032142de2f6875ca16b141c0c950b38fe2204a858c15f032542be2738436a15b116c7d650ab8682067c81250a98df20a92853c67b087610e427390a58a8606d2851c3a7095542861bc86dd1f0d3eae7c98faaa13f029483e509d82b20bfc7d7509b8abe1cf284cc379081d425e3f8885d0e891fe61bd856f0ff213127ebcfd7098d425601f8398a12710d47d9873ea1233b3c2634f9f87920f1c2608f9ea11f157c215508d842e1c04305508b8c5218841cc4639833e18e2840c6f12101422600a8144a10f1fc43c950859fe61592841c30502ea13a438650818cf61cfa83fc425007e0e6a83ec5730f121f140d78543081d41ee7c586df1fad41e632d907787ee109283ac43520e7150439f507180f60e3c1f2506f9dee3dbc7dbcfb70fa141b618286df027a0baa835c5c920d30fec341844c9043202441050678de21cfa18ec31d0ac9415e82b8f3f1fc941960d281d4a0c7006c0a24f01812e3c02830c72720bf1bc43a04ff58dba3fd282eced7089610027f2c2ff1fc9416e1d3844ea0b3056417b8178a0af056417f8178a0ab0e8421b505380720e5a828c3f70ac93b360b68ecca09f05540cc81b49da33b44261504d8ada16540cc880d1dee06d2825c4c520933b3c4078594a08f0dec262840d208b1fa43fe50438ad21b7c81847f3898a3b3c40785928fb715bc1bd87db09891aa621a86a90fe620f2820c165004940fe0e681a506a540f628b8598a07704b46e850398bd20e626c7c37b1b1d) (ReplayFast.packedGroup 6 0xcd619c833514cd49ee27885a4a2db128c8b652798b0a3dbc40092778a7a417a93ac48f0b4a13c427a844f0ac20732772c56f1dc946ee19a8339159141762b6910e9dc73b8c8dd4d9f8a2a367a4b8c15912e13e9e2898fa6a087153482e47f98a2a410a286c50d0ff11f6e28687daa007144c8014bfd97e62ff28edc46723b540c62b49030a0e314848384fe58a3a3f9291bc5e9246d081604b825083e707cc10247f38a1615a43f9526f82be49ba91cc51f24710e36290838ca4e71c9c19c905ea4e319ec8bf8742a4df07647cd4c89896e3222936c461074210d2935c56520bb026482e5269834a1634396857f0ac9499e0d281cca4cb075c0af81931eea3f02931c3f123c1471e39391c69f133e241af83611b79498628f85751f0d497e1bb85c106ea16ec247925aa2b30dcc1ba85270942456292ec497248505fe0bf85089d1b3a3472286991d1d496e344844ca4b31a2422a525791f2495633d88fca35715ac8d552538946490a928c37306ea14b41f4524f868a1d04926c4e9036d492e24e814ea4930c5c2b252478e5a1592866c34521994916242814e9277115c2c0814f126724ec22d846d126524ee49d84611261053e1b98377029d490e1b9837500fe14b41f2458186e60dd42c052418a461352705c52f09720dd437e81630a11380e70182ad0566382a701ce030576397291fc91906f624828c0c307230148f63789112a477032c1fe844ea05b0e842b9851b06f604ec26287db0fee1fac8164f2989163ca291cc57509a948de268839a8c43187431052318b161634555923115d548d67b28f711fd548ce2c4858d03d548c6061896c9f3314dc2a28f98873b00fc2f2839ca45f2f9c5f08ad517222be45f2522d8b121d6277ac20103fe0c9a0bdc09102f507d60fa8ef4a45715ac7ad52298a16443a913c22505e1489608580dca43b030c615520fa43a483a7ffc1551ffd488e33d8a48a4432adc5a080c312ed487e19f8347163148762c6921d16760cfc55a521d8b1a0cdc19c8ac29d6f10c475b521b943e294c7ad8a408c731bdc31c521981c607aa252c3b50949485e2c6831306ad48562898bc2958b0cfc19e833915891dc63b880a6a42716242c681eea42316341ac4c47988e0d8c627421b84360bba907c58d241b2cac55b83451695482e1ab82eca41301248f952078b5e095a902c08b0489480e2c68356a403038c06e51ff8b16163402680e0a3fb162c34651fb8c6609128fcc0e3017d47de02591f2a3eb1aec34651f38bee084a8f8c1e3217d47be35c868ca3db025c34751eb833215b40d751e5901a442e285910a99d31a4c34642d3812e015c07042d185a613a41684ce7998633a434c8ce69f2302248f246b38c6a18143598f90a3d300a474c51e787b23c728f2c63304fe1ed41224d7fa3ca35fc1628dfca3cb0ad41598d66a3c714a40f28f96a3c30e842308436980b14542898c04a3bf1b4c153518b806604048c54bfd97fa2fdc2308c0ca3bb04c416e82a697e711cc5f951db88ba118c5fa4bf388ce11e45f94bfd88b611b45fe51d98a4615f43738f86a3af1a141d6844ca3ab15ec1fa84850cc2474e1c88424a10b15fc842478b898e1e2c7e951d18a2611842c951cf8256025401251cd8a2616623c6c4db09ce164c3c681b6a39705ac1a681dd03a5472628c861121b1471e233867b238a1cfc26e84e50b2642cc21a51c590ba217c3f88815086a136c2c951c38cf63e7437b9096a38314940398143031946fe289847911b146f61298257012209d21efc0390bbe0f7c1cc51bb9cee38d43518e74a37318ec2f382610ce137e66fc8dc90d4637da8dbc8b50c2222a28dac1110232109a8d9c4d3102546c62be857f0eb946be1da862aa35b003c05f51ab8a2a11cc67b51a98382025406b50318a1640c28d3c7791031388605280fe862338a471983111c412c4e589870ea34b01e40368024a347006c0a651a185f20c144f0519f807605328cec5fb0e05447e588911ea33714542ca51998872465e29a8592a32b04dc41c4aad8c4e2ab28c9c56b0b2546463998564a31f15ac239859281a703540698024a31b00fc8c5c08d017d462604880bea30f07f40fd8236a30b010426c51838082011426a4af982b61bcc28a834715f2443e88785949feb1f9c3bf8ff4a02b145423c90151f4d460628e8174a0af147482b4ff58a3a3fd4753517f8a8210d27facff502e945f628f857522ef3e1c8bb8f8ca2f706940f551799f1a3e1c096917780860512190c34706421f428bac4a30c4e0faa0b4c50502d2113c1fe80249073148441c517388ee029468b5005807600fc26a4edba2ae40140e8d15703a607440b48edaa2e301d40358024a22b00f488a4faf811a036a7d5cfab1f5d45be28b8594a2db0204092479f900a1e7a8b5c46711b145a639388d8a2cf36ec1878db0a2cb157c2125163869606941915161834a0742884d1092049457e7538f531ec945760aa8674a2b70ebc067844ea2b302041f247998b9e3a643cc8212a25f16fc3764d9f8de244426accd59056a44ba6accd59058a367a558cfeb0f862ac27e7c59510221f9c3bf8fcea2af06840b281cea2ab15a482451538fb20e028a8c4a3024d1d860d08760a29f05947cd514d82aa272a8a5c159139545260d08564a28f00cc05f514588b6450e1f88438a2631b74175507b8a1e))) (q (q (ReplayFast.packedGroup 6 0xa448a89175011a331a9cac8410a6e4b7a993c331264d4e4e08e8127091a0382993d3271499424619f8b288cf3145433c8a9f101e15a436f9090a71f0cfc5295327a64e4df49c78825101a3bdc757819913b23f140a881b706663e241428ae0a71f4c9c9be89d9271d4e462968143008d4e3e7528a3ea23b3dbc40a911ca71b0c0c3788fcca6fb0cc45224a6f866229ba4eac07f13a946ee19f91baa64f4df42bc8eeb13ce4df42bc8eeb1ea24e3219bc337264d4e361988a88a6fb4df49c4538b833204e475f5389866229329c3c6e321794df69be833113654d3614281249d4b0c0c28a833b269a0adc752516d852245b29c2c21525054df6183935b229a294a950c20103fe0c7a33cc825172e2a7a33bc811254112d624b93548967432c21b84b3096a192c1e086790cee0314063937ca707149445f53818a5222fa1e1c3a108b20f0a3c0d0190049178e2f285e31f0d05de0bb87811fbd4dfe01d81468feb1fd43cb81b4a6f703049bd537d86fe16aa9bdc285023942661f89098a6f304741428ae4a6ef01f414881269e6301647985375893a049a9b9c61113754dc60d883591ba918de31b91f2a23b447482f536f89363bf277ccef903714db624e8122a6d70fd42438428a6d304dc58753678aee12642d253658a0a064a9b1c19f21994d8619d8a3ea6bf015c06b535da00a02fa023c38f1e2e40148c18046a1971164865535b8a2a0cfc378815525223e649a5c80d26963ae29acc4f70ac94d5e05c842ca6ab02e4093527b8aee120c93d9036a6a7120c2d2535189423bf29a7c5290b493a96379815b05aa1f0440a87951d494d3698f884110963bdc40a8ea59d4a4d2e29c859499ef145467b4443888614229a4c6110a321f9c38884e51f5115be237856ea06b116c81a530385f22e62806c2f9130915be2b7837b0c2240323a0c7f70ffa3dbc3f493030e814d1e0418aaca68b1c0480b53439e2e0642806c51920194d060b1933f81063b5297cc6f1068a1c9c97c905f10b61f9c99ec2bf0e114cee9988a08a6573c749958398a01b130c3fe8ecf1dda210c80647698ed21c3299cc64508014cde22f8ec8a66b3b7c2b253338fba0f02998c37b1f2920ce37888329fcb18447f24f118a3e3c42997c527074e12241f24cc786ea331a996c3b709d54cae2f2826e8eeb1dd407d5329a4c243e439e50a190823ea2388c7e70fba1c4485083c0a64f0cfc59d4ef99df203ea7cacdeb1f2a37b20bcc51d00ca18440bc8f3f0e154c965ed861117814c8e10b82eea643199c761531f8de60bf438645db8bb618aa98ec6eb1f194c6e375866d0e794a3e77b8f6f251d4c66308846f0d594c5e5a2833716694c561628e0ca62708741d6860508a94c462dd85c50e064a2a987c5b50b7a18aa986c5b30b7618aa985d1170c554c2611987d3047949662dd83750b820ddc92c53078b6a16f40fe81fb0c5608d27ebc50f1fad4c1622a86b9089d4c0e2a0840ea603058c17852ff809a035a97ec2f105d21bfc154515180fe454297dcf6f0e8942de02290b6a5f31bc439383451fd94406880834705a94bde040823aa57f010495f52f5811a035a979c12d05514bc638086ff1d594bbe28f8f11207248e2976c3d91e2e0e62975c6991cf14ba604e8256a5cf01ac10a8232a5cb07ec0ff826ca5c708f431192d6a5c3080414d8f2ca5bf3dbc82f52dda5ba0d141a08ba2a5bb2ee41a38b84a5b70ad471452d989e613d417752d7847a08cc2ff8eb2a05f0f5c81752d5825a0c8a969ce391d021a7c73b52d188821592967c30505f227ea966c4f309ea0bb295ac4f509e60bbc94292b4a5970eac03883e8a593055417552c7818610da962ce391cfa1a7474042dd85be0b7428452c389de15928e2d1c50e894b061d583eaa327116c8c952bf8bce082a863c0cb218d4af61258324a5772ddc1a28b34a1ff1e4487f52b9875e1152953c20d254d4a6e378929aa56f162c1d38c88a56b085401252b386b60dba958c5150ad61b7c7684b81970201944c152af8cb21722783c4f31e0d4ab628a859510221f9c3bf9082a1470fa485183e6a2431794890523b874e48ea872c6f321c93b46236837b1da2164a7aec3051eb94aae141836ea25f16bc89752a98dbe131a953c51d02f21c3c030860d04754a9609b8ee4a5473e643a052a18ad645ba94fc6dd0e794a7678b818ca53705547ec527d8c2243828ddc33b066e2e22562cac523762b427aed27d09d23d7294cc00b001a035a94bc52709123d8a42ac33f10aa137c3ef4f0b9e161c3a7a8c1550de23d44948cef71ede4a4294acdcb0b46392a949cdc70b46391a7aec56f1eb9460638083ad1dd13d46183851d10821dec38682c923012156378833f06ca3d443e3854510a94a4619f928fa0be15147fb528d8b4638d2940c51d060e1c3a7ffc51d1ffd396e1f883a1250131fe712830f1cb531e637986f1173131ae6358c790d3a31fa945c37509721422944c0af016a009280cc52502824062943c15d0269434e27990d2a50b08040fe82eea5070eac02f51bb866e46ea85fc5df0eb93efe2878fbe935711dc239845d135522b645688af0049227e450889f0049192e237864b06fa1032385c70b09ba1c42286c46f0c22143245fc163217d22f645e88bf0049416e246905aa5031bc4393867b212549fe29384890b4949f628e813d1e45) (ReplayFast.packedGroup 6 0x2fbc5ca8bdb068e056c1d092790fee4a9486048478e4a197c1d183b714fe2e4c5f082f90de63c8a392c1770e4a4e0442347db874204dc3ed48478e460e8c32f83b717d22f84418c6df0add1c9632f83b70e9e2d12391c3b7108e15e450144b389f605847d143a38cbe05dc1db857d0a4a42d453b83a317a22e343a78efd05f22f545e98457091e0d1c9a48bcd0fde216c1d09270874729dc28c90b5076e05dc292883118923bf463c8457091e2a5c2b98ab11082210c42487e70f763dbc3e28eed096624ac87a891b171e247c0ad82f9068e3da493c82d90e8a15043928723074524ae87f8b9489671fac63c8519125a24ac5f78bdf1f7618441d083f109652ac677e845718f214947ff8ab11f5243d417c8b8e956314641da8b9502b6439455886dd17564984788872d00862f0a7ffcc7926063ea45f74fbb8b0e2e647dd8bde9893197c3be48318cbe29dc28c83b5216a0edc0bb85250afa1d3c53f8b930332056c3798beb068e2ac45d4872d1062210487690e4906314644184bc38afa4ca254bc177076e2a5c54290f514f52e461d6850894ef0edc2be884714073bac59e465f8cbe0edc5018bcf02ae29e2501c3b70b1e211c32f92b11685197e28a83b7216a312485a858f108e0ed428a83b708da15ac2c9880d10223bdc3f38c7914ee1dec308865f17de443c5ca465f876e280c396819902ee01f429285150cbe1b748728b990326054490f81b68cbf15f432f4a778a2a2a148878a5690a719ec84b8fac908f0edc5a283b70a2a29dc5e18c491786412428a83b70ad6211c2ca880f10223b3c3f38f8b10a641745c848478ad606c40bb90491786211c1db8c7900fe145454084730b2620443f38fff155b0be40c581372121214e63c8be726063efa423c52d00fe128c8b68627155a4ddc046884710a60382624cc4917a94126382875902ee15f49c8807f20320a448a84bc393b205da53bc515076e2f2c8248bc31716417453b504980fa05da5e1c3b7177e42d45e186df0ad614540bb818b026e412285ad38302ed3c8e287813f1e4542463fc8b909fff3efc53e4fe3a18205da7cecf9514852e961978ba49f2b0cbc5954f3fa166164a418cef71ede49e40de8745073e0e84060867310622f62624cb8d20ba29e2502c4f32169280e28a856d0b2a203477b8a0320ba42ac5d74a0397323fa45bf477d876e2d123bdd33d0e1d05de9d3817721220edc3bd849b1dfa280c5a1477ba12205541db877b14061df242bc13b098d1dee848851d02ee15fc1db8a0526f22fac18281390de24b2442b877b0dba1cb45f486650e7928160aa8063178a2fac7a3830502721bc48ba4a0382aa0c147f1477d80c62f820bbc3b7262e15e43a78eeb02ee28145068a0308de1844508877d140e123c77e933a8efb1bc428c861108de0fc41d0867b1f3a1aa484987ef0c921c843f3929f0e1105de1db8b3f076e424498b874f0af23bac0bb8b3d168e18443be846f17ce0dec8168f95091e2f7a0bbd091262e1d3c1db93ab02ee2f545e9877d8de21dee28e830502723cfc7ed4177a7564c5c1db874f02aa147477e848f212215e47758177264a2f7c18281390de23f6c3be8ffe82ef0edc3a78efd0a3e42442bc845707421dec308851d02aa05da3bdc51d02aa161c5f786f1060a04e47ed82eb0ef61b744009179056e31220bbc30502723f6c0bb877d80c21df29d5d3170af23bac9d4c3b716794e9e1db89e4a62f0edc4f283b7168a4de4848477d8ae606643bd877d1dee1e240da81af01824c5a9bcc15500c54c5e050937890af05540cc8857262e3afa9d2c32f17514e5e0408285096941e62bf849701023d1c1c386e307ce187c83c8622a6e311bc7ce867b07e20e843f790930a7a13aa9b0cf8d09b2148478e531f8ad204f436f92aca61f11845ed5291a61e3b1a91bc5e50eb945d636e92c8a1230edc5214a97876e1d3c5404a638d264e5a3b1c12d0cf301040a643b786620eda325c4cf042518de19d9090874b0c1c4f043a3874a0e8c3258636876f45d433c83b725221d8c91b857923c614a445f85a508ae123c53182fd14ce296c87a8a5c94c70edc29488bf26c24dc23b1c5190b0e2a8455385790a521bc419f88bf0b4a298c247815b05fa2a5c1d092790ec6210416a82b7263d4e76944811ca523163c91bc679272d14fe021923680bf085402f43b7a73a26cc8ba8a5302aa14642c386f1067e4a4499388410ef614fc2a283b70e1d4286378929121411f363e6881523994e7e23c939ea74311e42cc4f3f9e7e3ea233cc3030cf1461e2bf9186a73b0c1c4d9527789e2113a876c6dd0cbf3e1c7c680430cbe1cf23b1c6f10f821efc3b1885b24ed19e69d0939d22ea06c433c90eca71f1c3488ec841223a212a876c29106b23e2233cc07d052214641da88bf2182149465081370cf24e3c874860d077a08f46eb80410bda0e6a1dbcf4520be0edc87653a395f226d29ced39d27431d3c526539f901a47329ceca5326b626ca9cdc8070f4d0d560b18354a733163c9cbc7050eb14dae26a90391f1942b61d091cd101a1fac85650e98de23fb4387853721d13fb63788feca65b15fc05c866f26d54c9e18381550a32161c3789291067e3ae4420877b1fee14f43878f45265a1e428c3c6651d85196e32d873ca2eb0cc499385791dd629128a8c07f0c4e461c296807f22da)) (q (ReplayFast.packedGroup 6 0x9e486c43b78ea62b9477e84570a3e15d425b85890de214643088e5f13a60c0c9a4885b24e62b8c3968aeb15560edc19f896d04f21f7a575c15f034a46ec93385650e8a110433d8aea9cbf3bf422b851f0aea1bc418390a126922aac42d927315c63d9c570833d0e8a19ec575848f20ae25b2706caef15c22bcc8cb8aaa98b3316470282bb1cbd316615682b31c19315e62b8c590ac949f693c8f7124e549e628a8598a4eb1fac7b79072a49f113422883af01ad43c630490f0a49b0d741818a0e85b31bdc16c523b82be076476950f58ad611d42cb50ef8256051281fc1db02be40fc6c6491f81064a5a3f1c47b123d13861ae81768867138421987e2a0e710ec21c84e520e51fd606890f503be15342a8844f0a0a073221ec469125a203487787f4837706ec0dc84e709d2150c2a2843d1f661d1a6c6c15f03b6074a624c3130d1d2fa615182a5002a16e410e4bc581c631245e2847d17d1359e6c682c71acd47562bf852926ce169424190d995ea47545784e5b8af22bc457a8ae91dd62b9c237861121b2274c72d8aeb091e48ea72dc51908de1bc42c28e5b07424dc4571885302a205541998eab155543667758ae70a5243642d2848f15d548ee5738ae91dfa4cc457651d595d61a3433d8dc8a3770ccc19c8eab15c546667f48ae29d4318ec750519795f22bd28bac1e3117d45b62b6883aa2b7064c112836ea2a315b42ca44e3867e138a888c1630dfa4a12271cf6f1dee138a496c7eb1dee24b20dec793037a1fc426d843a8feb165c2cc85350fe9421e7ff880d210d3b7637485231db92b168dd8ac4a1eb077c93a50438ac2410a5f1c1a717c542f637f90bc996f191497442ab85b60c4c65b82ab04ad438628c90e09f9f145c7e74ff585fe3fd286cc45d21e93e7e28d8f9e9f0703b47c1478b8ae21e2a841c51d210505a60b28168a19b143c888502d8a3243627b6d2a11ed91e3622e902c886f0d140cf80c308d243343c68436a26313943a3512587ee191a88ec6e71e8d44360cf8f6f1dee1c9c9274fe7867e19ec85a465787ea1cb477a8656914b18147a146578cca12147f386570e7a17a4452507582b641d2843c0c308d2435c2cc85390a6a136c0dc9087258d43fe04b935e8feb137c3fa50ef8a72165a3fac0c30fea10e2857d06f215d138e0dc81bb0a8a138a876c47b2399435e23485971ffe203275dc6c50d7a10b2414c4690186144c41483a1101a10dc3f58ebaa16b3bdc7b787430e8a151492650af901a165a853c62104793e4e7c98172a14b449495f873ca12f0ddc1b9842a9a870a749704cf199e203c46a15091897a12ec1534f998e8a139493847db87ea4ae21d1c3a30fb62f1a1d1c47907453ae628b8155068e1bdc8878f990a723ae283ac6f71d713e3e2918f8ea093435c42f5033874e12041f54fe78e621a0c7f34fff8fd63bdc06181bb0372139c8194fe78b160fd42429359206d2f0e28a8bc293ef0c1417c89f68cff145488e45ab9f32055428a86f1251e4d2a062c0c50cfe16aa7f1c48d2475246e28a891a9fb719a421483f725d20a1c1384fd1897244327e1c18304753eee23f85989f4b4bec4064fa3932211a45e04c499892264423f8bc69ed3180c3454f23885610b41fa84ac9dcb11ec23089949d97058c9054ec18b6617143764c7980da401a624c47b08f226625f7c4bb0dd92f8e14d928697c301bc76a4bdb8cde1cf25e7c6df21c92f0e2b492a8975710b421484d1213511561fa935908a92e561fa84850851211e25b858b07ea12148eb88468e83162c7e846618726135232bc58b07ea12148eb8ec10cc2195c3a04ab18186429a556c8391e8e04dc8984a978a2a18449d0847910224da47f34a7786da08f2496c0c31259280e95382d6925b4294273843a92570fd424090dc923f019407e491b860a3f6a21bc7931dee1fc44069197086d22962c591d70e81211e8ea93348efb12141fa91d70b160e9c83487410cc20e2476047418b923b7c7d2472587e2030c857471189ce06d232fc1b5214a14e43f5880d204506f63c98ef70fe220348cc417782ee01f40de4587853604d20dec177037a478c3be865f02ee0edc39287410b0e3f8c09b871108f242443798aad20291c4648d8a808b0f1d04392865f0a3206f42bf8177076e149480c90c1026e050c4958711114e22942c3848707ea456c01280b1108d1c461db81bd0cbe146439281772032430409b8143125614940cc856d0e46164c050880d1dee064c0a8891f0369161e28c858714ae2a0453d815b0de6184417c83a10e2243bc40885330b2124ae22b84790fb62a04494892707ea1c8c8ad80a1004a211e065811e8e831c9432f8177076e22fc8608525026e1d04423491b82ae2f8a423ca8114fa11e43fc47db88f24c3a3a0c15716851c960de8177076e12749bb80b915c91c8e2b68ecb23d5131e7e184c68cbf06f49d483b7272e2b921d1c467178106f60bb83b70b0e197c1d187230a3206f45e88bcf0af214a43a785a509622f545e98457091e1bc45e683a10cf649f483a41bd82ee211c29487230af2169422b848f152e15cc0cc83b70e4a31e428c83a31236184403e87db21ea2f5c5c790c106f6056c1a381371dca1fdc3a08ef7014206f448fd37b15c91f6e5f38bdf0fb6430248dc8470af205dc29485a5091e0edc3928c790e9e1c8c28c83a317c6) (ReplayFast.packedGroup 6 0x11845b44afd865e29322dfcafd04aa16fc1534171846605c411e53dd804a16ec9edc21d1de54f66146836e99bf057c66f53d78afe1d029eac4670cf615029e9c34305331bdc14c8feaa7a318447f6517f8742118c33d917f20cd4f3e032861108fa3ea4424884b1dda1e0c531528fa51e210494053cd827215c47844f7f8c2237da3e1c56108490a663e1815905323dfa9e5c6ff053a0bb29d7c2bb1b4d433636f86f305f243327b5d3af1ed54f260ac85170b32203440887bb0efe0b5415a8fb6837711ac0dd4f999ede1fac33d846b1f3106ee19f81baa0e70c0c28641bb8cf641cc06181ba8f0f06643c38fd2a29302946755123a306448a878c58f03cd34b63ad90f085830b04696478f897a4522194c0a50dee1f440ad83470f1e1e443c487bf23d60ad415e82d4832b0654194496f8afe25ba9e3c6d31d354f161808d5aa78716e438082a905d94f060468e96a5ef0a3497b4ef9814a3be29dfc07d03dd06d60da880d09be164a9dec49708514eee28b8970908f15ec42353b9827a2f0a3cec79d03e53afe0cc8ebea76f072404a924f01b94ed620e902e870714947c3402f805e0e0a8c2c57b23094ece01c90f89dff0ed40424cdf80fa3af22eac2490baa3bfc66f4fb183ca05da531ca631f614ec60ac8ff4a75f0cfc85a50738f2e21843c987f1018619ec83947d98fb207ca8c2c04523094eb60f881ef02be41929d5d0410a114ea6146807d02394e9e1d0846508754c0e39387428a834c0c88545358a2a118429a91e10fd61fc4406885d0b2614dc82f45358a2a1bc42a0853511b11f363e6836498fb1a643518c7ca72b0a249c9c1dd06dd0c7618d831c90af15c442b50458a8641129c1c033010a4e0600980bea6f70de484f53778ae204ec0d753378ae6029499b53718afa15929b4c1a502be075c0e7536782be075c933535f86f204dc84f5359863e0c940d391de8f0f1c943c352df8a56403a3fbd2df0fed43162bf866f21894b4620e918ca58f4a5c3464d8d82be363295fc20103fa0ba28eac5f70c664afa7f7c6f10e893efe2bd838708493e5e0418ed29ed33fbc2ca4f098dbe0c147eb4e5b81ca05ca578c08f017d2bbe10081ff06512ba61d08ae895d712ec154440d881a1a541e04ae98b061bcc0ad90e510821fac400853b258d2b9e04c80da87a734040728c9c81573c24055405387a6014c1d94ae196562adc1a08b1892db14243efced71ed112ce0ae84b28a1b1bc47df43b783924b420f3caef0fbe274c1db81e70a1a2b943a5830315e5215623e86111c89143657a850d076e079c57281db15560cfc0f2896d0b461d3c578829504f221541b287c7216a1a6c71a47df95de0edc51a87df155607844e5c33115c91f7e3a58af315ea3d443a98ae48a37146c7db43b78e9e2bc43a58af3076e274c3a989cb15e90ede1db850d8e962bca1dbc50d12da15e41db450d8e9e478c72d43b78e9e14345708af10ea62b9457a833d05fa0edc5758ae6876f09e41db8aed0a1e18443ef450d8e962bcc294875315ca2ba47cb850c95d31d2c5798e5b0e962bcc3a98ae50a1b2bd44ec8ae706ba058c294818f026e064c030896d0e9e2bc414a8279076e2bb428691d515d122fe29481e5117d4d4e06891caa62b068c0e64d679ace0b2498a4dfd858e37f29a8c2b718b14d2e0968e9b06920aa295ec02510364af29a4c68321b94cf62bf866f1d8548960e39224a3d317548f4533b8de2164299ac57726a54cc62398596a0373ddc80d803502994ca637c8e9aa64b0ccc82f531789e646ea93fd27f03a54c3e82885c89b1b076c2948d8d2376073a981d275101901be0b0806f1da54bee28a86f10c2216449ca870882eb056417f81749e2f3c5c9b552ed816602ec0124efb865a2b9240bcefb102d4ba61ff86470ac6027a970d2e11ab60afc6b152e1857a0b246f052058c624812185c30b061e36d2702c6690859361670282c5058e0acc6c24e05a5c20ad41648e04a5c3359415b8d6ea59303a468047a78f4e1ec495fc213000a09127dbc2fb1f6d3ec628d8fb0a57314b4663802500de0f92954c1a103991c963f58ef703321c923fac48f0fe94a9e0b081d7019a0732952c18b25da3bf2880c6f722014a7e1d483e890a7005400d80da88bb1174429529d825606aa25ac4b503c601fc769818b02ba4a7405a814ca53b078c03f8289096a3b4c0b0815d2476062c9c9800d02992a362b4856b0ada2a3225ac07f051212d47a9c1fb03fa08ca25ac1e326a201fc14484b50a5a3d4c929917506e615f47c386dd11ee23f447c88fb11b623b417c86f123553d4e0f1807f20323d4c94481611f894a16137873d1d861cac12b4b138a2a2c4a8d3c56d23d61e2440785969ea701fc0f18289024e123408e84b70afa4e44769818b24760dbc280816102c603848e78099248e0d6a775c1df1dd503ee87a91a701f509061208f250421164628a86110b223d4c384527f8a5e46ee0c9818f009a00d48e75197897a12dc0a650d98a4a050c94e50a18da60a92836c15f1eea073409281a11f81397e04b825694c7137c27383c6808f148402349cb94c62b941838e5f15ce428455589cb1469397e2bc8aeb95ca1a4c775927f15d5272e18386f1065a2b8c7b38ae102b2397c57683b713962bba72fc15920d90ede77e86930ea62b941db8ae709421224575c96d052a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1e23084671152433445a474388c221d2219c4331fea24ba2a0c37308c247643a1443386821d5c7fa88f106e61c9c2198925110e21cc28b854111821d1c47f86f70686229c459916b125224ec86691d90e86245a3a3c58d124a05ac5e78fbd0a56245c23088a70e87248428b8373033604ec42787f32062028491f86dd218a3bea2a0c3411fea10cc44387570e862492219c43312861e5c43c83410eae23c400885c1004616ec3aa86870a8221ac433886510f605ac5e7858d08ce19ec7de852b12f6051c256813b1b29150645d88db0b1a05ac8e588f91f7a0304233867b0a8223ca219c79710f2250c434889d0eae23c439385170dee0d0c459916b119205642c1819b1276408c406880f1ede1d1c2198801096246fc0ee829318a1232691a88b48f2f21e43ab88f70e870d140cf85171fee3bdc3cb880d10c223c43a18b970b3224ec8b6487991060d0689892af06820a4c8f243418eae22cc90e913111e2232490e83410eae44c445988f11bfa21e44328fe910f937f6855879710c23fac86b894a9193232443388d308d2412262ccc591bfa0afc62c434186820d0c46952af9fea23c43ab921d226221cc497892508d222cc824d0491fd54876898852f0eae3fd4478801f00321d3443988ff1c162f3c46080d903de4872928c0830c5249428f2c01f003207640af80db03a5430e86190f2a38f1d5447c51bf86e6476446349438eae23da459d1bf116615c44a1514986e6476449a51318eae23c47fa874d06e624948ec89210ad244c448b925d24a6246449483f1238e24ba898c92506e64764490856922923dbc8f29131118147962978bcf11fe3fac4975149924a11848f28920a2633d6c49747f1818645223abcff50eae23923c6c8b9128e25343c689388f271e5c43087930fe219ec1a291310875337e0eb8cdea4cb47442cb888908ae119c2c0888ea37f15b42b49000a2db0dcc8ec8944a19b128c2c047438e4e19ec3a1506d86e647644a3494386e6250a82fc67b1ac1250e8ec8942a0030dcc0088023003e00648ec88ac9feb0cb444e4d9f8e5a367a7dec5230dfa4a2a7b8c52509a9367e2c681a51fa12f3e37e858d02d64a2a5adc55b0aaa14225abc57d1f0d2bf633192ae8f63201c3d848d58dfa1d623faced30a5a400216cc08126990a660e392fe85270dac3a9875106960d3446a829316e62c9459b8b7b22da293a149c2990ea623542be829306960d3419982d902be1fd4475cafd16691fd63fa8b1716761bdc17c90151f2e2cb23fac32f0a2a294c51f872705f23fb43088f9714890b66382833316ae0b643fa89e285b30ccc47582d90fed23ae4ba8e9f10222c5c0ac905711d62cb216cc70520c2367c16c4b5796462cd45bb897d13de1c9c0ac905720be2d4c42d88eb8a423fd246ac34b0e9a235459c42998ea61d441a5834d05322dcc5928b3716da23ac3a68b7891d715a441d8b7a85331d4c149834d05322ca44c08b7716e211fc285874d16fa442c40887e7179d0a6614c8b5705260d2c1a68f7116b623aa7b8c47f0e9a25fa5adcf711fd62d6a7b8c85f102a442c5b3c74d16dd2d6e3a68b3896af0a643a9874d16e90a663a9834b069a0ccc5ad8b5716ce2c8c14c8b3496cf0a4c1a5833316ce2ccc4bd90611b3f3dc474f4b678de21c14149834d066615a45b3872711b211fc16c4b6786960d3458b815905fe19d45204b578ea62d6c1a5834d06662d5c58b8b35166619fc5e74b5b8a2a143c5b54b578666418442f88150ea60a4c5ab8b6b1f7625ea5abc3330e4e1bc43a9829316ae25f44a88569237e057c7cb897896af0ccc830885f102a1d4c5ab910b16b615c45264b5788fe11f44f78b5716a52d6e199906110be205442d87e70ea60d342c98bcf16452d5e0af8f9696ab039c6414b4f99360c3c64f47f593c21fd44fa47f791de294a3fac9b322da27ca16cc97312ae45b44bf42938fea0a4c3a98b7685271fd41a587f70e9a1c9c14987f5069a0ccc3a98b2316ea056437b8feb05fe147442d8fed0fce1efc30682d9041a1d445b98fa925ee2d4a149c7f505261d4c4f747f585260d2c3fa89e3065e0a4c4d987f58fea23d4529834b0fea23d41998299148123d67b288110efe4eea477c32f16751fd61a687f511d71d3459347f585260d344f08b2906962c5c393833320be217c40a8f65147d0a4e0ee8cdf05260d2c1a687f5162e2cec59c86df05f2290409f8d9f0fef1d4c59a47f585260d3419987f516522c9c3938a3f0fee3e2a3fac7f511ab0cbc52847f5865e294c149850f1fd63ef45e742938fea07740af8f7506960d34199829311aa144c4758b2116e22ccc37b872711b215b452548eb82be239e29291f091ab3f1447388e9192a2d423fac1dd02be3dd43fa88f511ee32545b547f582be14a48f843698ea62932149c15f03ba3f143fa875305260da45a98b6508b22d6c05c81e685271fd40af81dd1f8a235414988eb169e119c5aa48eb88f211845b348d583ba057c7ba8fc50fea2da446a8457069a41b49ef8fc516d2235464a81010316064c09b852f16ae23ac2308b1b219a2d42475cb1f219a2d8a46ac8e708c223ba3fac45702be07747e287f501a207342b081a1089e11442788375075a49942e188e711ea1a24236829311d6048c05c88d486d3115c0ee836927bf01f40934b6991d211844784b5796ae) (ReplayFast.packedGroup 6 0x8c00f886308d2229c446910b101e49a43e2888b017e051c43f9337014a130449641018676229c19d817311e2220c08081dd115e37dc45548bd82724ab2457c1730a2a22cc5cb88111bee1f9c75388a0820314547b388ab0ad222cc08088a110ca1bcc17f846919ed22ae482915f115d04067cd84f5069645847b3851506e60dd42b488b311421bcc17f8cf708ae119c22d83e507c622d445581011d7522ce09d915482a722ec19d8153114f15f46cf415382e614544788efb02a6251c4a09193101e3b3c7c588b882a73bec0b988f10de20044011801f0032054c45388ad06063f32453c15711e5054e28a8919114e24840a99192913f4eb48b0443b82e6145421d89331e7d22564068592905324d44548901213a222221dc8f11266450c21d83a112611d5622f845910e91d1e2c48377097215e49234433833206e20dac8a3014a242a0b9c8fb0e9623dc47e833b11f605cc0da843311da23c422d856b07e21d543a386f7238a1bdc3aa845b0ad6160c33d88950a2e05642c988d9101a14f440083a110512256440851308b615ac2c9880d0fd6498c06093671105220644188f924a623a23a3c45b0e8e236a3aac45b0e8e0ccc44088db067a1d52440c45b0ad645847a688830182145c2c9880d0fd649d4931867b10532204474475583ba23923a3c58d06e600440118f67179e3f54705810d0a4614ac0a28883113a23cc47481391b1d139622d856b09ba13942c990b31f5919d60609274886705cc47688fb086623e447888bb0e9a116c2b58597101a23947f388fc881b01843068fde836b05cc47d88f110d206d420688fd08d222ec843833f0eaa2392206c8f110d211a42c7837306ea12ac3a686750186231446588c1237e09e4206910b11a6230c409867b0a560f8c26991068ceb1d342c784ab0032007c06c88f110d211a42e085bb0e8e1a1c6aa867b11a619d44a047478b1e232c49f867583de373a2a4d2571aa906d647d874d11ca23ec0b9833b11e221a4234858f06e600442e0801f0b76476454680bf036a10cc25586870a92165c4068675127e240c19e8f988ceb11a444e80a524ae34aa2a4c011003e02fc2348941129a22e405292551a5510ce3a488fa859f14ac1f441b58b1a3d9c70581f082e723ec0b981b510d106f60a38432836b23c447d81730b1e06f433a82cf0e8e07bc2a488b9036a1d546a9454982e60b3c2c786750e8e07bc3aa88f10a9210f23a3c67511750b3e47886750e8e00640b9801f01b216ec6158e0b043a34bc45d88db08d234cc16790868e8f030c45d46759df60cea0dec88306ee12e447d833b24d206f22a4c67b11f106f60b9858f11e2004401188b31f8a07ac0a387470a9206f444a88c7027619d20dec51708d2163c4598593101a3bdc0de81551616066445a867b11711d1e28b84690b26203477b80110046051c2c781eb003202143a38155161620a40cc88a88e8f230c44a88c708c301942304549892a1602230c13b192105ce0b9833b8682237a0b9c33b02e61184705854902c614bc1b983771eee46d40c8446186e6004401191d9029905ce478858f1df622cc230889d1c0a203c767880d02e607b47e288fd0e8e119c5b48881a19a23e23a3c1b30cf6471a0d9d0b524ea06cc47988830a16215c15f8faa82e700440118fc5028e23c42e085bb02e61274343889d11fa23e4219c67b1ac210cc44141738022008c7e281470b1e118445988f10b8216ec92586870e8e381440788110f121dfc0b984671aba37c433d8139112105ce447817312891d1e3a388b9116a19ec6f841738a1606640aa9377027641340b980a10182018408f467591a623c42e085bb0d0e417c46544619df61d3444a833111810cee0088023003e0064230833b1172227c2c788b32452400219dc46111e20cec925867486770664483906d22120cec3a6892e8ceb163c45983730cea2c943a6867b23b223fc7b589048ceb06641a3905d20de3ae48848513101a499492e914888c33bec47880110046007c00c88d3117a11843a688c088c3163c459833d0cea497446183a108c2474440687eb1ede492c93888ca8ceb22544408fc502b20bec33a88c69f8b0dcc0088023028a15ec9204efb86ee12e49344e059eca4992496ccf90cbf1d4425541bd82aa030c23481bd0cbd06d62b6819908d2030c0de892d036937de00f801901b63f521a0c34111f62274702856d11e214546fb84670b2620347b78efb11f93ef6296837306ea020c1f24efb8e4e42026fbcdf711f1381670288f69da3168c6ca4e058ea61d5a49ec903213a24f26fec5210afa0dcc0088023028a13526fbc7510ead373e22f90e69aa749544a64d39a4ae34ea628c27906c9250e234846710f524ee0eb815f1f8923264a580bd16c1221e0618d52881b119c88588110fba203c3e285690a260e841f8837b081a42b243cc3730022008c0a2923890cf37dc69c867b018621f221bc37300220ddc00f84368eaf3fd44724541893a02e4702449983be4dba05ec37300220ddc00f85770926109c212866f017910de2bb8499084a109c33480bc86831d341a04433827623ca1a0c94306823fd44438517086623c4234875706e647644908569221610dc40688c11ede3fac47f8bcf0a56245c2a088a68fe7142c76847978616373a3c9c0c30e4e11ac3c94757865e22e2219c74d0865)) (q (ReplayFast.packedGroup 6 0x15b444e44b991ee0dcc1ba88110efe12e447d852b0c5249445e783e91106236c030851720b112e64078ecf11ee12e4296852111064ee447944b991ee12e4476856b10321de447c886908c211fc1b98375113a029407c806107d2183447e86f1162648ec3abc305110512e62dd85c1017a1a24495446191ca118447d8011004622743ab88e90972220c0f883071bfa23cc0a3813b1ab51d5e47c88f710d211fc23088fb24f2204c269875711be21ac05e837706ea1844356867310ea113225cc4610eae237c43a8fbc88c3118443b88f288c312fc43c88e910d200440118019113a12e44418085028e07c423044b98b76170447c88f711ca21e4474865f101a3bdc3ab88df017a162c1bb84b906ea382c46d8eaf11761a242269269095d21e692888e511ee21dc4798b97113a20443bf880f1d9e142c441813b10ae3edc36e8f0311b521de1b991d890eb23ec47c845711ee21a4472927910321de41bb84b9003e006444e885b0182035c758926911d921ae47288f904f221a2410c5cb0be6207c410861290cf2b1457046578afe195a432c51521d107ce01881f290c7142c4594299812e0a623f9c1e3275117662b587f2870b17641c24105820a4b4242bc51110ad1cbe1fd9348805f175c01745838e5e160a2a4c16d0a91216e92c80bc905b497c05e48298ab2410a400c09d26711fc62bd8edc8cfb491405e40c58cfa03123ebd0a725c51e361828fce8eab4afc79647478afa2eaa32bd2450cad1d0e2358ab0898f143c26344558b161152330c15b2201197e28993a08b071bfc9c3454980e24e121c2c031070913ae39f8fb3274d13862b690c281f711d407d44c18e5e42f2258c7d7105a19420f9c5d922a607ca22ec35305260d6a21ec57b0cc110ee22d89ac886f07fc006801f012e07421a0cdf906821a6434e8df48683371c34a8dc4867705ac97e41bd876a0eca0ddcde71bd21a5c6f141b58a5e076485841b3829a00940b08c9482e7058c473415383c64f62080c34927b102f605e81010ea22392080c0bd0e9e02f419d810102e623dc0a983311171054e0a986670662225a0a9c33f0cfe1bc428a872d0022008c00f801902a615f418183311f9a22b20a9c6f10e7a1b74181870c817b23e447881730202054c05e85c10b761a1c44e88fd11ee19ec00880230a2a454421e880d0fd63dbc8bf81b310d223a44ea8dfd037902f60a985c10b761a1c05e81b5020206c40b988f1003e00643a9892f0cf605dc06c8873018634ea0dac753125102f6080817311e202f41ae88b5117205dc0dd8864817b17042dd8687020206c40b988f1003e006405e84e101b221ec0618d38817b04041ae85c10b761a1c2c781b102e623c4008801f003205dc06c81b5017a02fc1a0887d0fe223221a0c1bb10d106d61ae81770e0a4c344338611127206ec43a4153896206d40a9833b020206c40b988f10b82007c2dd80190d0e0d044a4894d0e8e065c2d1843b126e4c9c44781e501b210dc43d80c30a910d062e085bb0d0e12c40da8153067604040b988f1068219ec4a585a311e205cc080833b02a606d425885c10b761a1c1a0867b129622e40d887050022008c21d930d1272118c308845d1f6221e44488147128e04ec6c9445d820206c4478801f00320364443887c868306c422e894b0b460d0421d893888bb1bc419f81bb227e217c3ca86f103621c143ac85a30e8e0d040cb81b71fee139c22e843b111221d48f18930896306d40a98101036205cc47885c10b7624a4492892f0d0e19ec2d18341122e10ee8ac8fbd03d10d0638283b508c618449868e8e836b054c9cc817282a71d4c47b85c10b761a1c080817311e214540a9888303c6250c2cc880d1dee1fac0da887d24ae10f20dac94311f22ac443441538a2a05bc0aa81531bfa018c382930d0b0646dc45a88b9115219ec37883a102ea31ec2754153913a05bc28a9151101a203c76781528367236c57c88fc82a723f447c925708ce06ca080c153068206d444288a30202243c43c890d02760044011814711e222ec48985c10b761d3c48886870cf635840ef8ed108d621ba0dac1b5117606943a3443788c61d542328877086e21ea0a9c8bb0b1a05cc382815f02a606d42948ff9262106d608088f682a722ec0808341121e1d3c2bc88f10682244c488867b0b8216ec34381730e0a057c2c685292516171438181db0b4a06d40a98f58836b057c29481db003e00640e680db021242c20a9c9110e0a054c484930d1efd05d63f7885b22fd054e775900910de40740da8d0e820322ec0a98341020249bc46f41018682237c08081730a2a23c41bb84b9003e00641a5817503ba229c21d8599101a20443bf80db1faa41944148151096249a44a088830ea21e32258c3a10a2a160c3788801096223ca21dc4690e8505d61a591610182040445388f106ee12e49348a8d0ea2495c21d4101867604041a581dd27b1040619d88a711e2040422b846908b6250c0a7887682030cec43181010022008c00f801910d622b40b985150b3220443bf8df70b1e0dcc1bb84b911420bfc0ba92690982197c738486b867637dc43181730022008c7b2814710221dfc43f897b213a21aa43fcf6510221dfc2c78df702e60ddc25c9269127a004400f80bf02e602943a884ab19f204ec68f82ff1209218e080833b0b1e23c400883770972) (ReplayFast.packedGroup 6 0x532482d2bf26a602f476d42518a4a23f2102c251040a026c0e6490387ea475a47ec57d205223f2480c57d09b123fe9bc89e291fb448c7c348fb826606aa47cc00d234523de13b80f701d633c2479c6dd267523c62bb934e91db006c8d647b38b721eca474c31f208e0c92473c8e71b420b146ad48e785760af46ab48e591ca0b1c15f8da091cb378415d8daa91bf15fc5ed48db8ac2069c612842a91b3145487247979b4e37641578dd086171e5c185830d1b6501ce0f180730315232e0b08be0919307640af927f2041231e0ee829327b123168d2818a917706440c5815f03dd12c6308847d0d5909562e984b11175094e12a910304a606a42b248c38cd610aa460c57d263922ee2e9802b070122d604b80da916722cc07780f7191522ce64e80ed1a6122be6e18ca701e23422370c6e10db510a62bf8428915b177c1ed85090c56148c1cd48ab8af61d02454c5230a11228e40d8ecd0b0d22864508b5d08f22d32450c46d08ea25e244ed2050f6b1ed413f48978abe153c8e9489189c64bcc2c0488f80164222446c669111702e42144889842e0bc2443c13f02722822442c00d20c5220e953901085e71824179487d9cd61a54736487b827a29f243cc5df0bba3e1a430c13d1385217e30183b290bb12f457547a189060fd483f90128f2b34b41784769857e0af441f4745838e04340f746e986123bba33cc56919ed16ce22391ee8b3b156c2a5873c88c312dc25e8678853300e491b41b98b9e17d4309410b89da4b0a00cc5f723ee4e6c34040178532220c25b81c706ce0d641ab810b244a005c0f481ef0b46215c2ce8529052a00641fa872d0cde1d047618425235214fc63c4019838e0d9c1ac810b03d2058c91281ef230212dc1ab80170b46215c2ce852900324a642c592ef03063b1c0dc846110f61c7c43e86e91dbd06e60e3836706b2042c0f48017244a07bc2d1885725324bbc0c18ec7052a058c8c084b706ae167429480190b1609dc19980c10e5a160c7568ec30dba1bac2e483fb10f221f42b286730dde065c2d987a1066206e43a28aa915120c0c28c87688373217c43087950f9e06e41b2830314611e8659e8a4306662d2c3a2885d10be134c3ca843315b64c6456945b38f422f4c4cc8ad90b663be454047a18f420cc455247a186061e843b48519180d220e0e38367021621fe3a781ee8533071c1b3810b03de167414c887e9103087c177487f86ae166c94c90f11d86099c0a684e28533071c1b3835906ae042c0f781e90a521d3c3a5872d0e6e21fc0468097012a0a644d1832690ff166c94c92ff029a401a43ec5090aca01648d4487b8b1615647994879889a4edc22448778b5a16bc344486988f611fc5fb40198032007c06b429986ce042c14a81c704e643fc14c48578a5a020c7b1429986ce042c14a801704e60a6411c482d905a11dc23989a0905b267423f8bf48893162c27b84490ac91f8e04b80d68f433d3c7f740178d8e005a3abcd1f1a46101468e45b3978e11c44cc459b802a006c06b4581a6a23162271cd67057a0aec15f8d6e802f0d9c0858231244a071c0f481ef0a52005c0c884fb00aa46a406b809909c5005e1b3810b038e4a649128017012a02648cb84e2802f0d9c08581c703d205f42c081ef0a52489406b80590032005c00a8231052a4a642c5814d232e3ba42ba911708c2166c76192f106b1166e7598c25265d16061b387aa89c707bc2c5859d0aca1cb41ab44b98c6a1e82121c3b521f1083e1078f2504850916319824488c31bf41ac432d8c660224122d2091e4a091218cc319249106d63ac87170e79053e37f8cdc810b0b6c5f4401191fa02f4008814f090a23b424588e9010a23dc23088fb036a2394196845724fa237c45392b111e50cb605e8011029e12441bb8375003e006406b9304829f021447b80110972053c47d858111d211b4196414f897206d4472801111fa0ddc05e8375089e021447b8693029e23b423a846d10d22204068935b117512e600888fd010a23dc0da88e5017a0dd41bb844d0ce6113c060814f11da15ac23088fb0a2a1bc42c9880d1ede138c939873f1176237c2a280d1114e21a444e88f3027e235a230c74900210cb633e88ec836b1d4400840858e9e004600880850ea62392042c011105a02f41ba83770b8216ec344844d0032007c42d80d7113a166c6cf81b4802323e405e83770b820dd42dd88f700220214472868910b623f422680c101a2123445d88e909c64e7a0dac32d11bd021600888f7017a0ddc04288bb036a123482d92430182220c28b8155209a22720dac085117600442dd85c111ee02f41bb837511d2144c344885b11fa1134087810d090e23b42b5910f1eb6236c46f814786920dba042c011017a034442d4011817a0ddc2e083750b7612e400884af24b50046230886b052616ec2d985c111f223dc25c88e90cbe20443f3801f10b6030434488fd002223ec31586110de23ea43ab81d924de379412b88df061a36e2008c8f710d223a432f88190ef22274408877f0fba203c767880d1ede11fc0088023003206d43f18883010a3f1403288f3028e04ec42b8c970d3a3e7a3f1c0bd0b16382c93788db1fd6237a0dac0fd0fc601840da888290eb07641b7486b803e006443544b9803e006425c886b81ae216a25cc8f910d223dc23f886b0972030442d486b8b2e))) (q (q (ReplayFast.packedGroup 6 0x30c5244ec18a8a4c9a75dd373138d3ade5178a310c22289a758c63b196e3cf412b4eaf9e8215924adc95b018629ea3c2ccb70f091dbe3b791fa9d1f14a47474ea7a472147c2ba92a49d1f057c7fe4e0b828a43bc96a4b658cf62d92702c34d272519c6096919e848f091c3384df9a376074a6fbc68d09020f926fac0990b8d0b0e0f18289028d0ae615c82c305a937a614580b926d92e9e1a390748f272e9c3c98bd6886312dc2184de586622d02274c1750c224cca0bcd3cf09d205e26f0cb470cf62d026e7c3f51f7d325e64b8d0499173b7c6454db985264e52599c00b040e2cca41ac6f127991bfe1a593948b0b04a48bb44eb8dfe0a7480543c78c22146423e86f109d605d41d088350fba03ac1e3453b8de219ec2c283a10a75161637885850c2205d41d090e09b6704fc36f8611098d363e1988b4691930d3495f858d119135ce19789e29ae30be483d4d6786622d2a6b0c33113c9222638088889aa73b3495b42fd8de60bf43874d3b841209d25b3c52516ce3f2a495c57f0cca25bc4958b95219e1cf2485c0bd01a2242c42d478180fa47043c04d39a1f209d2699c49d0cca1b2a697c9e71a5b14848bc49798cf625e229ec2fd0a79348e14580b926e92d662b8857316b11e8643b87a09a3b19747568623253d33766ef85a31cf120d63088834992f168c68f48358cf61ab441a87eb1ede45fa64ad0992471322e57b832498f74bc439e478788be1e1a410c69510413166181900c918715fc4614c518d363ada392c45f0e491b8637c86e094fb03e453e443d8a4a10f260dc03f27691cbe245872e9053154c41440c5818e031260cc30127911f5e7a987d696ab1d3c96344b38a0212ca1dbc58b076d2abe09e8f08874b0bf41d243d3955e0f4c0758b5485e71c041794c17998e0faa218ce9d26b90bce28186ff20d500662188018832b065438082f28c5721e43154c1382822f8a603c941075e206a5ffc665092a2ffc7df4c018d0609340804b918b161c045c84bff87f220e41c3849502824ae25edc3f117b52fde3758ec297672c1446f8bb297eb0a149ce4549820615225f4c16d042a0bba0cacedf032a17221b9c5230afa1b9c37e871f10f244448ec83731016160c99e8ec31f42186c7564be19e0643e2446c49d11192f6e22c9054887b050c21e4bcf9dbe4c3a5e3c6fb1efa3b7c8284b7188b62dc48a24bb9867a470a546c15f03ae3dd42c681a50e5a2d349538565151a10025d5c61b0e3d2dc6859859696df113c05e4b6d89ea0732570cae10b492dae036823c8437093412585c9004a1c0410d4b698a5a4d1a5b3d3bf200d2d8e008802496bb0cbc5dc4b51808209d25a6c0d126cd0c8637b8320966701d40b8406982c201a40c947a18aee1e82590c483206d2c3658685089617126c9ab4ae7867a278220fc415083e1592570c55103992ac687b80d5004926b62bc85a4928b0cc4194c0f9168504061fd864681f3292c3a880f915ce26b45588ae116b204044bd894516e20ca4590494595622b8408080f90e9a2d644bd8475014a43d48d388110fce2ccc4a28b0b16dd2cce60c8b0b182d251609b8c1b057a0b24801934118010406570894501f2078c0808ae6961714543bd49458e9a25124a6c94d1d852bb68c4826e95d705840c948c99c162322573c32f16652b863a98b6a95b716c43154ac580164e024f6c6a31bd9252e1a492aa91eb2dc447a8b6281f31d4c07c48f58cf62db207cc0f9149503ee05280fa81f327b4562894b15622d645b588f51eca20643bc834b0e5a069419283231dea3d9c7ea829b053a0774060809712f6029423a80fb01f20184032827715da00445a8824d0c4608f410382090ea9252e4a58b6a95b3157c2b08322958b2ccc1978a4a8f271e4c9b144eb8cf613aa55dc29306dd2ac63a9840316d6054c525453d8a2a14f226ed10d101a3eec26f84dd1fb1276e2b689da951b170c0124a8181e236f20a9c32f02a6292a4eac1d71ecd054e0a98b3293430cf4590415382a626724a2cb2116de2be45b8477b857a0b2487e415396b225149378abb0e9a26845b8856d0ea22db40a9897b08fe165c40688111dee1fac3f3874316de2d8c28a86f10ef618343088b510902215a0a9c34902a526863a68b7124de268455d49ada4de2aea4d0c751164215b437b910f15f20c842898c170ce619ec5ff892b182525165258945133b0cc45a1497988ce49d24a2c9ed128a2d644a58b3306ba3d9c3a68f6510221dfc3f3813916de420c36e933d001125364d1826e92972aec0aa806316cd252636e933c816f02c405b4947883a09d24a2ca4b13da23d647a8b208a7b3eec7b98c508a7714f429d494390020c6229dc53b212525062bb87408fb3016427b856508922b9a1c2c7d9070924fe39b84e2910f153484d487b910e21ec4dc493d88da473249cc4090ead24de28b8f68926b02f42c58fd092671bcc58949318d9e1c0a497c1e3218124b627884f30c1524a6396832692170ddc485492586ea0ddc22680bc92431904348491994522be454949138a3a4e2a485c375121602f2480c885003600342be91771202148487c4911a5762af2487c5eb044607ec760912f13463b340a782ee921b243c4868d72921f4b6c486c2bd055a35c22e3c4b726e10a7e2e386ff004a0a7c36d490b8922113a0bfc187232e05fa483c0150016) (ReplayFast.packedGroup 6 0xcbc07c93b916710a7e7b2880f027220443bf87e7065e15b42c78b0516062c1c91e83050de2420c587876708fe03e449b86dd0c1a2bfc0308f470a42428c9bd8b00848f1dfc3f3816b069a16342c7886f10da26344c7898b247a0c143789083161e03e47d489370dba183425b857d131201844448f470a420e348518ff322ee0e3c39e80150036068414f8ead048d23a675a82a89157229c2be8ead17ee172244ac2090b911f6610384e28b7f12dc45544e79ae60d2c0d2874d0e5a0c8c2df84e713f628746b882f90a2a2c4441280f9102215f43f390e50dba45e43a885211436405450944e789ce16fc3a68d730696069439683230fb21d444f847d9a23e276c40788111d9e1f9c4f98f8b01f215f428a89e12342439480a86dd1a5d16fe4fa875113e2139c23f858d1ae606941a5874d1faa03044f98825101e3b3c7c580f90afa1cb419285c70ea20fbc0ca87d9114e12dc3e2809706460a6c0b592a10ada225406a87410882112c01289e9014a03ec20882770c921a8c44490710e7a3acc746450d8de24cec15f8fa689cf25440cac1950b7e0cc447485171eca10e6408877f12f106560b585bf087216342b6833111d23d94406880f0fd63b3c69c81a51faa0d3c48580c101a204e43968749032a2f7c5f8806327724ab42738be70dba40d42e38bd507de3d1c8f08bca832b1cb47b288110fce20343f585170a1a2f5c4a285c707de47842be8583096e1cb457781390ada0cc45a48b3d255a0e3429086dd22f206525ebc331247a2d22286c33117da2f7487e850d0dba2f5c2be8dbfa6422b9269cc5bf13d523a619889e50b7f1d4421cc43911d23d94408877f0a2e16fc198897992e22c6221cc5bf1b1e16fc4748f65101a1fac1988d391faa3d9c060810d01a21a345b88de508ce450c4bc843918ee2f541f792689a7316fc4f5c3311f2923a619889e50b7f16fc4f581dd1eca20443bf8517065e25c458b45bf93d635cc0eec1dd034a0d2c8a788e9086e4e542df4d0788f2184458949eb83ba3d9c8e59353018227ac683832f166d341e4778f65101a25e41978b3093d727c48e580c10e9a4d4c2b689f5112b27ac4f9846712f2145444a45bf8b7e23a2603c10703e1300678e8d3890e7242c4394bf38a4a3c5a5b8c6931a0d19f633e8b7082d30ddc0b449f786623f12416d24d13ed11665f984588397038c416416d80aa072a02fc16d00bd1cc63988c00920b07744824bc783b636fa515c0f91455108e2118f088dc31ca4370421b83fe086a0d9c1b302892a366cf8a8c89f313e45e3437586ea301a5ffc06b2055236e2a888da96e310f45ff417f806a05fa2e2c56b16e10a7e2e2829e8fb313f43ec4905869a241212ac40b04a93fde6c78b4b16864f545a04ff58cd202e424e8f329bf3057c6fc902094c32e4c1988a6095bb28cc1988adc9fd711a45e64ad7817a036c02b8fea945b2b5c1988a2c9fd74afc98b82f09f833dd44858fc09fcf142c90a4621802218827f1c5231ebd3f6623d8475177d35c63798d709fa316b48934fcf8dbe29f27e2c30105ea26d243dc137101621ea7dfc331167d3afe28e8139060a3afa78bc1831e2d3ef637e816305dd39ae1988976833f067c5344dcb9c6639ac3518e6895ab0cc45204a2b95aa0cc45154987930e0cc44ac4bed860a2f72506cbed14191c1e6e587071b893ede29490de941f02dc21649f793ee283a5f6c30517d93ece17c8b8c8f271e4c5f34fb183322b2a6dfc529216127165178a7125362712683cde11695328e6df8d0701e2328a540cca1150234127d6c99b0dbe25ea52ac345068e29523b3c47d0c2201943b38fa89f5714649e84d539fc6354a7d0c33114693e7e33d89be9f371c5c11c4eef86623bba7ccc46b1ffd3e1e1988a469eff20dc3574a63860e1844032847d14c53dde07a8cbc9ee732746e083bd1b893dae6f98dcb01ee32ba640c0ef01ea3202676c0f319d934ae1988a5099e70cfc50f47b78f6e33cc0798d548f6f03b40728d2a8f3b1e743db4f2182aa145c8264ea18c6a111c7904bfd84c23a824d7c43b135d248e22f847517b122c649188b088b32ff46018c0f08b2305209ec13f027a26ca5fdc13105451b6e7f986db1d592fce5f98bfa92470cc44914b6f82ca4aa21bbc37506ee2dba051c01301453b9e0818057038e4bd2329c90721a9193e35b8ee68b53193c2d486529ed304448a340df870e037a7a7c3b5095d3b9e2fc8ee69e4b25dc19889569b1f363c5274f138d323c92027c04f1e251f0e2a887c29e7f148c2958f1a8ecb153c3b24f3d8a9e423a799c55121a13cbe0af81d491534e245a2482d88fa20b2105c5ed008a0a1c1054189896e22a20c0c1890302142276ecedd149d3cb62c693aa9e4f41040ea41cb812e072c0704ec79d9a0bba056cec7143d02a601e80450855000e054800301591d7e06c875f00aa036278ccf1923a93c96797920893530ed425448b588ea2dca434c3b50731205e07180d6900b18c440b479f87ae3c72202c057116907ce20281f28c2711d4434443b887626a21c0c5f50c2620143d341b983721e7c8f440ab805602ac1c04f098bca4252781c3b5094d3b9e2238ee69df7133c793433594860cd45204ef994863bbe520833914a53b76521827912ad3b469118a529cbf190c72f4bfba3b62fec2378c0a96cb2d945bb4ec792ae)) (q (ReplayFast.packedGroup 6 0x24545df80a5043a1cb436e86eb0dce1b8c2e38bc907f614542e490e517222e2a14fc4b707ea49a2102c29f040a002c1988b43167e115609f90c8889316ec2e0868912490a7e198800b03a602f415180230afe367c39681a50e8213dc25e829f0806054c2b68fe702be110422a8fd520ca19cc199911b0dee2c62220c72d034a15fc3a084bd07ea042c6cf856d0b2a203c767802302be002c4e5933d0cde1b7481884c306f23bd409b842b01a600cc0c8429f87ea15fc2c7845708f62f14227891512de1994069803f202502f615181a503a6002c0718331053e1cb42c684410b8e0fbc05e856d0b2e20443f3880d0fd611242538b3d0e92144c8f084e71692030436e8fd521ca2c62253c58d0882074c07182a300160cc414f872d0afa008c29284310b1e129c0d285c707de02f42b6859710221f9c40787c517822f342898749014a139c2078bdd1a121b743788bf321fa1c241de8f3888930a8c0d281d30016038c198829f0e5a163422085c707de02f42b6859710221f9c40687eb0e921ea459e8b490a2647840608fd5163243944a48ae48883002c1988b43017a074c00580e306620a7c2b68597101e3b3c3a483a39f162d2205ec2a303a6002c0718331053e1cb42b68597101a1fac0d2858d0b1e12b41d185c707de02f448e8915124e2dc493640bd85460694396858d0b8e15f42b68597101e02f4011815f0016163c198868d1bc237c43ac91d910160de409b80430282060c84f8ce3167e0fe43f88417004a13e43db805903110e8e2c781d301c612b40058331053e0a8c011815f0b1a1a346f08c770eb214bc1d186fd069e1e521d1c00b06623f9c151802302be15b41d180c11632419437b833311050e8e1988ff683a70a8c0d28023001615b419881d307462d3443988711322061c42385130e92264c4cd846d0de2164c40887e708823f544c290e50dba139a220c56d00160cc40118b4d132206944388847132611b43a4899b0e5a16342e3857d0a4a12dc0af84490882142427386dd0dd633dc1798c5889cf15f41988dbe8747002c19888e3054602f4005802306621e040c341d38546002c011833109ce0a8c011800b0ada0cc41d181d3123a2454438892723a24d9c5b886751019074e0c3857d0546008c25b800b0b1e1d648ec880b10c6010c0a08a8d03a5218e0c38023087a02f415181a51016050443781d28a6b1dec46b421d8a4a135c5ab813706f241f20c3c02310ea0a8c10e8b4d030d0876005833112f63eb47b04187830e24ec011418780160cc410e899b12f60a7c0c3421d8016008c198936726d22754060833310c62d2410e85351ae22e2a43ac00b00460cc415184e710e9231637e883f0dba3b6244fc749168d21d6005833112ee0a8c011800b26ce030443a48838746378488d487586621d247fb486f82be075c441486d8a16163c9ea867b08ce030488d8333113d1e064bb81a502be075c7ba92a70f01218e005899c8f53002c6f244e7969a25da19dc00b1acd0a8e198800b1f290a7e7728fa2843b0cc46b88b8e840b0cc40058b3c83a7002c735419595da09d20c3c13f0ff1002e3a882930046057c0ec8f970016074c060818704ee0a0c0ca8061040a1ddc409856d0e9a16544ed8c04840b03f423f847b1611065601181d902be062c9378187050608140ca8ae31f0a0c2a0c3c8750045002e149802324de139c14f833b03b2057c8ab8f49001637e40c388c48017008c0ec815f032a1d34937915705463e5c0c9818b0a4a05340058041043a08e42c085dd2251087610e85ad0b721bb42c044e78e9a065401181d902be242c7cb807d051a4304948829303a63b6c020930888731a54724433b865e21b214fc32f10dd073e37d9016832b008c14f80f9039e065214fc1d902be0d349379157067614948ad41cf804607647bd8563032e2324937850b027e0cbc41f88d70dba1b7c5d94195804606540ec834d1ef22324937815f039e436407c813f065e20fc36f898c83ab00448e741cf832a07647bd815f069a3d240e99157257e2b5c0088ab0832b07641a69157257e2324937815f12763f0448293c30326062c01d8041051a4b3411e812705521b1456d40238662008c0e78f65032a145c21c41958b1e065401181f11ece27aa0e7cd6100471d442738f6510221dfc28b897102721f9c14f834b034a1cb419280230ada07543a687a90afa2c9c182806321062c3c49b81510dba183403081cf1d86098453b47a99eca20443bf851712e203e498f8b2683ab008c2738f6510221dfc28b897102721f9c14f834b034a1cb419283230ada1d3457d830500c64c7c8418b0f126e054407c86dd0c1a01840e781d50afa45e43d48f0109e213cc290860b06da3bca14fc02309ce145c0ca856d1eca203c40887e70efe04e419789711712260c3a68b87247a0c1484180f9126e1b745c08f470a422e0c5ab837908ea427a011c75100460d340d2872d06460a7419292a109ce05ac14f824d111222ac07c814910c61b7427182090ecf0044645429f869a069439683251ece16343968331048f440c2e3800880470d340ca84e70e9a15b409c832f1eca204412392bf053e0a0c0b588890efe1f9c3b3857d16720c148418b0f126e1b74306806100ca08f4104820712124d840a28023025a3fcc63d82ec9213237c7a389091fe51d9e7b2880f1d9e) (q (ReplayFast.packedGroup 6 0x2df428a90e50dba4cf47c681370a89196e51f889514a10bce0a9889f0cb50a4e5bc8661164901be3a6829305e601bc423c75315791fde3788515162614dc7f64567855a38aa26fd3d314e10bce179829385264aaa26ec4811b9d0c8615b8e2885e701bc3a88abf06420bcc03784dd158211fc03785150de2287c2b692ab06660d248b48ab489bb0c84179806f158211fc03785150de22acc50f856d25560a0c199911b05f22454499432180de2b0a179c75312fa01bc4b581878016255a037c74d00de061c3a98b74830f01bc3a882f3122e0c845be81871fd220344ed8bba864329cc55284dd15510bce4bf806f8ea201bc179875316e50bce48b806f06421d4c5bb8b352536409c4f784df13b22d4c30892f880df1d44190806f1296159c1798a4f1fd22cda179c51509ba3eec40688111ede1f9c52088f302a615b4179852521be020c2868b2c8acf252c3fb406f8ea2245c4c0806f12ca3fa44c5406f8a2a06c448d880d22a2463c32f92792336211c4af895d08ae17042b3866f00dd246e886897480df01bc809491792960c82479c6f125460ccc95543218ea61d441908b790ea22c945b9866195f22dea309caa715422be455243218c264aac1998321164e13860ad8a510cc243ca190c613064228fc59181b125560d6c199828308fe14540a9856d1fba13840a88b2913c23e5c21188f316350c8695583330506056c48b90f31dee2034412832116ed245e44a8a4c8cc33bdc40689db16e9184e3a9847192e625f44bf8af91301072e30981cb180611c4607432185f20c848378dbd0cc21a7442082b70e15245634e8dbc921711fc379927902b2203440887bb0fce1dfc50147858f0a095a0bdcad902f60c7a484c0712581241676f881b004a0c8c1508c8a919301b457544c39a76130a462c4dd1481073e29581ce914f07644f748a39ae22c92423c95912d2211c4b34345868a2902450c60d20650d1e5bb83471579227e51f889595f2294a037c06f25ea3b12441c4f126c921d62ad8ff30c063cb2439c56b19ed21c65668bb713fe147496e938a90db29944e393d31551218e4318a5b14ce48ac51048639d524f4c519485b8a2a20543c1918f123646545494847929e4a6c4a94801868a0d0c51047b7947e1546520834314a509ae2b08551084e09ac21244238e5a237c2be838309ae3b0c21187a9808630023d2c15316e91e56450897c8f03106c4a3477da7762aca39fc9d122962b2233ec0351c1519d62898c0508e62fe200fc01f0026003400d84a68cb7054c528445988ae4d5422c45c188ce11fc4b045958a2a1c3442588150b2a15ac523454583322d847e98980889315b4412859708922862273c02309ce20947b289ce89cf008c2b688110efe273428b813912e24ab456344e5a2f21e948bb44c3a54209c413a824b049a081c2e48ecd1111129e95092bc889311cc50a44418a2e05547c9916e8747093c192410d90b60434224417b884a05ec213433b891a0e9c8388d5283a73fa459c4187a21a2ce20a9c0f90a1615b42ca880f1d9e3e2c07c81d30e9a061c396850b02a6066409f883f11ae1b745af88df15e5054e3a6815285e727d47f489e2854720443bf880f0f12203477b8199027605548278e5b26ed074e07c81d30e9a055c4bf421d8afe196a0e9c21d03a603e4285856d0e9a0a8c09f8157107e1da436e915d0e5a0bcc19d910f162a237c25a8c1108aa302219dcafb11be12d45d0845517390bce4fc910f14390a8e3a680f9043a074c0ab876922ba27cc1618af2853f02d405788a3251108763a680f9027e008c41f86df1581081682e8b2683a703e43a68187865e055c59c415380462b0207dc023139902f657e87311129008e19d802302be002c2c6856d06620a8c0d280bd0a5a03ec0c381530e5a229c2be838d0b8e0fbc0e9820521ea11d4052880d101e139c3c487c50dce1b8c207837909aa04dc7e985451dea087495b848b1e520bcc8ce421d9ede20045a493250649081601182a3034a02f407d8187040a074e3968ef50cf9061e07d8153030e002c011858f21ea11d4052880f043a1b9c3ac4187817a03ec005858f06622cfc88e875882a703ec01182a300160cc445388e30f0103ee00583311686008c05e81d316d2002c2c787590546074c0058331168e061c0a980a508ea2e5c40984d310321de44078ecf0f8a20347b7850b017a0e9c2b6813f2232235c46286dd0a86151458c84110dee192439f8ec30d2a1a642a680fb1f0638820a9c153040b002c7df41d380160cc45a181d3172e203c767800b06620e8a0e9c74902a6061c07182a3001615b41988b41167e37845a384e510d9054e0c380bd0546100c0a981d31d8a15fc6cf850b034a002c19888e30efa2d1c23f844083a70a8c05e81870806054c0e980e30046057c005856d06622d041028b490de221b45a391870dba40c409b933e840b002c1988b410806054c0c380e3054615b41028b190dee21b444f420580160cc47ea874901823fda0e9c00b066211a45a040bd8546074c05e8205053e0cc40058fd9094e144c26144f9869e4a82261c56d0b2e20443f3880f0046149425b81a502be002c2c6833111c6004459f80a5043a1cb436e86eb0dce1b8c2e38b4907f643942e48b911631129e2b6833100163f642cb88110fce203c0118525096e06940af858d122e) (ReplayFast.packedGroup 6 0x14d423c880109bd14d622c834b0c72138437885350a6e03e489d8305155a218c5118a550b5518e65928af9145d13861a586f108b2138429b8305202a289c75c8a5888f318e418285ab1d6e11e45134639936a3aec4dd82f908f113861a586f108b2007c14480811ea6138429a80f91bfa148483c8537060a184c36e91ab1232296a309c57d0e5a0dac2724537a74626c229acfcd263e0be44da44e1803e0a241b78333136616ac50f434b88b2007c144834b1c0a22e455388b713922aa4519931f0a2e0c1407c857d152e2a24290885b1096138483c8a930a6715ac90d44e18afa22e400f82890e5a0d242c184e50dba1cdc38686ef1e5613721a5caa708b2163c00f8533272a0d2c29b84e1117222dc554833314ea145c7f087bd0f821eec767881510824ee48c78fe501f22a4c83c8a888a67116400f89c91552299c299931f22760bdc89c80f9155a15f42908a93276219da22cc01f03c611641448aba88b3007c3a6828903c60dbc199853514a6184c22c8aa514e2418442c8ecf125e45d409b8525178603e222cc01f03c6184c529874d096a0a241b78333125e01f48ba81370a4a03e4528858f0dbe1fe497d845908e64cb454346138a6a154600f828903c64aca23cc4790fed14d600f81e30512051c3a684b5125e01f49838b330a6a108c2928141278e01a49ed85bb10362fd40d98097125114d600f892f026e0a240f18147166601f43a680f9120e05340b881a7025a24a412f812708ae1fe45284533954e299c5198aa91512056c89c851505f2341c7d485330ad621045499135265a2a62286c57b0705137e52a8a2289bb4afc1a6829f09850d3670580b516a1072e0e587948623187411d42d59afe0aec15e82ad1ac90a0e6c082ad1b0d09ae7e3860a83c333141598cb083b30cbc5db406f8ab6155488b8ff2803f1d343a9801f00de137a0c3c9c3065e27fa037c06f030e23aa037c72d03c2007c1a681a5064a0934275806f030e4afc0b58889115603e4526883516ed01be00f8187114e01ba0c3c1e1003e01bc0ec81870a6a0b54005875103b2293c005834d257e05ac2c6826b11120a0c3788e9f10221f9c4068f6f0a2a0c1498f90fd202a1c3c07c86dd096e15f40088a41148a1c9c290838d20ce45e47f9869d06223ac439e42d580de07641a6853504d61bc439681a5064a093427592bf02d62224455911301f109ae0058a52817f15c46d98bb0803f007c05f826b16ea2df40e98ac084d702fc00f806f03d609ac1978b3484d707843a8815310d623bc13582d5094f0cbc55a42d5904a20443f3880d0fd63bdc28a816303323fa446e8b370e862cc41498b2d01064adc76a92f1026e137446b8b2e852715b4286426b904a203448d896a817f007c526875114a6255c50f88c5149d007e0f0806f03d61d4443580bf14a21e941b683490ea2007a05fc06f06da01bc0f081eb06921d4443580bf04d6058c9e592a111123ab426180a1003e03e455e81990a89007e0b193cb2542222475684c30e5a007c2be852518260a4c802935d0dd6129c2a8875484d714541b68153182614942be834902c64f2c396801f25420b5414984570e6e1bac14b84a70eaa16dc1268c8b04de09c4578826b09a231e22a8c3f718f208540368f2b049a191c2688ef30a0637da2a2c5711f1604fc3fd42d582a6304c292857d0692058c9e5872d003e4a8414987370dd60a5c25387550b6e09346458271014231e409b8197109d0a5e8c1900504e90a4e609857d02c64f2c396801f08463b0c1c693910cba1d5205fca4d0ea2293c529806f03d60db40f083490ea2255c28a8fbb10221f9c40686f110d61cb400f80bf0dba1cdc384860d0c22287c3f58ef702c64f2c3a18a451492130c0418ed510ae120474b40bf82c64cf49e5872d003e4a844448ead098602fc74b87d883c30b5414b829300de07845594293852e0a4c591800b147d13865d1800b14cd0a4e14984e08a6f285c00589c8852f1d4c149806f03d60a5c26fcb750016294214bc2930a6e151414b875100de07ac5268b7320ae2d4c475872d22c6137c36e8d7101f215f469644df85fe1bcc0ac813905d50a5e037829303d6002c2a2853705fe1474379875106da0dac52982970aa2219471984df1f761a747d2429780161cb48b18297149e0bfc485454580de0a4c0f5818712f914de037829303d627bc29ac00b13650b5614982d489c307ac03742d580de1d4c87d429385260b5403781d9108d10f628786df027e1e2a16ac2930ea62c8c037843d033207641498753068e056c0db87910f7e1f9c3a8836d06d625f42708b730a6a1bcc17c82d5052e0adc159831f0a6e098470345378e1618346e5453596ee18e459a44e189c23072238cd7101f110f6149836885e714dc5d3429380de1d440ec8293157e01bc0ec829312d611fc5608a1f15662b0c28a882502a615b441d880f102215f42928ab50fce439436e933d1f1a0e0c9af8ab885271d4403781d910d60dac3a982f308e20a4c21e8b250c2619842b68b7d1eb62eea21ec65b0ada276c4068ef7087a2c9c5948845162d10f63e890ab16750a4e29292a10526196c0cc856d13b6203440788111dee1fac3c487e70a8a2c9c59485150de21d0c58f843d0a6a2c7221ec5150e5a14942be84b7267a10f43a086dd10361644384806d11422c6a2a2c57d0fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b9c950872d0dba4b5c3eb824f028e0c8c40d8047026e2bcc28a90830e121bc44ef41478efe1f9c2be829b004a011c09b89d321062bca039c233042e08f42c1857d25421cb418f832505360b8c2b080730e7a45dc29085da80e71cdc96b87d7067601ca085c57d25421cb403a80810232044433e881b09c60c8c192873701f6440c214936a80d31d441a4801f0b1e042c0a38069043e0ba478388fd02921d340b689a303d64b82034c147021601a40b6c36d1ecd01a61a4801f0b1e07ac43588e700d205220a3c10b06921cb400f835d0b1e0dbc8bd81eb064a1634123410b82160db4937816d003e1d344aa8a3d147228ec0a3847f01f21fe42b486df026e4cec9a08a36821749bc1a4836f10d6042c115821f1e0e437a085c1630e5a239c47281370dba1ce441f80f9096e149460990d9021505b63a8802302a60d2400f858f02da07ac1b7886b00d223f410f8f0680d307ac03488e50e6e1cb42be84e50dd6160c95081eb097e239c447888509a2382c33e803b01ae061c0b98da11bba375c682840b070905ce47384d1096e05cc1da81b30472188c31682bb1b4a36a412a8cfc8367089c10b90a311b62f3a0c3d231185505ce79184af03964eba0b6c153096e008c0b1852518261cb42be8063028e21ac1b6810b82c60d2495f801f1192456c085414782c615f4031801f04a21cb43a6834927964afc609852506de22244358147030601b4460881b004a0e8c2e4414786920dbc95f8a77046618ac311821510360e8c01240638a4a018a085c81b05e2009419284ff049e094a07dc31b2206042a05fcf65089101ce346864680d3239426588e680c7050c9a1401f8ea21d343a9806316ea01cc00f828900d238140e9875300c60cbc05f8187159a244475f40bf80d201cc05f8349003e0a240d98146817f01cc07c81d30ea6018c09f8f8b0dbe1ffc767876b1086420c4f74073803e01a40e9875300c612d416180bf01f201cc0ec40bf82e6007a039cb5d0de20cbc05f8bb480d3074c3a9806301f6076407d806903a61d4c031818700e60bfc0e9875300c6007c1978db910e103ee3a9806316ea018c3a980fb157a01a4031875301f6074c59182f9068e244c4f7406983a61d4c031806903ba05b40ec41dd803e14942a8815f23e105b6031875303a601a42388073865e2e12034c75300c62dd40ee801f096a078c144857d0a4a108c034873702da0a5c0398141278e0d1403e930727b907760e980f91146074c07c8063003e1d4c14484b5125e01f4483817127b608242dc86ed267a35c45cf88311735074e031836883674a84086820481f71bfc00f406383ba008c03180fb03661d341978ace8367077407d8063053e1d340e940fb80c6077407d8023094d03ee14f8063036607747f488fe80c707740a9874d0366008c00f828900c603ec4e788cd119e3d94408877f27762b1c1a48147040b160c39682050e6e130c26e81030222017c2818f2a840b160c396857d09c103ee03181dd02a61d340d9801f051203ec1a481472542160c396857d021a27cc28b81390e46028426f40fb80c607743a681b3053e27cc28b820480c707740a981b30afa15b400f828906960d240a385832542043414980fb0272018c95681510dba22247568ec2852707749bc834b104a20443f38515053e06cc0a9834d13e24de441288110fce0a4c4f3434d803e0a240a3810d0b060d24378872d0a42184c36e87370e12183426e821525ed0d2e0ee882510221dfc14f81b300460d2c3be89cc86972be49bc89e0836707740a9801f004606cc14481e306de14941a541b3803e1d3425a81e303ba054c2928069051215f416184230e6e1b8c0b6829700e6050474d834500fa4c1c9ed85bb03650d160d4824b12510a7e14f834503ba1d341a6832f17790d36197802314024de4568429f83ba054c00f83450e9a11642c1835b021a0a241b5834d25421cb42be8479053e137e26f84e189ca3b0c27a88891d59137e39b84c2853f4a8408180b50222382c9b5829f09e2017a23cc1dd068a054c00f874d08b2160c1ad810d06d61cb414485210c261cdc26e854909851166011845916fa4de44fa434d8e5a15f405c866f267a425c1a686dd0dc620e426184e716fa15b49bc8b1114361644509435b83ba1d341a28023003e0a241b7814706660d6c22ccadf259e1cfa1adcfdd13e90d160ee81530046007c14481e30a4a0dbc1a2834a80e7149400f807326d50d2e8ba835a868b007c3a684b50512078c1b781dd02a614942be872d08461cdc14b816d26d605041a292e504e2092c18b893503650d1609b8023014202bc1a28723234e145433a434591a2234c0d9416d803e0a240f1836f01724cb413887f302da47c20eec74d14a2007c14481dd1c0a0d2c22c8479138a11e428a834b0de2007c14481dd1c0a11641a284df060a4054535929b144d137e4d889b71d764be21a2c4790696007c14481dd1c0a116426f931f01f237f41a2889320f214cc5144345868a16aa26fc515003e0a2470289b1136e4434406918f137a02e42bf866f04e232dc9de4479949e0d2c378845908f226cc1829015148911e639681dd0692007c144814706961bc422c89b3060a4c7c07c85210c261b7439b834d107216520eec34b08b2007c23c8a6510da271c75c8a7303ba28c223cc01f1b720d2c22c863909c2) (ReplayFast.packedGroup 6 0x18c00446399116002214bc2970011005e00b8008896712cc004462b96160022311d12d001102f605e8008894f129c0044613911a00220cac195001117c63c080088bdf300400445db9fea002223cc4790011172639880088b7b37a400445bb8ece00222d5cd230011112622480088b2b4c84004437386e600222c8c94d00110b6616c80088a8315040044551a18a00222a7d285001115267ed80088a8f4e5c004436786ce00221adc35b001114de8958008803b007400442c38586002229ac65d0011099e1338008840f081c004425f84be0022132c265001109a61348008817702ec004426184c2002212cc2590011097612e800884b7096c004424d849a0022059c0b3001114ce32c800885170a2c0044287850e002228bc669001109d613a800889cf19b4004420984120022270c663001109b61368008850b0a1400440af815e002205ac0b50011092e125800889bf237c00444dd8cde002205cc0b90011133e98a8b628987188425fc4230e3d12d62bc873c85e3133c78c406f869a0bc2008c01100dd005e00880168967004448244af802221d205ec011017912a6008886e894f0044976421d80220872069c01101a511e600886da88e30044763446980223cb222cc0111e4d11260088d1c887700445e740b7802202da21cc01117fd108e0088f7c829f00440a743a3802219521c2c01122e10dde00890c686df00446c6436d802241021b5c01109650da60088d4286cf0044978435d80224ad21adc01125110d360088ecc8697004484243498022206a0e8c01103a10d1e0088622867700447f9432380223d5a177c01110a10b8e0088ee085870044756429f8022172214ac011141d0a4e0a2814900862d5a147c4e30b0204b41398144851b0aec15f8e1484e709cc271428995a60cc4514427382fa2392138c0f51f2109be297871e80331a7c00c426390ba3aba12ac18b21a6058c913425384aa094c131845f08d2303a131c9af04ab26ac12a846708d6269a12ac9ab134a11fc6054253982a10ec23a8c0c839f00440e78f5684a31bf41a9424f8cce0022123c2450662226a122c01f11c5086e36181b2840b4b9400441eb84de00220f3d33d0011078e2a7916483bb00440ff854683b33c7c97986d90e79007e00f800883a70ee466d41cb84e200220d9c2730011061e55a8b3b067e2caa0b9c72d0dce47645f0873c801328d41988ae50e9a00220b6c2f72299002651a816d001243c47064009946a0cc40048ae482db008c0f341538de20c149e7407384ee01cc05f414797a20cc4547410d8afa1bac43c83910bdd042e5d6833114e5018e2be931a802f07fc57b400b802e002c12882170106187c11c400b82a6002c0318017096e14940b19345182605b40b981470aae1c042dd85b90b5a042c16d810d245905ce0b1888882db054c0b183491111054e00b87010b72058c9a092f32645051e00b87010a4a1b9c5d5410d89fa1aec363860a8217086c494401780c61c042dc8163042e2224177801706ce4d2c7e5401780c6051c0b1810b0b721c0410b82ef002e0a1c5b392f306e61d62085c0630b72058c4448701042e0bbc00b8147050e0d3c979880b0eb1009619880232749005e0318147050e1c040b1821705de22240868525096e2e442de85bb0b72002c77486030762042c12c826504563edc5e383f3002e05049798025062a021c04f85a307f2267c000815324420cc405641539a7e34f41228d548217002c2d68525096e058c5c8810d028e018c143810b0e023ba41d88589222e085c17788890b7215f411c815302da4bcc747835682db1c040b1821705de22242de85bb18260c4c976827282a712a45f98efc828f018c08682951f420a3a086c063050a0a34148821700fa22fc12882390c3a1d62085c57d0e6e19bc1cc8382816302c41fc842880c7058c29284b700c6094410b810b222e08d2085c2170b1208d430e86190eb2002600481e680c71c042dc81630a4a15f425b806302163b0c26b873d25e6155430482ee82171c040b19323042e042c373801f245a1864380816305e2042c373801f245a16342f885bd0b76002c165921706ae0c24609823b00fa01b4012887f010e31041208c42821712dc29281630e0214241d88609222e16f42dd85b90afa0bbc11d807d021604340a092f325da1cb4218410d82c612dc29287010a120ec49a285bd0b76002c2be84d526d6105c97681332321042e2928163096e182438082ef1112018c2dc85b704e20c4c00e825681f703ec7228e4d0d2e393a07dc0fb0d421a6c72940fb8872391a05fce8d0d3e1a9474940738d3a1a9c748406980d2039c0778d1e80d3351c07a8cee80c719bc333801f0e02002c0b185250afa12dc03482630e6e0e0c031932a80d31cdc3378667003e1c040b185250afa12dc26b83830f52018e9a28bab2459002e2be816300c50026005801f001228d4555919915e9002e00f800b146900260348349051a0dbc0f1874d0e5a1d4400f8009205201cc2be88fd214a136429086dd146a15b457988bd13ba277c99d89d680e701a41a4828d06de078c3a6815301f2294498f89b2808f0464083837722e100260348349051a0dbc0f1874d25421cb43a8801f06ba4b9c004857d021a042c03980fb25ae011c83c8811017e28d207dc58101f61392023c77f0fce08f430685830afa)) (q (ReplayFast.packedGroup 6 0x39ca3ecc87d1cd11f5e291871e87670ecc2d447c1827e251209ec13d14951efe59f901316811ef636586548f6300547d78b6e8a7314e4350869b1c3114e670886951c250bce857853905e51ea628a90ed06063d523d2ce9b09ad1e864dc80231415111625b8bee833f2d140118a428337067c0cd8fb0833f067c512429382860a4a1e8c07d228d0ece786800280b301641e884450765063e0c7816317f51e567a082568f23295c5348ea914491e3e095919e86ab057c1aa4289945a11cc144478b8a822a0c18289b88b6f16dc54182f914ad1e1e01585d308163c3a3c0cfd511d11df654e833117c91dde4a28a5e8b8317046c182c51c01170615a82b31ad515ce22f857285ef170419882f68ee301cc32a476796c61d5604d8ef08ea71bac371800b053d0c8615f83208ea33b0c0ec474d83f607fc0f545e38a461fc42f1935d03650e8e39e83a30eb11c9639b82748ae715cc05287870e4a04dc3f28c948e87002c3764327864e217239fc923028d184e7128e811cfa352c73b8c510f62184a07fc47501fe1ddc40990f48cf31bc433c47318e6230dc1628c608e630ad41598c348b3b190431a81ea89f701345b144498b3a13ec22484b70bda12ec39844fb889212dc85b81fb0ab212f427684fb09ba10a448484a689f7167422484bd184a13ea37fcb65107e23d227dc449003e12dc85b8493092e0f6427d8ed503e21bba37cc1e9226607b22cec4b7089242dc2ad84de88c31afc8dc4449803e112411780370df216740fd84bb096e12f427684610bd61bb43a480832596020439b874b16c6072c0f8824b188a27ac76e446188c21bfa224c4ed09ee0fa42f084bb096e1124398c7170dd91bfe37f8c3d057a31ca37fc2bf059230e2224c55b0a961cf427681fb09761122193c55d0ab612ec25e8325064e0d3c15346f989ee13b437c459d89ee13b42ce86f9845a08ac1f4459d803e445427b84ed0df20fa42f08629096e12ec376859c8df3445425d84b709ee13b411783e302260824041859d0dda1d2432a874b03e2317462286a318b503e607c8a0906622702377cc4d057a30c236dc47308fe257a36cc4e3025a1602361cf9f13911a9e16f87028cfb113c22883ad0d761a2233bc48324f63bf43d041d1a2ae034c0e84499877e126473845c18cee17042358a94886f3aac21b836c8cef17044b1467584a6315a10dc21b04d919be1af8e3e8cdb15ac998466b9faa301c7b346699546202c54d40cd8b5e033225fc247097d02b607180ac8ccf18f45214665a37a07aa2dbc3030b6d09c634f8270821b19ac0864663803e4842330c2470675176e08193c083fb07f42ed45c98a66172231fc2010da60a7a23cc4e708f116ee95085ba86eb13dc1ba46399da219522d5c0bb0c7111360008f77190d0e162718581029204b48be40e9889a114c0e38ad880d301a468a8d4101d238d20e6c04d03b903be1c280ef19d603d469840ef81de4b22075c8b31b8634dc0758ca681db03b400085ab039a323231ec33119e6294a31cc20704e9110e64780ef197903b607684428c571864846442d89ba10b2309c633011609222edc08d00ae2d8a2dec349064d16ae2d588f7000116de19882f514c916ae47b8c808a8f2e4c0118a568a830cc41818301138d0abe61f8c4f055e312a158c5410a8e38e471782b11af1151e2a38549056235ec34a8d768a9338dc34a8e3a8a8f38c434a8e2c8a83150434c86a31b32398c1588e7e8a834b142a082b11b2e1a746ce45419cc21a747324517a41e3152254c18303e112661de8459877233320a5c52f0295073607780e9190903b607681cc888733c407b8cec88731dc474c43b18b16110a1c2cdc31a12039c69b43118622265c23b8b72862311d4239899885ef0bdc5ec846b132d0bde23f846713290a561988a66852705045b1428b866227220e6c8f719e2039468b41a394de2ea2084c9f713720bdc52b40fb9caa392c3508e50817f24a4192834f23bd011e4638207008d02c635791b30b31011e023857f017e3bac3ac84970afe07ec2c684dd017218e405887650ab20fdc1b681cf09bd02fe05f804703f616342bf80fb0eb2137405c842b085a3cf42ac83f707f20db439e871906460a143048311070a04640848b6e83130db40e640fb89ba18aa05fc04703f63c6c24c87590dce3cfc7c780bf0036068c2548292817f011c78d84990eb203ec05f40b7876202da07dcf3f0dce15ec00a8cdf22ed02fe0fd8f1b008e12dc2f6858d16c6068414280cd031101ce07d80730d4602fa0c4c4990eb21b9c0f380b909ba095c0e540cd8b6e0fdc1a540b788460622023c5db03f602dc24e828b019a145c0588459017204842de8541008e02041178f1b052a34ca213ca57150a26e49e98a68852b1d1c0e58c490ec1033601e803702410326305829e816f15fc06480cd093a07ec33280b716c6011414a40b783f61994148849d016e1b2c30c85e1045e0324066800f017216ac0e38426816f0a4406480cd03f6184c2ac820706da2d8c05b86190c06181430084690a8e455c21c823a8a8f150433286130abe071c2a38f1b09921cf205bc49d016e034434844278966152205bc0c9019a18fc31e858d0f1e07ec5b180b7008a109a32ec6f90df6196e19d82c30e791966297826f1ebe42a232ac01f1b1d0d163788515271d00261a2800880c7) (ReplayFast.packedGroup 6 0x15ee0a0857b0526129c78a46ff8442182a33ec01f1681112625b84491e3519de3a484448c27184c6d582c91aad184e16382c51ac501fe03f81f08bb70f9c0f845d9810607c22a3cd2b0ba90e9686e81f082ef007c0bb42ff803e0e942a382ff0f41175600f8b488b37007c56a8b2a896b007c79243538dba12d210ec01f06a63e220f8d37d003e2cf20cfc01f03e105ce396880b23b2010c373857d0dfa160c3eb81730c3a087201bc01f033d00ce019803704e9151631f82e2870b007c08185db11750d6661982c5187d0d4600f873f08ea3faa19bc01f16310a9e0b1815d054d0c663a4912e85ef05843ad42df803e22a212ac01f1485094600f8350840339c473b840b0ead06ee2ec82c92191042e03987bc817f1884211826e809f06147e1817d0c1100961fa91d7100224aa010c02109c6013c26e8733004a02fc01081b3016602e400f857f1f3a3bbc0e7885d1e0a166c42981a127ad013e01082d5009e13740f582870e66009405f81b30172007c2bf86d30caa21748508f050f0204cc0f487410a2e1a3420f81bb01873bbc906404f89ba07ac14386550e66009405f802104ee06cc05d80b90142007c2bf82d504021b4c1b5885d21423c143c0813304a209544a085890e96168c34680cd0ea6013c08585d50656030c51142518eb207bc7c041cf839e35a415a8dfe839f0b1489e41878b5a16e43a1410b809e0cc419b832b1445030e4c38a6d08d6030c7cc8774804b02fc00f802506ad013e0cd8977009e1e4c085895b150629a44198a8482170cbc2a2810a809f2b2c1978a24804b091c0c380bf004213740d980bb016602e400f857f0b1a0db4128874b004a195447381c303e214bc45d82d509c6428442e82df0e66033416e804f0e82107c31c81cf10be0bdc06b8d9484a3007c26e81b3017200840c38251017e1d6418c87b1048e129c1ac82d51e0a0e121acc52921b5094626e81eb036602cc05d824706da061c05f8021003e1d642d081db03861634123838505aa094442e91170bba033431f42518eb2168c0ed8655038615fc1c282d50e6621743a091f513d61e2c31c8e791cfe1a8474041c7803e094205fc02111ce13740d980bf034e1cb400f8325048e02ec00a85bd05360d640e3857f004213740d980bf034e1cb425e80b9003e484c2b284171ee2107c3a081e70dba3a3c30987490caa1a3417b80d70dfe3652309c01f04a207aa0e3c72d017e069c192824709ba06cc05d80150b7a0a6c0f386d30afe12f43a08309004202e400f88e703e207a441c81c70e9e1d2c2d184171b1e1a3441692390dda17743f88612817f079c01084dd036602e400f80b7017e079c05b84dd0366091c25380210172007c33b8c790a5207bc473467783ce02dc3969359098f007c1ac40d7858a0af470440bf83d2239a05bc72d034a02fa010c4dd0366008406b8247094e02ec0a686e7016e137a06bc4dd03d60a1c26e80d70366008426385e3803e1d62263c247017633840a680b303b61fda086c9450ae2131a05bc72b0aaa05346708525021a058405b833a81af13740d98021048e035c05d8145029a007c05c81ef01661fda18fc333063e219a0c3c4dd050e07aa06bc02101ae079c61284dd036602ec01080d703ce0514396857f030e168c21287c307ee24a477a93c70ea605320c3c4dd036600848cf84dd036615fc0108187082a02ec06b81450e5a16242e38247069201b426e81b30176008406b81450e5a15fc123836b0685035e00f874f09ba363c01081b30afe035c34681d90bc60cc45b88e02875b140c02f41879dfa4d3c9bf40d781721d3c26e80b309060fd47fd924f0f66035c61284de81af1ccc448402189ba06cc05d80b3017207ac00a8021097a04ac0c38589019a19dc24183f512820eb406b867c875b0c640ed874f0e52120c2d0881b16420eb414f88970291206e43b86890c0212ba33bc12b030e007c09689290e9e27ac2f1c68d0c72380a2eac33110d625dc5b8922108d63552185c69719a1061e26e81eb003e061c128c2870eb1061e0958021097a100c26e81b3017202cc00a812d1252061c2c680cd0252007c3708251095207c40c28621112208e4304832284a304b4370812b004212f42c680cd125204a400a84dd036602cc05c81eb003e15fc5b791571f5e09441a983f50c42206c10b822506963af42f18148830f007c0f780d706ae0c2c0c38db51b46379c69a86310116175218cd0090e9e19da0e4c09703920c643c2453f876a14fa438c5dd0c7d21be18089f090db37ec1598e2a90d70cc45d2486599aa38f40788d2490c71494802836a8b37166c06e81ab0e81216e6688ccb0816321a42cc4771169215e859893c90a30db493344fb8066023427d47f38d9e1bb23cac6d30fe510e601484388137026c3ca404783da011c0f8484f83da239a2d8c5b90b62211e19d84de907713cc8714839a4d207a240dc471006a08e23bec1330ac90d0e2948192866b25143be877714562a6c7528a7c8347068c433405980b214220d1c3350662008c2a38beb0686068a0e9c1d319b23a0c1de8e8683a7074c66b83bf1d09074e1dd81d2902731ac63e8c690d2a31b2400c6e30dd60a7a3fdd2d91eb11fe685b90091e351436442850d11f11fde149852511911fce00e82568fe31f9473f86971ce91f9635086951cf1101e3ab84071272))) (q (q (ReplayFast.packedGroup 6 0x343a041c8a90b8d01c60fd90b7052620bc02285ed23623c7429080691da6140403880830e7a099c08e80951be9020e5028ed91da642c444181fb0abe158c395872d0e520cec1a3835501861fd404191370946178a041c4b51946096410f826b013d01c685b8f1d0a4201a48588ed303f60a4c02285ed236227644178265222a02bc8c6809310c63b0c395872906aa030c1a38f8904764c4c45c8d3480d301a403880831e39028e06b80a3057635aa038c069007201c4041903881df12dc280886302ba1d9c0d940a381ae3622038c06907be01c429a84e7049e0a649d984d70a4a0f640c186751dfa178a038c069010601a4829857d09ae1d442c04069807201a4038875d0bd202760a484e280e315f425b824701de01a41ef803906b612d40ca8287044a028c1da83d907ba0f3c1c6807104a6051c3968ec3069210c441786e30dce15940d9809d002e2d8c0dc83e70ca906e616a829b026220b42848e771cea347c7048e1d0c021f940dc414781de00e4034835b032a0a1c2be80a307b2094c03883dd028e06cc21888ed0e6645da0a3c57d04a612dc12383990db22d8c3c281a1018607a41ab81471bc51b662be8253096e17be3998754873315f425b8ff11f1a22143c240a381de01a401c839920724e0c05185af1d8623721adc24700d200e4040828500d640e42f786d906b5051e0f485a5028d03be9d9803909ce46c414c80690e6e148407743518b020a3c58640efa2f21602034c3df007207ec2f68449216e3c748f391b10a420f3c0778535049e0d4403482530cea20b41b38c89069a1cdc48046758dce12fa129c5890aa615542ab858b246619d2034c24f00d216242c5825318e116162c2936080d312d4133911500d2093c32a84a91cea38d439a87370d3a4d8473c90ef24d512a625a83e788ee235a1a8c0811e3903be78e8081045603bc78e80390bda46c485b83e706a21ccc919852108610d4678e83e7216e12d411580ef079e148401c85ed2362479c470914723162bc4049844f0e6610c462b8c4706a10f9e11580ef1e3a0f3c01c85ed2362479c85b81fb07be1cf49b0855506760f9c47084a90df6180436585e2895314842c28c8887cf12a4476917c81df3c740408f1d079e00e42f691b123ce42dc22481fb07be0f9c03886db0e661b9c4168547096a072c3b8874f033e150418280ef0f421f8a3b8c6e70a4222a43aa834d268a200432087708db712d40e58ee300d2073446a86550396025c36587e323fe068493543e78a4207ec39e93610aaa1cac19d8145025212fc9a28b5b105a180477187bc81e7327445780f31a010efe2ac844908490eee35e865485df0f9c0f882ef0776202466043bb87720efc65f42ef87ce0eec0f841bf837e0bba25dc74f09750eee7228cc30776390a30dc1b50bc6186c19d42ef8382070c17745b99abe0ad46e944bb8e9623bc32a434b83f607fc01043118b7212ec1a54147896a0c4442c8331028e1b6c46d48f588d611dc47a83311129237e1f388de91ff018408e48fda03e072a244c48903e123de0f284b480df22ac037414b825a052c38f8f5f2651052e291814a8a5b14b40f844b3a54212ca47ac47708d62a2a479c5fd0bf2114a144c3631bb105de32a8177051123be308854683a7074c2ed48a191421d0a167c2cf03e115a62b4904a90d739bc15b8e56901339041de8e448dab0d1c36a83da8cfb2924198867c8f471e8c30f833a8f471684672833a8c7318e419888bc87d30fa40f845cb90d60cc454a4495892a07c20fac62f0b9607d43d188090c9923ae77d91f28703172c1c048e9824603bc25a411d823a0f4c25a47998bea1e62471c4a303e1133e5b784ce91c33bf43fc4321864238f246fc3bd03e1237612b81b2911b3ee481e43a7874e07c21a9c7090c920d4a445c60d0c22247c0f843a38afa002c1d1487fa5be07c2293c52703e10c46188888b10fe11fc4464369849a092c1b44499893239d246dca9106622232203c2bf055a0af474a8e631e3e3662100c4070401235e7c3877491ab1cb472f48d3850e1b2a00fc01f2405030e00f80c28347007c0d1431f803e0c7a023c01f008d1efe00f87be8513007c14448bb803e22ea3c8c01f0f21066e00f819a86ab007c1aa4517803e145a427c01f109d1e2e00f878a8b6f007c2db47a1803e1e8219ac01f0669234600f922e919f007c4f546f9803e1be21d1c01f074519ae00f866a8953007c2544427803e109a466c01f14590c4600f83108213007c08448b1803e22c20a3c01f028d199e00f8666918f007c53048c5803e2b7243dc01f10f5230600f8fb2917f007c506482d803e20b245ec01f16e122e600f9220916f007c77c48b5803e2d9a433c01f10cd22ce00f920a8f57007c3d54745803e1d120dac01f036922ae00f88d49153007c91648a7803e40fa451c01f1d95228600f921e83df007c0f7489f803e23820f6c01f03d907a600f81e89137007c5cc4897803e2f5244ac01f1799224e00f8b8c911b007c5e9488b803e2f4243fc01f132521f600f8a7a90f3007c5034875803e2e3a435c01f17b1217e00f8a109073007c534481b803e2dfa3f8c01f13f91f5e00f8a7e8f87007c52b47b3803e29e23d8c01f13711e4e00f8a8486af007c1ab4775803e2cfa3adc01f16891d6600f89e48eaf007c55b4743803e2d2a39fc01f175d) (ReplayFast.packedGroup 6 0x14dc0e581d90412228c061833b09fe10cc3aa80c1011e0a4a049c57d048e06c441c87931066443442280c1101a15ac93c87b3116a115c2bd81d917d2023e03683ac80e3024c6e4401980e242dc78e8521008a17b48d8844903f601a404a808f0c1a1e7c1e680990dc61b9c313861f04460b0c14f86611152015412f80190a1203740808f410bc6467447082e903820d5a080c06903f6011478e808f0132189c111861f216e1b8c16185ed053e1b9c330805504be46c403880950c1a1e7c1e680190a421124454850901ba3a744178ed7020204bc0b382a51156075429084311dd6051c0618e6c82cf0ba4498412fa16e3c7429083cd089222a4284879f008a07ec2f186a711c204d45b187ab2505037606e89291e6e0c9206ec5610692069c3238ac525060ddc3464019889222a42f686611d3a097c0fd829f0dba01140a8836d069a20b400c9359066647741718547032e15843858647108219cc77b8f6f036e3fbc4624019889222a474e804503f60d34416836d0a0e18b485b8f1d0a42037476b810100321d7c081854711c205dc6ec401984a2219c7198e6d1cce351400c8e1a81bb01140fd836d025e06aa02ad0b701321b9c78e808f0c4e17b40fd861f1152198437182c30f3e025402291b1089201a40e580ed0eaa005c3c280dd00aa04bc5b140dda16e02643738f1d011e189c2f681fb0c3e22a402291b10cc21b8c04a82c30396005c14f864504c61124034879f01da088c1e685210a12178c8ce88e10f560ba204cc08f0f3e025403880450bda46c478e90b703f6080c03493612116189c30f8223067622a439e8535222a098416180ed01ba053c36b809921de171a04cc82d1052038404c865481c332cc70e8e231cf20cb468f40998a6a02642008561125220a425480d106ae219c719869f1cd90376022908b1e3a189c2f690b7115246c40388521089216141ed40d78d4a1a5c71d408f83f617b485b804523623c7429080d7012a01c4224806901ba1cdc399823b011e33941f5883b1212200427e81671d3a305c0708ee30f7a13f42828ed706923d040d088b307d9038629083eb09fa3a7460b89091ec6085c76b8b55034210c40f680e105b1085e365807310de22fa0b3c1cb0c82042a047c069012a037411d87330e6e42dc0fd85ed008a46c478e852101ae01c422483cb04a6023c135882d042e085440081670a12403c2a988a90c8e128c12f8405096a48cc1e941678a020d340b3816b1d3a1be404f408f8e6e181435c88011152190476b8c890396023c097805b16c509ae39987370532148432a874f0946067c627826a84a708ec29080d70c0e094c4004299a58a152434c86a31cfd09ae25a819f08622a02129c23b09fe1ccc39b82530e9e168c5aa83410ca9094e29085e30e5e128c0cf8431023a10140e540dd83f617b485b804523623c7429080d7012a01c403480dd1076094c39e833b0c0e08ea129c1fb049e44541b385e30942168c25a882d150103760348045216e3c742f691b100e203740fd852101ae093c45482530a4207ec672917908f103b60768121824212d2129d0b71e3a0f2c64480450bda46c429080710b0903760fd85210e7a155419d83a90b0a322206bc6e70cba1c7a04ad0b71e3a148402285ed236207ec13380950e921b9c3a5865d0c361c7a04ac26700e242dc78e8521008a17b48d8844903f601a4116828701ae20bc39e8ec30676178c5aa80950ca9035e1428287045a087c12c826504ce07ec9b084b50bc64a5c5aa8655028e035c47a8cdd0a0a20b4846834d02d6200406e92e881af178c5aa929711521ccc25a85210caa23d40a380d719ba20b49a288011e96191c2b082e30b0e0c9466382dc83cb168c6ef40d78a8e2d5494b87330dc6148404a88010c8e15841ff80d70552214c0ea8e811cfe389c70f8d4d0c1e201206bcb550a420ed409a8c170b46035c0eac547060a1e2c2a0832f0fe1051e31c865481af376c2dc88211bbd025694b83a919ca42342d1882d08ba1f6477788bd1bbd01c685b8f1d0a4201a40388147012a0a1411683f307d6168c45d409580d2011422490b71e3a17b48d88071012a4d8429081fb0322232c280815d16c617bc06b81ca838306fc0e09282837329040cac32b04a9051e03480710315035e3998862813f072c0ee811c812b1cdc9b04071a16e01142f691b11e3a148422481fb105e01c404f827701ae1cf429a8095211612fa06bc17d0aaa1cac36a80d6812b025412785e2812b027c13b8071216e050441780450bda46c478e8521089207ec03485890e9e1d2c0f28095096a44540a3804f0676168c4848c1701da075404c8082828f01a40fd85ed1e3a01148d8882f00e21d2c04a91150a6a027c0f284b50e9e195413c858904ee05f4224879f07b60d1c1b386d7028e219422682b701ee03c468c41478a8e0afc15685b71182029468d409f80e205f485b882f008a17b48d88f1d0a4211240fd809f045a0044313861f21161e7c39e82c30a8e445445483db06ce1b5c2f1865503ca0c8417c83030b6e12d48b98892813f01c441780450bda46c478e81fb00d2027c0a385e30cba09ba0a3c0450bda46c422481fb049e082c39e855501af013c19d409f83f6247c3a781e50caa12d447a809504ce4a3415f9294812b1cf42d187a280e342dc78e8521119201c2049ccad01e2)) (q (ReplayFast.packedGroup 6 0x1c431188171ece1f4c654869d0a21001e079811f190603cc1308c9b011207dc103808704462a0464c81cd00e217dc31991fb0f5a169c1098211000e0b2c16681d1194a077436686d3103a175c65741dd9d360af464841d1883640ba0e6c6bf1d420472079ccab03963274043811d01e6193c36280710d321952079c1cb040e03cc11d411f99523274043811d0d82195434e85b300e103ce08e8097040a015c54080db102e0ab40e882ab193d02f65408087023a09d40788d0d06c602f411d805703ba04b41568d02817b088c3278cff1e26343a043c04b0a5603cc07b8126809b0204093404b846200d6025822b0096099c6f782651a12329c01a8d37010e37b402682870caa1a546f891f508960e5c00c4087845a012a026cded194e237c6f5404b8096152488a8def194e081c0198db71bb201341118daf00920afc15e82ad1be635746e88f1f278e0c24165820e809b37642a480eb047607f415e82ad20763572025c20703f600cc6db8221045e36bc6f68dd90bea0afc15e82ad1be635746e8812d1e3e4f1c18482cb0482021c0458b63009a34da01ac0c101ca047a019c0330462152c12c82611b8615246f7822f0a7500ce2a58033085223a2019c65500660a1c6e14033812e19542a582770a92013401a91ed0096036c34286b104ea00cc05e81cd1bb20a841568dd08097152c13b854900ea012c1048dd9057e0ab415e8df31ba235741b493c6809709dc32a86b104e900d613b854b0a920a2401a804d00950a26130822f0215012e2a582770096152201ac2770a92342401a8d5d035a0a2412a454b84be08c66d382bb1bb1012e6848da70052152c04b88e91a6e08941188daf1bda012c3cc454b9b4e07fc5b182c51aba04b43cb4549915e049a29dc6a513d914c616e8654869718c41a5452b9906327409380f5194d148634c86c50ca903ce0798126812302448fc40eb81d6049228bc8a10ead0f561ea86548a231b0432a4507874e0be41bb44e98dfa3cc402f44b585b21952256c38700d207c2240c34d090112ae1fa83e6895302e421644058a4e1012251c3d9091d128674e91f8893f0704284449d8e9e195224dc34723b1114e1d382f908a5118e1d084630a3213a224cc3d9205d125e1ee85da89270f7432a40c58dea0312248c52f200d123e05c8126891b23dc1ec88f0891702e41cb44878bd20e2a240c1d50a1111362ec8ebc886f20fc1da86dd06f21542219c3a706ed10c603f812488530a1c32a4405820216921ffc12f07e706dc1d381f087db085c1a384d487d707c485f837687cf0e9c22740e381c63bfa1f2c0e313510f8e0718f0287c3038c7a7439581c60e521efc0e30955036607180d881b7038c06d41ef81c607ba0cfc0e3033d07a607181e8824f049c25a411f823e12d2091c1230969049609284b486430c8425a42f985f212d203bc07709690f7647184b48103020425a407f80fe12d205cc0b909690f6e24e84b487b3126c25a43d7890e12d21eac49109690f4e24784b4822b045425a411b823612d2081c1030969043e08784b4822f045c25a4119823212d2089c113096901d603a84b483bf077c25a4285850a12d2035c06b0969033e06784b481a3034425a40af815e12d205ac0b50969044608884b483af075c25a40cb819612d2083c10709690a4614884b486d30c4c1b443cf8932176a1e6c4fd0fbd0e06291867486971a8c1c0431186960c4205fc247017d0f2e3738fe2877f04fc43043b58a1615a21d6c6d70d4d0eae0ff8436819b170c06642a38a220a8a1d4c4dd0e8d023e011808e8737152c1df409b8636026a1ccc01f0a2d0e5e26e8428872b0ed4256438f876a14c21c6c3b507290e2e1da839a87130ed41cb41f187d607c21c3c3e303e10dde1f281f086e70e3c0f84367890207c21adc48b03e10d561eb81f086a70f640f84347870e07c2192c38b03e10c8624b81f085f312340f8407780ee07c2179c3cd03e10ba61e581f085bb189c0f842d98c4a07c2040c08103e101ee03d81f085af187c0f842958c2e07c2145c38903e109ae1f081f084a70f540f8424587ba07c210bc52103e107561d581f083830ea40f841b78a5607c20cdc247053d05ee43c8331137d05de43a833114b905d6145885e82e70a5444d416d913e0cc444c40bd83f602f20b3c4630a75056e7e4817a811f023c19883370eae056c0b6875902ce151c28a88250de60be440688110f761f9c2be90e50e1e1b7415b860d03ce0e0c16b80690032083411c416786621d5c04783370e861d2437382f30caa079c23988d6811f059c198824502e60cc42c7854726f2023c3ac416786621d5a0abc3730bc5053e0f88eeb096904be31481f0820307c425084b481bb1bc41d086110a3205d484986a90fce1c841a940738b1201144708259069a1684039930b029e0f6a04cc49f03e101f603e84b48127124c0f8408f8e0a178c3498655011e024c3e18af90f25024e0498705036220940ab881111a21f9c2be85950dba236419b40938362066c0d18791104a203477b90251136443440d408f811e09540ab8328811f195428a81b10016023c396858300c6005c12a88b5049e04dc39180a1050e072a047c08f1082212c40a8825107244343c9408f801615f425b8655049e091c28a81b101262094197880d101e1cfc77b87890ef647ac0508287116a) (q (ReplayFast.packedGroup 6 0x1d041ba80b91dee3bb49348197089e11f41e0875701821c42031c00903ce233a004c3310eea008c0048063011e077c01181010e96151c2ba851f06620cbc2cd872d0eb21d5c3a18139060a055475f86f105d60ccc36e84e4811f018c0478023020215d477e81dd0809018e03181430e5a233a031c08f0caa11dc052800900461d2c2a380f3060a325a00dc3310e86054c3ac4009804612740808023003600241e988f71df9002600d802302021d2c2a3888b0d26147c25b8589014a11dc197859b0e5a018c0a180b70012168c69480ef09a205f40c19117235e10ca077d23919f20064689400980460cbc2cd872d0202018c753802302021d2c2a38efd0912146436e872d0286018c19887430de21c244208ef70012058c8c091af1a15002619887430046040477e872d0aea12dc1238009066e0a4c3e881610eae3aac1db88a6816f040401180ef0422122477e401b8202008c0e880b703b606ba004c01b23be00220a1c023020215d428f84b70b12401425040ef8202008c788926102860064197859b0e5a084c2d182c0816f074434980230202147c25b85891dfa0f94197859b016e4984034801905d209cc5028508816f1cb408080230aea147c1238737016e48e4034801906e606340b080ee816f04040118575096e16240a081af02be3aac4a180b68427008c0808575096e162425041d18d26008c080857511ee3bf40e8840484233c44930814310d106be01183310cfa15cc3ab41ada30640140d9410186620ca408081ad011e0cc40d780a50ee906be01181710dbe06bc7c58ecf10861ffc3b586df0662420c3ac41af804615e432a8331035d0406197859b0e5a008c2bc808f0caa0cc4080873d0e96151c4a287c10dbe08441098149035f14a447b85a5080a0f4c2b781af1129084e142833119f635f41ce911504f636443ce8d6e8423023c011859b0e5a1d2c4a285470caa15e439e86df0c920cc43ba847704250406197859b06620ca40808023011e19545ac83310e96151c6b8823104221dd43a1833710621bc42938aaf0eb217648034231804615e43a58547011e19545ac802306621dd43a188310de2101455788f70eb10406047865500460cc4118874b0e6e151c7e88d71050a072c13a8f430496081c3ba83371062243c080810a84630cc43ba872d004615e43a58547225e3e2c3fe87e9011e19544188477027e2d640118589087a065c2a1840f06f208c46138cf503ee159447c84008463008c29385890b4633e4614814911f2060c2b28377074e1002109c13f0a1e411421e421191f200ec8fc420f812610b40fec25b04ca00820fbc74f0912195423b804a83eb19ec06e41dd87a6074622b81d0835f008c3a58547066214a40d741d18cfa0fc432a802306621d0c0a3874b01ba151a0d7c167112d06660ef85a50a9a0344227850515c105c63a585468277034c255411f868e4982079c3310eb1030e0118529266a19f4478809306621d2c2a381670e85023e3a7802386621d6c01b875700460ca4047859b1fd21d0a011c3310eb600dc3ab819900461dd45cb880f0f1215b409f81af014210da011c02306621d6401b87570eb6100c061845708ea11cc236845b00fe1954296867d05220e9c1bb81f105b2175441280f307d642dc01f853681870cc43ad80c3066200dc3ab81990eb615b42cb880f0f123b3c0118759027e3e2c22a8fd30a8e01fc297850b0ada04fc22a883f098a04bc36e837904de140c1f440f3901a0cc4047859b221a1d0a061c329011e233a011c2df02de008c0f683310eae3f740798329011e030a079c1991eca203c3c4813b05464ddc14280a10ada3c8422080c111fd03c623e804a81b30c8424740bd8c7a145a043ce27061e3972038c47b0b9501260e081f0800f0364043800700aa02f4038804901e2371c6d686930d8a07d46e240f18d2603c46868cff0d8a077206cc0490d82021a024c0f30caa012408f826101b2178a08fc0490bc602f432a80f304120d040248087040a04bc38b861d108e0f82024c74b0091036605e807100aa001c0b880f1023e1c5c06c4049800e02f4038805501e6012439b826102e203c406ccd11057e2a02024c0f3040e082432a81cd017a01c402a8007010e115c08e820503960d040e88097188a36b4680929301b201242fb862f0032370420585d30ca2192c41340d98b1249ec04991af0bfa17ec2348f3101b1074607886991a190736043859f017a07340e8865506821c742f141dd83ea342a0e8c08700aa1b1411d41c98afa1cf43718801002e19140e48356832b0cbc0ca41cd810e1b04043859f010e001c0798055017a01c40e684dd07c1073632a826b023e09840b8cdb11b5a0cb468041658836006205ec0870b66047202ac087023a015422386b90d6623f202ac0bd09ba03cc111800700e2021c05e86c10caa047c6e2811d17fa081c2f3816500aa37042e68db10c66340404485f3150207340b882ad1b7507367c48775014a09520b8cdc5010a0c2412487ad0e6e208c383861480ab106c02a41659ee604d620d8868823f03c434e8d0a817b047402b80f30446001c043820503960d0404b8209040e19545b180db102e12141ad915702ca06844348f73055602f409a40f3823a09b404b823300ae188c40b8f6702e1001e0038233023a001c136809704ea327404386b300ae) (ReplayFast.packedGroup 6 0x82426140118022014624a80930bc50046399849506ce13741238011003b0c8c34691248023070438b8713092a0d9c010800f0022005e10f91ef0c15004632a84dd0d1a0ac2007c00f002202dc0528733001e1254190801101920084099807b082a005c12d80830ce2014420f9091003a2172028c0c31151007605d86d3003a091c14d84a703aa0c4c037836900a217741f4407b8266029436980c900420074007857f09ba10ac1fb813f026204e48ef82e100f608e40aac2d710e104fe26e857f026610ac1fb85530ab20044052800f092a091c09f81c102a70c8c2f1413f8a121c4c2f14139848e04c41a691de826700440648021014a1ccc007849506ce1b4c1a383250bd2104c17483530dda1c4c099909106d22172099c0090da6008400e857f048e11a40798133062647f4333814718e904ce2bf84dd03b24284248884e81e7159418e88fa8193003c052857f09ba091c0798101027202a421580c9068e0ba41a985570266268c78291df09d20d2209cc0a50bd6003c24a83670da60044123841307ee0a7c0e085e30e261c5c34686ff07d1032608080a50bd61ccc007849506ce0c8436980110afe1374123842b0aca0ba41aa83530b1a13fc09c821f04b247f489280c8827313740e5823b05a607bc08e41018afe13742ac8449085503ce0528733001e125432a83670642004426e841504ca005c041876313461c5c061841f0d1a204a061c58d0a0207bc7c08c4710f630ca00bc0bb0166091c2ae85570266477c25388ab0901003e05280110afe1374123800f0ac204cc78291df03520c6c18a802101520d2410a806f001e02940998f05063600842b180c309ba1d2436486b91346072c20e80f2801f029439980a500221374080841d082614fc00785bf0726171c041858d07b61b240f781cb002e428478288b5002a038c00340178012163418980ad2402199c616400f814a14fc2f486d300220e2c376800f008a00e478291df004212444278313002e05ac44440838dce020a080c1390186029400884570afe04fc37384d51e3e4f1c0ab8100827f04e405280110afe137409f8149025a4f1c3388763085609d41fa83950236406c2f1413f82720294008857f09ba04fc37281530ab2424442e842b017202ec1b4832703de1bba0a9c0a50e2e04e432a86d3002213749eb839502a6055434683410232011c15390b882ab0e54142415389ba02e413a811b11cd04fe32a80a5002213744548547225e3f444d1861110e204fc9eb841f072a050e1428274827f30ec1628c628273030c05280110afe137412383db0e921b143648139097a12dc2ac8677212221744d188c30b220c4c33884a7001231e410a8237033e19ac3338c5282731ae4364874907b6029400884dd01e6268c13a841f0ce216340f7835881e71b4c2bf84dd048e1bac26a82971e3e04b49e38145030e1d4c00b912481870294369801108ae13b427787190e66030c376852501e600540078133083e04041ed86c9033e038c0e6410180121e2c2a386dd0caa1844385884b102a00244d9903d05bd03ce00880a50e321b4c061873309e213bc276857f048e3c148ef80f327ae10ec080810d87b6178a080c3950d7218aa079c0a523be3c1438c86d301861bb426484f30afe13741238561062a10ac79584a681df1ae422383948187029400887330e3213bc27685eb0042030c099831b1e09030e26e841f04ea1b242f140b7836e12542f140a58012023e0f381b8804707bc00dc32b006d00462bf84dd048e16243a783d90126120c00d85b103ce137c3a882a91e221d2c2cf85a30976003c008855107161fe42ef8022802300241548131001e005439582a510ba166c3a88655002216b4343818f11221e2c13285e10531004600482470cb6004438085090c06008c1328f5901c60cac67380650f61008e6b68d9b058a385a00dc5890afe137400d802303b23c1491c813308261ccc2e3406380ca0cac3d840238012006c3a5851f096e1b7424183d90e9e16242bf872d1d46168c2a38023247204b49e38f6700c6008418991ef028e02b433392011aa1018e12391830fee0512011c09309761d3c32a84830b12115c2bf84dd06f21074209902d063a20dc0e58277028e1ab200dc6d3003617a43a586ec8037006c3a589a2803716242bf802100360fdc395824d04c5006e00480210da6120c049874f09ba1d2c7e888710d0e006c79e85a309761e5418981471eda199c745401b8e9e19542c4857f09ba105412d8813063a1ccc3be8f048013233c00d802300121d3c32a833100c613740f386dd0e96151c4a2912f1fa215c43a18689027e35c43788fd7021a0cdc55782bb0c1a18443ac8527012617640f88163021614e4281888080c7008c004874f0caa018c00d833106521d0c09f84dd03ce030c36e86d30e96168c2a386ed13461bc443b907b021a0aec29c40638036008c19883290e861d643a588350a8d006e031802300121d2c2a38733011e0f6404985a30012008c3a786550186006a047c06300460024123874b0a8e13742bb808f084a0fdc400800909ba008c2bb842507de12a47fd874f0caa0cc43a1868d028e19f423580dd041e0b5c085408f8046018c36e80090e9e091c3a5854709ba12dc32a857708060cc41bc83470726184428c88cf0e861bc423187090cfa1efc420884907ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4437680530d9e05fa009c00901c61e2c0cf888f0149001e26e801104be15fc031842b07ee002c12c82470026001c04984950a5a00740a9400789ba004412f857f00c610ac1fa80070e921d2c1ca40078afe1374008825f00c610ac1fa80830976183412c801307ee15842a990eb0202002c2f586dd001e115c123800703de057c047805f009e061400f405f8012081c2a392871ee22d8c06180090a8e13c402f80a881070024008825f04b2018c00984dd0afe10ac1fb83f50ac2154c87582070202002c2f5800f08ae020c1ca86c5000e03240c2928706ba16dc03d40c983de057c36e82470192013c00fc8010336241c00f40c98012151c26a80c3a00e02a62db913901921ea416f408f8ac21d148a08cb68027004c041c5a3000d018e00482070022097c080800b0bd6096436e800f08ae137412383790826018c047838b101613242a3851901521d3c24186550c22030c041878b0e16212477683c9078201941d0817a810713742d18082818700244058259048e08bc158807b0c821e2c3a985b681530024103825f0202096436e80a901860024110820704be040403680e50ff616dc05240e58afe07bc2c681bf232102a600485470a3213740099007010616dc0f792690b3602a489c870c8153002442588150b32027e19587d6811f024c129834705d20d4c009808303de16340af850921721fca041d0db031a057404f40638826004412f8101001615fc268853f184a0524049849506a604a409587330aca178c2c681ef1d79015629685250715007e36781bd0a11002e26f872103ce166c005874f07b2024c241874b0caa151c195801e8017091c2d88011001e002c2c084950bc60c8426f872b04be09641048551017e0d4c009c19f000d002e00484dd09be1cac0f3859b048e16c400580b907b60a142a885e304ea16ac2f6838b0c4202fc1e5832b084d002e26f872b0aaa156c26e8ff103ce091c2d88011001e15fc0058d850f0a23e428688850be20e4405f81c68017137c39584dd110e079c12385b10022003c2bf825f04b202a410485510cb60e2c03180130106178c36286b900163e3426b892d033e038c02a400b801222dc442800b0b6e117443540839f1e02fc44240638afe137400884df0aaa156c7f881e70f0900460048011011d01460048254803f00243c983c710f9004601085eb00a20044007845709ba081c1c5813f225e3f4400f874f0906168c32a91af0d0e12ec03182650681018e3a7857f09ba10ac2b081471252020a00fc009004200442f58051040e0e2c031813f00de003c00f81490187067c3c580a480c701bc2bf84dd01ca072a00fc13f048e00842f580511fa20cec37686cf088a018c03782070dba004400784570afe1054132836b026612140618be905da16f40de801f0a11030e00485470a3216dc06141338042081c123857f06760dac03780510022003c26e8655115246bc1ca8133083d04fe03180210bd601440088207071601bc007857f09ba091c39987170e961d2438983950caa0fd421582650262194c1b584a7097a1d04099c3b10f1e0ac2098c0090caa052448680b784f20952031c71909ba15fc010801100a2018c2f58207071601bc1238fd10676167c05b826501cb0a1c21583f5072902de028801109de13b400784dd048e072c20f878f001213740e584ed09de107c20a80b30b3e0e3c27a84f30042081c05b85b706ba0bb43b081a706ad02de27984f109de13b405b40c3a2721c344208f6f018649a406487a90b96231c57488cc819300243eb8a7d0cf21e4a061c0090b361edc19590610f2502de004806f0042081c052818103de08ec93481c3037e08543db8283056a395a031c5eb0e363f4436291ae80a30144031800f0012149429184cb0f16147c037819f014b373415a8d5a80c7014429285230a3e0044010800f0afe13740f391850b36178c1ed86c90396107426c888f01c6018a028c0110042115c26e805103ce137c5ab872b083a17b40e58287045a12fc2f1848323de12ec0a38083880e3372028c57f096e0044010800f048e17ac3738051010602cc20e84d50526058405b80a50d8a46bc4549116816f0024123829309ba15fc0d686e70dc612dc10c82150b6e1c0c02e82f708d20c7c3318c6e814b00840288247001e00442bf80830166099420e84d5052601b411d4083804213740e58287045608b400486e70a8e195430884dd0afe06b4399808302c2057c0b185bd063e09442db8e6881071b9c0c985a30bc50146004802109ba15fc03786e70022003c2a3878b00a2135420e81cb041608b432a861100f7362c15a8e5880df137405c828503950146004800f09ba15fc0d690ef1252166c373878b110a223c2a380110042014426884b700c61954308806f1e7a072c2df822d01b6352466780e51a4101be004878b00220084007826500dd018e004874f033e018c5a7406f9252166c2a386dd0caa01bc2c48733083d01be004819f22ce05e413c87b080a3008426e822b039602e444780e28023024c24a80110936178a00ec1c105ae0fa2008c011036e014200bc129029900460498367092a01bc39984dd048e178c00e80110042024c1b3849500de1ccc2f187130afe13740da81c1002e072c20e83e90bb20522037c021048e01ba008c49501260084123801100df16c426f85e30e56) (ReplayFast.packedGroup 6 0x151418980db0392097c48385c1002b119403840138022003c12385dd06761ad43a78749088a002c0fe80bb0166137400988010cca00dc487821c8027163405c800f0e9e001c2bf84dd048e0c641fb9125019a098c212825f034214fc26484a721b6004a008c007001e1d3c3a4800b0bba1114008859b004602e2008c009017207bc2c6860d0a8e1b740d29269019a105c438815b069e16dc385884b102a43b416f400b801e0b7400782870afe003c00384dd048e042c00888010d22162c4b78b9507ea12ac192828b0c7e066c05983110f1e005c05c800b0029005e3b0813a802b06ac00a88168017003c26e80070022042c2bf869112de0a2c31f84ab172a091c400874f0cae069c0d2878f001613ec0f7804b01ee327c15a8c908023003c003857f09ba011c18c400b89ba001c0858011017617ac00782470cae25bc2e48349068e18fc483800a8023002400784dd048e008413a859d1242200432b809b062e1e3c0d28667039d003e0038655001e151c008806f002e007442a807300c6007a039c0090caa13742a381e701f6166c2f186df0656047c53e406389ba001c00b801d0216180c32a800f0a8e004403788550afe3f441a383ed09960e1a00fc4dd000e005c00e810b048e007c2bf85b110ee196a00fc0070caa003c2a38011002e01bc00e88550afe1374123801f1002011e1a39076803f13740038017003a042c007912f0d11007600480170022003c2a38655000e15fc26e824703fa10b41cb90131e660fdc1fc88870bd20074101804504b2087c115801f1fa21bb44d1868b0a8a1b3c238859b0b6e021c63f869701c1007e21683470752184423e8e75057a364a00ec4dd000e07f41cb8887085a005c008800f0a8e195400e8fd1068e0ea4308847d1c1e0b146c9401d89ba001c0fe8397110e0fdc2bf9013085a17a431f801c802f004432a80070afe1374123801f03fa08b421683971e6600842ef85590aa60fdc1fc888704ae011c16b8347064a0bcc31f843b05aa1b3c00b88ac808f11f429f80a2803f1954008806f000e1374039804705ae17e423e8567003d011e00480630caa00440378073121a082400384dd073616ac007857f048e211c19d8047225e053447c812b121e1d042db868b003d01ce03182090022003c32a8007048e01cc23e82d7108e011c4d140738012018c32a801100de003c00382471c6a1e2c2db82bf1c96268c0c3804680c713742d58655002201bc00780070afe09d403180b308fa153c632886d18ce37ec2ee86d302720b148d786ed222e132c6ba406f801202da031c00f016615fc26e854f0bba11142d58007048e0b5c4548047225e1bb431f86cf00c60bcc456801705a9018e21283f50039011e2bf84dd1002037c83b401fa5a6035c9758e348023002400384a909ba122c44385e907f20fdc2ac857f0172404c0078655048e178c0a3868d091a1e2c142806f04ea0044251807303be131c05e8e6c8023002413a822f00fa1e2c771400f800e1d2c382865509ba0044405801f0dca003c031807b01720a140408275008e036203dc009033e012c23f87d70cd2270c1df93c480c7018c26e84a9050a16ac1c5406388fa014e0cf804a801f1954008801f0dca202c003874b0afe137412386530a5e014c2ac85530abe15841fa83f707f206d4191842300be018c00780a304ea11f414240638afe13741038b6307160574216850904ca0f34085405f8bb20122029c80b0afe13741cb84250176129c1c5815d0bb242e200fc0070e96137412385b103ce137c443859b0e56122c310801f0cb2014a00fc009033e012c23f809e8023001c3a586550afe137412380110172007c2d884df0ea21cac0298149033e03c424d4053817e08242c0401f802202ec8cb80070afe137437387330e321c4c38b81490f1e005c3a0801f084a154c28483cd03fa042a00fc4170a7e15942ec84fd03e1004600384dd048e0ea4216839711f2052448380430ab2154c1fb88870a5e2d8c19187130a7e057424f400f800e137401084e304b61c5c08588a50469002e16a82651219001e007857f000e00443a783db050e17c4005801f1ee2004a00fc00b000e137400882870b561b141ed8495048e007c44780e30479007e26e828704ea02cc5b582928017003c00384dd00220a1c2d5801f0d8a002c39982750e9e0f6c02782d5047a1e3c0c182af083d013e0a48012803f465c39840118022001c00785e309060072009c19f1ab100463a4800b0dce001c008800f0afe1ccc38b874b05aa052400980b90176096c3c79197047a1d041ca85d880270b5426e8275050a004c1b3801d828e1a3470140138afe13741ca853f2209001e0058011001e15fc26e824704be09642f58101040e001c19083d707b61954009801d0dce0e2c21590eb0aa60fdc38c8717064608ec80f82190c120ac40948b62803b001c1ec810c8027002400383db0caa0c84103800b0bd6004412f822f00fa046411080130a8e1e2c7da40138012002c007857f09ba091c373838b029243ac389847102120292003c01104b2097c005800f0afe1374031842b07ea001c00986e70e921d2c1ca85d90261004e004800b000e08bc26e801104be15fc031842b07ea15842a990eb040e17ac007801d0f16004c04984bb01c6223c03d40138bc6004c24a401d848e01b45b192870282)) (q (ReplayFast.packedGroup 6 0x334c65e869f0caa1af4002806f19a632f434f86550006002416e847b0e9e1d6a004c009197a000c65080f5190e110c1b08cc91dce08ca004c00500de334c668862f197a1a7c0018ca101ea321c221825f1972002465a85f705e21e9c41388070d02117c2d4400984be32e42f0803d011a17fc0124005800a002c65e8003199a328407a8c870886333c0048cd1021600ac11e803f011a097c2f68cb9069632d4302802580ae3b9c25980250b3500ae01f823d041200a60038868801733346678ccb0772176a004c23d000632f40028ccd01ea44546434005999e32f4001823d000a1b0432a82610d3a32e488a8cd3190e2a040b280e70112168c6658c8f0b9a111c07783df0806011a002ccbd199e334435186550006328435c85a319a617cc3178821103e209c4018681085e001c1f14003800632e40028cd104c232c439b82c719a900160058cbd000a002432a400b8016333408d8ca08017000c65c825d19a2096400286550d2e1a84669809b199d002634c86a319a601bc66740058016321c0048003197200141308cd10d26018a004c003197200141308cd10016321c201840910b633342f6804510d20f72002c00500520782002c291001609d46588cbd0d26321c65a86bd0d62333c66985cf11d600140044029800632e4148800b04ea18ec6588cbd0d260aac66483610502002c6438c23058e333c66a85ff10e1002e0018cb904b6097c119800b049a078415580351991002e0018cb904b6097c11e82330bfe023a001c003050a32f40378ccf047a002c05c911519a21a8c32a80190d72332c22c8496804b0c24186830f19920214662400b847e0a14001806f047a072c0058cd5004a00a41648c92805301040968763028a149426e801916ad00960058cd5056e3312005c23f050a000c037823d03f6308460f85eb040e08ec302800b039618d40cd863f0d9e1b44662830f0b360b8c2de81a700ba016c15a85091926132c0a6400b850a000c037823d199e32f488a8cd10d46009444e8c8e8007334c0018ccd00160a4432a86970d36334466782670059002e0018ccd19a632f40058271190d002e65e823f001601ec012c1031941002e6698003199a1a7c3da400399a600a40538cbd047e321c13681cb0112179c8fd87af0ee6009400180270056100c665879f10d2333c1ee800a8053334c11f8291021e045c32a8c8f00f6321c04587af0ee6009400180290056100c6588ccb04ce1e7c6688695199d00b601680310152321c044876f004900c611f80aa805b32c411f8031005a00a46658c93190e306c05c8ccd105e021c66980a9015732f40f5869f077502a614882690616195204dc5f90c82023e65882c703c221c466a406f8136023c03780a7822a3282037c09b0d6e19540378cbc814b168c650409f87c204bc2f1409b997a333435a86550d4a12e4668408f89721e6c0e54087999a021c65e8083222a334435286b50ca9021e116808399aa0b1c658407b991e32e479a8cd280e705f490c4009801210e2038c0090f0d018e00483b280bf002409e405980121e2a02ac0090d85014e0048666808f00240554037801232ea01ac009116d009600480a6800700240014023801228fa00fc009136500760048a9e8037002452940178012292a00ac009143d004e396878480231c7438a911700b1003e1f081b7025e0fa4417871e80171a7432a4007801e002c30c8007002210b426e8397110e003c3a4800b1fa213241c983f90aa6156412380130522072c085868f0c02180c234850902720d342638ad88027001c00784dd11a6003c3a780070016240c008874909ba0e5c4438fd1085a0d1c00a84c907260fe42ac82470d761804301827508d20072008c007001e002c48185ad0e9e1d242bf84dd017202ec0fe854700220a540098425068e3f440f3859b002e017c0a4819f25c1005e0048055048a067c7b5832b1f9d004e0058007001e240c00881c1052a1d2426e8887082e3f4410b83868023003c003800b09ba07f405d80b90b5a1d3c3a4857f048e00540098fd1088a1ccc029836b0a4a00443008603002e1422009c00f0e9e02e400a81fd017602cc00585ad000e137412381e709be078c00986190216180400d84af00aa067c01a401b801222dc90080ad06ae353a009c1e703fa02cc005800f000e1374010868f00231864085400b800e15fc26e8247001616c40f384df0cb61cac3b281e30bda07f4332400b801e1d3c003857f09ba091c0058011085a0e5c80985e90a7e0fdc31f8801090e011413a85c1002a0a42008c00b001e1d3c3a4800709ba02e40fe80110216004c2d783f70b3a1a0c2228015003a49a400d859a803b07bc01a40178012163490080ad185d004e26e800703fa004408580bb0016003c1238801090e25bc34840118012003c12385dd06761ad43a48445001607f405d80b30172001c26e80110026199c00b8357003a20040128665240202b448785b71a890076004857f06ae199c059800709ba0fdc892842504be14fc0e7839901e5005e00782470bba0cec35a84dd002e093489240178026004400782470bba0cec35a800b03fa02ec05980b9000e21c4400802503360e2c90086cf02b6131c238822901d5004e00882470bba0cec007874f0e92111405d80b30172002c2bf800709ba16341b68013034a3aac42880cd0e82) (ReplayFast.packedGroup 6 0x9d42f0800d011200fc14f4045809a163c0f68195015619f4026858f03da01242a382ff0926065402380d1074e114c02e844f008a15342af805b0036022c36e8801068a2b9c98f89a0815b001c46b40ab80ae034433e404d893a0b7a014c029009a072a054c4b50125029e004823c813f1a4c04f40a58d260f8204dc6930949026634983de812f1a4c0a340958d2646ba049c4970ca90246349896c811f19ac2cd408d81d2166a045c59b0b2a1952044d1410b35021e1278654810b13e42cd4035861200d2041c5bb0b3501ee275859a80e724a42cd40718982166a037d0650b350196761859a80c72f8c2cd405da0d2195202dcef50b350166933859a80af3f542cd404f8e5a166a026c5330ca901263a48654808f06942cd40458d0a195201fc29d0b3500f634985e280770d3c2cd403983da013201bc2df08ce19f2014c24d0b350086296807f06ed004e2938376801f0ebc067844e801b0a5432a400b81020482001c00300160264244868d0006002c04c800d0b4612243a581470a8e014400f83071bbd0036005800301260d4c004800d001e168c0c5400f808620bc147400d8b460d0a005c00306aa0d4c00483790016003401482870042014400781ef02be0b7c0098547217204dc1da8017005b010c268814b0b01004e16f8051001e07bc0af835304a61c140c8824703de057c2c6835505d20d4c1298379026e010c1da8239002e12dc1a384d10282142430483df0b021b5c0698013075a1e02007c2df06a6094c86f802d0caa0ba41bc80310a8e062c5028137001e0ed41a38016806314f4011402d8666068c7a6802e8043014401680090016067c0108dd50576368a010c00b033e00340148287004200c42c591fd028e317a010c02d00060d4c1aa800904720834005819f001a00a413b845713ee36841b280210f8e231c3dd82b305a100c6001835306aa002411c800b05d2094c17282db05ce142425b804e805b0024005800d00a2067c016863c805f18dc00a402d866600b40d19161020a06cc1d5804311cd00b67b38034804f3d9c2cd4021911a007a009c35109c5003639b800304a6002c006835b0042004c2c582e90012239425b819f02be142445585810dae1e92010c7370836448400484e28027000c006835b0836002c00481ef0026448439b861280270d542f285350702178a006c41b00161b041ef400b80060d541a98009050a08f2001c009004e002c08a811b04ea003402185f10006004c01b85e280270024013800b022a046c01d400b804e000c00480310016003401486c9071616d41c485df090e21dc1ca800d083a06cc209841903de16340cf802d037e00bc04b80d3097a004c010402fa176140c13785e28017002401785f10086002c0018027033e07bc0af86c92172178a017c03100060f841c684e1005d00c60018009006200fc1c983e10d9200ea018c003000e00c41f0400b801200e40018027033e060c00584e280771b0413a403784ea1794405838c805b0f841ca80d50fb5009e013800911cd009e003802d004e010c0068003001200dc1f080af028500de0068009006202bc1488274805b010c20c84cd0711009e29f8043001a3b0c0048043001a000c013802d083a06cc0ff82570d1e16bc321838b096e00dc1ca874102564a745b180d30fb500de021802700630034017c6c9005100b61f0886923f2481c10d4029801217c40184027808600340048027083a045c434920703d5009e021800d0012050a006c5e50269000e004874f0caa000c2f88069001a00c413a81eb07a602d424c81150059003600480030be21794434838d007e010c3928f1080071d3c32a845706f209dc00186490bca1374434838d0086202c78885470dba00ba005c5e90051000e00182770e9e195422b8379050a0034241874b028e151c25885190c2220f441b87830fc21f9c02883c10016298c17e83a100c205ec0bb85290b46437a006c57910d217a476180510656166a001c285000e002401f81b3001a15e400185af0bd23b0c12b4003808600e4013838d0e96168c7538059003e0194001403184ea07ac01f8090805f18448e48f7e805b08dc80f834080570b5c024402583da012a010c1ef0b1a06fc2b2401985221952008c71f05e61422005c3c509b60f22002c52d0a4e07b2001c00500160994643826719a2096465c86310006335404480711996174431880950806194478680368017020c001c737000a3344001826504b2321c65c80890c6201c46658009800e0062001cc21183e32c400481b300421ccc39c8e9d00060b148fc803b192500266688cb1000a002400886c900160b14003882f1925004660f873318421ce43aa8009199e195434a86a119a6333432082570472407c21f831d03c100260048717000a1b1c2f14009814a1d3c32a8579000a000c6108c1f199a11f439b873319a21a5c66985f9045a3d0c6588021036607cc74e8ccb007e47e2002ccbd000a01bc6698009199a00442908cd08023002466680a5000a002466686bf0bc600140048ccd0d7e000c008842107c204ba008c025197a00140048ccd0006308460f8c871502039c6478011038a01ca012c4dd004a324c002806f19a6002466686bf00060f841aa8ccb058a32c423091151972321c04491fb0f5a1f540178cd50e2e178a012c009014a3332004c00500de))) (q (q (ReplayFast.packedGroup 6 0x49c025807f009f017429389ac809302b47418e890816349a023c0bb015900fe0568075009500ee03f804a806b14b42ec81f100060fa2018c035260500be068802f0ac20f4c93b8198805f0f4c0688b6d033100b604d804a80331c9c05b400d80a2001e00c8007048e02b4035800d010e00b4199836f00a500b63a5854706061d2c2a3857906ca1f243e587e709a600b4324873d0dba1c2c0668089010a079405f402d80b600fc066809680330cac027400d803e001c3a5800c8023149c2448030801b02b42a38f5d002e12dc0038547060e15e4006804d0a4e183400c858906560044244809701123372008c04b018a07a42828503074e011c04880971cf10036003874b00320cac00f8547001a1bc400d400d8a8e147418380ad000e15e404380a92502024c424884d0c92134c3e7806500920d943398527012e014c24481f7074e0e9404680c507f60552003c00d000e067c297803c801b010c2a38007033e07bc0af858d002200bc0c8802d05be029c40c87cf0a260034033808700761834058864900da0d94199832b00de02b4061820080db01b438b82bf1c9501b6113822d1f360a3201dc007033e010c2a3800d005e0b7c0338f3b03de057c2c68011032200b41e7832b05ea1da401d91d90eed00be16f8007033e07bc0af858d0086151c00880a710321de40068067010e0184036818300f203f412380c1037e3cbc19987cd057a028c1158d74801b029400381ef033e057c2c680110079001e16f806700960294003852d001a1764858400d85be019c02580a5000e14b404c83a70006176486f83e9005e04bc006854680871c1401e400780f60b7c033804b0006001c01e804323b208ac0a488e680f7021c16f80670096000c6e080a5000e00f402181b700c202b407f840b1b8e139c39b8535097d010e05280d4807714bc37e816b010e011c01d807b260222240218225044e020c79d8f5f0bd20f3c1af81d2808719bc71a402d80860024047802d018d0046297812f0bb242e406a81f10bb6140c27b808b0021035604c8003074e0b3a04fc15f089900c61d380c4801b00c40064007801a001c04f40d381ba0032052c007014a003204dc00d000e026a066c88b001902660068007013103260fa800c818f001c1c44097812e0032062c0070959025604a800c80d3001c0344037806e0032061c007070902fe3f2800c817b001c1e8405580aa0032048c091001902ee336800c8173001c7b440b18162003205bcfab001902ce0b3800c81572ee400640a9a79e0032053c65f00190286418800c81273c2c006408f800e422a045c007105d0226674800c810f09e400640858d2a003203fc46f001901d6239800c80d711dc006406788fe003202dc6ab00190136308800c80931ab4006403d807a003201fc6af001900a613e800c8033003423b80ac801b014402680490606003400c884b102a43d405640198032001c006801b11ae11d493e86dd20e600a400b40198a2a43f400d400d801a0132007c561001d003600388d7001a006401f83d500b60494025846d0101016e01f83d5001a0064025846d0102016c093403f807e19f202dc0072316006429880a7012500fe028800d0032019c02d80c1007e0814091811d0926018449e88110efe01fc00f807500d6133c0a88f45009301242a3407f80b6030400c800d007e048c249811d00c2144c49e88110fba0f0c1bf837108b63f7c2e683a107e220343f584351ede3bdc033808500a100fe02d806708b60fc42b58051001a028401f8493127a0e84406880f1dee1fac7b787c5086a3b241b8837d06fe01fc042c63d0036007c00a816d25460674062407f8ad6116c050800d00a2019c02d80c1007e124c49e880f0f8a3b24408877f003e06540138059004601240a882fb0a8e3d141de893280b7116c006805b010d019e22d856b001a006403380c100b6124c03f8127014202142c984db0a2a40d42a387ed01521f1484c408580b6116c2b5880d101e1fac3e290351d920e7c1bc802080cf116c1f8856b00a2003400c8089127a20344078f6f0f8a02140478ec908220dec045811300ce02ac0af80590092151c939801a80cf00640068089010a116c49e880d101e1f142b5808f1d920fc4208808b02260e843f584350c5e0dfc1be805b02de031c00c800d0c9a20ac0fc876d0f72019c13f8c9c81570064324874d001a28ac80c8525016a02bc5758b62811f003400c80a1011701f408e40858a26048c05080848113003400c84930861021e249804a810b24f440887dd101e1f1440687eb08da15ac1f8805b2196104406086730c920494206810a80bb01fc01c405b90ae2f6a022c007048500fe22d804a805315f4045400d80a200a40248547009a006c00681d700a619fc0ca830320e60d1436e808b0afa1ddc7528a2a805300340eb8053003601242a3804d0b1e0064043874d032a013c181938d068a1b7403883a3002d003600d804d0b1e07b4024854700520bfc00686f1015a11b4439893d10221dfc40687bb0de2007c011851b02b20cf415c4029800e00340ca804d0b1e07b402b80c101a2235c49e880d0fd62f6c33e400d8036013402485470de20034056856b003e008c0ac878c801b01142178493032a01342c781ed008e006402b8085011e00ec0818029010e09d401f80090d2200342ed403f8216) (ReplayFast.packedGroup 5 0x240068579000216943a588f70a8e05d40bd8011019100ee0068579080a23dc00f403987a6000201ac1bb015900ce17e8050805717140564029815a02ac028402598320142010d0cb015900767a8805080230fc4056400f860e0142005c33d00a1002603f80ac800f0c04028400586720142000c051000e003c005800103ae077c00280110012004e8ec80ad05be005c02f90c88023003c1428011001600040eb823d00d204448ec82750e6e0272008c0ad001e002c000800500fe0a1438b80111c960afc71a401180a2075c1b18e7b058e382400491d902920b246c4400f801600040ef803c801702b401d800580160a141f3854d0002053c0078123007e0012007c00100160f9c2a6814f0ab20e9c142800f040a048403b803d02d206dc43f87150189003e000800b07ce15340a783fd0ab20e9c05a80b9007a0fcc0db8715048e11a2000c0010029002e00080d10029001600088cd016a02bc0178b6f11622d8c0078188800300040068284800302b4002807f000200343a5804b11ee006c0288547009a0cfc378928f003d00160008005001a149c0408507005600244d6810308a6167401440018002003404083ff00790006056807f009602b4028800d000a02bc0d8807f004a02f47a980b50206002c008825f04120024000806b0042476438b86531fe22d8c020812d065601ca008c23d00221c5c2ee8020802307ac443879b08a1002e05e8f53222a139c29a80450e6e1cec11e838309c6008447984230ce211e2002c0ad001a06c4102800504ea09b400580110dd2004c03f8737004a01f411e8233261217fc03882c2802700340d880050016004413a8205074e017401c803505ae0b0c13682750dd21cdc019401184ea048c09081ed030624fa005c00d003a002c0028275003a1cdc00681b10026004413682050dd2041c16b82c3006701c4984401d815a0014136807f003a00ca010c8f30129007600688f700a21d2c2a381b1003e0c1c31e801b1d8202da002c009015a00340d8800500b5004e0278126800b02b40288005001a008491c874b11ee151c00980a101f23d4400e4013874e02040094021801a06c40f68049074e0082024c005036207b4006807d036207b4102800d01da032c0678041815a01440d8820716c605740c890b90a4a151c05083350656018a002c0ad00a2081400681b10b160104032800500fe019c0f6818302fa061400080ed0196033c5b184bd025a08240358223222e02543708fbd0c7a0b0c263804880d701441778363079d019e032800d11ee0144056874b02921504930873704010016032800d03620014040850680cb02b400681b100b7)) (q (ReplayFast.packedGroup 3 0x440f6803d003e012c00191d900120044003814900be356a010c0570cfa0304015401f88ae000401b401182de002600f8011001a00842bc88f7269e0f4c33e800d11ee15e49a783d302e2101425d8529012e0022010c195002a00340eb815f00b20344010803d001a075c04f4021806e00b200bc2f900010046008801705be011c40681b10036014c04b90b4802f004400080030086151c8ec82df002e0004006803505f1004600680210a5200e400840218076003401f83d3002223dc0b8867d0166006a004c0b30a32002401087ef0fce1f740198fdf02e6018486f4011807600240ba805502f600440698170807f) (q (ReplayFast.packedGroup 2 0x400e8008800305c400040038036000c00680010012077c0b8800f005e053c0028027004600a433e4005800a0062001c57900030b7c004801b003e0004011800b0dee0092000c03d002200340038001002e000c0094007800e0b7c023880d1ede025c018801a800f001c02b82df001a034404b8020800f) (ReplayFast.packedGroup 0 0xd8003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30237 : (runProg 6 (evenMask 217) (s30237,get4 s30237 0) p30237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h23 h26 h30 h64 h78 h84 h87 h92 h126 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u90 := (R u26 Z1307 26)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30237 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5011 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1939,(R Z5806 u127 127),Z1939,Z1939⟩,⟨(R u113 Z2612 113),Z7438,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4056,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z5153 u78 78),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2076,Z6713,Z2076,Z2076⟩,⟨(R Z2810 u23 23),(R Z7763 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z380,Z4480,Z380,Z380⟩,⟨(R u26 Z1425 26),(R Z5456 u22 22),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2237 107),(R Z6920 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z596,(R (R (R Z4825 u23 23) u87 87) u127 127),Z596,Z596⟩,⟨Z1754,Z5654,Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7240,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1018 84),(R Z5061 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1985,(R Z5992 u92 92),Z1985,Z1985⟩,⟨(R u84 Z2669 84),(R Z7568 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z247,(R Z4144 u78 78),Z247,Z247⟩,⟨Z1299,(R Z5183 u78 78),Z1299,Z1299⟩,⟨Z2093,(R (R Z6769 u16 16) u92 92),Z2093,Z2093⟩,Z2852⟩,⟨⟨Z402,Z4568,Z402,Z402⟩,⟨(R Z1514 u94 94),(R (R Z5526 u23 23) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6996 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3105⟩,⟨⟨(R u109 Z657 109),Z4871,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),Z5684,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u128 Z2480 128),(R (R Z7297 u16 16) u92 92),(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3858,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R (R Z5104 u23 23) u78 78) u87 87),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2026,(R Z6240 u16 16),Z2026,Z2026⟩,⟨(R u113 Z2720 113),Z7667,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u26 Z1322 26),(R (R Z5232 u23 23) u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2175,Z6823,Z2175,Z2175⟩,(R u128 Z2880 128)⟩,⟨⟨Z489,(R Z4648 u127 127),Z489,Z489⟩,⟨Z1584,(R (R Z5544 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2309 45),(R Z7108 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z752,(R Z4915 u78 78),Z752,Z752⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨(R u113 Z2516 113),(R Z7336 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3578⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,⟨Z1128,(R Z5133 u78 78),Z1128,Z1128⟩,⟨Z2054,Z6306,Z2054,Z2054⟩,⟨Z2772,Z7723,Z2772,Z2772⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4381 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1400,(R (R (R Z5419 u22 22) u23 23) u87 87),Z1400,Z1400⟩,⟨(R u43 Z2216 43),Z6870,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u126 Z2973 126)⟩,⟨⟨(R u107 Z547 107),(R Z4761 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1627 30),(R (R (R Z5565 u23 23) u87 87) u127 127),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2326 109),(R Z7185 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3325⟩,⟨⟨Z813,(R (R Z4967 u23 23) u87 87),Z813,Z813⟩,⟨Z1880,Z5774,Z1880,Z1880⟩,⟨(R u113 Z2552 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z922 84),Z5015,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1959,(R Z5815 u127 127),Z1959,Z1959⟩,⟨(R u113 Z2617 113),(R Z7447 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4088,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1241,(R (R Z5164 u78 78) u127 127),Z1241,Z1241⟩,⟨Z2080,Z6725,Z2080,Z2080⟩,⟨(R (R Z2835 u87 87) u127 127),Z7804,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z386,Z4520,Z386,Z386⟩,⟨Z1466,(R Z5477 u22 22),Z1466,Z1466⟩,⟨(R u107 Z2241 107),(R Z6926 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z609,Z4850,Z609,Z609⟩,⟨Z1769,(R Z5662 u127 127),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7251 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1025 84),(R Z5065 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1993,Z6078,Z1993,Z1993⟩,⟨(R u84 Z2674 84),(R Z7633 u92 92),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4156 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1305 u90 90),(R (R Z5191 u78 78) u127 127),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2098,(R Z6774 u16 16),Z2098,Z2098⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1518,(R (R (R Z5531 u23 23) u87 87) u127 127),Z1518,Z1518⟩,⟨(R u107 Z2275 107),Z7022,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u109 Z664 109),Z4879,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1818 107),Z5712,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2491 49),(R Z7303 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3862,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2035,(R Z6249 u16 16),Z2035,Z2035⟩,⟨Z2734,Z7675,Z2734,Z2734⟩⟩,⟨⟨Z328,Z4236,Z328,Z328⟩,⟨(R u30 (R u26 Z1326 26) 30),(R Z5257 u127 127),(R u30 (R u26 Z1326 26) 30),(R u30 (R u26 Z1326 26) 30)⟩,⟨Z2195,(R Z6840 u92 92),Z2195,Z2195⟩,(R u128 Z2886 128)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4696,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1599,(R (R Z5548 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2313 109),(R Z7132 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z764,(R (R Z4920 u78 78) u127 127),Z764,Z764⟩,⟨Z1863,Z5758,Z1863,Z1863⟩,⟨(R u113 Z2521 113),(R Z7340 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩⟩,⟨⟨⟨Z172,(R (R Z3996 u23 23) u87 87),Z172,Z172⟩,⟨Z1137,(R Z5138 u78 78),Z1137,Z1137⟩,⟨Z2058,Z6474,Z2058,Z2058⟩,⟨Z2776,(R Z7743 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z357,(R (R Z4388 u23 23) u87 87),Z357,Z357⟩,⟨(R Z1407 u92 92),(R (R (R Z5423 u22 22) u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2224 43),Z6875,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2986⟩,⟨⟨(R u107 Z556 107),(R (R Z4767 u78 78) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u128 Z1660 128),(R (R Z5569 u23 23) u87 87),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2330 45),Z7194,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨(R Z824 u78 78),(R (R Z4971 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1887,Z5779,Z1887,Z1887⟩,⟨(R u113 Z2556 113),(R Z7374 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z5020 u127 127),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1967,(R Z5836 u127 127),Z1967,Z1967⟩,⟨Z2645,Z7475,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),(R Z4120 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1246 84),(R Z5168 u78 78),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2085,(R Z6748 u16 16),Z2085,Z2085⟩,⟨(R (R Z2839 u87 87) u127 127),Z7837,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z390,Z4540,Z390,Z390⟩,⟨Z1477,(R (R Z5502 u22 22) u127 127),Z1477,Z1477⟩,⟨(R u43 Z2246 43),(R Z6930 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z615 u92 92),Z4859,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R Z2456 u64 64),Z7276,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1034 84),(R Z5070 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2006,(R Z6170 u16 16),Z2006,Z2006⟩,⟨(R u49 Z2688 49),Z7640,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z277,(R Z4170 u78 78),Z277,Z277⟩,⟨(R u26 Z1310 26),(R Z5219 u22 22),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6783 u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z2868 128)⟩,⟨⟨(R u65 Z446 65),Z4592,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 (R u26 Z1531 26) 30),(R (R Z5535 u23 23) u87 87),(R u30 (R u26 Z1531 26) 30),(R u30 (R u26 Z1531 26) 30)⟩,⟨Z2294,(R Z7056 u16 16),Z2294,Z2294⟩,(R u109 Z3151 109)⟩,⟨⟨Z724,(R Z4904 u78 78),Z724,Z724⟩,⟨(R u107 Z1830 107),Z5720,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),(R Z7320 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1089 u87 87),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2046,(R Z6261 u16 16),Z2046,Z2046⟩,⟨(R (R Z2759 u22 22) u62 62),Z7680,(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z335,(R Z4250 u127 127),Z335,Z335⟩,⟨Z1381,(R Z5267 u127 127),Z1381,Z1381⟩,⟨Z2201,(R Z6844 u92 92),Z2201,Z2201⟩,(R u113 Z2924 113)⟩,⟨⟨Z512,(R (R Z4737 u23 23) u87 87),Z512,Z512⟩,⟨(R Z1619 u87 87),(R (R Z5553 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2317 109),Z7149,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z774,(R Z4936 u127 127),Z774,Z774⟩,⟨Z1869,Z5763,Z1869,Z1869⟩,⟨(R u49 Z2527 49),(R Z7347 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4010,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1145 u94 94),(R Z5144 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2062,(R Z6548 u92 92),Z2062,Z2062⟩,⟨Z2783,(R Z7748 u92 92),Z2783,Z2783⟩⟩,⟨⟨Z365,(R (R Z4396 u23 23) u87 87),Z365,Z365⟩,⟨(R Z1411 u92 92),(R (R (R Z5427 u22 22) u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2228 107),Z6895,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z586 u16 16),(R Z4810 u22 22),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5576 u23 23) u87 87) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 Z2336 45),Z7227,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3375⟩,⟨⟨(R Z829 u78 78),(R (R Z4975 u23 23) u87 87),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u45 Z1892 45),(R Z5787 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2575,(R Z7385 u16 16),Z2575,Z2575⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z972 84),Z5051,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1980,(R Z5859 u127 127),Z1980,Z1980⟩,⟨(R u84 Z2661 84),Z7483,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4133 u23 23) u78 78) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1255 26),(R (R Z5177 u78 78) u127 127),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2089,(R Z6765 u16 16),Z2089,Z2089⟩,Z2844⟩,⟨⟨Z397,Z4560,Z397,Z397⟩,⟨Z1507,(R (R Z5522 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u43 Z2250 43),Z6986,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u45 Z622 45),Z4864,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1780,(R Z5671 u127 127),Z1780,Z1780⟩,⟨(R (R Z2460 u16 16) u64 64),Z7284,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3829,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z5098 u22 22) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z2020,(R Z6194 u92 92),Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R Z7648 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,(R (R Z4188 u78 78) u127 127),Z289,Z289⟩,⟨(R u26 Z1317 26),(R (R Z5227 u23 23) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6808 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z2874 128)⟩,⟨⟨(R u26 Z471 26),(R Z4620 u127 127),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1576,(R (R Z5539 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u45 Z2301 45),(R Z7063 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 (R u126 Z3196 126) 128)⟩,⟨⟨(R Z748 u16 16),(R Z4911 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,(R Z5746 u127 127),Z1849,Z1849⟩,⟨(R u113 Z2512 113),(R Z7327 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3882,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,(R Z5129 u78 78),Z1122,Z1122⟩,⟨Z2050,(R Z6272 u16 16),Z2050,Z2050⟩,⟨Z2764,(R Z7692 u92 92),Z2764,Z2764⟩⟩,⟨⟨Z348,(R Z4357 u22 22),Z348,Z348⟩,⟨Z1385,Z5273,Z1385,Z1385⟩,⟨Z2206,Z6857,Z2206,Z2206⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z522 43),(R Z4757 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5560 u23 23) u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 Z2322 109),(R Z7177 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨Z809,(R Z4960 u22 22),Z809,Z809⟩,⟨Z1876,Z5769,Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R (R Z7356 u16 16) u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4032,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1221,(R Z5149 u78 78),Z1221,Z1221⟩,⟨Z2066,Z6674,Z2066,Z2066⟩,⟨Z2793,(R Z7756 u92 92),Z2793,Z2793⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4408 u23 23) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1417 26),(R Z5449 u22 22),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u107 Z2233 107),Z6911,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z590 u16 16),(R (R Z4817 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1731,(R (R Z5581 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u126 (R u109 Z2358 109) 126),Z7234,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4999,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1925 109),Z5793,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R Z7392 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z883,Z5012,Z883,Z883⟩,⟨Z1943,Z5807,Z1943,Z1943⟩,⟨(R u113 Z2613 113),Z7441,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4068 u23 23) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1238 84),(R Z5154 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2077,(R Z6715 u16 16),Z2077,Z2077⟩,⟨Z2816,Z7797,Z2816,Z2816⟩⟩,⟨⟨Z381,Z4484,Z381,Z381⟩,⟨(R u26 Z1426 26),(R Z5460 u22 22),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2238 107),(R Z6921 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3047 u127 127)⟩,⟨⟨Z602,Z4838,Z602,Z602⟩,⟨Z1755,Z5655,Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7242,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1019 84),(R Z5062 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1988,Z6006,Z1988,Z1988⟩,⟨(R u84 Z2670 84),(R Z7591 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z249,(R Z4148 u78 78),Z249,Z249⟩,⟨(R Z1301 u90 90),(R Z5184 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2094,(R Z6771 u16 16),Z2094,Z2094⟩,Z2853⟩,⟨⟨Z403,Z4570,Z403,Z403⟩,⟨(R Z1515 u94 94),(R (R Z5527 u23 23) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2271 107),(R Z6997 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u109 Z659 109),Z4872,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1792 43),(R Z5701 u127 127),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u128 Z2481 128),(R Z7299 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3859,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R Z5105 u23 23) u78 78) u87 87),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2028,(R Z6244 u16 16),Z2028,Z2028⟩,⟨(R u113 Z2725 113),Z7668,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,Z4220,Z309,Z309⟩,⟨(R u26 Z1323 26),(R (R (R Z5234 u23 23) u87 87) u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2176,Z6824,Z2176,Z2176⟩,Z2882⟩,⟨⟨Z500,Z4676,Z500,Z500⟩,⟨Z1585,(R (R Z5545 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u45 Z2310 45),Z7112,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z753,(R Z4916 u78 78),Z753,Z753⟩,⟨Z1859,Z5755,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R Z7337 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3579⟩⟩,⟨⟨⟨Z152,Z3976,Z152,Z152⟩,⟨Z1131,(R Z5134 u78 78),Z1131,Z1131⟩,⟨Z2055,Z6330,Z2055,Z2055⟩,⟨Z2773,Z7724,Z2773,Z2773⟩⟩,⟨⟨Z353,(R (R Z4382 u23 23) u87 87),Z353,Z353⟩,⟨Z1401,(R (R (R Z5420 u22 22) u23 23) u87 87),Z1401,Z1401⟩,⟨(R u43 Z2221 43),Z6871,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u126 Z2978 126)⟩,⟨⟨(R u107 Z548 107),(R Z4763 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 Z1636 30),(R (R Z5566 u23 23) u87 87),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2327 109),(R Z7186 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3327⟩,⟨⟨Z820,(R (R Z4968 u23 23) u87 87),Z820,Z820⟩,⟨Z1884,Z5775,Z1884,Z1884⟩,⟨(R u113 Z2553 113),(R Z7371 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u90 90),Z5016,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1962,Z5818,Z1962,Z1962⟩,⟨Z2626,(R Z7450 u92 92),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z206 1),Z4092,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1243,(R Z5165 u78 78),Z1243,Z1243⟩,⟨Z2081,(R Z6732 u16 16),Z2081,Z2081⟩,⟨(R Z2836 u87 87),Z7809,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨(R u30 Z1467 30),(R Z5494 u22 22),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2243 43),(R Z6927 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z612 u92 92),Z4855,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1770,Z5663,Z1770,Z1770⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7252 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1027 84),(R Z5067 u78 78),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1994,(R Z6108 u16 16),Z1994,Z1994⟩,⟨Z2675,Z7637,Z2675,Z2675⟩⟩,⟨⟨(R Z272 u22 22),(R Z4160 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1306,(R (R (R Z5208 u22 22) u23 23) u87 87),Z1306,Z1306⟩,⟨Z2099,(R Z6775 u16 16),Z2099,Z2099⟩,(R Z2864 u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4585 u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 (R u26 Z1520 26) 30),(R (R Z5532 u23 23) u87 87),(R u30 (R u26 Z1520 26) 30),(R u30 (R u26 Z1520 26) 30)⟩,⟨(R u107 Z2276 107),Z7024,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z665 u78 78),Z4884,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1819 107),Z5713,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),(R Z7305 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3863,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1076,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨Z2038,(R Z6252 u16 16),Z2038,Z2038⟩,⟨Z2746,Z7676,Z2746,Z2746⟩⟩,⟨⟨Z330,Z4240,Z330,Z330⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2197,(R Z6841 u92 92),Z2197,Z2197⟩,Z2889⟩,⟨⟨(R Z509 u90 90),(R Z4708 u127 127),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1601,(R (R (R Z5550 u23 23) u87 87) u127 127),Z1601,Z1601⟩,⟨(R u109 Z2314 109),(R Z7133 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z767,(R Z4922 u22 22),Z767,Z767⟩,⟨Z1864,(R Z5760 u127 127),Z1864,Z1864⟩,⟨(R u49 Z2523 49),(R Z7341 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4004,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1140,(R Z5139 u78 78),Z1140,Z1140⟩,⟨Z2059,Z6478,Z2059,Z2059⟩,⟨(R u126 Z2777 126),(R Z7744 u92 92),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z359,(R (R Z4390 u23 23) u87 87),Z359,Z359⟩,⟨(R Z1408 u92 92),(R (R (R Z5424 u22 22) u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2225 43),(R Z6885 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 Z2989 126)⟩,⟨⟨(R u107 Z557 107),(R (R Z4770 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u128 Z1661 128),(R (R Z5572 u23 23) u87 87),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 Z2331 45),Z7196,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3339⟩,⟨⟨(R Z825 u78 78),(R (R Z4972 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1888,(R Z5782 u127 127),Z1888,Z1888⟩,⟨(R u113 Z2557 113),(R Z7377 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z5028 u127 127),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1970,Z5840,Z1970,Z1970⟩,⟨(R Z2651 u20 20),Z7476,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4122 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1247,(R (R Z5171 u78 78) u127 127),Z1247,Z1247⟩,⟨Z2086,(R Z6754 u92 92),Z2086,Z2086⟩,⟨Z2840,Z7843,Z2840,Z2840⟩⟩,⟨⟨Z392,(R Z4552 u127 127),Z392,Z392⟩,⟨Z1503,(R Z5503 u22 22),Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z6940,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 Z3079 128)⟩,⟨⟨(R Z616 u92 92),Z4860,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1775,Z5667,Z1775,Z1775⟩,⟨(R Z2457 u16 16),Z7278,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R Z5072 u78 78) u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z2008,(R Z6172 u16 16),Z2008,Z2008⟩,⟨(R u49 Z2694 49),(R Z7644 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z283,(R Z4172 u78 78),Z283,Z283⟩,⟨(R u30 (R u26 Z1312 26) 30),(R (R Z5223 u23 23) u87 87),(R u30 (R u26 Z1312 26) 30),(R u30 (R u26 Z1312 26) 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6787,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2869⟩,⟨⟨(R u65 Z449 65),Z4596,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1572,(R (R Z5536 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 Z2298 45),(R (R Z7058 u16 16) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u128 (R u126 Z3185 126) 128)⟩,⟨⟨Z741,(R (R (R Z4907 u23 23) u78 78) u87 87),Z741,Z741⟩,⟨Z1833,Z5729,Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R Z7321 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1090 u87 87),(R (R (R (R Z5114 u23 23) u78 78) u87 87) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2047,(R Z6262 u16 16),Z2047,Z2047⟩,⟨(R (R Z2760 u22 22) u62 62),Z7682,(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z341,(R Z4252 u127 127),Z341,Z341⟩,⟨Z1382,Z5269,Z1382,Z1382⟩,⟨Z2202,(R Z6845 u92 92),Z2202,Z2202⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z516 43),(R Z4751 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R Z5554 u23 23) u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 Z2319 109),Z7158,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨Z775,(R (R (R Z4952 u22 22) u23 23) u87 87),Z775,Z775⟩,⟨Z1870,Z5764,Z1870,Z1870⟩,⟨(R u49 Z2528 49),(R Z7349 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3632⟩⟩,⟨⟨⟨Z178,Z4012,Z178,Z178⟩,⟨(R Z1146 u94 94),(R Z5145 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2063,(R Z6562 u92 92),Z2063,Z2063⟩,⟨Z2787,(R Z7750 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z366,(R (R Z4400 u23 23) u87 87),Z366,Z366⟩,⟨Z1412,(R (R (R Z5428 u22 22) u23 23) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z6898,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z587 u16 16),(R (R Z4814 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5577 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2338 45),(R Z7228 u92 92),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4976 u23 23) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1913,Z5789,Z1913,Z1913⟩,⟨(R u49 Z2576 49),(R Z7386 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5053 u127 127),Z982,Z982⟩,⟨Z1981,(R Z5861 u127 127),Z1981,Z1981⟩,⟨Z2662,(R Z7523 u92 92),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5178 u78 78),Z1292,Z1292⟩,⟨Z2090,(R Z6766 u16 16),Z2090,Z2090⟩,Z2846⟩,⟨⟨Z399,Z4561,Z399,Z399⟩,⟨Z1509,(R (R Z5523 u23 23) u87 87),Z1509,Z1509⟩,⟨(R u43 Z2251 43),Z6990,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3092⟩,⟨⟨(R u45 Z628 45),Z4865,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1781,Z5675,Z1781,Z1781⟩,⟨(R u128 Z2475 128),Z7285,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3830,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1040 84) u92 92),(R (R Z5099 u22 22) u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z2021,Z6214,Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R Z7649 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R (R Z4200 u23 23) u87 87),Z292,Z292⟩,⟨(R u30 (R u26 Z1318 26) 30),(R (R Z5229 u23 23) u87 87),(R u30 (R u26 Z1318 26) 30),(R u30 (R u26 Z1318 26) 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6812,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 Z2875 128)⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨Z1578,(R (R (R Z5541 u23 23) u87 87) u127 127),Z1578,Z1578⟩,⟨(R u45 Z2306 45),(R Z7065 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨(R Z749 u16 16),(R Z4912 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,Z5747,Z1850,Z1850⟩,⟨(R u113 Z2513 113),(R Z7332 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,(R Z5130 u78 78),Z1124,Z1124⟩,⟨Z2051,(R Z6274 u16 16),Z2051,Z2051⟩,⟨(R u126 Z2768 126),(R Z7693 u92 92),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4376 u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1397,Z5274,Z1397,Z1397⟩,⟨(R u43 Z2212 43),Z6858,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2942⟩,⟨⟨(R u43 Z531 43),(R Z4758 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5561 u23 23) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 Z2323 109),(R (R Z7178 u16 16) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨Z810,(R Z4961 u22 22),Z810,Z810⟩,⟨Z1877,Z5770,Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4036,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z5150 u78 78),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2067,Z6677,Z2067,Z2067⟩,⟨Z2795,(R Z7757 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4412 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1419,(R Z5451 u22 22),Z1419,Z1419⟩,⟨(R u107 Z2234 107),Z6915,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z591 u16 16),(R (R Z4820 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1742,(R (R (R Z5583 u23 23) u87 87) u127 127),Z1742,Z1742⟩,⟨(R u109 Z2360 109),Z7235,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5001 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1930 109),Z5797,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),Z7428,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3722,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z906 u20 20) u22 22),Z5013,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1955,Z5811,Z1955,Z1955⟩,⟨(R u113 Z2614 113),Z7442,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z189,Z4080,Z189,Z189⟩,⟨(R u84 Z1239 84),(R (R Z5156 u78 78) u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2078,Z6719,Z2078,Z2078⟩,⟨Z2819,Z7798,Z2819,Z2819⟩⟩,⟨⟨Z383,Z4492,Z383,Z383⟩,⟨(R u26 Z1429 26),(R Z5461 u22 22),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2239 107),(R (R Z6922 u16 16) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3052⟩,⟨⟨Z604,Z4839,Z604,Z604⟩,⟨Z1756,Z5658,Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7246,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1021 84),(R Z5063 u78 78),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1990,Z6008,Z1990,Z1990⟩,⟨Z2671,(R Z7593 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z262,(R Z4150 u78 78),Z262,Z262⟩,⟨(R Z1302 u90 90),(R Z5187 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2096,(R Z6772 u16 16),Z2096,Z2096⟩,Z2856⟩,⟨⟨Z404,Z4572,Z404,Z404⟩,⟨(R Z1516 u94 94),(R (R Z5528 u23 23) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2272 107),(R Z6999 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u109 Z660 109),Z4876,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1793 43),Z5710,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2483,(R Z7300 u16 16),Z2483,Z2483⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2029,(R Z6246 u16 16),Z2029,Z2029⟩,⟨(R u113 Z2726 113),Z7673,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z315,Z4224,Z315,Z315⟩,⟨(R u30 (R u26 Z1324 26) 30),Z5247,(R u30 (R u26 Z1324 26) 30),(R u30 (R u26 Z1324 26) 30)⟩,⟨Z2177,(R Z6829 u92 92),Z2177,Z2177⟩,(R u128 Z2883 128)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4680,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1588,(R (R Z5546 u23 23) u87 87),Z1588,Z1588⟩,⟨(R u45 Z2311 45),(R Z7129 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z755,(R Z4917 u78 78),Z755,Z755⟩,⟨Z1860,Z5756,Z1860,Z1860⟩,⟨(R u113 Z2518 113),(R Z7338 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩⟩,⟨⟨⟨Z159,(R Z3980 u78 78),Z159,Z159⟩,⟨Z1133,(R Z5135 u78 78),Z1133,Z1133⟩,⟨Z2056,Z6470,Z2056,Z2056⟩,⟨(R u126 Z2774 126),Z7727,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z354,(R (R Z4384 u23 23) u87 87),Z354,Z354⟩,⟨Z1403,(R (R (R Z5421 u22 22) u23 23) u87 87),Z1403,Z1403⟩,⟨(R u43 Z2222 43),Z6872,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z2983 126)⟩,⟨⟨(R u107 Z551 107),(R Z4764 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5567 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2328 109),Z7191,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3328⟩,⟨⟨Z821,(R (R Z4969 u23 23) u87 87),Z821,Z821⟩,⟨Z1885,Z5776,Z1885,Z1885⟩,⟨(R u113 Z2554 113),(R Z7372 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5017,Z936,Z936⟩,⟨Z1964,Z5819,Z1964,Z1964⟩,⟨Z2628,(R Z7451 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1244 84),(R Z5166 u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2082,Z6736,Z2082,Z2082⟩,⟨(R (R Z2837 u87 87) u127 127),Z7833,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z388,Z4532,Z388,Z388⟩,⟨(R u30 Z1468 30),(R Z5499 u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2244 43),(R Z6928 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z613,Z4856,Z613,Z613⟩,⟨Z1771,Z5664,Z1771,Z1771⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7255 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1028 84),(R Z5068 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1995,Z6140,Z1995,Z1995⟩,⟨Z2681,Z7638,Z2681,Z2681⟩⟩,⟨⟨(R Z273 u22 22),(R Z4166 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u30 (R u26 Z1308 26) 30),(R Z5210 u22 22),(R u30 (R u26 Z1308 26) 30),(R u30 (R u26 Z1308 26) 30)⟩,⟨Z2100,(R Z6776 u16 16),Z2100,Z2100⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z440 65),(R Z4587 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1522 30),(R (R Z5533 u23 23) u87 87),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2277 107),Z7025,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u30 Z688 30),Z4885,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u107 Z1827 107),Z5714,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),(R Z7308 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1077,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1077,Z1077⟩,⟨Z2043,(R (R Z6254 u16 16) u92 92),Z2043,Z2043⟩,⟨(R (R Z2756 u22 22) u62 62),Z7678,(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨Z331,Z4242,Z331,Z331⟩,⟨Z1362,Z5263,Z1362,Z1362⟩,⟨Z2199,(R Z6842 u92 92),Z2199,Z2199⟩,Z2893⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4720 u127 127),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1604,(R (R Z5551 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u109 Z2315 109),(R Z7134 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z772,(R (R Z4923 u23 23) u87 87),Z772,Z772⟩,⟨Z1866,Z5761,Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4006,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1142 u94 94),(R Z5141 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2060,Z6482,Z2060,Z2060⟩,⟨(R u126 Z2778 126),(R Z7745 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z360,(R (R Z4392 u23 23) u87 87),Z360,Z360⟩,⟨(R Z1409 u92 92),(R (R (R Z5425 u22 22) u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2226 107),Z6889,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z4799 u22 22) u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u128 Z1671 128),(R (R Z5573 u23 23) u87 87),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u45 Z2333 45),Z7197,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3353⟩,⟨⟨(R Z826 u78 78),(R (R Z4973 u23 23) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1889,Z5783,Z1889,Z1889⟩,⟨(R u113 Z2558 113),(R Z7383 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z970 84),Z5033,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1973,Z5843,Z1973,Z1973⟩,⟨(R Z2652 u20 20),Z7477,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4124 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1251 u87 87),(R Z5173 u78 78),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2087,Z6758,Z2087,Z2087⟩,⟨Z2841,Z7846,Z2841,Z2841⟩⟩,⟨⟨Z394,Z4554,Z394,Z394⟩,⟨Z1504,(R (R Z5507 u22 22) u127 127),Z1504,Z1504⟩,⟨(R u43 Z2248 43),(R Z6972 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z617 u92 92),Z4861,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1778,Z5668,Z1778,Z1778⟩,⟨(R (R Z2458 u16 16) u64 64),Z7280,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1037 84) u92 92),(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z2017,Z6174,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z7646 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,(R Z4176 u78 78),Z285,Z285⟩,⟨(R u30 (R u26 Z1313 26) 30),(R (R Z5224 u23 23) u87 87),(R u30 (R u26 Z1313 26) 30),(R u30 (R u26 Z1313 26) 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6796 u92 92),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u128 Z2871 128)⟩,⟨⟨Z455,Z4600,Z455,Z455⟩,⟨Z1573,(R (R Z5537 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2299 45),(R Z7060 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u126 Z3186 126) 128)⟩,⟨⟨(R Z746 u16 16),(R Z4909 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,Z5743,Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R Z7324 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1091 u87 87),(R Z5127 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2048,(R Z6264 u16 16),Z2048,Z2048⟩,⟨(R u126 Z2762 126),Z7683,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z344,(R (R (R Z4314 u22 22) u23 23) u87 87),Z344,Z344⟩,⟨Z1383,Z5271,Z1383,Z1383⟩,⟨Z2203,(R Z6846 u92 92),Z2203,Z2203⟩,(R u113 Z2930 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z4753 u22 22) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1621 u127 127),(R (R Z5555 u23 23) u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 Z2320 109),Z7160,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3308 128)⟩,⟨⟨Z776,(R Z4954 u22 22),Z776,Z776⟩,⟨Z1874,(R Z5767 u127 127),Z1874,Z1874⟩,⟨(R u49 Z2529 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4016,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1147 u94 94),(R (R Z5147 u78 78) u127 127),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2064,Z6620,Z2064,Z2064⟩,⟨Z2789,(R Z7754 u92 92),Z2789,Z2789⟩⟩,⟨⟨Z369,(R (R Z4402 u23 23) u87 87),Z369,Z369⟩,⟨(R u26 Z1414 26),(R (R (R (R Z5430 u22 22) u23 23) u87 87) u127 127),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2230 107),(R Z6901 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z588 u16 16),(R (R Z4815 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5578 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2356 109),Z7232,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4978 u23 23) u87 87) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1918 109),Z5791,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R Z7388 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3769,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z988 u87 87),(R Z5055 u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1982,Z5863,Z1982,Z1982⟩,⟨(R u84 Z2663 84),(R Z7525 u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,(R Z5180 u78 78),Z1293,Z1293⟩,⟨Z2091,(R Z6767 u16 16),Z2091,Z2091⟩,Z2847⟩,⟨⟨Z400,Z4562,Z400,Z400⟩,⟨Z1510,(R (R Z5524 u23 23) u87 87),Z1510,Z1510⟩,⟨(R u43 Z2252 43),(R Z6994 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u45 Z631 45),Z4868,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨(R u128 Z2477 128),Z7287,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3831,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (R (R Z5101 u22 22) u78 78) u127 127),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z2022,Z6226,Z2022,Z2022⟩,⟨(R u113 Z2718 113),(R Z7650 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4206,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u30 (R u26 Z1319 26) 30),(R (R Z5230 u23 23) u87 87),(R u30 (R u26 Z1319 26) 30),(R u30 (R u26 Z1319 26) 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6819 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u26 Z475 26),Z4628,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1579,(R (R Z5542 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2307 45),Z7089,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨Z750,(R Z4913 u78 78),Z750,Z750⟩,⟨Z1853,(R Z5751 u127 127),Z1853,Z1853⟩,⟨(R u113 Z2514 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3884,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1125,(R Z5131 u78 78),Z1125,Z1125⟩,⟨Z2052,(R Z6278 u16 16),Z2052,Z2052⟩,⟨(R u126 Z2769 126),(R Z7694 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4378 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1398,(R Z5276 u127 127),Z1398,Z1398⟩,⟨(R u43 Z2213 43),Z6863,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2946⟩,⟨⟨(R u107 Z542 107),(R Z4759 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1625,(R (R Z5562 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2324 109),(R Z7182 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3320⟩,⟨⟨Z811,(R Z4962 u22 22),Z811,Z811⟩,⟨Z1878,Z5771,Z1878,Z1878⟩,⟨(R u113 Z2550 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4048 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z5151 u78 78),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2068,Z6678,Z2068,Z2068⟩,⟨Z2801,(R Z7759 u92 92),Z2801,Z2801⟩⟩,⟨⟨(R Z378 u16 16),(R (R (R Z4420 u23 23) u87 87) u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1420,(R (R Z5453 u22 22) u127 127),Z1420,Z1420⟩,⟨(R u107 Z2235 107),(R Z6917 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3035 107)⟩,⟨⟨Z592,(R (R Z4821 u23 23) u87 87),Z592,Z592⟩,⟨Z1743,(R (R (R Z5585 u23 23) u87 87) u127 127),Z1743,Z1743⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7236,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3433⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5002,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1931 109),Z5798,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),(R Z7434 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3733,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z921 84),Z5014,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1956,(R Z5813 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z7445 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z4084,Z194,Z194⟩,⟨(R u84 Z1240 84),(R Z5157 u78 78),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2079,(R Z6721 u92 92),Z2079,Z2079⟩,⟨(R Z2834 u127 127),Z7803,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z384,(R Z4512 u127 127),Z384,Z384⟩,⟨Z1432,(R (R Z5463 u22 22) u127 127),Z1432,Z1432⟩,⟨(R u107 Z2240 107),(R Z6924 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3067⟩,⟨⟨Z606,Z4849,Z606,Z606⟩,⟨Z1768,Z5660,Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7249 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3810,Z35,Z35⟩,⟨(R u84 Z1022 84),(R Z5064 u78 78),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1991,(R Z6038 u16 16),Z1991,Z1991⟩,⟨(R u84 Z2673 84),(R Z7594 u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4152 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1304 u90 90),(R (R Z5189 u78 78) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2097,(R Z6773 u16 16),Z2097,Z2097⟩,Z2859⟩,⟨⟨Z405,Z4574,Z405,Z405⟩,⟨(R Z1517 u94 94),(R (R Z5529 u23 23) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2273 107),Z7010,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z663 109),Z4878,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1815 107),Z5711,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2490 49),(R Z7301 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3506⟩⟩,⟨⟨⟨Z87,Z3861,Z87,Z87⟩,⟨(R Z1067 u22 22),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2032,(R Z6248 u16 16),Z2032,Z2032⟩,⟨Z2731,Z7674,Z2731,Z2731⟩⟩,⟨⟨Z318,Z4232,Z318,Z318⟩,⟨(R u30 (R u26 Z1325 26) 30),Z5255,(R u30 (R u26 Z1325 26) 30),(R u30 (R u26 Z1325 26) 30)⟩,⟨Z2178,Z6833,Z2178,Z2178⟩,(R u128 Z2884 128)⟩,⟨⟨(R Z507 u78 78),(R Z4692 u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1591,(R (R Z5547 u23 23) u87 87),Z1591,Z1591⟩,⟨(R u45 Z2312 45),(R Z7131 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3237⟩,⟨⟨Z758,(R Z4918 u78 78),Z758,Z758⟩,⟨Z1862,Z5757,Z1862,Z1862⟩,⟨(R u113 Z2519 113),(R Z7339 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3984,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1134,(R (R Z5137 u78 78) u127 127),Z1134,Z1134⟩,⟨Z2057,Z6472,Z2057,Z2057⟩,⟨(R u126 Z2775 126),(R Z7742 u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z356,(R (R Z4386 u23 23) u87 87),Z356,Z356⟩,⟨Z1404,(R (R (R Z5422 u22 22) u23 23) u87 87),Z1404,Z1404⟩,⟨(R u43 Z2223 43),Z6874,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u126 Z2984 126)⟩,⟨⟨(R u107 Z554 107),(R Z4765 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1659,(R (R Z5568 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2329,(R Z7192 u92 92),Z2329,Z2329⟩,Z3335⟩,⟨⟨Z822,(R (R Z4970 u23 23) u87 87),Z822,Z822⟩,⟨Z1886,(R Z5778 u127 127),Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R Z7373 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z5018,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1965,Z5828,Z1965,Z1965⟩,⟨Z2633,Z7474,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z225 65),Z4108,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z1245 84),(R Z5167 u78 78),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2084,(R Z6738 u92 92),Z2084,Z2084⟩,⟨(R (R Z2838 u87 87) u127 127),Z7834,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z389,Z4536,Z389,Z389⟩,⟨(R u30 Z1471 30),(R Z5500 u22 22),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2245 43),(R Z6929 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z614 u92 92),(R Z4858 u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1772,Z5665,Z1772,Z1772⟩,⟨Z2435,Z7272,Z2435,Z2435⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1031 84),(R Z5069 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1996,Z6148,Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z7639,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z4168 u78 78),Z276,Z276⟩,⟨(R u26 Z1309 26),(R Z5217 u22 22),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2101,(R Z6777 u16 16),Z2101,Z2101⟩,(R Z2866 u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4588 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 (R u26 Z1525 26) 30),(R (R Z5534 u23 23) u87 87),(R u30 (R u26 Z1525 26) 30),(R u30 (R u26 Z1525 26) 30)⟩,⟨(R u107 Z2278 107),(R Z7054 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z693 u16 16),Z4894,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1828 107),(R Z5716 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),(R Z7314 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1088,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1088,Z1088⟩,⟨Z2044,(R (R Z6256 u16 16) u92 92),Z2044,Z2044⟩,⟨(R (R Z2758 u22 22) u62 62),Z7679,(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨Z333,Z4244,Z333,Z333⟩,⟨Z1365,Z5265,Z1365,Z1365⟩,⟨Z2200,(R Z6843 u92 92),Z2200,Z2200⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4733 u78 78),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1610,(R (R Z5552 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u109 Z2316 109),Z7146,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z773,Z4934,Z773,Z773⟩,⟨Z1867,Z5762,Z1867,Z1867⟩,⟨(R u49 Z2526 49),(R Z7345 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩⟩,⟨⟨⟨Z176,Z4008,Z176,Z176⟩,⟨(R Z1143 u94 94),(R Z5143 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2061,(R Z6540 u92 92),Z2061,Z2061⟩,⟨(R u126 Z2780 126),(R Z7746 u92 92),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z363,(R (R Z4394 u23 23) u87 87),Z363,Z363⟩,⟨(R Z1410 u92 92),(R (R (R Z5426 u22 22) u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6891 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2999⟩,⟨⟨Z565,(R Z4801 u22 22),Z565,Z565⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5574 u23 23) u87 87),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u45 Z2334 45),Z7200,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3372⟩,⟨⟨(R Z827 u78 78),(R (R Z4974 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1890,(R Z5785 u127 127),Z1890,Z1890⟩,⟨Z2574,(R Z7384 u16 16),Z2574,Z2574⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z971 84),(R Z5050 u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1976,Z5857,Z1976,Z1976⟩,⟨Z2660,Z7481,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4132 u22 22) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,(R Z5174 u78 78),Z1254,Z1254⟩,⟨Z2088,Z6761,Z2088,Z2088⟩,Z2843⟩,⟨⟨Z395,Z4556,Z395,Z395⟩,⟨Z1506,(R (R Z5521 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u43 Z2249 43),Z6976,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u128 Z3089 128)⟩,⟨⟨Z618,Z4863,Z618,Z618⟩,⟨Z1779,Z5669,Z1779,Z1779⟩,⟨(R (R Z2459 u16 16) u64 64),Z7283,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3828,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1038 84),(R (R Z5093 u22 22) u78 78),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z2018,Z6190,Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R Z7647 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z286,(R (R Z4186 u78 78) u127 127),Z286,Z286⟩,⟨(R u30 (R u26 Z1314 26) 30),(R (R Z5225 u23 23) u87 87),(R u30 (R u26 Z1314 26) 30),(R u30 (R u26 Z1314 26) 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6800,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2872⟩,⟨⟨Z459,Z4608,Z459,Z459⟩,⟨Z1575,(R (R Z5538 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R Z7062 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u126 Z3195 126) 128)⟩,⟨⟨(R Z747 u16 16),(R Z4910 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1847,Z5744,Z1847,Z1847⟩,⟨(R u113 Z2511 113),(R Z7326 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1094 u87 87),(R Z5128 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2049,(R Z6270 u16 16),Z2049,Z2049⟩,⟨Z2763,(R Z7689 u92 92),Z2763,Z2763⟩⟩,⟨⟨(R Z347 u87 87),(R Z4321 u22 22),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1384,Z5272,Z1384,Z1384⟩,⟨Z2204,Z6856,Z2204,Z2204⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z5556 u23 23) u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u109 Z2321 109),(R Z7173 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3309 128)⟩,⟨⟨Z808,(R Z4957 u22 22),Z808,Z808⟩,⟨Z1875,Z5768,Z1875,Z1875⟩,⟨(R u49 Z2530 49),(R (R Z7355 u16 16) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,⟨Z1201,(R Z5148 u78 78),Z1201,Z1201⟩,⟨Z2065,Z6662,Z2065,Z2065⟩,⟨Z2790,(R Z7755 u92 92),Z2790,Z2790⟩⟩,⟨⟨Z372,(R (R Z4404 u23 23) u87 87),Z372,Z372⟩,⟨(R u26 Z1416 26),(R Z5443 u22 22),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2232 107),(R Z6907 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z589,(R (R Z4816 u23 23) u87 87),Z589,Z589⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5580 u23 23) u87 87) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2357 109),Z7233,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4992,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1924 109),Z5792,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),(R Z7389 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3773,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1016 84),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1984,(R Z5990 u92 92),Z1984,Z1984⟩,⟨(R u84 Z2664 84),(R Z7528 u92 92),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z244,(R Z4142 u78 78),Z244,Z244⟩,⟨Z1296,(R (R Z5182 u78 78) u127 127),Z1296,Z1296⟩,⟨Z2092,(R Z6768 u16 16),Z2092,Z2092⟩,Z2850⟩,⟨⟨Z401,Z4563,Z401,Z401⟩,⟨(R Z1513 u94 94),(R (R Z5525 u23 23) u87 87),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6995 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u45 Z634 45),Z4869,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,Z5682,Z1784,Z1784⟩,⟨(R u128 Z2478 128),(R Z7296 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨Z2025,(R Z6236 u16 16),Z2025,Z2025⟩,⟨(R u113 Z2719 113),Z7661,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4208,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 (R u26 Z1320 26) 30),(R (R Z5231 u23 23) u87 87),(R u30 (R u26 Z1320 26) 30),(R u30 (R u26 Z1320 26) 30)⟩,⟨Z2155,Z6822,Z2155,Z2155⟩,Z2878⟩,⟨⟨(R u26 Z478 26),Z4636,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1582,(R (R Z5543 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z7101,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z751,(R Z4914 u78 78),Z751,Z751⟩,⟨Z1856,Z5753,Z1856,Z1856⟩,⟨(R u113 Z2515 113),(R Z7335 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩,⟨⟨⟨Z139,Z3885,Z139,Z139⟩,⟨Z1127,(R Z5132 u78 78),Z1127,Z1127⟩,⟨Z2053,(R Z6284 u16 16),Z2053,Z2053⟩,⟨(R u126 Z2771 126),(R Z7695 u92 92),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4380 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1399,(R Z5311 u127 127),Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z6869,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u26 Z2962 26)⟩,⟨⟨(R u107 Z545 107),(R Z4760 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1626 30),(R (R Z5563 u23 23) u87 87),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2325 109),(R Z7184 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3322⟩,⟨⟨Z812,(R (R Z4965 u22 22) u127 127),Z812,Z812⟩,⟨Z1879,(R Z5773 u127 127),Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R (R Z7359 u16 16) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩⟩,⟨⟨⟨Z185,(R Z4052 u78 78),Z185,Z185⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z5152 u78 78),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2069,Z6690,Z2069,Z2069⟩,⟨Z2804,(R Z7760 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R Z379 u16 16),Z4476,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1423,(R Z5455 u22 22),Z1423,Z1423⟩,⟨(R u107 Z2236 107),(R Z6918 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3041 107)⟩,⟨⟨Z593,(R (R Z4823 u23 23) u87 87),Z593,Z593⟩,⟨Z1744,Z5653,Z1744,Z1744⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7238 u92 92),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1936 109),Z5804,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2605 113),Z7436,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30237 ok30237)
