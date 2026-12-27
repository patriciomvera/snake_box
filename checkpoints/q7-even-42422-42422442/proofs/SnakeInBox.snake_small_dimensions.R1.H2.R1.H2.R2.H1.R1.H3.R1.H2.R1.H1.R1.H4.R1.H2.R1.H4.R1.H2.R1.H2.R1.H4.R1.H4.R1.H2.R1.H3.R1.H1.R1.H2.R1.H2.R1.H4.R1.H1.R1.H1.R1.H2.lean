import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s17021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 792723698397610020) (lf 57349) (lf 57349)) (lf 101717107957927) (lf 15906676901) (lf 3211625)) (node (lf 2885787659) (lf 15503794375) (lf 15906676909) (lf 1144021519950659638)) (node (lf 1026915284114751620) (lf 131405666967755) (lf 1693419988264484952) (lf 14227767342)) (node (lf 792728653582860428) (lf 6510288981) (lf 3178789) (lf 954873079682203720))) (node (node (node (lf 2483101701) (lf 1071950177185005610) (lf 2483101701) (lf 2483101701)) (lf 94905178124558541550665754) (lf 16577847527) (lf 3252619)) (node (lf 13758472331) (lf 128107132035271) (lf 139654017663182) (lf 116561319559252)) (node (lf 26940786663433) (lf 53331750395977) (lf 2056379) (lf 112162668904506)) (node (lf 34637770743847) (lf 1007699) (lf 3457327) (lf 116010826154026))) (node (node (node (lf 13221798021) (lf 134152767569980) (lf 13221798021) (lf 13221798021)) (lf 69823216705583) (lf 128108608430249) (lf 1335342)) (node (lf 14295408773) (lf 8560262142083443753096) (lf 16443662515) (lf 13422362648)) (node (lf 128104447402121) (lf 1728659) (lf 14093884496544365527102) (lf 13422559304)) (node (lf 11216124835161333678120) (lf 876645) (lf 3506497) (lf 116011631575108))) (node (node (lf 13356032135) (lf 1663171) (lf 15906726091) (lf 13086605336)) (node (lf 1564815) (lf 130305886871749) (lf 8121147447) (lf 12215222326)) (node (lf 129205167038635) (lf 778263) (lf 3211529) (lf 136353669906516)) (node (lf 4094058517) (lf 7315726437) (lf 3391829) (lf 140746884087820)))) (node (node (node (node (lf 1106053) (lf 1098979475154960420) (lf 1106053) (lf 1106053)) (lf 105015642742935) (lf 1892455) (lf 3178861)) (node (lf 13624254603) (lf 57729259987013) (lf 69826572574799) (lf 102265521045562)) (node (lf 88859811084653856798556166) (lf 131405532717199) (lf 141303956283577) (lf 17046683694)) (node (lf 1062944631225090188) (lf 6510288969) (lf 3326245) (lf 950340894765252622))) (node (node (node (lf 2483200005) (lf 1044936280431722544) (lf 2483200005) (lf 2483200005)) (lf 137451705688242) (lf 15503777959) (lf 3449251)) (node (lf 918828891447050372) (lf 128107668906181) (lf 62129856946257) (lf 1144030866671910996)) (node (lf 57727649128485) (lf 12396716473473078771784) (lf 16846315707) (lf 136351925076026)) (node (lf 61027123585067) (lf 16778936522) (lf 3309873) (lf 950373881993625642))) (node (node (node (lf 2617319431) (lf 140750239547452) (lf 2617319431) (lf 2617319431)) (lf 17114325179) (lf 1117020816129425608) (lf 13087752250)) (node (lf 3691192343) (lf 15772262603) (lf 2007157) (lf 917528)) (node (lf 101716168319113) (lf 102762089264516544363790356) (lf 140204578824383) (lf 113263388508236)) (node (lf 1450152) (lf 1892581) (lf 3227973) (lf 134154579509308))) (node (node (lf 9740205152082650513412) (lf 97926681115941660810297348) (lf 16040943787) (lf 116561319460888)) (node (lf 352291) (lf 130306155323533) (lf 16712130803) (lf 13691617356)) (node (lf 8633913990596238000266) (lf 103367511432038938879508502) (lf 3178765) (lf 17046683744)) (node (lf 7852154901) (lf 7852630117) (lf 3490135) (lf 936826793187835918)))) (node (node (node (node (lf 1138823) (lf 828759099599880230) (lf 1138823) (lf 1138823)) (lf 136901614297257) (lf 7047274535) (lf 3342701)) (node (lf 1155085) (lf 57730333745221) (lf 69826438094895) (lf 109964249792584)) (node (lf 1035927981128999074) (lf 1071971074416656526) (lf 9445854497302812360920) (lf 112162400469046)) (node (lf 26941189349391) (lf 8120901657) (lf 3309863) (lf 116008409333780))) (node (node (node (lf 10000343173) (lf 1098975073886765104) (lf 10000343173) (lf 10000343173)) (lf 1564735) (lf 108807751488355205487820872) (lf 3416479)) (node (lf 13892706443) (lf 119311039013001) (lf 62129856716849) (lf 136352529055856)) (node (lf 101716168335525) (lf 14027440332) (lf 17248985325) (lf 14227767360)) (node (lf 61026049777679) (lf 794719) (lf 3359031) (lf 1098994318964588586))) (node (node (node (lf 4765048839) (lf 140751447654460) (lf 4765048839) (lf 4765048839)) (lf 175926223028284) (lf 1117020816129196200) (lf 1335392)) (node (lf 1499287) (lf 8634004080183119200394) (lf 16712114419) (lf 102265856147496)) (node (lf 128105521225897) (lf 134704470204565) (lf 1153061708850118846) (lf 136353133035596)) (node (lf 92487031319406406267060242) (lf 1925351) (lf 3375433) (lf 950373883335802942))) (node (node (lf 110512261111943) (lf 117111478853765) (lf 1941613) (lf 136352529055768)) (node (lf 1400995) (lf 1062963875027648652) (lf 17114783987) (lf 1409136)) (node (lf 130304007577771) (lf 1777815) (lf 3326221) (lf 102266124582958)) (node (lf 7852040213) (lf 7852564517) (lf 3440993) (lf 1153011674492731412)))) (node (node (node (node (lf 1335435) (lf 828759099868315690) (lf 1335435) (lf 1335435)) (lf 1531963) (lf 16040927463) (lf 3375473)) (node (lf 147339658502154) (lf 99135754527527676485877768) (lf 140203773452495) (lf 954876383787122766)) (node (lf 1384489) (lf 53331750412365) (lf 8523833403) (lf 136351656640566)) (node (lf 61026184060967) (lf 136354006204616) (lf 3244331) (lf 950373881590972452))) (node (node (node (lf 11074117765) (lf 140749434224690) (lf 11074117765) (lf 11074117765)) (lf 35738356211759) (lf 108807751488355205487591464) (lf 3506559)) (node (lf 945853788350218387) (lf 7969930299079227113608) (lf 62129454063665) (lf 376856)) (node (lf 97318121824393) (lf 696403) (lf 17181868268) (lf 17046683712)) (node (lf 35737416622121) (lf 1585320401457348696) (lf 3350935) (lf 950373882530496562))) (node (node (node (lf 13355786375) (lf 140753863868476) (lf 13355786375) (lf 13355786375)) (lf 565315) (lf 7449960491) (lf 16644333688)) (node (lf 1261056275853262856) (lf 59928820162573) (lf 16443547861) (lf 11275075624)) (node (lf 1400875) (lf 1098995421161226388) (lf 3187075) (lf 13825343566)) (node (lf 1089971177395601554) (lf 1925315) (lf 3440975) (lf 747672308961034248))) (node (node (lf 109962438189190) (lf 8412670170696942895236) (lf 1639371844329701452) (lf 116559171977262)) (node (lf 774711505958748292) (lf 100948774286038799349235726) (lf 16577781943) (lf 12482723886)) (node (lf 97318390243469) (lf 2023623) (lf 3375385) (lf 109957605818414)) (node (lf 34638307581975) (lf 15638241477) (lf 3539297) (lf 101165002358804))))) (node (node (node (node (node (lf 90117) (lf 828760198977306660) (lf 90117) (lf 90117)) (lf 105015777091751) (lf 16443547845) (lf 3228009)) (node (lf 2885804043) (lf 13490512007) (lf 15906480301) (lf 918836589504331834)) (node (lf 30239724216359) (lf 114912858300559) (lf 1693419988130267224) (lf 786478)) (node (lf 1062946280693907620) (lf 5973385289) (lf 3195173) (lf 116009886015530))) (node (node (node (lf 4630585349) (lf 140748897353770) (lf 4630585349) (lf 4630585349)) (lf 105015911276715) (lf 16040911047) (lf 3375481)) (node (lf 11610988677) (lf 128106595147913) (lf 139654017630414) (lf 116559172206676)) (node (lf 57727649128487) (lf 62127843418185) (lf 17114816755) (lf 116560715481146)) (node (lf 25841409253391) (lf 1728715) (lf 3178801) (lf 116009885728810))) (node (node (node (lf 1105927) (lf 17181376572) (lf 1105927) (lf 1105927)) (lf 69823216672815) (lf 136904835899561) (lf 12215148598)) (node (lf 116558232961156) (lf 5302231115) (lf 16577880243) (lf 13690830872)) (node (lf 101716705222821) (lf 1744981) (lf 14093884494345342271550) (lf 13422690376)) (node (lf 1369155862660497448) (lf 876647) (lf 3522881) (lf 134154580066420))) (node (node (lf 7305658333200028598407) (lf 1613893) (lf 15906726059) (lf 102265520603160)) (node (lf 12751913102) (lf 112713566560397) (lf 8523800691) (lf 12483657786)) (node (lf 837764100167843978) (lf 974919) (lf 3227913) (lf 139652204838996)) (node (lf 7852236851) (lf 7852597349) (lf 3539285) (lf 765690006005432334)))) (node (node (node (node (lf 1138821) (lf 936838887815741476) (lf 1138821) (lf 1138821)) (lf 9076653869361651925142) (lf 7449944167) (lf 3195245)) (node (lf 11476787339) (lf 57729259986953) (lf 69826572574767) (lf 1144016570873266234)) (node (lf 88859811120682653817520134) (lf 131405532684431) (lf 136905641238713) (lf 102266795671606)) (node (lf 1062946280693858444) (lf 8120967257) (lf 3162407) (lf 950352989393338382))) (node (node (node (lf 4630683653) (lf 1071957878195994672) (lf 4630683653) (lf 4630683653)) (lf 137451705688234) (lf 1908841) (lf 3506553)) (node (lf 1171471) (lf 119310502109321) (lf 62129856946225) (lf 13087146080)) (node (lf 57727112224777) (lf 12396716473473078755400) (lf 16846250171) (lf 139650460008506)) (node (lf 61026049810447) (lf 6510321749) (lf 3326257) (lf 1044951123436044330))) (node (node (node (lf 4764803079) (lf 140750642249788) (lf 4764803079) (lf 4764803079)) (lf 17114325175) (lf 1117020816129425576) (lf 1335360)) (node (lf 1237139) (lf 13758980235) (lf 66528306159701) (lf 16643981336)) (node (lf 128105521160357) (lf 102762974726248130400632852) (lf 1153061709118619886) (lf 116561923440716)) (node (lf 11879678120) (lf 1925349) (lf 3293509) (lf 17180549180))) (node (node (lf 79791760605869319544422404) (lf 97926681115943859833552900) (lf 16846250155) (lf 13087014936)) (node (lf 417827) (lf 130305886822541) (lf 17114800375) (lf 13825835086)) (node (lf 1053944578863022218) (lf 1777875) (lf 3195149) (lf 16643981424)) (node (lf 4093943829) (lf 7315693637) (lf 3318163) (lf 1071934784022216718)))) (node (node (node (node (lf 1204359) (lf 792724797909237798) (lf 1204359) (lf 1204359)) (lf 12416630952) (lf 7449927719) (lf 3162479)) (node (lf 147335430619140) (lf 57729259970569) (lf 110621361578709332567834670) (lf 109964249923656)) (node (lf 1035920284480454790) (lf 1071971074416623758) (lf 9187586568371679461560) (lf 116560447045686)) (node (lf 61026184060971) (lf 14564368585) (lf 3326247) (lf 1044951121959649300))) (node (node (node (lf 11074084997) (lf 140749300006960) (lf 11074084997) (lf 11074084997)) (lf 35738356244535) (lf 108807751488355205487820840) (lf 3359103)) (node (lf 13892706439) (lf 128107132035209) (lf 62129722695761) (lf 139651063988336)) (node (lf 92919941079177) (lf 14027440328) (lf 17181917428) (lf 786496)) (node (lf 91277957880799342247591950) (lf 778319) (lf 3424567) (lf 140751649718314))) (node (node (node (lf 9597689991) (lf 140753058463804) (lf 9597689991) (lf 9597689991)) (lf 1441187619047702576) (lf 1117020815994978472) (lf 1597536)) (node (lf 12282159239) (lf 1679437) (lf 16443662549) (lf 11274813480)) (node (lf 128104984289417) (lf 1098997070630109380) (lf 1148555360443678910) (lf 139651667968076)) (node (lf 102816619585683) (lf 1990887) (lf 3424585) (lf 1062965523690389572))) (node (node (lf 92368171745412) (lf 8412670172896167502018) (lf 1639371844329750628) (lf 139651063988248)) (node (lf 1466531) (lf 1695823) (lf 16577880247) (lf 16644407416)) (node (lf 95119232770189) (lf 1728711) (lf 3162383) (lf 109962706288712)) (node (lf 1387172460260261908) (lf 6778560549) (lf 3473761) (lf 792714902304587796)))) (node (node (node (node (lf 1597579) (lf 792726996932493354) (lf 1597579) (lf 1597579)) (lf 34638710399019) (lf 16577798375) (lf 3457393)) (node (lf 1207006482449645572) (lf 114912455614661) (lf 1144045712696983758) (lf 113262784675918)) (node (lf 26940786663461) (lf 62127843434573) (lf 2089211) (lf 139650191573046)) (node (lf 34637904994319) (lf 761931) (lf 3309867) (lf 950352991003951142))) (node (node (node (lf 13221601413) (lf 1153055656971763762) (lf 13221601413) (lf 13221601413)) (lf 69823350956087) (lf 108807751488355205353373736) (lf 1335320)) (node (lf 1220629) (lf 8560226109437932765320) (lf 13577312605488510992464) (lf 12214255640)) (node (lf 128104984289447) (lf 1745107) (lf 2089087) (lf 112163608428616)) (node (lf 62125695688745) (lf 1585320401457348688) (lf 3375425) (lf 1098994319501459506))) (node (node (node (lf 11208351879) (lf 1153049061915164752) (lf 11208351879) (lf 11208351879)) (lf 581699) (lf 7181262891) (lf 16644595832)) (node (lf 1261056275853246472) (lf 59928551661581) (lf 1117027414004498644) (lf 11275206696)) (node (lf 10994520702000933650442) (lf 729159) (lf 3252619) (lf 136353267253326)) (node (lf 1089973376418857106) (lf 1925283) (lf 3457359) (lf 792708305234821128))) (node (node (lf 109962438189188) (lf 8412670172895966150788) (lf 15906726093) (lf 13087146030)) (node (lf 1026915284316102818) (lf 100949364644900102929465358) (lf 2039929) (lf 524334)) (node (lf 130304007577765) (lf 1630359) (lf 3408153) (lf 109958679560238)) (node (lf 11437512784544503578646) (lf 15638241445) (lf 3162467) (lf 855765297222090772))))) (node (node (node (node (node (lf 90119) (lf 1153019372147982372) (lf 90119) (lf 90119)) (lf 101717107859607) (lf 16443547813) (lf 3309929)) (node (lf 9597722763) (lf 8486430125394151096454) (lf 1067481769849749676) (lf 927848738104918074)) (node (lf 88858040197222780681601030) (lf 131405666967695) (lf 136905775456441) (lf 917550)) (node (lf 8707655931444491223180) (lf 8120901717) (lf 3227941) (lf 950352988990685192))) (node (node (node (lf 2483134469) (lf 101166881407024) (lf 2483134469) (lf 2483134469)) (lf 138001528610987) (lf 16040911015) (lf 3408249)) (node (lf 13758472325) (lf 128107132035269) (lf 1144045712696983758) (lf 116561319690324)) (node (lf 57727112241161) (lf 62128917192781) (lf 17114816747) (lf 12483035194)) (node (lf 61026049810471) (lf 2056403) (lf 3211569) (lf 950363986388828202))) (node (node (node (lf 1006706695) (lf 882809985133166652) (lf 1006706695) (lf 1006706695)) (lf 12819325111) (lf 128108474212521) (lf 13087719478)) (node (lf 1237015) (lf 5167996939) (lf 16846315699) (lf 14227767320)) (node (lf 97318121808009) (lf 64327135043605) (lf 141304358953151) (lf 136352864600136)) (node (lf 11879678120) (lf 942183) (lf 3547567) (lf 116011630624828))) (node (node (lf 1122313) (lf 46734412161093) (lf 16846282987) (lf 109962102112280)) (node (lf 303139) (lf 130306155323589) (lf 7986896951) (lf 1409088)) (node (lf 1053944578930204834) (lf 581655) (lf 3293449) (lf 917600)) (node (lf 3422855189) (lf 7047258181) (lf 3359063) (lf 792711603769704462)))) (node (node (node (node (lf 1335429) (lf 140748494700580) (lf 1335429) (lf 1335429)) (lf 9076653869361651826838) (lf 7986815079) (lf 3244397)) (node (lf 13624270987) (lf 57729796874309) (lf 62129856700463) (lf 113262784528448)) (node (lf 127005875314855) (lf 1071971074416656582) (lf 141303956185273) (lf 12214337590)) (node (lf 26941189349415) (lf 6510288921) (lf 3211559) (lf 950352989795991572))) (node (node (node (lf 4630814725) (lf 882802288551755824) (lf 4630814725) (lf 4630814725)) (lf 137451504287914) (lf 66528037642313) (lf 3187075)) (node (lf 1215997189164187654) (lf 128106595131529) (lf 62129856913489) (lf 136352529055840)) (node (lf 57727649128457) (lf 114912858317001) (lf 17249034477) (lf 13422362688)) (node (lf 34637770711055) (lf 6510321741) (lf 3162419) (lf 1062965521945559082))) (node (node (node (lf 2617368583) (lf 1044949469739221052) (lf 2617368583) (lf 2617368583)) (lf 35738356260913) (lf 1049465172316979368) (lf 1597504)) (node (lf 12282159251) (lf 15772278987) (lf 7852679253) (lf 17046683672)) (node (lf 128104447385737) (lf 102762974708232082422267924) (lf 1153061709118619838) (lf 13690994764)) (node (lf 1466419) (lf 1876163) (lf 3342661) (lf 17181597756))) (node (node (lf 9740205152083657170950) (lf 117111747322053) (lf 15772246187) (lf 10939662360)) (node (lf 1351843) (lf 1062963875027697804) (lf 16712130791) (lf 14228488276)) (node (lf 97318390292645) (lf 1777863) (lf 3244301) (lf 17046683760)) (node (lf 7852236837) (lf 7315693605) (lf 3375457) (lf 140747018305550)))) (node (node (node (node (lf 1597575) (lf 936839987327369254) (lf 1597575) (lf 1597575)) (lf 16644513974) (lf 7986798631) (lf 3244399)) (node (lf 1207006482449645572) (lf 57729796874249) (lf 110620845065368920025317422) (lf 1117002671837872200)) (node (lf 8486322021408760414342) (lf 1071970524325265550) (lf 2056315) (lf 12214599734)) (node (lf 34637904994343) (lf 16711885013) (lf 3162411) (lf 1062965520469164052))) (node (node (node (lf 13221568645) (lf 101167015624754) (lf 13221568645) (lf 13221568645)) (lf 35738356244527) (lf 108807456308923179341512744) (lf 3383707)) (node (lf 113259295359110) (lf 128107668906121) (lf 62129722695729) (lf 1144050657881211000)) (node (lf 128104447402149) (lf 14027423944) (lf 17181917420) (lf 917568)) (node (lf 91277957943850287122169870) (lf 1040479) (lf 3506487) (lf 950367285326413872))) (node (node (node (lf 10134560903) (lf 140753326932028) (lf 10134560903) (lf 10134560903)) (lf 175926223028272) (lf 7449976939) (lf 1335408)) (node (lf 1261021641035644936) (lf 59928820162629) (lf 16712114405) (lf 109962437656616)) (node (lf 128105521160329) (lf 972894631594852500) (lf 17249067257) (lf 116562057658446)) (node (lf 133603213631667) (lf 1892547) (lf 3391821) (lf 1099008065611399276))) (node (node (lf 109960357789828) (lf 7822338331541218279556) (lf 13429734148749317144652) (lf 102265520603182)) (node (lf 1351717) (lf 61028331806735) (lf 17114783975) (lf 17047060606)) (node (lf 130303739125925) (lf 2023635) (lf 3293455) (lf 900822184887795758)) (node (lf 1499191) (lf 15906709733) (lf 3490145) (lf 828760197903564820)))) (node (node (node (node (lf 7158066364012550996100) (lf 101166478753834) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 33539064487979) (lf 15638257863) (lf 3482023)) (node (lf 147339658502148) (lf 128106595147973) (lf 139654017663206) (lf 1117005970372755534)) (node (lf 22542605918217) (lf 53331750412361) (lf 2056435) (lf 12482773050)) (node (lf 61027123601455) (lf 1007709) (lf 3326251) (lf 950356289807319082))) (node (node (node (lf 11074183301) (lf 114361557975100) (lf 11074183301) (lf 11074183301)) (lf 69823350956079) (lf 136904835915977) (lf 1597464)) (node (lf 5704458261) (lf 8560262138234951729288) (lf 13577312605488510795824) (lf 12482723864)) (node (lf 101716168335497) (lf 1728707) (lf 14093884496544902529118) (lf 113263120072776)) (node (lf 62126769446959) (lf 1585320401457315920) (lf 3440961) (lf 14161477692))) (node (node (node (lf 13355835527) (lf 1153052362060709992) (lf 13355835527) (lf 13355835527)) (lf 1614019) (lf 16040960235) (lf 17046986878)) (node (lf 1220749) (lf 100344827939109294114947084) (lf 2023543) (lf 139649252048936)) (node (lf 10994736874783047434250) (lf 974937) (lf 3350935) (lf 14227865684)) (node (lf 8929061901273685835922) (lf 8929278100447367282850) (lf 3211601) (lf 936823494652952584))) (node (node (lf 1138699) (lf 98531217785703672605851654) (lf 15906726061) (lf 139651063988270)) (node (lf 8412490009117514285188) (lf 100949364644900102929432590) (lf 1693419988264583256) (lf 13422362670)) (node (lf 130304007577741) (lf 2023575) (lf 3424537) (lf 900822187572265018)) (node (lf 11437512784544503480342) (lf 16443613413) (lf 3228003) (lf 140747420958740))))) (node (node (node (node (node (lf 155655) (lf 101166076100644) (lf 155655) (lf 155655)) (lf 135802102669479) (lf 15369543845) (lf 3342697)) (node (lf 11476770955) (lf 1646665) (lf 1957999) (lf 954865386523361338)) (node (lf 88859811120685952419553314) (lf 113813078204559) (lf 141303956283609) (lf 16643981358)) (node (lf 1062946280693907596) (lf 5973385241) (lf 3309861) (lf 950352989259120652))) (node (node (node (lf 4630618117) (lf 855785096081817648) (lf 4630618117) (lf 4630618117)) (lf 104466155454634) (lf 16577781927) (lf 3424633)) (node (lf 13758734477) (lf 114912455598217) (lf 62129856946281) (lf 1117009268907638868)) (node (lf 26940786647049) (lf 62128917192777) (lf 17114816699) (lf 12483166266)) (node (lf 34637770743823) (lf 2056395) (lf 3244337) (lf 950367284923760682))) (node (node (node (lf 1543577607) (lf 1098982770468175932) (lf 1543577607) (lf 1543577607)) (lf 140200551866551) (lf 136904835670185) (lf 12483584058)) (node (lf 1677910023) (lf 13893214411) (lf 9224480056519836713138) (lf 786456)) (node (lf 128104984289445) (lf 102762974726248130400632900) (lf 141304358887615) (lf 139651399532616)) (node (lf 1450156) (lf 106994141370981130044981282) (lf 3195205) (lf 116012436029500))) (node (node (lf 40134926082057) (lf 97926681079912863791333380) (lf 16040943819) (lf 112161125400600)) (node (lf 319523) (lf 114912724033677) (lf 8523800631) (lf 13423181896)) (node (lf 1053936882281627786) (lf 974871) (lf 3326217) (lf 16643981408)) (node (lf 7852154917) (lf 7047258149) (lf 3424599) (lf 101164599705614)))) (node (node (node (node (lf 1597573) (lf 1153055656032239652) (lf 1597573) (lf 1597573)) (lf 9076653868811560468630) (lf 7047274567) (lf 3309933)) (node (lf 13624500363) (lf 44535120437257) (lf 69826438291503) (lf 954873085252239432)) (node (lf 819747502366670982) (lf 936862535504150670) (lf 136904835801273) (lf 109963377180726)) (node (lf 34637904994347) (lf 8120901705) (lf 3227943) (lf 950356288330924052))) (node (node (node (lf 9463472261) (lf 1071953475719888944) (lf 9463472261) (lf 9463472261)) (lf 4362575931) (lf 66528037642281) (lf 3219847)) (node (lf 9961593105863866925062) (lf 128107668971721) (lf 62129856913457) (lf 139651063988320)) (node (lf 97318121824421) (lf 114912791199944) (lf 16846332141) (lf 13690830912)) (node (lf 61027123585063) (lf 6241820749) (lf 3391797) (lf 1071972721200316458))) (node (node (node (lf 2617434119) (lf 1071971067906097212) (lf 2617434119) (lf 2617434119)) (lf 1441187619047702576) (lf 9150634525732254580904) (lf 13691543628)) (node (lf 1237127) (lf 13893197963) (lf 8121131093) (lf 11544100904)) (node (lf 101716705222793) (lf 134704738771093) (lf 1153061709118554302) (lf 13691125836)) (node (lf 3959873587) (lf 1876131) (lf 3293511) (lf 17180647484))) (node (node (lf 9740205152083657170948) (lf 125908377215173) (lf 9224444023324234301610) (lf 13087146008)) (node (lf 1368227) (lf 1062962225558880396) (lf 16712130743) (lf 1409120)) (node (lf 97318390292621) (lf 2023641) (lf 3293453) (lf 139654620758136)) (node (lf 7852236821) (lf 7852564549) (lf 3408225) (lf 828752501322055700)))) (node (node (node (node (lf 1204363) (lf 140748628918310) (lf 1204363) (lf 1204363)) (lf 16644513960) (lf 6912794663) (lf 3342703)) (node (lf 1207006482449645572) (lf 99135754527527676485877828) (lf 140203773485263) (lf 1144024269602144328)) (node (lf 1035927981061849222) (lf 1712209) (lf 8523833459) (lf 12214730806)) (node (lf 26941189316623) (lf 16711885001) (lf 3195179) (lf 950352990869733412))) (node (node (node (lf 10000375941) (lf 1098979476094484530) (lf 10000375941) (lf 10000375941)) (lf 69823350956091) (lf 108807751456828358694338600) (lf 3441023)) (node (lf 12013707411) (lf 8560262142083443769540) (lf 62129722499121) (lf 1409048)) (node (lf 101716705222823) (lf 1728595) (lf 16779215084) (lf 16643981376)) (node (lf 1450033) (lf 12986944728738600517712) (lf 3359035) (lf 1098994319367241776))) (node (node (node (lf 11208302727) (lf 140753461166140) (lf 11208302727) (lf 11208302727)) (lf 175926223011888) (lf 7315742763) (lf 1597552)) (node (lf 1261056275853262868) (lf 44535388872717) (lf 16712114389) (lf 112161460944936)) (node (lf 8560118009301034107016) (lf 1098997070630109332) (lf 17249059064) (lf 13825212494)) (node (lf 1089973376620322978) (lf 1990891) (lf 3359055) (lf 738665109706276872))) (node (node (lf 900812293645844612) (lf 8412634141899923931268) (lf 1639370194860933196) (lf 109964249595950)) (node (lf 10773348921001831055364) (lf 100949364644900102929465414) (lf 17114783927) (lf 12214255662)) (node (lf 130303739125901) (lf 1728663) (lf 3326223) (lf 918844280247222318)) (node (lf 30239992635415) (lf 16443580645) (lf 3514795) (lf 1153019371074240532)))) (node (node (node (node (lf 872488965) (lf 936842186350624810) (lf 872488965) (lf 872488965)) (lf 34638576115755) (lf 15638257831) (lf 3506545)) (node (lf 11610988683) (lf 110514274869385) (lf 131407344877774) (lf 1144027568137027662)) (node (lf 57727112241189) (lf 62128917192783) (lf 2056427) (lf 109963645616186)) (node (lf 61026184060943) (lf 761883) (lf 3359023) (lf 950357389318963242))) (node (node (node (lf 13221666949) (lf 130854232637500) (lf 13221666949) (lf 13221666949)) (lf 69823216705591) (lf 136904835915945) (lf 1409187)) (node (lf 14295408787) (lf 8560262142083443769480) (lf 13577312605488242360368) (lf 524312)) (node (lf 128105521160359) (lf 1990867) (lf 14093884496544902398014) (lf 116561655005256)) (node (lf 62126769446953) (lf 843877) (lf 3473729) (lf 116011228921918))) (node (node (lf 11208417415) (lf 1630403) (lf 16846266603) (lf 17047249022)) (node (lf 1212556) (lf 114912724082885) (lf 8523817079) (lf 1409070)) (node (lf 102815948431499) (lf 729111) (lf 3178761) (lf 14227996756)) (node (lf 4094058533) (lf 1876069) (lf 3293521) (lf 140746615652360))) (node (node (lf 1006739467) (lf 13893181639) (lf 15906676941) (lf 107214598307894)) (node (lf 1026913085091496068) (lf 100949364644899552838074382) (lf 13872496543863466164312) (lf 13690830894)) (node (lf 130303739076749) (lf 1108004269683425430) (lf 3490073) (lf 954873078608461896)) (node (lf 105015777091763) (lf 15906676933) (lf 3178857) (lf 747687702123823140))))))
set_option maxRecDepth 524288 in
private def p17021 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18b42b943c78bf60f1a1b4c5e706d1173e2f4836884fb173c13e410b81ce042a4bac38d076f0ec41db48fd872623f22a1c3b50a8523fe270886687df0cec47f402b80560fba462c0ef1189239607488e491b703c446d48dd8422237244bc0ef112d162e078858a910703c44414889880a22224b9c42510f911ae078846a894703c4251427384ba09ca13cc25d04f1131e19f84c681730d0405c40fd81da03f208ac0ef0229045e077811682c703c40b1411381de044a088c0ef0221043e077810e86b30cec1ac435586760d52168c26105a109d612e827484ef097413b416b81e205aa0b2c0f102c9059e078816683b703cc0ed41dd81e607720ecc0f303b1075e07981d690c303cc4304971848a251a4a8c51b12a105a6078816891c703bc47148a382da228a4b7c0bd01ad25b6140837e92d7004c0614969858e0bb24b3c51b0aaa14ca4b2c02f00e509be19d84d904dd258e28d88ac911b02f444648c185460dfa3dbc3450f6d172646085c892c30fec22644ff927e13fa1dcc3b10771257e229824e92bb18cc12a495b817624924acc51f0a3a0f722e9c6290ba524ae49580d492870ed428c894292af240c28048f78a320ed411f84e70a7d22b612588f686930ce41a4488d899e13521abc39506ad175e078888c86bf18d42eb40db81e222b206ac0db06be03524aac5b10b75254e06b89238afa16f21abc33b06ad23f619d89228c3b0cec47e461b8bf2170c12b43538c3a186a137c26f06a525462aa84eb0a99223e27b888f124d253e0dc823d04a90d5e26b8356929b16ec12a494b8b8609522d0c61d0b41223e2938247111e251a47ac39111e9252649f84fc92130ed4484494781a2038a4a2c2c7075117d61c585f491eb035c47a84fc91f3091c47c494389be08dc48449418c66094a49fc43b0c49227619d889c8b6318d42d8493d921a188a2f2c6350bca0da249dc4f109ea0f722e2c91304a9170e2e285c28beb21942fa85f70c5624e626784fc8bb718742ed488f911e08aa49bc42d0a0124d619f83a89267107c226493183da2012497c1fb0b6718a42d9492d81ae24ae2f8857d8c5215f2494c4ed09d20f72483c5210a65240611d8907121518ce48086328a4b0c1424f45238a4a148c1ee482f835620ba493c5270492154a492c33b06ad248e136835292430cec1a9491f8bee17d203dc0cf05060dfa03cc079001201ea48ec41912370fd42264919837a095226ac3870672135248bc865122b0944489c5f50bee1702488c4c90af5243e2f6890d8c6a18ca485c3b509ce08ec29f49098a7e241e31986350b760942482c27f057d15ee1c38339075602f42bd45e186720e042bdc34b10ee219226ac34b01ae1784318857a89a3134426a83dc920717d42fb862a920318d42dd40f7805a03da47fc39306a923f613683548b17021c446442980d2162c316855e884f10a4213837e91f711a424e48f98a4e23de27b854c919303bc21488c887b70f6c1e88057022523d6315857f8bee15fa479c3f5089523c61fa848491df0d4426d416988c6021c0bb8168918b107c46248ed872e0dfa475c46302c923a61fa841f0276112a05bc0f3016d239e22e818891cb11640d5808302b9238e20f813b112d238620c849c91bf020c0d1815c91bb13bc1cb84470a25236e045816691b305440e4456f8bd615bc04948d781e613040ec45cb8bd6172a46ac55b0b010b8e17183a891a7106c1ee48cf894e233a468c2830039233e22a8472919b01fc04948cb87260dfa464c061022921ee01f887a918f169c301c6210c05231602d81168ad718bc2b548c38b320c2c44548c18c42183213dc25d05d609ea1f7c25907de0d1413548bf85c20ea22d6c62d0b5922f61d382ec81ff03b41fd80fe9177100445cc0ed01fd22de12e827a916b1064225458f8b1e182a44bc05b022518462b5858f8c5e169207dc0ed01f502de05b889688f311e42aec55d0c21156e316858a8ab303b4020840701fd108e2c585590c1211ca185c55b0b1d0a1612f805d0616108c14248b388be11841d448b18b1618b42d145958b2a15642d181c282b702040ad48af8b1a165e3178596914704bc07688af01fa0f241e588a2915f0024005811307a2059a456c46302cd04060768100915722942b448a984ba01042038276914f03b41fd80fa914b18b42ca48a3822600440b348a18c1e227e2f5856e913b0e4c1ab489b8ada226631085c8912f13040ed48958102026a07cc0ed01f1224e0768041080e03f2448c60d0b0b18842c245fd8ab617f41e3488f811622362348166911703a402681a30211222626084da910f01242088108910b023c1d448838116118c0b5488184aa114e31386290b79114622983c908a121fe154829d06fd21f6234849e88d711ac0b3452b88ca126a160c52b0a520f7215dc2c106da0aea43dc25d06a2100c13d446781da101c080446588ce11941d44879859a0ea4232831490ef17bc21dc6310bc110e621d83bf08710d861b383610a7d21d613f82c7065a0c3a189c27f0625153e293854e90e7148429b44a388d205aa250c4a307a21282438c16708d611b41d445dd851e099c19585c70c5e1772437c40b08b21252436c0cb01c521ae117825088f711ec23f83dc90d311f424083dc90cf0e4427e486587620e041d583b890c702241d44861816e076242fc0e501ed) (ReplayFast.packedGroup 6 0x27e24fac9f50d5529ae0b2818294d3148429a4a6784c20cf429083a894cb146c130833d0751298e0a38a5486ab0e541aa4a6181a2083252fc171090929761a8827884f700ec1ff827a94b703cc078822c938f021c4e348b1809a22c21a6c0e70699296602b807294af0954319854293e700e44f94a5587f600e407e461b8c362192529c41f0221294620f82030221293e1fd814d006603f2523c141148d29362b2858687a30f442424a4b884a0452524c2b300ed291e20f80570229291622b815c948710940884a4180b6043a51fc45508e928f602b81129477015c0874a3980ae107c0894a378092288251ac1391467015c518c425022528be2d281c2834f069c041815c945b01240854a2b852a10d2514c45902b9289e2578a25881610d2511c04d036228862098108943f022c25149b7870226da50ec5e90b2520a62128896885f10bc0dd88289137009c133889b0129286e010885e861f018402d830e9433118c0b888da942f0fb4509889108e9279e20589e6942b02042cb49e787ce279c509452588ba10942924a13804a217a508c2a71151165e22c81930386165c0ae4a0f884a097407885d712b22212506c04d082222c60cb81c311620422505c3bf078611d2504c0690b9a159a3fac081031a05723f7c7ef0fea07ac40147ef83c2077c3f74a07892215022a5c37d0a9615342128209022d185e1ca8616940b0e240e842418a320902501c0a701bd05960b2816b010e062a221c4430a2509de01a83f9055a09da500c463080205d424249ff82ea03ea29ec4df0a7927be1c581d113de17ca4fec3ff080614e24fdc28704cd27e61c58325120527de28d853493eb1ab4216869093e7100407e49f188d205924abc38b085e255c1dc4995828a03e207dc40101f50ade212899482ab276442f40cf8d920c9436140cb856e055415c40b186f6032c06780b1061d24de1d68325076d02ce05980b18162007247ec605086923d61e5849e88cb17ac2be84648c5b0e2c193862d126d18761c988fd0c3a132405d88f493df0d4c25e493d8722035a232c39111fe119406b48f589c223d229ec4fd127a14f24f6c3930c3927ae1c982be93a700e44e949e9810a02d24f3c43513cb17a42c449e387ae136a4f0c49904cd277e241853493bb10d403485650c09276e182833085f70c6416182fa8c6b033c31a49d98b0a15b24b5c00912d5275e0058017018527561ce83b8883b0ebc1a542a1855e0a841bf441b883a106c1bf493187560d2a41dc0e901ed203e407883b126220e241dc1e303ce2032407c80f107621624e9c40113a513561b384d493a705fc08049d189be138438d49cf8192035a4e6c4cf075e25224e5c2650691240e27e8903076d27261c885eb0afa14041b380d688d708a42358226938f05dc06d49c58a4208b241dc1df107505860b083dc91eb032447a49c391fe24f447b49c191ee08fc497c0c9039e139c49786368b2f165c2d2427184e203041f749bf8aba11d24dec48b0a8526ee182833282cf021c0b349b980ae25924dbc3ab076d148e20c852292ef0df40714241848225da4dac3a9045626ce236808f02cd26c626f88ea935f00e408049ad89be13f2222c441088a0f724d5c45d07b926a62938228934f226c13344998b9a162224bc499092e0f724d2c3ff04ed13fe24684bc868f13fc1a349a386d218da4d0c91f0771267e2938552933b262406f437986f20afa4cdc27f0619266648f83ba84eb00ec13a4997880609e2438c3ab07020c841328870932b016c08b4993848e154a4c8c5550a3613ac2a544c783aa131a4c7c407116d176e2ed85f2931b1174242498b874e14da4a4c9490695262601d82768417034427b824b0415261e1d382ee80eb00d403a498589ee092c2a94983888e110c13b49798a4225e24c0c05300e925fe12485270a9925f605e84d492f725641d449798a6a14cc1d483fd08c212124bbc48b0a81256e06b836709f9248643180a891d7133c05e88f491bf11541f0843508ea17ee2fd8600919f022c2eb488789be14fa232c4c912b50c26232830905a1036613f830e81a7032406c40cd81a6033243bc877068d21c61a4843b0bde0eda31ac0cb003918c61c681d08c5f24fc1a345d387f209da14bc5eb052e174c13184c906b1119e02084668c5b240c0e845d3885a140a1b1c52104510a5e2e985eb085a0a5c1b185008c53146c2a54627899e0d2a310c03f04ed090e24582430a85185e26b89208c27161c44f809c8c1700c401a835480b3034c02c837e819b033400e45dd84b21772303c0f110e117861d585e081ef0fcc07b45f781de23aa1dec3e1119d0ece07888ea8763039c46f434d824a221a0adc0e902b50416073810483a30ec41de40eb81d60742084c0e70211041e073810682bb03a40ae426784b2099a134c25904d109ae12c826a86730ce41a642f987660be21a5c33906950d1e19c834687770ec41dd453f876a14fa2a0c3b50a8114f61da853c85ff0ecc17f42fd87660bf217bc3b305ed0bee1d982fa8b9f17dc2e745638c42158a2e3c62f0b8d160e31785828bf718bc30543698c520da22f5c6290c4d175631885d48b5f18c42d745b78c6a16da2cfc6350b3d16e62dc86168bd316e430345cd8b72173213ec5eb04f9177e2f585de8aeb17ac2ba45658bd615921e3c62d078d179e31686128ae7)) (q (ReplayFast.packedGroup 6 0xeec192875495d31d741d6875495972abc12949a186ba268248ac38d122a0ee2562c23704a126764898a7e924f08d4380475585921d2a39fc061022511fe362875d05921d2c1d6838d077217e42e1847f0ebd1bb64de870085931bb43af80a709060b243b187310eba2b9c39f8317063e0bb416387548e7f1d7439886c5071a0744246c5f90b8611fe54a825488f70e3456582508593146c16487610aaa277c37642c98dda11ec38987310e020b2428d84831392029c29a875f0a8e06f423f82350e4625c45018ad113ae25ac05a447f8eba0e2c2648a0301761b14440825506ce254a23dc7310e02146c11c84e10dda27243af84c9037a1d741c588808593146c4c282c90e6211ec2aa87610e021d7c3ae871309c20e2c53f862d0b821cfc48f8ab9158a074223dc51b0c520dd41d442c988f60b24391447b952211ec49342c98e620b1c3aa87010ebe123416582c90a3608640b586ed0906280c053847f0312061c4ce8143045e20fa23fc47f1392029c202818895cf08f438048c391860ec22a8c4eb0aa1232620f889691830fe413c41a788ae069a1b8c2d5051e099a02fc371040a017a08ac2b51181017e464811500be0dfa572c413023622c2571c011001601da570c175149d2b7e008800b00e529362558a3e900b12a451f450f840e291a157c50f055e11423fbc023149a01a22c9c5930b3a1fc6084800502b907960f287f70fe2078440247f783d6077c3fb41e5901a1ff40f2883895bb1f7c149884a95b70a0415e400f8036003c0544019803200340544ad98806262256bc3970669005e38281bf0df5004e009801701692b5625c82950e85293652680f695a7156445c83fb0579264e1d6899295a3149c4a282c706ea0bb4182899e83af13040eb4acf808a2b3600f806892ef0f842088295096610d2420c14f00e520de5378976901320dc4048840921f2b344878a70959b0e2c0e8445f88c6117c1154a8d806603fa30cc12914250d6e0268197021107f627381fc85ef186430f835f123e0eec0e8839b06b60bda4dec23d137929fe11c8918939713dc2a949b58526099a111c223094504060ba81009327264c12148db8456218623188da88d714844da40a18142029c23544c789e6131a1c7c38b071d17761c189ca8a2311b453f44f580461772278c43d0a2109b6136861688f7299c2908a5b06ea13c427a847b0a6a15141158229110a218450149cd93aa0d82289c2110a2524b605e892c93330d0419f81d8924b0e544924993933218e2498c3811261189e1c58626848f146c19d83a914b6299c12384f7132608ac4e68a8d154a125c26c86069597244c0e84a9b87162a6a564c03915252b1e0f481fa958b0c7c3aa4ac389060622498c4c912612b0617782f1058e0cca55fc33f09b50c4616383109393120c29b46278756189a4c5c2f105da0d444c541dd86820cfc0ee4297871610b455983270be2272414b4abd9412099a55dc5c70c010bf61b282fc95730b1c196899a926b0f7416089348173074c05c4ab7899227e255ac3ab017a133c4ad499389ee264a52ec03f14b92ace19381d09537188c54d862a956316e42c94aaf93421702556c03d01f12aae23d85369553244c4324a9b921a247c54d4aa783720952552c4d3098d2a8e0908a36954320c444e422781e603c41134a9f807a29ca1a3c4df068d2a76029801c95372754443427585ce09d24e4c0bb1391248e491825685a3218c1684a998d7206f4364428384e20a0c4184a978b721622481c38b12052a560de870092db13e44b64a9382e629d2548c4f7048e267a139c3ff04e50d1e1c28346951f0c2c2b64881910213f2546c527139a2a2e115846d05a1234612f88d0951315ac2b04a87813e0332442c8850c0d11261fa8448950b15f449e44d989b2120429b4a8389c20e442dd85bd0b6217ac2be81fb11fe07a406b47f9807229ca141c0cd05051fbe3f78807106a07943fc43cd879a0f542244949870a25224cac1791329263e020898e933b00f445c477f86b222743bf899c8223043c088805f084d2a06486824294ff023c0b542838506232a404c1df1011216e216885a8ba70a942e94a7d807a030a53dc28300e20af253cc05300e529de0b78a748eff0ff41ff8358871f0e141c7877e820310040804a75810e02a20afc15f045529ce20288b891fb09fc465425b84b623f24adc38b077217c42f5857d12b5295e27084fc90ef0c841328877076d278e188831504fe0cd24e6c527110a08aa4aac3210e85250e11789428a07133c2814845939a0d9c422488d837a137c245823d14ad211e4aa81fa908b0ebc4464831817e030400e450187221402416c25f067a0dfa3f9c82d10620d143f947fb8ff621141a28846857f0afc15c83f9116d24e6029862f805e01da18dc385127101be192831b0ead01b6036800100dd140e1d78385085a0994317850287970f2c4f149cd872202f44e64a5f94be1cac11d870a93970ebc4e54a5f846608dc38d4a0d8246283213ec46314bd090e273824281a70e44069425b84b609f252ec40314b926e609c89b891e71064479454b80be152a4cac033132917de045816281ef039407b44c582e217da261c4c307ae0f4c24f84c50aa509be1c9826e94e3146411b888691970cec4654a6f87520c2604683088d430e341c386a094db051407e49f9875a) (ReplayFast.packedGroup 6 0x31c1b485d905fd09ce19d828705261e9c172827284eb1e8442f83f107ce1ec40ef87aa83db0cec13a406b80d607b43d1424d868200c2035c7b100d614c43d941df867e0cec1fb850b09b501ae3d887a10f6614243d683ed067e0cec26d83f7080609343d3802d0f56077c3d086e506e60dac367885f029e04dc2c085870b121e1415e879b0ab6172c2b285e9052610441a680490dda148c3b9806b0c1610d2126c7a10232085a0efc79d0f461b9412687a50f420d040ef81ed0f3e1ec40ff88d6867b0cfc19e83f513551a8622e849e84eb0a1c14982950f4e09d43d4469f808a01a234ec13914711a6e017833d0682021454e46998826288c55884948cc30cec1d4430786e60c1c1d441e784aa18cc2a041e383c6079c40441e383c6198234bc49d11f6239a34ac08501bd1a4e1128a1e895311640d28a37115e0572112c225075106c602681b100fe12a2279c4f311a51a4638181bd0ec91a3e146867a8bf70214182895086fb0f8420583bd0bf610d202fc37d00bd19ee016867a8d1b00b44ad437187d60dc2335c3ad0cd509ae1f9826a8cff04fc52845298a5219fa184c3a306111a160bc8a628d0305fc4f9438987122aca33fc4f3154909ae016826a8cfb050451e44c78a52131a33dc3f313c203da33bc03b04f60bac4f589a48ce70fb442f46718322020c522466f86321d62334c3ed1435197e42f83bf06b51246248823d0a85182e1c68a7f122624da24dc397057910b611c8254802b299c00a86488667247c49b40158ca60ccc3268685002a126c487842d14ca1a0200ac3330c9a1a1424d890f0029126e18f8656802b1a34326833307161a1418f81d10bf2170c24d80150cf9126e11a8918885b08cc270838b03a2243c2f685f10b6217ac2be8a57085a032456389ce879b08cc435438f94ca197a199c60b0c9a1ab434283330cde1ab4338838f017608bc53286b5076f08dc497438f84ba0fba199c64d0c161a141db83330d5a1a541c4866915650cce3268333071e182c1e689f514ca19fa1c7c6850c160edc1c5831f03a21a1430583b70bda2434538838f085b2994339438f852e0e3a1dbc6930d621aac18e890f0d190cce32686770c160f3434283d907aa0ccc34786a5085a299424d85570cf61aa2199c64d0cee1a1419986910d260c7c4db85ed121a29c41c7ca650d2d0cce3268677071e182c342865307560c741db85ed121a29c4199468d94ca1aca199c3cd066629942ab885b0d6519fe1ec83d50d561a14357849b0aae19ee244885c8cef182c34286ad0cdf1ac4353831f136e19a62f6890d0cd2299435a466b870221da305c60b0c991986404872303cd182e330860b0cd519a611b86988cc32994305868504ba185c33986690a3208dc33789b70bda243450386608cdf1a1418f866e8c171a1412e86170d1a08dc28c860b0ca619ec34788650bda243450386768cf7097430b86850d4208dc28c831d03a217b44868a070d3219ea305c25d0c2e1a8411b8397105a1a6c305867e8d37097430b82370d0a1a6c31c891f10ca074418f86a48d3723dc34c87168d1b1a3432f46998a3212242a0468d87b20f5424f8990802b092c00d801501a22a32342ca650d3e1a3434d8a670d0a1a7447686988d3b1a34532869f14ce1a1412e861712861a72546c0b501c52a0e0a68a8c905b13bc068882c912311541f684731122286a398c3f70e6112a622a84a894db05b44da49cd88ae1fd2498c17b0e251ffe05d89308faf1f5c09087fe8987130c0ec47f1837a1fc2497c38d04a216ec2de85c1121a15f448f89cd01ad182e49788f680b301643058072948703241c681d108f628b62f685f10b6215f40fd81e1139d1fc64a085408aa30acc19a454d828228e2291c0230fe113ae27585510a461532313c203148500c601880c28b2302f431345758176273a0d1c1a3009a222c05685750b21174e17385d28a570ea428d852a943b0fe44c44577882215da4f7c40b086a17fc2ad81a5069915de21a8a1d111512a6254841305ea02bc24a85b90aed0b8e01d82e31241272e2f384948217012420881250215015602a8072926704ec49949b5806629b2431c035134903ee0a180fa8a3f121428f8862933b0e1c496c0c9125a21924bac0c915051196064846492b70fcc1348499893203da4a8c05b016925264188356925718d41bf4927890629a2476caa9045e2b12250c30509411fc61f289b48837149c124822a8763104c22c81a50fe10dee2ad88a511160f0c1d8436d86da0dec1b9841b02a60a8c22648d582a21132444c24912a120d642b8823034a205a403c4df0ec1200e4cc83a88ec724ac1dc4761899e25223afc3af12911d760de8706811b023405a47558526226a168c2d107511d2e26f831a8e63113422584ef11d91c8e0f6880283c7078c40441e7900e079c41a4713828e229a380c15f00391bb60108a2d11aa217a362c031029e29e2246c3ed142511fe19283ba85931cc4380875f08fe1c4c574875d05921d2c3628325133a25d223fc75f0eaa17b4486847f0ec212343b184df0dd9123636289270e46146c24682311396121c23f87610eaa17e42e18ae90eba0b2454a874b1352095c19289ef08e214dc4b884c91112276c537895b03d61e62493c927091b12343aa447f88fe1d8c573c51b0aaa22b223fcae708fd1d56574875d0ebe))) (q (q (ReplayFast.packedGroup 6 0x13844404543847a08dc37c451f92be295a0dac1b504a906e60dc80168a0306f44de823d128105860b0822a88a70944229886686fb129c1be44918eb21cda247c11d0dd910e61f0843880bf0ddc02f4413824a25da1fbc02107ed103e16d841281f705ec07d437180460dc21f1c3e70c310ed601d85d28743027c28f428b824a27ba0d1c0830345096e05e876083fb102c20740d392160e8426f823b0a86095406483b507222a9c248848f033207f42da85b10afe173c31180d300961404433828b07c6096a3c2c2cb12691e0e11982390df11a9e293897114de2a421ddc83f103a06ac3f3430784760c1a02cc33b00b1004e009886c863313bc35342fb86320eec17d45db921209441b3835d12a50eee2ed83ba8ee708f411d86f68d4f1a9c4b8473f86fe109c39f476387ea24ca3aec48b047a1fc23acc75d0ed51c8e39482350e0d1ad649189ce8d6713dc1258a608d6313dc12586af8a36154a2dfc62908fa24ea1ebc7e5105e206a1e9c3d307ad168638582350ded06d60da85a10b7d1ab60df86d88d5706f437b43d787ae127a354c29504c112fe0de8325097d1a9e046837e8a9f08ec1c68251120212661ce8aae86eb149c124897f06ea153a183c95d1215023602e837307520c1c046426b893209aa190c321140904ae3ef880d0256214a186c38d0ec50986024841113b9067e410819f0fc5097e12f8261061a0052352c14b14a919fe28e84d30a65184654d89ac8c0b117447045df880a26ba225c3fb089517660558159036916e629089c88b2b1b6c19286d6862b0e9c2a483148af3120c560453d873a14f22b5c5c908ed0c6e267831b127e0ce21bac375106d143653780e2895309244d4445180a60c1405a4439894e28fa209c3eb004e099a207c4a711bd02d604580b4880715842b5809487ef0f9c095885e87a3012408e8068879f11640d2815c877b0f241e8436981020474254433d872a0dfa19bc11d0fed0cae09a882885ff06442ca8670843f1044461420d909220e410f8822821b043410642c3856e205a13cc519046e094448489a10b81041e0cc810684eb067c0e142738c22070a126c7950faa0d143e940cb8246032a116c1310c4d07b60918a8f0195077e1f0847483b71f0c1a287c083b304cc51e41078826041a0c2c459027e12bc205859d0b72124a09fc193145104f6019814900e503d62e685710139031e2e5860f0c0a282c21a406d957610d2006c3a5067e0d04006822b045a07640ff87a080d70cec1a08033018500c60a580fe801b1e8c19f834103b61e7c00687970676078453e878c801b0cec1a0800d00d600c43c6406b801a1e8409f87a1001a031c3c5802900da1eac03580f50f3a0604094802f04ea16042ad80cb0f3604f452c40cb88220d6a063c02900da1eac1f3800d00d61e8407a837306d6014c06381850f3a04a413a85890bd20604017896513020a1c0658a2708a2276c3d741858f42003409fc14f0391031e3d0800d03e21ec40298029067600d44cb8287108201b43d583e7001a1e843ce812904ea162406385e90f36289c09e8402818f01b43d58411023e003401a85890bd216042ad806b01ea0cec3ce835b0f16031c13c8287054e025c25c87a8818f0f3c1ff869b0309025e1f3811f082210d2036c7a100da1e340ef81f10f6101b6006833b04990036036800d0f3a23643d0406d8f561e14010812b04ea16242f485870aca227c1f3800d0f3a1e8403687a9018e1ebc04b8069008a01243c5879b026e20a204bc785050e07b43c3813f05a6025c03f89bb0f1504fe1438334818f1e843c28021001a1e741f3812b04ea161c2b285890bd201b43d4855d018e09cc1de87ac818f01a4024879b026e0722036c29500d20114024878b0f3604dc44b882908121ebc2568434801b1e1401087a1024e09d42c085890b06156c2f485a5027e1ea400687af09620ca40e1879b033a1e9433f87ab07ce0a54513400d8f0a04fc3d48021024e09d42c485e90b0e177c2b287a10f060cdc00687ab07ce12e414a82c3086a10e434f806900da0e34208840f081a1e2c063879b0bca0adc31185790402219c49e81e90f3d00363c2813f0f52008409382750b0e159419d841905fe0cf4077800d0f3601240348287051e23043d342ff8f0a04fc3d48021024e09d42c385cb036e01ac07a833b06e60dac3d6818506e21e9c1fc803b04f2029c15f413f8f0a008409382750b02156c0db813f050e17643d582ff0f16011419583f70f350cae3d587a1032e04140fa87b30a1a085217fc13f05fe0a1c4dd42ff8f0a06dc09f85d90f560a1c19587ae827f1e14010812704ea161c2b281b700d61e8407a869f0f160bfc0c2806900921e6c35287ab07ea04fc20f836908950bfe3c28127004209d42c385650d3e1e2c353845113b61eac3c28021024e09d42c0855b0f421ebc19482fe8d4f049c01082750b0e159434f878b0b1217a41f38a270f5e17ec3cd804900d11a963ce806b01ea1e1c0c285250f5e12bc4f345d980d603d40f682730309114616982e70cf61e9a201c8290f5d0fde3d0813f08a20da628687b28657008409382750b0616942c0855b0f420ca43cd813f083e246c3d684ab0386067c44b878a8653066455142ff8f3604fc46442c3824e00841f384b9052a1a7c21a8439065201a4036832b0816103c20683910586) (ReplayFast.packedGroup 6 0x279c2c3858910ae227c2f4845d119a024c04b84350fda01f4040881708120c2441180ef126a128a07ac3e70fc200943d380930ada161442f811f1086205c02b884081d3016c3ef80e901ca212c02081850fc21eb400f828701ea15b42b18acd117601244218131102d061608c88ba81eb024c03e80810f4a208a074c7e10fbe007c072884b00b61eb4143880d01d220cc09380f5101a217c1f8885910f6037a07dc01f119a2a2434f40e98fbe0ffc12e82870fc21e9c406801f012615b42b485850ac622941fb885301d21fb447183d1102d03a613e8823101a1f8456788e50232047442b8817108622d420c898d01de189c275869680b7039442587ad0fc2215402d82a704ee1e74428885309661d3a02dc85501ca212c12e87ad050e1f843ef801f01d203b44c780fb106606143f6826910a20a94429812d096a0f84130881700b6037c418808b030e119a134c7df0fc21eb4072884b10aa03a407d81850fda101c020898f01da007c12e828705b202742b685631172119c08c8187159a022c021883101bd03ee072884b0fc21eb407487df050e1f3407d8851054a214c1f081850fda276c42b84a704d2208c1458817025e1562134c16d0116181a0c2c0e51096101c02087e1003e1eb414388cd0ada158c5678119117103ee072884b0fc21eb4074840700821f7c00f828705b202742b68563117204640978acd0092205a07ac587113e1594049800500d103a640687df003e0a1c0748851054a214c09583f70b0e227c46687ed13b6215c25389e681d320341f687df003e1f3416c87b3013a215c2b6858510be0464095811d10860fe445a8419102e017c282887e81cb1eb4150828701ca03ec3f0883305b6215407a82b310a60f9418b802704b2054416b882301d2020444d83ad084e1fb44ed8857095e064c22c840b027e06142cc8603113217f4218826909c6132c48144278102009c466856d0ad20c2c45280cb027e205c3e1885685af00cc08040f590661f8442882d7004e03d404e83c107ca15a442988a515c215bc41142db850e0b6a07dc0fb01c90d2e20082b182f626d2104c16d119d039615087e1004e1eb4143880d07e6039441980f510a20acc42983e30252161c2c4889f0bd22334087ca270fda276c42b40f5804e0b5c4d3809c81cb1f843d682a101ea21543d3880d07e60a1c0a887cd11360b5c42882b30562214c1a58823081e215c20580e50f9a014c1048119023e210c40b8897021e0814213420988b21f3407b85810ab622941d8815d102e06a409c889714822124104842681cb215c22c83f301ca1f8401382590fda23942cc80df113217f405d8269099a1782207c9db146a1fb440b811f06f6160407b434b82e21f9a07ac027050e1e7407a42a18fc21eb414382a110661f7c16d8855081e009c3f1834b10a604b41f284bb0ada233404987ed000a020403488230ace05d446785e9144e215a25dc12d0c06158c51380690d3e215c02487ed0a4a205a1a5c7e10f5a0a8441982870fbe103c3f1831705b6215420080ed004e05442158a0110460204049856d0ad22264452856f027e0f0442b826704d210641d68381136e17bc2f9843b06a612ec06f80bb06961324299865712b11f8e14382db10aa009c131885105760b5c04e856d0ad222644528267078215bc50088228adf02043fa815d102e064420f8135112e1fb216dc02705b5103e3f08833004e203409380f70fee161c002856e85430a8407dc40f01f6210a207c7e1004e1eb4143885505b70b6c07ac0f5081d0a863ef87e1004e1eb4143880d07e61f8c42a87a70fca0a8442847e792f20eca150c7a70542214c1fb85810b0e229444f88cd0fda276c50c88571046038422c884903520572150c7a70f9a024c2b685851436046408e8817108623a420f805f0a0a0a823f2c2d711351f8e40687df004e0b6c207867b0b9a04ac08e8571102e233447187ec8fab26043f647d39046020409f450b91060894424444f901a03dc1f181190236214c421881707ea291c20f844f0402142c40747c3826628ca3d7c419029a25820aac7e1003e20cc406812707e6055404e47ab8f5e1eaa3e0c14f10851ece04e88a110091ec61f2889a8eab0f8416d87548f4f020403f87a710451eb63ca81510f5a1ebe19289548f5b05443d5c74f064e1cea3d4c295051e214c50e884a8f3b0b6416d88510d5b0a9c425448f8fda238c40b44378fbe2034095811d07ea24cc40b441790ae11443f64151886e1ccc20b81f50d2220cc421814f0286054409b87df101a214c40b83e70822123a21bc4170f3a13ec39986911066210c08c814f0286054409b87df101a214c40b83f707ce10442c485e9086e0a1c14a8794882f0724356883280a3105c02881088f4f28643f647a582ea036a3d1c30510f91ab63b286ad0e651e86506881686470c8c3a6479f823205440a78143026e214c3ef880d102e0f9c50d89e5012d1e7610a88428f3728d440b42c3831a06440c982c28f2f14441d44795866a21423c6c13b102d1e2e455813e890b0ffc45f82c1916612120b0c2c102c11e1e48682410df51e0e48682430df51d8654187de821b13e4086475989c203243ac445384a2114c2de836715091d6611c81fa8587215c16187ec8ddb250c39245a18f06168230cc9a50315174e23e8869088a2b6a2e7c2390b6b)) (q (ReplayFast.packedGroup 6 0x27f4143804a80bf15444298129062e11c40488177104600ec42b89db066a1fb414382a70322020c025c84b10761a3433d8581075626dc45285ef02ba175422d82dc8077154442983e7025200ec14382a7144e212c3008583107500ee0c9855110a612bc094832f10c60bcc425886f152e20ea007c7cd0096003c01c840102fa00661d080a8801f024c02f8851009605f43e6800f00321eac15d803b07fe19dc490828112b1024e025817d0f9a22cc478405f901a012c01bc17d06620ef401b845d131a0ff4299851b093900de0be805f07fa216429983a713c60214054803703e21ff202fc17d0f9a0b02025c9d30fbe20cc406812700421f34025885100be214c25c829507ce098440b80ef01260aec12e827b07fe19dc14088b30cfe0f72049c85310661f7c428880d004212e409383e7052a098440b86d502ae271c37e88230586063c038c2031091017e419880d00be0a1c1fa8851024e16542208071131a028c049884b04ba22dc33f88690c9e0c9432a40938f9a19ec3fb8325008a195432b87ed12b229ba038c851024e1654223828707ea10ac42b825f09621954072874f0de21dac4cd83ad02ee0e9c1668823088a165c2df85330cfe00143b684c905921fdc1a3404b8fbe20cc406804b10a60cd414383f707ce049c01085870b1215942f4869f021d012e4068833076a212c1f98335050e0c5c093802108e2024450d868d0cf616042c383ab136e22942b285ef0d3e17543f682dd13b60b1442b813f138e208a003c03502a2001c038899510aa20340258093101a0334428802f14ee208c1f6845704ee212c01682d50f560a1c2b58266819b1544049c853023e26e440b404b90aa012c42887c10b29012e0178a7710460fb42a88853066a0a1c153884b081e03dc42b85890bd2012a038c035000e0544419807101262a0c4298123102e210c02b813c81272154419809310a212dc0178a931046115c066828701d2214c1f080610b2a04cc40b40e990a205342ca40cd80be024e419802f10aa284442583eb1526208c19a82870566024c42987ed096a19c42bb8599102e180c21a840903b101c64198007006a1f344068071023204a408d884310a6205c02b8a470a1e081408a862e816300bc524407190aa20cc4068007006a054406680e910a212dc3788855101a20cc066828710a203ac42582770b2a01c4429829f055612dc0c180b10fda283407288170626109408b846911f623e453540b181e220cc42880eb109609dc429825d096e00bc3e680e506fa215c1848a1f01620dfc210837511f503ae16a867a81d30a1c1f682a70566212c42980f7096a16242ae85e9086a0f0c23940cd866a017e3d58850808f11e42c44007806a001c01c804702f2017c08c80f880bf2154342885302f200e453b80a91046021422b87ed0d9e04bc10f8816808f00d400380390fbe05444198047023204b407f8852808f20cc3ef8855008e214c25a80cd10a2017c15d898f07262414072c66f0e9d033642a885307c220cc25a8335050e024c3f682ff1046021c0b985d710ae289c46382748127215442983e1106612d401c8085015205cc411845700c2205c2fd8857144e102c0c983310bfe0bcc4e54061831a104421a85e90b25011e42a804710a216540a5884280bf22a43d4884b05aa1cea023c83300721f7c1da884b00460cd414380470fda1a7c2af88a50ce2017a023c7df076a212c1f589db10ae011c22a84ab08460ca202fca931045011e40b841f026a225a003c7df10aa00d40a8880d00420fb40238833024e19a42c085870b12160c2d685650bd2169402f82870d3e1fb40308853096a289c21a809710ae0f1440b8829056e055c0fa820104061cd441c884900d2070c11a800701d5018601081270cd2161c2b282870d3e1fb404285cb00c221441b880691096012412e803b07f20a7440b88c5116e03bc06688cb040e210a030c021024e19a42c38565050e1a7c3f689db10ae12ac093889080bf1f7c0a88035008e00d44068833024e215433485870b960cd4419885510a20dc44258a1d15aa214a023c855101a0fb43ef87cd00c2214402f8669008e16042c483b5007622942f4885314ee208c3ca82870536012c42b89db06621fb4180837b034e205c424842510f20ea418a849c80bf20343ef87cd023204ac08e881710860cc419a841f055e017c13f80e506fd012e2538a24808f212c42887df07da03dc2c485e9066a0a1c34689b70bda0e043e587cf0126214c3fb8047008a012c3f685e513b6103442b84a70869024e3fb80450092123a030c80d0fbe1f3418b8061109600ec04981190256047450e82a9053a205c42182bf083e017c46580e5840e0442049c3170fbe008433485870b1215942f4809307920fe442982950966104c03488171086010c3cf8112812700ec3ef8989116e0a1c1c980690086011402487ed102e238c48289e880c320343ef87cd051e0b5433d81190256047440b805b9086107c02f8a53022608040308731101d00d63f087ad050e0394425805b07fe03a4153803504ee214442980930202208c04082b1106612e40c2859710ae03d40e185a70b46180c452815d07820f0c21a40f5832206343f68817026620a2049c80d01ca212c074827710a60f9c3f080250f5a0a9c428805b006a0ffc12e828701ea20cc09484b907c6) (ReplayFast.packedGroup 6 0x6416d86ac809f215442982d305ce013c1f08833096a0b4c3e188170246104401b882300e705cc2c5404f9096215442988330f961f3c42b8073102e066409180e70816115412c83e1096a07f421c829105121824306855d0ab6179c1e386030b56041c084849309ca145c21981c10476013c4d1888680e700cc02b813300e5022600780779506006202fc05300ed00d615987ae801f20cc00382d3101a003c42980350fc20146012804d8c260f8a01bc457031a26fc2c94035806a215402f8832801f2154419803510a212dc40683ed000e0b4c00787e10316009404e87b30ae2215c176855d059611d422b85d71045003e42a8833006a214425b8007101a0fb41698047102e046c01b8857009a1fb4007882308ae063423a86090c1a22942c28a45000619ca007c00f119d013625b81971162070c2c78a0a806f046c1f6880503321824306855b0b0a28840008672806b2154419880d000e0b4c01a87e10316009401b8817008e214c25a812907c6285c2c3845508ae227c42b8823013601f42eb4037804a20cc1f68019000e0b4c08d86730b02161c2c488a5113e15744e68036808f153400c4037919a293420b8822806b2154419880d07da006400382d305ce212c016803510a612d409480470ce500d6406802d10aa20cc1f6842b006e205c08d86730cf609ac2c085890706156c2ae8a4d10ae013401a8822809b0c5c03287cb0f9e021c22887ed032e01341ad8051020a105414c85d10bca07e40fb8849044620e201bc057028202c2018c01f00fe100c5674019806200643ef8833000e0b4c01b885101121f8400f809d0ada15a42b188a501260244429812d052a2b3407d80490fda210c40b8131105102460038019006220cc3ef803701121f8400f82d3013a15b41858569114a024c04888230ade0f0c0568817009204840c68108815b106422e832b026a2474054c875093d02460188007003220cc3ef803701121f8400f82d310a202742b488a5012615cc0ba88cf0fda0244022807f102e04840cb86ef01f60c7405740938fc220cc42b87d310ae21440ba88610fda0c4417a86ea81131f7c01b8851000e0b4c175817f0d02212c147808905761b9a044c023023204d440b804900d2157c2b0855b0b8e0ca41338857077e162c084818d104500de00382d305ca0ba442587e1004602742b6856906162264452852310a600dc40b804902420ca442b8093104615bc0c683c3021100de17487e105ca212c169841f026a246c1438267078215bc4ff8822806300643ef8833000e0b4c42a80370fc2007c04e856d0ad215c444f860306162264452855d0b5202a4411808910a20bc425b8a0b0062214c1f0812d145500c60208031108502a622b856f10a612d40ef408985a6022442b87cd0126214c25a812d0a46282c0e1884b05be02a440b835b032a1fb43498848815302a43f6819b109208b442140a9884a11a41828a1f056e23e425240938ae610643d187ed008a01fc0488817032e02b2048c41907f625cc09a887508990226526832908720fac1f4881710a6212c42c8135008229ca042c2250bed00de42a8833006e017e42884b70077003c378403790aa00643ef8833000e0b4c173884b07d6003c01b8853096a04b456e80c70a4500de3528842806b115c1f585890aba11da00cc7df1066001c16987cd101a00840938019006a1f840aa884b013a097417282e107fe15b42b4889f10a2161418588a50b520f8c50d8853077e0f041f88859090600dc42b845d083214bc01d882301021fd40ae8817058603bc30284f309a2152c43f844880771f344678a0f0fda0d6c40b40378962285441187cd096209d40e187ed033a142a01ac833101a049c16982e905d62144425828f0cf500663ef8833101a049c010800705a621543398587113e006404e87e08033001c169883310aa20341f687df0042049c33985890aba293442b801910a212dc23a84571046029c2c54019800e0b4c4198855101a0fb43ef8021024e19cc2c4855d149a215c2c385cb0b022294173884b04ce0a1c00789bb0fda19c42c58822801f029c003c151006a001c0078019006e20340a28680806f1f3400c817d001e00bc054803b10a602240428a77104600dc428805f0f560ef406c852a80bf0f9c42887ed10ae12b417a8459035621bc30a860300be046456f405f88161a6421a8817050e04e4571403b87ea0e8201bc0370033003c01d817f080200bc3e680188077003c01d885100be1ba419286f080bf003c01d8851101a20cc0bb809f1046017c42984b90252024c22e87ab050e0244425825d04f60ffc074881701de015c2128aa109a60f72074c129031a0f9c20880970bfe18042ad85830212000442f4091906602440c8818f019b1fb407088488127214c1f388330252214442b87ab050e289c2ff8601114a160c09f800310bd017e0bb8823005e1f3413b884b00be215c3d582a3056a033408c88f31086141404940cd8f560a1c13b884b0cf6165419281410122063440b405f805e1f34258819300be0a8c15a80910232046c42188170a1e024e02a837e812320ec2c18a2e80bf00bc0258119023601dc02b8816809720ec2c0855b114a0ec447288170fda050449c403b901a20cc017847101220c5c2a888530252017c53a80a9104601f4042803b0fda215c0c8898d066a)))) (q (q (q (ReplayFast.packedGroup 6 0x1400887df10ae1164000800705a604e442180150fc21e9c0238569114a23940ae87ed035201c4520401580ae00bc4204011800e0b4c1fb8587113e172c02385230021002e40680030056002c002401190960bac3f0400b901a214c1f38001000e0b4c4e380db0fc20044005807d004a026c2b6858510be04ac42088428007203401580050002001c00180150232071200ac82310ae1b3c0a9813b0fbe205c41a8369146e1f842c682eb0b0603dc425400380022034015800302a6072a001c007000a2034015800108c628643f680f107ea215c3ef802100061f84466856d061600cc08e8437102e2ae4262841f002a1e1406d40338d9e288c3c640038002001450c87ed008a001c17482eb000621444258817051e0cda015c00510ae000400382d302fa05c43f088230f4e1164023856d0ad21614452815d11ca20d43f688e310a60f9c509801982320722002c85710aa1154000800705a60014429840b094e10e4304860d114a179c44c8019006e1f7c01988170056208c41a88e5079e12543f6808105e6014c4f487e080570514536816d080a101c42c884b00562ab43fe403380660514451882311ca29e43f640378032215c00382d30872183c44f860d1132180c304855b00021f34291884b006e205c0928413069a288c4288835035e1fb416f816d010a212201bc001000e0b4c09788a31126208c0bc87e10102007c04d401990ae001c16984390c1e227c30685850c1222942ad8001101a0fdc3ef8019104623943f680470fc200dc40b811f0761011e0128894806f04e402989e9157224e200cc00705a610e43068585101a0fdc3ef860f113e180c304855b094e006440b811f012e288c07b82870fda212c0298074803320341fb87df0002001c169813907b628ec00787e1004a026c03f88430fda080436281e4801f05bc0b3400590aa00143b080010d0a1f8442b800705a6007c01b814702da229a002c85510ae000400382d3101a00143ef800f0fc2009400c80379046020404d8569114a239452287ed11c620d200cc0070002215c42a80050fbe003c3f081530d3a205c00c87ed036200da00cc15300a602d455c8078801f054c40683ed05a6003c41180190fda23942ce855d100a00de42882b300f100661f68053127202c414382ad10a2212c402802d0b92099a007c7cd02de021c3034005901a0fb442b800f000a205a007c11d143616042ad8a37144606bc066400580021f3409d805a8007021c000816f000e04ec0b18a531086080c10080a0800320cc0028851008e214c25c800f006e000c00c800705a600043f0804b104603d404080990ad2227c45285a902b6070c08c8123102e210c02b8a4b045a0804106404b880200cc0ba88cf01fa1fb409987a0800320cc25c82d305d61a04425811902660f94146881700e61044411843501ea17fc300855b0b8e04240008266808f01dc007c80d1066003c4298129000a2144001800705a6011a007c80d1066001c00c8003006e012c40b811b05a6003c411804d0fc2009404e856d0ad21614452885f07821fd2026c8330096205c08d82d305d600bc42580f70cf61604143837b0fa9003e01b8003003220cc00382d3138e1f84012809d0ada1614185800f0fda012c40b811b0cbd012e20c867c801f1f3450f800f0c0a205c293811b01ee22fc4254037800a214441988570962000c00c800705a600dc0268853009e208c22c80510fc20204025813e80a30bac340884b023204cc14683e500c2205a027c03700060b5c00c404d80060064419800705a62b84527882302fe11643f0856f0102012e048859a806f001442880031066001c169880d006e214c094804780a21f84175803b8d1e212a01bc80d000a21444198857096200dc3f6804715ca205a01bc00510a220cc42b84b10006006400382d3006e205c08d819900761f8417589c71096208c33d8287009500ee0128273013900de0078018806b288c013ca8f012900160018005003200cc00382e90fc20b94425802710660b4c01b8857006a214c1f2803b1046020404d889b0ada0a1c18587c3102e032c3ea403b8032001401b8857006a214c00184010066001c17487e105ca212c013883302ea114407e87ed026623340f68816806f000c0028401003200cc00382e90fc20b94425802710660b4c01b882302ea03f40a48842806f02043c5809a800b000c00382e90fc20b944258027003220cc169880d07e600142b68585113227ec2274005800a215c001800705d21f84172884b004e006416988cd01361fb4040845110450016001800705d220343f082e51096009c41982d3000a013442940058006001c174880d0fc20b944258027003220cc16982b3089e16042c3855b113e233404d87ed000a0384424819d001e205c08d8a20801f05044644003803220cc00382d310aa003c0448853096a0f84027885100761f8400188570f86205c0918411141a00dc3f6882300a625a405a400387c210e43d9860f0006024644f809880772154044883310a612d401d405f8ab2212a027c8550112214c1f08833096a003c00c800705a6013c42b87c3102e048c20880371046114450687ec809f21540038019001e022402787e1012220cc42984b505a610e4307855d113e16ac02f8817024606640e1405f8066001c169813300be1fb403f80988123) (ReplayFast.packedGroup 6 0x1e411780a1042a027407880ed01e6037442181e30a6201ca057c0990c8d02b604c86888153272403b40798ca21554054809901221a243438381013203b407989f700f201dc241843b0d0617bc49b40a9845e155400040a189ee03bc079824b01a2083a04ec0ed01e61fba04dc18300ed02662908a5a812f16e403b4095871a10b424c830681270f2447a405f8c9a024c02f8943071d024e533864880bf017c32d4089847a221a02fc05f0c79021e05e80d480bf017c12e8653010e0e3443285f10afa020c4168644810f185c164405f872e01dc12e805f07b20f5456b825f14ca1272042c18700ed01ce0c48076805b08cc01681cf0b7617042db891f00e60ee203bc6b7010e021403b863f111e1bd2043c6e50dc60224043822f0dde09442e0891f012a0cec377838d07720eb428d80930dd225143754095922e0b22049c6ef071a074418f86f08123135c4b340898dc608d436f40858dca1b84042809101120f343b84091810e146c37086ef071a16f42e0857d123e273c43280bb0592037c19d835705c60d642ef821503ae1fba044c6e50472094411786e2810b1b8404386ef071a149c20d89b30cc20212043c0770de9021649682c8810703244b7407d8a42135c30b853711ba269203bc6b700ee01f437289430dc501f603b84df09f601f4164833b0a761bbc23582311536020643384c900ff155c483407780ee1bcc03e82c90dc6135c30b833b10e6148424240778de601dc372407d8d6e01f4377899d0dc101f603e86ef0dca23b4371407d8d6e25c412286ef017a1784264852111b621ca03cc80f0ffe079203bc2370a3208bc2ed80bb017a01d61ab82c880e70e7c1ce822080e309c446888ca80db029c56140698f561d04191876480c3029c24189df1406261c29c851d13fa23ba02fc0a70af1016e0518a8680af0c9437f40558d662a44414897080a70eac1644051817a0c32027c47d10d224a4278404d8b220b22025c2270e01011e19d89448027004c2614045863e0bf2021c8a90c3100ee0688318806f29fc0694035870a0c6a019c3ad05f500c62be85b3005f07ec0f4893c805b08cc128402b8496251a014c489004b0e4426f825b099e14f2010c111040e081439f401f864a1cba00ac0e50ec9000e00a80031025001600283d68037146c4ef401580060054400401986760cf200ac11d0fb5004636d81b90e69002e31a80e280131f243e283450f21001e45283b0800b067c0c981910fd5000e3eb812702361f62000c00100060014005834b02f610043ef871310a6001c08c812501fa205c0048a30800f00040018005001605ec389885306961f7c00382d300221f843d3801f002a205c024801905ca214414a8095151201a200cc00705a60004002800b02f60d2c38988530056004634081431085002e0018001000a001c16987cd101a002c08c884300221f7c51a8817023e214c1fa836d123a23cc14382b5055a1414425837f003200b41f98267104617342b8801b008e1f8200dc02f00a90046406845d00ca04740958437102e106447180a88017203400280030002001c169800b0fbe0064411800f0fc20094023856d0b0a217c07b83e71096214c0a982ad1239003e0be81c6801720340018001000a001c1698065001e205c024802910a2002c411801b0fc2011c008856d10a6158c1fa8419159a0a1c46a88428037012401082d305d6212c1f9828f1579002e002800300021f3407881711432271c06d89b30fda1f8400d800b07ea10644bd4029901a001400382d305ca0ba442587e107e60064411804713b2286a00cc00500021f340b883b30a422212007c065000600140008007084a1a84163800f061e044c09b8842801f00040028003084a1a8400382e90a4a0cb43f087ed0ec6002a002c001003200a400080050fbe05140e44005800e00040018855001e214c00287e107c2007c01888170066214425986a88067003c4298031102e104400380010006215400287e1003e00a416987cd00661fb403f8755012a212c2b682df06160d3444581ad104621240b6822513e100ce0008003000e21540078853000a1f8400f802905a61f342508209104622542b6830b11320d3429181a11096212416f8549075100c60038001000621540078853000a1f84014812f1052228c3f6882301061d5402f4029801e214c0018001101a00a4095811f0f3500a60038001000621540078853000a1f8401282d30c261232002c005101a009e0bc81c6802b0194212812f0226224c021884b15ba148c0118a08800b0014411845705a600543ef8a35102e047c51a881708220014411845707c2230c3f6805313d20c1442884b308ea18342c2867300521ff43628842802b0f8416983f70b0e16242e5855d0a4611d442584b305ce2142007c00111b2210a002c469001d000e000800705a6215c002800306961f7c00a88530062205c09280330fc21e9c00f80350fda286441a8027146d00d600f80348067102c3ef82d305d20bac428884b15ba12b41f2806d0a4500c600a885300020014001834b02f6001c169812f0d02224c015c7e110962b743d387b0802b000400289310005002e429800705a61f7c0958031052a2b74172885080072034002800705a6000c42983e70016208c00a8817023e00ac3f0804713b2284a015c2d305d20bac01d8850802b)) (q (ReplayFast.packedGroup 6 0x1dda084c741090e146c573873d063e0bdc09c84710a6e1c7c03ac24b09ee0344084811509b601d407e834f020104ee38486110e05039e122822a80fb14841ab8617007e135c2778529025201f421f80e6827306f427f4055842e0152099c9d701bd04c633581ef10e104be16583a880c71384031400b8492002a095c8a9131e04ac465412d819206f42168239108d03a607482c8818f031c054412b86de0de207ec0fd06fd04a61ca851281cb023407240bf817e2492093c57d139d049638b810b871a00b2024c709046a1caa011c02305260124214810a822b0cec55f405f826a017a07ec28501c503ce19d80470d4d03a605e805a80eb2a2c1d4401f80ea007c06d407580ea0b241ab80db8e6e00c639a805b07221ccc018870d019213842fa82c901b602ec316893d0e5a15f430e85f1126e1cba06dc73300b61384316872d0c3a227455b872e806300c439c851b0e661cd427b80db00b6192c55a82c9052e1cb44f680d30596198206dc0310e72146c399805b156a0b24067c33b0496033635880d10a1900c627d873500b614ec26f8557019a1c7401887330c96034403a82c9067619fc316872d04de0e4c4b680c7013a14d423086608063137c38680c911ee08fc4e180310c6d0336399805b14d2241c26480cd0e1a23fc3c18622819b0ff4264852109be192c122897100ea08a4088845f01160b2431689f901e60cec396872f09f222fc06983ee80eb01d439b805b156a1cca03ac0750e3a016c39983ab0e6a033428d855515ce14cc38684c9019225f2066c7330756016c1c3873907721e1c2f6407580b602f41c3873311121ce403a86fa803f1ccc06e805b071a007c38e86fb0e6a02ec06682c90bc2219426485ed121a09044b38738819b024439c82410c72247c08e81d10e5e0c5c061c0ef1315007e399805b071a02ec29088890e721bec39a807505920cec1ca84d70076025c386872f003e264a03ac73509160d0c1d585e110ca13242f685ef0be6025c439890d08760d4c00f847104860d2425e870d022a06ec46e86d280cf019c02d405187560142037c0a705dd016e35f805b0d9a1ae4364823d00de06f435d8a811299016e35f86c90a362a6403a805b01521afc3648a9900ea016c05380df01761b1c2aa86cb07161ae431d84c90bc20b2407485cf0d7501d6364851b0c7614d403a80ff01ea02ba02dc6c70aaa1b2c1c5851b0c761b0c49b85f10bd6030c29b84c914ae1aec02d80e90591016e35f86c30d8e1b2c1c584c9126e17bc21d841d0176037c31d85f10bd6295c35d805b0cd61b0427b85f90b86033c54c86b904aa095c118823503d61abc07186bd0d4e276c013879881871b1c2aa86cb07161afc36189370be60d4c2fc85c3019e146c54c863b08e203fc07a84bd015e121c2a9823104a901d6363851b0a6a041c31484710d86033c24384bd0c3e247c49b89b707160b2404886ca80df1ae454c823d091625342cf890d04821af412289710bb20442035c0bb00e9018e1c58239005d010619d834114f9009e19d802700820d040618027067604044c74027804e037c07683a5067e0cec1b9836b007a01ac15e8ad307f6111c26d80db0a6d009e06e802713a600e409280ed074a0e8c19f837306d601bc15e82b915a6033409a80fd08de276c04f806280df04941b58a8315920034076869b13a600e41a0809f003a29ec3fc88b907be0ddc0718129049a0024037812b0f261e2425a8126825707bc0f081db0f7607fc109412986760b22093c4570ce216742ae8472824b040401e810106760d0406141238b2a1b62031c37706e60d0403141218a42200c1b1402f819209542da85bb0b7a16c42be802e823f08ec12a85bb0b82243448f89d51215006e2aa801a823b0eb423f411b82ca026a041c387010503ce07984c10139038611380e0822f08dc28c80bd045e176a031c063003900b6117802c822b0b2439682650e5d044e4158819034a2042088c521045501de27484ed018e02b429b4001845e0002027c04f00ed03a60748076821f136403b405b80b601da030c06100ed04260af80768097012c03b4043808601da00dc01b00ed0386070807681b7036c03b410793be01da082c92700ed0406501807681ff11f403b40fd82e601da053c0a700ed028e051807681f705c403b40f982de01da04fc09f00ed03de0c5807681eb120403b40f1830201da077c48300ed013e28e852f009d03ae068896c81d3146c330833b09ee261412580d10a1a280c053848313920b2c06983511581013e240804e815b02b403b406d80da01da02fc41f0895001e2ad800680b7017c02d404f80be013a073c05f155502ce02f80b28097017c02540e580be24aa005c05f0015038602f816081b7017c2e940d980be18d206ac05f1291034e02f8282819b017c22240cb80be125a063c05f12b102c602f84d0815f017c49d40ad80be21a204ec05f07b9007602f801c80df1ed43db878e802b0054037809d063e1d3204ec06f0e9101e6325809d00f2026434580ad0ca202bc1ce8663071a0ee433a85f9047a06f44a540af813a01e404c868b015a19d411e81bd0916079a04ec09d00f2194432e8659046e14641178279122e094448483ad0b7a17041b3835d0afa247c05783570176035c3368667071209b433240af8d461d7433c409d80f2250c32e4079815e) (ReplayFast.packedGroup 6 0x8c402c877f059209ec027405980860374078404f8fe6245c3484009804214c401f8001002e000c018851b01ba1dfc164827b0ff6002406685a080671c0c0198714805b00fc0008017000600c4050802c800f010c01f8003003a146c00a8331000e03c404d80ff05a200343e38045043a092c0ee87b8800f000c01f8331002a010c28d81c90232012440f880b107a23640a78137109a1f7440a83f70822068c2c087e9000e213c3e38a6e8093000400b8031045e0072017c001002e00c41c8802f0ded011600687d104361f1a021c0430006146c28886610002011429b83cb02350116001851b0a22198407f8169026605aa021c0030a36144433082c9007e000400b80f901f6037c29b80bb099217843a683af09aa1d7a01fc001002e000c0188391003a146c08080ef015202ec264803f00da025c0db85110cc201bc16482630bc20ce438185e3046a252a01fc0030a3602a40008405022a0ea428881010006146c0548a9f016e132405d80ef014e000400b8031003a02140a1820b0b4208bc229402d8ca2190c32a86410c16193a010c0010042000c28d801d045e210c45682148043036c000c01f00061554000801d8006146c02d801d002e1554048853305922444392401d80b61c9400e8ab50e160b24393829700320e4c30e84650e4217c408e401d8006191c392805b0a3613dc55a82c90676033c393812f052e006406989ec8007010c392802d002e0084001801f00b60e3400e803f059203a4432857b075617b42f785f10992243421d857d11ba0d2406b8019009209941b087210a2a02a201fc021005a005c00e821109de01e430b84d706ae0e54094803f088610fc0638982803b010c00f8725071a00b400b800314be1c2c273854f1486007418b899d07720b241d684d70e4202a405380ef1179010e01680170006007c021805b045e27040228714808700b400b8003003e010c117805b0eca0116476806b076d010e01680170042010c022801911ba132426b82c901d21782022c0430006007c11b8327045e11ec02d40438006146400f822f0eba1c0a016c02d003e000c37c888d0e4d00b601680028043000c00f8021002e1bb40108017003e000c26f89430da2155c3938957075a0184390402d9286007a010c02d0592007c0248020805b01e419d861706ae0e5401f85590392037407880f701de1e5c021852d009d008600f805b0006045c39286d110ca17e42e18255037e1c9a001c01f0e561da402d838d015a08bc016871b01621b7400f8769008a000c164861b037e1db2001c4ef0676185c1ca855900b207240108002808b1b7400f876d037e0112058c0ad0ed21cac02d838d003e00b438d84ef01a208bc10887bd0092245c23d876d05920c9c30b84d7025221fc00c40ad80b6007c3b4872b045e02b408080b0815b007c39580ad059208bc3b4805b0092245423d83ad062e1d4c05380c281631d4c1d68049122902b602d8017156a1da204bc0a701de03da024c543009101562e28630808b07244124017802e1daa011c0a301660b4200ec0c91459005e3b3805b071a005c39b851b012e1ca4124841b09221c1c0ac80ad0e32034427b86b10056015424380ab011a046400e85ed0bde17c42f9859f06be10ec2be8353036601143a8824700a612fc16480bd00a2008c1a4404581560e3408080ef014e02ec56880d7008a1d6a056c38d0e6e10b430585bd0ea215f42ba8100812f1d9c02d87370432025c0858718812f005c28d87370ece034427b802b09221c8c04685c5003b0e24432801911960b2200bc05b0aae005c39b8767071a025c47c876f0e0e08f43b5801d0e6d025e39b8767071a1dac39489630ede08dc00ec491003a1c1a00bc05b0e6e1d9c38c801702161ca200bc719002e016c39b8767071a1dac04b876f12fe26a426e81cd025a1c1a00bc05b0e6e1c643b3838d002e1ca4124876f012f124408f401782161cda008c119002e06ec008409591ba0062033c0670031024e19f80ca803300643a1407581e6043c03a809680331bf439686c10e820e3400c80c90c1629fc2de857d0126035a019c4e1025900be270802e80331c3c00c80330e8d0176290822903aa084408680b100b9013656880b480671d04360838d0066219449b863105921cec18f851b008e1cf2019c72d0dfa06f42f785f90876170c019823504a900ce39686c10e821c7c293888900661d14079804c80331cb400c8743037a1bf200cc0190df9017605688728033006405c86c880331cb411e8741071a025400c801d8916095424c81e680331d041c6872d00f2017400e82550b7616f42e0890d0afa247c1dc8865073a0d8406b80bb0e2e00643c040b98e5a08f424580b90a8226f41ce835d021217e41dc87408213252c39640b98e5a08f44ae40a5848618cc216405d8e5a0174117871e80bb1cb43a080a50eea01743be40a58e5a1d0428c823704a616ec2e0890d123e14fc1ae81d10dfa0c5c39682370a32281c39e806901de029c4b4401d8e5a00743a240938e7602ec080405d847a14043ae81bd06ba0e74565401d803a223437e401d89f600744a1871e803b14ec2ab87410716241c26489ad153608f43bd401992e20344277801900ba249405c869506aa037c00e80a515b100ce57386b1090e00ac055851b0e7a0f4c04981090eea1de403a80330152))) (q (q (ReplayFast.packedGroup 5 0xb242678845156a02f43a6876909be00944d8874b100e00d424383650c461894315839b15720d7c2d7857f0eae07cc043802905f20fcc27a400f800209141b181d506760e4c13780eb01c10036002801f00b60e4427d800113a200241648393000e003438d800f0bd60202007c6370be20ee41ce87730a7d00361c983910c3a119431b85f107720e741d6800b92161d4a003c9d100120b2400f87690e2a08ec23289750c6e001a004cab511d6032438a400580b6000412484a9083600c4002800902422664047846d00160b2455a800d0ec9002e000852101320e4c1378271015e0394005400d800212a40e6803280130014000841b0952092402d809901a200ac27b81d3011601c41648845156a1d3408080a701de25ac0264005800212a40e680310492016c27d8521003200343b280050e2a03444c284f700120b241cc850301fa1d341d1810101de02a452e806e801b0064018805b09f62ad41648297001a002400087170952092429080130e0a011c11c80691485002600084a90a4200244c2400d800212a412484fb0a421374270899f0e2e002606781d500e9001e01b8702800b13840968702800713ec2908557020d000602d801d0006146c01f800701da003c002800d00020ea400480d9059e00541988026801300f401c80de800b001c01f80030a362b2406f80410f2d00060078001042a000400b8031001e00fc00285a10022002402b87048013003c00080170062007400481bd02490026007803f0002005c01880630011004600280110002005c00180210062003c01f80150b4201a413f8007062e1a44381802d005e051409582ba805f000400b8031003a08bc412402d828e04d441385470225004600080170062003c01f85a1000e07240918011005e002408180631022017c01640058006146c00e8021007e001c007800d0752000400b8031004e0cd419883030602038c2d0854511fa0b241178004805b072400080170eca1c0c21786d8800b245c38180050776050c0e44027801e0004024821510790036013800d03ba01a419a87b9043a1f1a007c007007e000c00e851b0496034401589850a1a287c4ed802700d20112003c001002e00c400e822f000d002638b87110e2a0c9402a4007800600240db802d000e010c01f8001002e00c41c8851b001e14dc03984c9013e028c06c804f0b42093c28f85c10e2e1c441998714809f092c015898501660d04286400f800600240db802d000e00fc000801700620e4428d800f01ea037c05d86b504ae170448f804f005626140498a6e809f1c5c388811d0e290026021803f0002005c010803101e2026c29880490012) (ReplayFast.packedGroup 4 0x25c4122809d011a0174007801900ce177436b400f887a126a006c71b137a1bda005c001000e016c1c680090006005c002852101320cec30b84d706ae0e5405f810f0182198401d80bb0c4201dc03d80d500960b3c118801503a201542f881270d55002600180170002016c444876d0e0a001c002874f075a0e341dc85f90b86253c36d85f10afa08f404c891500120b241ab807d0176273c38b40098af6267409884c9012a1c5a003c7650006005c000852111121da43818691047a122c052871512e2039c05581590369001600180170002041429080a90992040405d84d70592178400d87650ed2141c284801f0e061a44052823d0e2a00ec12287be8007016c007800513a213ec0068019003e0e44000807f099213f4311862b0b62247c0018007138a04440e6823102761d6438a83210e21001e02d839109f6001400789d1000201fc26484fd0c56247c311890d001a006400f8009000e0ee4190839d00161c42004c00100b6003c00289d100120b2427d807f069e037c4e3855714d1003e002805b09f60004290809901a225c412280e706c6074c0ea800f05920cec330846d011a043c04e84f906fe01fc1a780df0202008a007c01f156a02f43b4874b100e188c1ce890d01121c0a006c00500b600040068971048a02ac1b181cd001e)) (q (ReplayFast.packedGroup 1 0x14290809900b60e34444800b0592014c074886500a215ec2f685ef0be20194264890d087615f443983490106035c07f80f504c603141b3800d098e) (ReplayFast.packedGroup 0 0x1f0012000c00b8001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17021 : (runProg 6 (evenMask 217) (s17021,get4 s17021 0) p17021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h78 h79 h80 h87 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s17021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7425 u94 94),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1388,(R u113 Z2555 113),Z3794⟩,⟨(R u1 Z200 1),(R u107 Z1818 107),(R u126 Z2778 126),Z4512⟩,⟨(R Z934 u90 90),Z2025,(R (R Z3077 u28 28) u64 64),(R (R (R Z4820 u8 8) u72 72) u87 87)⟩,⟨(R Z1142 u94 94),(R u43 Z2243 43),Z3488,(R Z5803 u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7602 u94 94),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1489,(R u113 Z2612 113),Z3854⟩,⟨(R u78 Z282 78),Z1869,(R (R Z2837 u87 87) u120 120),(R Z4676 u112 112)⟩,⟨Z995,Z2060,(R u126 (R u109 Z3141 109) 126),(R (R Z4851 u8 8) u72 72)⟩,⟨Z1159,(R u45 Z2307 45),Z3540,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7739 u28 28) u94 94),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1587,Z2664,(R (R (R Z3994 u8 8) u72 72) u87 87)⟩,⟨(R u78 Z503 78),Z1889,(R u113 Z2928 113),(R (R (R Z4742 u8 8) u72 72) u76 76)⟩,⟨Z1025,(R u109 (R u107 Z2141 107) 109),(R Z3235 u64 64),(R (R (R Z4871 u8 8) u72 72) u112 112)⟩,⟨(R Z1223 u22 22),(R u49 Z2491 49),Z3618,(R Z6542 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u113 (R u65 Z1723 65) 113),(R u113 Z2713 113),(R (R Z4068 u76 76) u87 87)⟩,⟨(R u80 (R u79 Z758 79) 80),Z1975,(R u43 Z3009 43),(R (R (R Z4801 u8 8) u22 22) u72 72)⟩,⟨Z1077,(R u43 Z2221 43),Z3352,(R (R Z4891 u8 8) u72 72)⟩,⟨(R u26 Z1313 26),(R u49 Z2523 49),Z3708,(R (R Z7008 u64 64) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7451 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1403,Z2575,Z3810⟩,⟨(R u65 Z227 65),Z1840,Z2795,(R Z4538 u120 120)⟩,⟨Z959,Z2038,Z3091,(R (R (R Z4825 u8 8) u72 72) u87 87)⟩,⟨(R Z1146 u94 94),(R u43 Z2247 43),Z3496,Z6102⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z7647 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1515 u77 77) u94 94),(R u113 Z2617 113),Z3861⟩,⟨(R Z296 u72 72),Z1877,Z2843,Z4692⟩,⟨Z1002,(R Z2074 u8 8),(R u109 Z3150 109),(R (R Z4856 u8 8) u72 72)⟩,⟨Z1163,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3550,Z6426⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7775 u64 64) u94 94),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u79 Z1614 79),(R Z2675 u120 120),(R (R Z4008 u8 8) u72 72)⟩,⟨(R u43 Z522 43),(R u109 Z1924 109),Z2946,(R (R (R (R Z4747 u8 8) u72 72) u76 76) u120 120)⟩,⟨Z1029,Z2177,Z3252,(R (R Z4876 u8 8) u72 72)⟩,⟨(R (R (R (R Z1252 u72 72) u87 87) u96 96) u120 120),(R u113 Z2506 113),Z3635,(R Z6594 u94 94)⟩⟩,⟨⟨(R Z164 u8 8),Z1755,(R u113 Z2720 113),(R Z4100 u76 76)⟩,⟨(R u49 (R u1 Z849 1) 49),Z1985,(R u107 Z3028 107),(R (R (R Z4805 u8 8) u22 22) u72 72)⟩,⟨Z1093,(R u43 Z2225 43),Z3372,(R (R (R Z4897 u8 8) u72 72) u112 112)⟩,⟨(R u26 Z1317 26),(R u49 Z2527 49),Z3722,(R Z7139 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7502 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1448,(R u49 Z2579 49),Z3817⟩,⟨Z247,Z1851,Z2807,(R Z4604 u112 112)⟩,⟨(R Z984 u87 87),(R Z2046 u111 111),Z3099,(R (R Z4841 u8 8) u72 72)⟩,⟨Z1151,(R u43 Z2252 43),Z3505,(R Z6198 u94 94)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7658 u94 94),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1572,Z2649,Z3875⟩,⟨(R u79 Z341 79),Z1881,Z2850,(R Z4712 u120 120)⟩,⟨Z1017,(R (R (R Z2099 u72 72) u112 112) u120 120),(R u126 Z3195 126),(R (R (R Z4862 u8 8) u72 72) u96 96)⟩,⟨Z1167,(R u45 (R u43 Z2383 43) 45),Z3572,Z6442⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7786 u64 64) u94 94),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1648 u16 16) u28 28) u64 64),(R Z2679 u120 120),(R (R (R Z4030 u8 8) u72 72) u112 112)⟩,⟨(R u107 (R u79 Z557 79) 107),Z1939,(R u126 Z2973 126),(R (R Z4788 u8 8) u72 72)⟩,⟨Z1033,Z2201,(R Z3262 u111 111),(R (R Z4880 u8 8) u72 72)⟩,⟨Z1280,(R u113 Z2511 113),Z3652,Z6606⟩⟩,⟨⟨Z177,Z1772,Z2734,(R Z4112 u76 76)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z1995 u110 110),(R u107 Z3037 107),(R (R (R (R Z4809 u8 8) u22 22) u72 72) u120 120)⟩,⟨Z1125,(R u107 Z2230 107),Z3380,(R (R Z5420 u22 22) u87 87)⟩,⟨(R u26 Z1327 26),(R u49 Z2531 49),Z3760,(R Z7201 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7568 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1466,(R u113 Z2602 113),Z3826⟩,⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z1862,Z2830,Z4652⟩,⟨Z989,Z2051,(R u45 Z3121 45),(R (R Z4846 u8 8) u72 72)⟩,⟨Z1155,(R (R Z2294 u76 76) u112 112),Z3521,Z6326⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7704 u64 64) u94 94),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1577,Z2653,Z3885⟩,⟨(R Z455 u77 77),Z1885,Z2859,(R (R (R (R Z4737 u8 8) u72 72) u76 76) u87 87)⟩,⟨Z1021,(R u45 (R u43 Z2103 43) 45),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R (R Z4867 u8 8) u72 72) u96 96)⟩,⟨Z1206,(R (R Z2458 u16 16) u64 64),Z3613,Z6510⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7796 u64 64) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2694 49),(R (R Z4038 u8 8) u72 72)⟩,⟨(R (R Z590 u16 16) u28 28),Z1959,(R u126 Z2989 126),(R (R (R Z4794 u8 8) u72 72) u112 112)⟩,⟨Z1042,(R Z2206 u110 110),Z3318,(R (R (R Z4885 u8 8) u72 72) u120 120)⟩,⟨(R Z1304 u90 90),(R u113 Z2516 113),Z3683,(R Z6797 u94 94)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z1781,(R (R Z2760 u22 22) u62 62),(R Z4398 u87 87)⟩,⟨(R Z930 u90 90),Z2018,(R u107 Z3045 107),(R (R (R Z4815 u8 8) u72 72) u87 87)⟩,⟨Z1133,(R u107 Z2238 107),Z3432,(R (R Z5554 u87 87) u112 112)⟩,⟨Z1377,(R u113 Z2551 113),Z3764,(R (R Z7248 u28 28) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7434 u28 28),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1391,(R u113 Z2556 113),Z3795⟩,⟨(R u1 Z206 1),(R u107 Z1819 107),(R u126 Z2780 126),Z4522⟩,⟨Z941,Z2026,(R (R Z3078 u28 28) u64 64),(R (R (R (R Z4821 u8 8) u72 72) u87 87) u112 112)⟩,⟨(R Z1143 u94 94),(R u43 Z2244 43),Z3489,Z5903⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7604 u64 64) u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1503,(R u113 Z2613 113),Z3858⟩,⟨(R u78 Z290 78),Z1873,(R (R Z2838 u87 87) u120 120),(R Z4678 u120 120)⟩,⟨Z996,Z2061,(R u109 Z3143 109),(R (R Z4853 u8 8) u72 72)⟩,⟨Z1160,(R u109 Z2322 109),Z3545,(R Z6414 u94 94)⟩⟩,⟨⟨⟨Z88,(R (R (R Z7740 u28 28) u64 64) u94 94),Z88,Z88⟩,Z1590,Z2669,(R (R Z4002 u8 8) u72 72)⟩,⟨(R (R Z509 u76 76) u90 90),(R u45 Z1892 45),(R u113 Z2934 113),(R (R (R Z4743 u8 8) u72 72) u76 76)⟩,⟨Z1026,Z2155,(R Z3236 u64 64),(R (R (R Z4872 u8 8) u72 72) u120 120)⟩,⟨(R (R Z1224 u8 8) u22 22),(R u49 Z2495 49),Z3619,(R Z6562 u28 28)⟩⟩,⟨⟨Z139,Z1731,(R u113 Z2714 113),(R Z4078 u76 76)⟩,⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z1976,(R u43 Z3011 43),(R (R (R Z4802 u8 8) u22 22) u72 72)⟩,⟨(R Z1089 u87 87),(R u43 Z2222 43),Z3353,(R (R Z4893 u8 8) u72 72)⟩,⟨(R u26 Z1314 26),(R u49 Z2524 49),Z3715,(R Z7098 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7455 u94 94),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1409,(R u49 Z2576 49),Z3811⟩,⟨(R u65 Z232 65),Z1847,Z2796,Z4550⟩,⟨Z960,Z2041,Z3093,(R (R Z4838 u8 8) u72 72)⟩,⟨(R Z1147 u94 94),(R u43 Z2248 43),Z3498,Z6118⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7649 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1516 u77 77) u94 94),Z2628,Z3863⟩,⟨Z300,Z1878,Z2844,(R (R Z4696 u112 112) u120 120)⟩,⟨Z1005,(R Z2075 u8 8),(R u109 Z3151 109),(R (R Z4858 u8 8) u72 72)⟩,⟨Z1164,(R u45 Z2330 45),Z3551,Z6430⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7781 u64 64) u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u79 Z1617 79),(R Z2676 u120 120),(R (R (R Z4010 u8 8) u72 72) u96 96)⟩,⟨(R u107 (R u79 Z551 79) 107),(R u109 Z1925 109),Z2949,(R (R (R Z4748 u8 8) u72 72) u76 76)⟩,⟨Z1030,Z2178,(R Z3258 u111 111),(R (R Z4877 u8 8) u72 72)⟩,⟨(R (R (R Z1253 u72 72) u96 96) u120 120),(R u113 Z2507 113),Z3639,(R (R Z6597 u64 64) u94 94)⟩⟩,⟨⟨Z165,Z1756,(R u113 Z2725 113),(R (R Z4104 u76 76) u112 112)⟩,⟨(R u49 (R u1 Z850 1) 49),Z1988,(R u107 Z3031 107),(R (R (R Z4806 u8 8) u22 22) u72 72)⟩,⟨(R Z1094 u87 87),(R u107 Z2226 107),Z3373,(R (R (R Z4898 u8 8) u72 72) u120 120)⟩,⟨(R u26 Z1324 26),(R u49 Z2528 49),Z3756,(R Z7142 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7503 u94 94),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1460 u76 76) u90 90) u96 96),(R u49 Z2588 49),Z3818⟩,⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z1853,Z2809,(R Z4608 u120 120)⟩,⟨(R Z985 u87 87),(R Z2047 u111 111),Z3102,(R (R Z4843 u8 8) u72 72)⟩,⟨Z1152,(R u107 Z2270 107),Z3506,Z6214⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7659 u64 64) u94 94),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1573,Z2650,Z3880⟩,⟨(R u79 Z344 79),Z1882,Z2852,(R Z4720 u120 120)⟩,⟨Z1018,(R (R (R Z2100 u72 72) u112 112) u120 120),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R (R (R Z4863 u8 8) u72 72) u96 96) u112 112)⟩,⟨Z1171,(R u45 (R u43 Z2393 43) 45),Z3575,(R Z6446 u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7790 u64 64) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1649 u16 16) u64 64),(R Z2680 u120 120),(R (R (R Z4032 u8 8) u72 72) u112 112)⟩,⟨(R u107 Z558 107),Z1943,(R u126 Z2978 126),(R (R (R Z4789 u8 8) u72 72) u96 96)⟩,⟨Z1034,(R Z2202 u110 110),(R Z3263 u111 111),(R (R Z4882 u8 8) u72 72)⟩,⟨Z1292,(R u113 Z2512 113),Z3654,Z6638⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z1778,(R (R Z2756 u22 22) u62 62),(R Z4120 u76 76)⟩,⟨(R u113 (R u65 Z876 65) 113),Z1996,(R u107 Z3041 107),(R (R (R Z4810 u8 8) u22 22) u72 72)⟩,⟨Z1127,(R u107 Z2232 107),Z3382,(R (R Z5476 u22 22) u112 112)⟩,⟨(R (R u26 Z1331 26) u28 28),(R u49 Z2532 49),Z3761,(R Z7229 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z7569 u94 94),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1468,(R u113 Z2603 113),Z3829⟩,⟨(R (R Z272 u14 14) u22 22),Z1864,(R Z2834 u120 120),(R Z4656 u112 112)⟩,⟨Z990,Z2052,(R u126 (R u109 Z3134 109) 126),(R (R Z4848 u8 8) u72 72)⟩,⟨Z1156,(R u45 Z2299 45),Z3524,Z6350⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7732 u64 64),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1579,Z2654,(R (R (R Z3974 u8 8) u72 72) u76 76)⟩,⟨Z459,Z1886,(R Z2861 u64 64),(R (R (R Z4739 u8 8) u72 72) u76 76)⟩,⟨Z1022,(R u109 (R u107 Z2129 107) 109),Z3211,(R (R Z4868 u8 8) u72 72)⟩,⟨Z1208,(R (R Z2459 u16 16) u64 64),Z3614,Z6526⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7836 u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u49 Z2700 49),(R (R Z4040 u8 8) u72 72)⟩,⟨(R (R Z591 u16 16) u28 28),Z1962,(R Z2996 u90 90),(R (R (R Z4795 u8 8) u72 72) u120 120)⟩,⟨(R Z1063 u22 22),(R u43 Z2212 43),Z3322,(R (R Z4886 u8 8) u72 72)⟩,⟨(R Z1305 u90 90),(R u113 Z2517 113),Z3684,(R Z6820 u94 94)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z1782,(R u126 Z2768 126),(R (R Z4408 u87 87) u120 120)⟩,⟨(R Z931 u90 90),Z2020,Z3052,(R (R (R (R Z4816 u8 8) u72 72) u87 87) u96 96)⟩,⟨Z1134,(R u107 Z2239 107),Z3433,(R (R Z5555 u87 87) u120 120)⟩,⟨(R Z1383 u28 28),(R u113 Z2552 113),Z3765,(R Z7257 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7443 u64 64),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1394,(R u113 Z2557 113),Z3799⟩,⟨(R u65 Z221 65),Z1833,(R Z2783 u120 120),Z4528⟩,⟨Z957,Z2032,Z3087,(R (R (R (R Z4822 u8 8) u72 72) u87 87) u120 120)⟩,⟨Z1144,(R u43 Z2245 43),Z3491,Z5978⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z7643 u28 28) u94 94),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1507,(R u113 Z2614 113),Z3859⟩,⟨(R u78 Z291 78),Z1875,(R Z2839 u87 87),(R Z4680 u120 120)⟩,⟨Z999,Z2063,(R u109 Z3145 109),(R (R (R Z4854 u8 8) u72 72) u112 112)⟩,⟨Z1161,(R u109 Z2323 109),Z3546,Z6418⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z7769 u94 94),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u79 Z1610 79),Z2670,(R (R Z4004 u8 8) u72 72)⟩,⟨Z512,(R u45 Z1899 45),(R u113 Z2937 113),(R (R (R Z4745 u8 8) u72 72) u76 76)⟩,⟨Z1027,Z2175,Z3244,(R (R Z4873 u8 8) u72 72)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),(R u49 Z2496 49),Z3620,(R Z6574 u94 94)⟩⟩,⟨⟨Z141,Z1742,(R u113 Z2718 113),(R Z4086 u76 76)⟩,⟨(R u49 (R u1 Z840 1) 49),Z1981,(R u43 Z3015 43),(R (R (R (R Z4803 u8 8) u22 22) u72 72) u96 96)⟩,⟨(R Z1090 u87 87),(R u43 Z2223 43),Z3357,(R (R (R (R Z4894 u8 8) u72 72) u112 112) u120 120)⟩,⟨(R u26 Z1315 26),(R u49 Z2525 49),Z3716,(R Z7109 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z7460 u64 64) u94 94),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1411,(R u49 Z2577 49),Z3813⟩,⟨(R u65 Z233 65),Z1849,Z2797,(R Z4564 u96 96)⟩,⟨Z971,(R Z2043 u111 111),Z3096,(R (R (R Z4839 u8 8) u72 72) u96 96)⟩,⟨Z1149,(R u43 Z2249 43),Z3500,Z6182⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7653 u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1517 u77 77) u94 94),Z2645,Z3866⟩,⟨(R (R Z321 u8 8) u15 15),Z1879,Z2846,(R Z4700 u112 112)⟩,⟨Z1008,Z2076,(R u126 Z3186 126),(R (R (R Z4859 u8 8) u72 72) u96 96)⟩,⟨Z1165,(R u45 Z2331 45),Z3553,Z6434⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7782 u94 94),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1627,(R Z2677 u120 120),(R (R (R Z4012 u8 8) u72 72) u96 96)⟩,⟨(R u107 Z554 107),(R u109 Z1930 109),(R u26 Z2956 26),(R (R (R Z4750 u8 8) u72 72) u76 76)⟩,⟨Z1031,Z2179,(R Z3260 u111 111),(R (R (R Z4878 u8 8) u72 72) u112 112)⟩,⟨Z1254,(R u113 Z2509 113),Z3641,(R (R Z6598 u64 64) u94 94)⟩⟩,⟨⟨(R Z166 u8 8),Z1768,(R u113 Z2726 113),(R (R Z4106 u76 76) u120 120)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z1993 u110 110),(R u107 Z3033 107),(R (R (R Z4807 u8 8) u22 22) u72 72)⟩,⟨Z1122,(R u107 Z2228 107),Z3375,(R (R (R Z4900 u8 8) u72 72) u120 120)⟩,⟨(R u26 Z1325 26),(R u49 Z2529 49),Z3758,(R (R Z7144 u64 64) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7533 u94 94),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1462 u76 76) u90 90) u96 96),(R u49 Z2590 49),Z3821⟩,⟨(R (R Z269 u8 8) u14 14),Z1856,Z2810,Z4612⟩,⟨Z986,(R Z2048 u111 111),Z3105,(R (R (R Z4844 u8 8) u72 72) u112 112)⟩,⟨Z1153,(R u107 Z2271 107),Z3517,Z6218⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7688 u28 28) u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1574,Z2651,Z3881⟩,⟨(R (R Z349 u72 72) u87 87),Z1883,Z2853,Z4728⟩,⟨Z1019,(R (R (R Z2101 u72 72) u112 112) u120 120),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R (R (R Z4864 u8 8) u72 72) u96 96) u120 120)⟩,⟨Z1172,(R u45 (R u43 Z2394 43) 45),Z3578,Z6466⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7793 u64 64) u94 94),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1650 u16 16) u28 28) u64 64),(R u49 Z2682 49),(R (R (R Z4034 u8 8) u72 72) u120 120)⟩,⟨(R (R Z586 u16 16) u28 28),Z1955,(R u126 Z2983 126),(R (R Z4790 u8 8) u72 72)⟩,⟨Z1035,(R Z2203 u110 110),(R u126 Z3291 126),(R (R Z4883 u8 8) u72 72)⟩,⟨Z1293,(R u113 Z2513 113),Z3672,Z6694⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z1779,(R Z2757 u22 22),(R Z4378 u87 87)⟩,⟨Z883,Z2006,(R u107 Z3042 107),(R (R (R Z4812 u8 8) u22 22) u72 72)⟩,⟨Z1128,(R u107 Z2233 107),Z3388,(R Z5533 u87 87)⟩,⟨Z1360,(R u113 Z2549 113),Z3762,(R Z7238 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7588 u28 28) u94 94),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1471,(R u113 Z2604 113),Z3830⟩,⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z1866,(R (R Z2835 u87 87) u120 120),Z4664⟩,⟨Z992,Z2054,(R u126 (R u109 Z3137 109) 126),(R (R (R Z4849 u8 8) u72 72) u96 96)⟩,⟨Z1157,(R u45 Z2300 45),Z3525,Z6402⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7735 u28 28) u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1581,Z2662,(R (R (R Z3976 u8 8) u72 72) u76 76)⟩,⟨(R u26 Z475 26),Z1887,(R Z2864 u64 64),(R (R (R Z4740 u8 8) u72 72) u76 76)⟩,⟨Z1023,(R u109 (R u107 Z2139 107) 109),(R Z3232 u64 64),(R (R Z4869 u8 8) u72 72)⟩,⟨Z1210,(R (R Z2460 u16 16) u64 64),Z3616,(R (R Z6534 u28 28) u94 94)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7847 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2708 113),(R (R Z4046 u8 8) u72 72)⟩,⟨(R u80 (R u78 Z708 78) 80),Z1967,Z2999,(R (R Z4798 u8 8) u72 72)⟩,⟨(R Z1065 u22 22),(R u43 Z2213 43),Z3328,(R (R (R Z4889 u8 8) u72 72) u112 112)⟩,⟨Z1306,(R u113 Z2521 113),Z3690,(R Z6850 u94 94)⟩⟩,⟨⟨Z194,Z1807,(R u126 Z2769 126),(R Z4420 u87 87)⟩,⟨Z932,Z2021,(R (R Z3075 u28 28) u64 64),(R (R (R Z4817 u8 8) u72 72) u87 87)⟩,⟨Z1137,(R u107 Z2240 107),Z3434,(R Z5721 u120 120)⟩,⟨(R Z1385 u28 28),(R u113 Z2553 113),Z3769,(R (R Z7264 u64 64) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7444 u28 28) u94 94),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1395,(R u113 Z2558 113),Z3800⟩,⟨(R u65 Z226 65),Z1837,Z2787,Z4530⟩,⟨Z958,Z2035,Z3090,(R (R (R Z4823 u8 8) u72 72) u87 87)⟩,⟨(R Z1145 u94 94),(R u43 Z2246 43),Z3495,Z6050⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7644 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1513 u77 77) u94 94),(R u113 Z2616 113),Z3860⟩,⟨(R u78 Z293 78),Z1876,Z2841,Z4684⟩,⟨Z1001,Z2066,(R u109 Z3147 109),(R (R (R Z4855 u8 8) u72 72) u120 120)⟩,⟨Z1162,(R u109 Z2325 109),Z3547,Z6422⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z7774 u94 94),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1611,Z2674,(R (R Z4006 u8 8) u72 72)⟩,⟨(R u43 Z521 43),(R u109 Z1918 109),Z2942,(R (R (R (R Z4746 u8 8) u72 72) u76 76) u112 112)⟩,⟨Z1028,Z2176,Z3246,(R (R Z4875 u8 8) u72 72)⟩,⟨(R (R (R (R Z1251 u72 72) u87 87) u96 96) u120 120),(R u49 Z2505 49),Z3633,(R Z6578 u94 94)⟩⟩,⟨⟨Z161,Z1754,(R u113 Z2719 113),(R Z4090 u76 76)⟩,⟨(R u49 (R u1 Z846 1) 49),Z1982,(R u43 Z3018 43),(R (R (R Z4804 u8 8) u22 22) u72 72)⟩,⟨(R Z1091 u87 87),(R u43 Z2224 43),Z3359,(R (R (R Z4895 u8 8) u72 72) u112 112)⟩,⟨(R u26 Z1316 26),(R u49 Z2526 49),Z3719,(R (R Z7128 u28 28) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7488 u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1412,(R u49 Z2578 49),Z3816⟩,⟨(R u65 Z239 65),Z1850,Z2805,Z4600⟩,⟨(R Z983 u87 87),(R Z2044 u111 111),Z3098,(R (R Z4840 u8 8) u72 72)⟩,⟨Z1150,(R u43 Z2250 43),Z3501,Z6186⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7657 u94 94),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z1520 26),Z2646,Z3868⟩,⟨(R Z323 u8 8),Z1880,Z2847,(R Z4708 u112 112)⟩,⟨Z1016,(R (R Z2097 u72 72) u112 112),(R u126 Z3189 126),(R (R (R Z4860 u8 8) u72 72) u96 96)⟩,⟨Z1166,(R u45 Z2334 45),Z3564,Z6438⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7784 u94 94),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1647 u28 28) u64 64),Z2678,(R (R Z4018 u8 8) u72 72)⟩,⟨(R u107 (R u79 Z556 79) 107),(R u109 Z1931 109),(R u26 Z2962 26),(R (R (R Z4784 u8 8) u22 22) u72 72)⟩,⟨Z1032,Z2197,(R Z3261 u111 111),(R (R (R Z4879 u8 8) u72 72) u120 120)⟩,⟨(R u26 Z1255 26),(R u113 Z2510 113),Z3649,(R (R Z6599 u64 64) u94 94)⟩⟩,⟨⟨(R Z167 u8 8),Z1771,Z2731,(R (R Z4108 u76 76) u120 120)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z1994 u110 110),(R u107 Z3035 107),(R (R (R (R Z4808 u8 8) u22 22) u72 72) u112 112)⟩,⟨Z1124,(R u107 Z2229 107),Z3378,(R (R Z4902 u8 8) u72 72)⟩,⟨(R u26 Z1326 26),(R u49 Z2530 49),Z3759,(R Z7192 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7538 u64 64) u94 94),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R (R Z1465 u76 76) u90 90) u96 96),(R u49 Z2591 49),Z3825⟩,⟨(R (R Z270 u8 8) u22 22),Z1858,Z2827,Z4620⟩,⟨(R Z988 u87 87),Z2049,(R u45 Z3117 45),(R (R (R Z4845 u8 8) u72 72) u120 120)⟩,⟨Z1154,(R u107 Z2276 107),Z3519,Z6298⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7695 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1576,Z2652,Z3883⟩,⟨(R u65 Z440 65),Z1884,Z2856,(R (R (R (R Z4736 u8 8) u22 22) u72 72) u76 76)⟩,⟨Z1020,Z2102,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R (R Z4865 u8 8) u72 72) u96 96)⟩,⟨Z1201,(R Z2457 u16 16),Z3589,Z6486⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7795 u64 64) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1651 u16 16) u28 28) u64 64),(R u49 Z2688 49),(R (R (R Z4036 u8 8) u72 72) u120 120)⟩,⟨(R (R Z588 u16 16) u28 28),Z1956,(R u126 Z2984 126),(R (R Z4791 u8 8) u72 72)⟩,⟨Z1041,(R Z2204 u110 110),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z4884 u8 8) u72 72) u112 112)⟩,⟨(R Z1302 u90 90),(R u113 Z2515 113),Z3680,(R Z6784 u94 94)⟩⟩,⟨⟨(R Z190 u72 72),Z1780,(R (R Z2759 u22 22) u62 62),(R Z4388 u87 87)⟩,⟨(R Z906 u22 22),Z2017,(R u107 Z3044 107),(R (R (R Z4814 u8 8) u72 72) u87 87)⟩,⟨Z1131,(R u107 Z2234 107),Z3390,(R Z5551 u87 87)⟩,⟨Z1374,(R u113 Z2550 113),Z3763,(R Z7247 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7599 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1477,(R u113 Z2605 113),Z3831⟩,⟨(R u78 Z281 78),Z1867,(R (R Z2836 u87 87) u120 120),Z4672⟩,⟨Z993,Z2057,(R u126 (R u109 Z3139 109) 126),(R (R Z4850 u8 8) u72 72)⟩,⟨Z1158,(R u45 Z2301 45),Z3536,Z6406⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7738 u28 28) u94 94),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1585,Z2663,(R (R (R Z3990 u8 8) u22 22) u72 72)⟩,⟨(R u78 Z492 78),Z1888,(R Z2865 u64 64),(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96)⟩,⟨Z1024,(R u109 (R u107 Z2140 107) 109),(R Z3234 u64 64),(R (R Z4870 u8 8) u72 72)⟩,⟨Z1219,(R u49 Z2490 49),Z3617,(R Z6538 u28 28)⟩⟩,⟨⟨(R u65 Z128 65),(R u113 (R u65 Z1720 65) 113),(R u113 Z2712 113),(R (R Z4048 u8 8) u72 72)⟩,⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z1970,(R u43 Z3005 43),(R (R (R (R Z4799 u8 8) u22 22) u72 72) u87 87)⟩,⟨Z1076,(R u43 Z2214 43),Z3351,(R (R (R Z4890 u8 8) u72 72) u120 120)⟩,⟨(R u26 Z1312 26),Z2522,Z3694,(R (R Z6855 u64 64) u94 94)⟩⟩,⟨⟨(R u1 Z195 1),(R u107 Z1815 107),(R u126 Z2777 126),(R Z4496 u112 112)⟩,⟨(R Z933 u90 90),Z2022,(R Z3076 u28 28),(R (R (R Z4818 u8 8) u72 72) u87 87)⟩,⟨Z1140,(R (R u107 Z2241 107) u111 111),Z3437,(R Z5802 u112 112)⟩,⟨Z1387,(R u113 Z2554 113),Z3793,(R Z7402 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17021 ok17021)
