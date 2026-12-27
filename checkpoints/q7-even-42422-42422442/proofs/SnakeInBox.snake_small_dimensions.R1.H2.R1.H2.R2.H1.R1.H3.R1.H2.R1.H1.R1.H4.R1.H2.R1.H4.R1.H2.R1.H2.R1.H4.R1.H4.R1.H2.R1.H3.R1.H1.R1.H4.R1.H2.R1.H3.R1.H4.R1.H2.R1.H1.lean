import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s40368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195197) (lf 8560118003799113007142) (lf 57349)) (node (lf 57728185999399) (lf 900806791724777488) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 855758700152324104) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111943) (lf 3539313) (lf 114361020940336) (lf 110512261111943)) (node (lf 130304007577771) (lf 9371657641756916432920) (lf 130304007577771) (lf 130304007577771)) (node (lf 1495254456089550922) (lf 116012436537358) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 110621361578709332567834702) (lf 9002749779680795328532) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 46730922074117) (lf 927848735823216664) (lf 140750642249788) (lf 46730922074117)) (node (lf 4094107699) (lf 7600833264370896437278) (lf 4094107699) (lf 4094107699)) (node (lf 729159) (lf 116012436766762) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 93469226270762) (lf 16443547861) (lf 16443547861))) (node (node (lf 1319061) (lf 1008913531397734458) (lf 1319061) (lf 1319061)) (node (lf 1126004372998078618) (lf 9371864816135868874792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2089183) (lf 1099008065611399276) (lf 2089183) (lf 2089183)) (node (lf 17248952545) (lf 6567806592340562624548) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597579) (lf 3424585) (lf 6789194546121779052586) (lf 1597579)) (node (lf 128104447402149) (lf 1144006672784883728) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 8265096213702441074752) (lf 5302198343) (lf 5302198343)) (node (lf 128108474212521) (lf 1098992667415445512) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1663115) (lf 89620398407696) (lf 1098992670099800112) (lf 1663115)) (node (lf 12819243151) (lf 8264916047727113371672) (lf 12819243151) (lf 12819243151)) (node (lf 12322920488879339913230) (lf 140752454844436) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17114718415) (lf 1153018271562596372) (lf 17114718415) (lf 17114718415))) (node (node (lf 1253527) (lf 864780749256523806) (lf 1044949475510779966) (lf 1253527)) (node (lf 4093943829) (lf 8855301933377975222302) (lf 4093943829) (lf 4093943829)) (node (lf 1728663) (lf 116012436815920) (lf 1728663) (lf 1728663)) (node (lf 134155989614776) (lf 140749300826160) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 12953329823) (lf 1080971125838446656) (lf 12953329823) (lf 12953329823)) (node (lf 106115691405471) (lf 7527136367765052981292) (lf 106115691405471) (lf 106115691405471)) (node (lf 876647) (lf 882793497022201864) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 1153018272636338212) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3539285) (lf 1153022671085568042) (lf 1613957)) (node (lf 128105521160329) (lf 900825483422728208) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 9372026963314640552008) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 1153011674090078222) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204103) (lf 107215269134352) (lf 140749434224690) (lf 17043571204103)) (node (lf 1071961176731369614) (lf 9371810764144247308312) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 123709085573321) (lf 17181696160) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074417) (lf 1062930883168141332) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 101715631349911) (lf 837761900606865448) (lf 140753461969006) (lf 101715631349911)) (node (lf 104465551376534) (lf 9372026940224896368670) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101272265) (lf 950367285863284792) (lf 15101272265) (lf 15101272265)) (node (lf 17249034477) (lf 13959954492) (lf 17249034477) (lf 17249034477))) (node (node (lf 3020234789) (lf 1144026468625399884) (lf 3020234789) (lf 3020234789)) (node (lf 1581121) (lf 9371873825534146887724) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 1044925280483246116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 8707908131370195288106) (lf 13355835527)) (node (lf 15772115115) (lf 1008922871206674448) (lf 15772115115) (lf 15772115115)) (node (lf 8560262138234951729288) (lf 1004392885984198664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177957) (lf 1153052356020912142) (lf 16175177957) (lf 16175177957))) (node (node (lf 1225005488064806920) (lf 139648916504592) (lf 1062963873617641528) (lf 1225005488064806920)) (node (lf 11879686313) (lf 8855446045267516456984) (lf 11879686313) (lf 11879686313)) (node (lf 1990867) (lf 1099000915631702052) (lf 1990867) (lf 1990867)) (node (lf 9445818464106941382832) (lf 1044925284241702948) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1269787) (lf 1008900885470511148) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 9371783751342576058408) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 17180549180) (lf 1728715) (lf 1728715)) (node (lf 141304358887615) (lf 134154378543220) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11342766215) (lf 711652306021711888) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695665) (lf 8265042167208377647162) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 8707628889501600137224) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 8781713118765142343716) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 114360349851686) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1008893184392282128) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115943859833552900) (lf 8265042170506912530496) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 1062924286098374664) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 3187075) (lf 1098975073886765104) (lf 110512261243017)) (node (lf 11879686309) (lf 7379454317788934766616) (lf 11879686309) (lf 11879686309)) (node (lf 130305886871749) (lf 140752454795278) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194347) (lf 6567806583544469602324) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 134154378182716) (lf 10268876933)) (node (lf 4094058533) (lf 9371720695450234617886) (lf 4094058533) (lf 4094058533)) (node (lf 974931) (lf 1071972721200316458) (lf 974931) (lf 974931)) (node (lf 17248985321) (lf 1062942981286101034) (lf 17248985321) (lf 17248985321))) (node (node (lf 10551960982613777399830) (lf 1144021520219095098) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575931) (lf 8855446054063609479208) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457348696) (lf 6272532570977943535624) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248952513) (lf 936842191987621924) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 8560081977201117233194) (lf 1409359877)) (node (lf 101716168335497) (lf 927836086473162768) (lf 101716168335497) (lf 101716168335497)) (node (lf 15503843527) (lf 9371954901322555981888) (lf 15503843527) (lf 15503843527)) (node (lf 15638012073) (lf 1153051256106614792) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624500363) (lf 86865915133968) (lf 9003074054247129382960) (lf 13624500363)) (node (lf 11476983951) (lf 7379535382582227583000) (lf 11476983951) (lf 11476983951)) (node (lf 131405666967751) (lf 122607358967856) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946225) (lf 8707664924895688933396) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1302679) (lf 927848736225869854) (lf 8707908142365311565886) (lf 1302679)) (node (lf 12819308723) (lf 8265042151815214858270) (lf 12819308723) (lf 12819308723)) (node (lf 999917878626533526) (lf 1062965522348212272) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 8523833403) (lf 114361155977266) (lf 8523833403) (lf 8523833403))) (node (node (lf 15100813465) (lf 927851485340483656) (lf 15100813465) (lf 15100813465)) (node (lf 12953575583) (lf 8855301941074556616748) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 1098966279136378888) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 8707664933691781955620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1044928579018129450) (lf 1105927)) (node (lf 8560118009301034123400) (lf 1008911876090232848) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119311039013061) (lf 9371900864724097204300) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129722712141) (lf 6789194530728616263694) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961593097067841052682) (lf 112155286855696) (lf 9003074055346641010738) (lf 9961593097067841052682)) (node (lf 35737416605737) (lf 8855337958876459368472) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579145) (lf 950356289404665892) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419347177) (lf 1153025968144105492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715094446217) (lf 900827139132686376) (lf 1153052362329145452) (lf 101715094446217)) (node (lf 3825541145) (lf 7527046293573482151976) (lf 3825541145) (lf 3825541145)) (node (lf 14564270233) (lf 140752455139384) (lf 14564270233) (lf 14564270233)) (node (lf 17181917428) (lf 134151156957244) (lf 17181917428) (lf 17181917428))) (node (node (lf 774711505958748292) (lf 1144027568137027662) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 35738222010417) (lf 8855446056262632734764) (lf 35738222010417) (lf 35738222010417)) (node (lf 7047258181) (lf 6494001586253917896712) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 140748494700580) (lf 3473695) (lf 3473695)))) (node (node (node (lf 40133315338245) (lf 3178861) (lf 6789203556619568693296) (lf 40133315338245)) (node (lf 33538393350187) (lf 1144037459110920208) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302231115) (lf 1004399483054063624) (lf 5302231115) (lf 5302231115)) (node (lf 16175177901) (lf 801728704534691860) (lf 16175177901) (lf 16175177901))) (node (node (lf 1225005488064806920) (lf 878288798956634136) (lf 9003074058645175894072) (lf 1225005488064806920)) (node (lf 16174686377) (lf 6862945487022662680606) (lf 16174686377) (lf 16174686377)) (node (lf 102762974726248130400632900) (lf 1004399485067329574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111830139851395719213236274) (lf 792724804620124198) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 1144008874291871788) (lf 1302683) (lf 1302683)) (node (lf 94902964506261946789871642) (lf 7822284270745919422504) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1663131) (lf 116012436930622) (lf 1663131) (lf 1663131)) (node (lf 1153061708313116862) (lf 140753058922600) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1368199) (lf 864774695634010128) (lf 1368199) (lf 1368199)) (node (lf 1153027620231119008) (lf 8265060181606887161914) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369543845) (lf 936845488643506184) (lf 15369543845) (lf 15369543845)) (node (lf 3195179) (lf 1153055656032239652) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1098969576328626214) (lf 1335429)) (node (lf 31339370061833) (lf 837761893560287248) (lf 31339370061833) (lf 31339370061833)) (node (lf 117111478853765) (lf 7822338327135587500096) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175145191) (lf 936853185225015304) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 8707718983484380266544) (lf 7379454317793297612932)) (node (lf 1062946280693907620) (lf 8264898033328603856920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027432133) (lf 950356288330924052) (lf 14027432133) (lf 14027432133)) (node (lf 140203907735759) (lf 9002776801278559600660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954846693886673028) (lf 1080971123154092056) (lf 1099005860212703292) (lf 954846693886673028)) (node (lf 7852154917) (lf 7822257243650597011486) (lf 7852154917) (lf 7852154917)) (node (lf 581655) (lf 950357389721616432) (lf 581655) (lf 581655)) (node (lf 16443449529) (lf 801737501433020464) (lf 16443449529) (lf 16443449529))) (node (node (lf 105014166282391) (lf 918841539252813888) (lf 105014166282391) (lf 105014166282391)) (node (lf 1423172670715281452) (lf 7379535393577343860780) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 123709622460577) (lf 936830095480487944) (lf 123709622460577) (lf 123709622460577)) (node (lf 3195139) (lf 6789194542823244169252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 6789203553321033809962) (lf 4630683653)) (node (lf 97318121808009) (lf 1144008871808172048) (lf 97318121808009) (lf 97318121808009)) (node (lf 40136939708425) (lf 7822347338732888768584) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 738678309348737038) (lf 7449960491) (lf 7449960491))) (node (node (lf 1417349) (lf 107213658325008) (lf 8707691962986127622194) (lf 1417349)) (node (lf 16040419471) (lf 8264979098121896673304) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 14966587452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657386792662138928) (lf 936849887495389204) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10330428896601853558792) (lf 1008893184392585246) (lf 1062963874422947908) (lf 10330428896601853558792)) (node (lf 12819308695) (lf 8265060166213724373022) (lf 12819308695) (lf 12819308695)) (node (lf 5973385241) (lf 140751649767472) (lf 5973385241) (lf 5973385241)) (node (lf 2056427) (lf 882806692772347960) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 1008916280780783688) (lf 319523) (lf 319523)) (node (lf 17114325179) (lf 8265042159511796252716) (lf 17114325179) (lf 17114325179)) (node (lf 1990887) (lf 6493992579054663139336) (lf 1990887) (lf 1990887)) (node (lf 3440913) (lf 936849888569131044) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 140748897353770) (lf 4764803079)) (node (lf 10994736881380184383522) (lf 927851479636181008) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128106595131529) (lf 9371900865823608832078) (lf 128106595131529) (lf 128106595131529)) (node (lf 110016382146554406048989228) (lf 114358739238926) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 113262784528400) (lf 114361557811256) (lf 113810124955787)) (node (lf 62126769446957) (lf 8855355973274968883224) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118984) (lf 116009483075620) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419347121) (lf 747687708834709540) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 119309428072601) (lf 837764099630121004) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581241) (lf 8855211866882985787432) (lf 1581241) (lf 1581241)) (node (lf 761883) (lf 14161674300) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 1098982773421408318) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 1080980471888609364) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 7527136375461634375738) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 936839991085285384) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 936856485638996004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40134926082057) (lf 3342701) (lf 7010591507102250238000) (lf 40134926082057)) (node (lf 59927477723179) (lf 6862900447727854010392) (lf 59927477723179) (lf 59927477723179)) (node (lf 15772262603) (lf 1044957718224109576) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 1044923084413141012) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 837759151089598488) (lf 1062953972912341052) (lf 10134659219)) (node (lf 1080969475564863656) (lf 7600815249972386922526) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 102762974726246480931749908) (lf 1044957720237375526) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1126034063570387122) (lf 114360350670886) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10671579283) (lf 900822190994817082) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 7527172394363048755240) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 122609506746436) (lf 6510321741) (lf 6510321741)) (node (lf 17249067233) (lf 6494001601647080685604) (lf 17249067233) (lf 17249067233))) (node (node (lf 26940786663461) (lf 954846689523597328) (lf 26940786663461) (lf 26940786663461)) (node (lf 1597507) (lf 8265069188806141919290) (lf 1597507) (lf 1597507)) (node (lf 7449927719) (lf 801715504489578504) (lf 7449927719) (lf 7449927719)) (node (lf 3506477) (lf 6567833615037838524454) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 140751448358950) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 927833887449874448) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8412634141899923931268) (lf 7822347334334842257472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608430249) (lf 1153029265873731592) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885804043) (lf 3539327) (lf 1153029268558086192) (lf 2885804043)) (node (lf 16040468651) (lf 7084324427007554584600) (lf 16040468651) (lf 16040468651)) (node (lf 1695823) (lf 122609506353172) (lf 1695823) (lf 1695823)) (node (lf 17114718443) (lf 792714902304587796) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563207) (lf 774708756708950046) (lf 140753326932028) (lf 2080563207)) (node (lf 7852236857) (lf 7527136360068471586846) (lf 7852236857) (lf 7852236857)) (node (lf 1827033) (lf 122607358148656) (lf 1827033) (lf 1827033)) (node (lf 15638143161) (lf 114361021759536) (lf 15638143161) (lf 15638143161))) (node (node (lf 8191210140627843104910) (lf 954870336271843392) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956063) (lf 8264979109117012951084) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 801728703729385480) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293443) (lf 936845490522554404) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 1153019372550635562) (lf 11074084997)) (node (lf 128104447385737) (lf 954865381221548048) (lf 128104447385737) (lf 128104447385737)) (node (lf 12101532535098123534344) (lf 8265096218100487585864) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726091) (lf 140748226936846) (lf 15906726091) (lf 15906726091))) (node (node (lf 112161729888388) (lf 102259078152208) (lf 882803388063383602) (lf 112161729888388)) (node (lf 16040583311) (lf 7527136356769936703512) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 127558315409512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192107217) (lf 855765297222090772) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10330573028832560971784) (lf 1144003926154002462) (lf 1071984268622545000) (lf 10330573028832560971784)) (node (lf 104465954128038) (lf 8265096195010743402526) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101272277) (lf 1099000916571226162) (lf 15101272277) (lf 15101272277)) (node (lf 17114816699) (lf 1098979474886524984) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368227) (lf 954875282128011340) (lf 1368227) (lf 1368227)) (node (lf 1564831) (lf 7822338316140471222316) (lf 1564831) (lf 1564831)) (node (lf 1925315) (lf 7010501413119470108680) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 1153022670682914852) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 1044949474168602666) (lf 11208302727)) (node (lf 11611234443) (lf 1144024264971190288) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 8855446078252865290324) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873101) (lf 936856484162600974) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706439) (lf 123151745310736) (lf 140749836877880) (lf 13892706439)) (node (lf 62125695639569) (lf 8855364980474223640600) (lf 62125695639569) (lf 62125695639569)) (node (lf 696403) (lf 1044951123033391140) (lf 696403) (lf 696403)) (node (lf 132506789224625) (lf 828752502127525924) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7969822190145161576596) (lf 878307491996762156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526441) (lf 7527109343968265453608) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608356753915930) (lf 129756532932668) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 140750643003460) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144904496058220550) (lf 1144037461594194016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 141300197744825) (lf 8855301948771138011194) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 6494019600652427411464) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 1098992669294493732) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605869320014209030) (lf 3375473) (lf 9002839867066505691184) (lf 79791760605869320014209030)) (node (lf 59927477723173) (lf 7600770210677578252312) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679437) (lf 1004384090293698574) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 6567779561946705330196) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 900809545872900120) (lf 1044942872669356092) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 6862963501421172195358) (lf 16308986035) (lf 16308986035)) (node (lf 972894631594852500) (lf 950360687853895722) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16443662549) (lf 140748629737510) (lf 16443662549) (lf 16443662549))) (node (node (lf 12550627467) (lf 927848738104918074) (lf 12550627467) (lf 12550627467)) (node (lf 102816351084699) (lf 9371846801737359360040) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 134155385569396) (lf 1040479) (lf 1040479)) (node (lf 141304358904033) (lf 936839992964333604) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 31339370061863) (lf 756691601501437968) (lf 31339370061863) (lf 31339370061863)) (node (lf 1614019) (lf 8855392020763685584954) (lf 1614019) (lf 1614019)) (node (lf 15638257831) (lf 7010591485112017682440) (lf 15638257831) (lf 15638257831)) (node (lf 3326257) (lf 1153018272770555942) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1153022670817132582) (lf 90117)) (node (lf 57727112241161) (lf 918821190502694928) (lf 57727112241161) (lf 57727112241161)) (node (lf 55531042054213) (lf 7527172407557188288576) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129453998121) (lf 882780298319200264) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001325701) (lf 3391859) (lf 1044931877553012784) (lf 92919001325701)) (node (lf 11611234469) (lf 6346436649659320827928) (lf 11611234469) (lf 11611234469)) (node (lf 1495254456089550916) (lf 122609506304014) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 13503584177088541573222) (lf 1153011674492731412) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5704458261) (lf 954852741401444376) (lf 127557308317756) (lf 5704458261)) (node (lf 3825623077) (lf 7822194193255813709854) (lf 3825623077) (lf 3825623077)) (node (lf 974937) (lf 122609506533418) (lf 974937) (lf 974937)) (node (lf 16443547861) (lf 855777398426681386) (lf 16443547861) (lf 16443547861))) (node (node (lf 10738679956) (lf 1080966176089964602) (lf 10738679956) (lf 10738679956)) (node (lf 1126004372998013082) (lf 8265069178910537269288) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826975) (lf 140753327874156) (lf 1826975) (lf 1826975)) (node (lf 17248952513) (lf 6789167521225479897124) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335443) (lf 3457353) (lf 792726996932493354) (lf 1335443)) (node (lf 101716705222823) (lf 837764092583575568) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893181639) (lf 8855392024062220468288) (lf 13893181639) (lf 13893181639)) (node (lf 16175145161) (lf 140751448113160) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476787339) (lf 83567380201488) (lf 140751448440880) (lf 11476787339)) (node (lf 16040583345) (lf 8855211858086892765208) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644899552838074382) (lf 116009483894820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9372026984762366017742) (lf 6789203541226405904404) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 1062963874020294718) (lf 10671546515)) (node (lf 7852236837) (lf 9371810767442782191646) (lf 7852236837) (lf 7852236837)) (node (lf 1827015) (lf 122609506582576) (lf 1827015) (lf 1827015)) (node (lf 140753059381432) (lf 828760198708920370) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 15100813471) (lf 1144019869408149568) (lf 15100813471) (lf 15100813471)) (node (lf 140200686117051) (lf 7600923344060025405484) (lf 140200686117051) (lf 140200686117051)) (node (lf 106994141370981130044981282) (lf 114359947821064) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 6789203550022498926628) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 855777391849996330) (lf 11074183301)) (node (lf 8560118009301034123428) (lf 918839882200645648) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128107132035271) (lf 7822347340931912024140) (lf 128107132035271) (lf 128107132035271)) (node (lf 15772246187) (lf 747675607495917582) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 109962102112272) (lf 8707718984583891894322) (lf 43432789811215)) (node (lf 1071961176731336846) (lf 7600959361861928157208) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 132505178595529) (lf 1004393987374891044) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363537) (lf 1098959680723976212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462601) (lf 878304193193394216) (lf 140753864622196) (lf 101715094462601)) (node (lf 1515577) (lf 6862963506918730334248) (lf 1515577) (lf 1515577)) (node (lf 1843417) (lf 122609506648120) (lf 1843417) (lf 1843417)) (node (lf 16846332141) (lf 127554087092284) (lf 16846332141) (lf 16846332141))) (node (node (lf 88255274378863047984037892) (lf 954876381639639118) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356260921) (lf 8265096202707324796972) (lf 35738356260921) (lf 35738356260921)) (node (lf 1876069) (lf 9002749773083725561864) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1062939679261163556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3228009) (lf 8781713122063677227050) (lf 7305658333200028598407)) (node (lf 8633913990596238000266) (lf 1080980466318344208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769480) (lf 1004393985495842824) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057823949) (lf 738678309751390228) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 149534722342920) (lf 139646432993296) (lf 1071971072872398904) (lf 149534722342920)) (node (lf 12953460909) (lf 9371954879332323426328) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 140751649669156) (lf 1728659) (lf 1728659)) (node (lf 9445818463007429755056) (lf 1062939682751217700) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 2080595987) (lf 1008913530458210348) (lf 2080595987) (lf 2080595987)) (node (lf 34638710399019) (lf 7379562412976084877352) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 17181597756) (lf 2056403) (lf 2056403)) (node (lf 1153061709118554334) (lf 17181573280) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 15503532199) (lf 756688302966505488) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 8855337977568157040698) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676901) (lf 6789194527430081380360) (lf 15906676901) (lf 15906676901)) (node (lf 3457321) (lf 9003074047650059616292) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 1044926379994873894) (lf 1106053)) (node (lf 31338833158153) (lf 1080950779503951888) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 8855337980866691924032) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282128667113555558440) (lf 1071931485487333384) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 756688309476966532) (lf 3219847) (lf 140749300006960) (lf 756688309476966532)) (node (lf 130304007577765) (lf 7527028270378879615000) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980293) (lf 950349691261059092) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735783) (lf 6789167512429386874900) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295441557) (lf 1080947480969109528) (lf 17181573180) (lf 14295441557)) (node (lf 4094058517) (lf 7084387480700872769566) (lf 4094058517) (lf 4094058517)) (node (lf 679959) (lf 1098994318964588586) (lf 679959) (lf 679959)) (node (lf 17248985305) (lf 1071950180540858410) (lf 17248985305) (lf 17248985305))) (node (node (lf 10551960982613777399822) (lf 900825489529700416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738222026797) (lf 9371954888128416448552) (lf 35738222026797) (lf 35738222026797)) (node (lf 1585320401457348696) (lf 639585917903945736) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248821441) (lf 8560054952304818077732) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 8707655929791062081578) (lf 2483101701)) (node (lf 128105521160359) (lf 954857684640038928) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893165191) (lf 9372026958916594040896) (lf 13893165191) (lf 13893165191)) (node (lf 8855486620552901755048) (lf 1153055654153191432) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1417355) (lf 107212987154448) (lf 1153051258790969392) (lf 1417355)) (node (lf 16040419495) (lf 7527109335172172431384) (lf 16040419495) (lf 16040419495)) (node (lf 114912858267791) (lf 122607493185586) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856913457) (lf 9002812830075578630164) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237127) (lf 954870333990141982) (lf 8781695118660283990078) (lf 1237127)) (node (lf 12416606375) (lf 8855337962174994251806) (lf 12416606375) (lf 12416606375)) (node (lf 1777753) (lf 1062972119417978928) (lf 1777753) (lf 1777753)) (node (lf 8255266875) (lf 1044932980823097394) (lf 8255266875) (lf 8255266875))) (node (node (lf 15101075617) (lf 954873083104755784) (lf 15101075617) (lf 15101075617)) (node (lf 17114341567) (lf 9371810775139363586092) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 140748226887688) (lf 1876163) (lf 1876163)) (node (lf 3293455) (lf 9002812838871671652388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1062942977796046890) (lf 1006706695)) (node (lf 1400875) (lf 1080969471201902608) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 9371954907919625748556) (lf 128107132035269) (lf 128107132035269)) (node (lf 62129722466349) (lf 792711603769704462) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593097067841052678) (lf 112163272884240) (lf 1153055656971763762) (lf 9961593097067841052678)) (node (lf 26941055115281) (lf 9371846792941266337816) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353741) (lf 1004399484933111844) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 936856484565254164) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 119307280490633) (lf 1008913530189774888) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953443865) (lf 7600833269868454576168) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777817) (lf 122608297689148) (lf 1777817) (lf 1777817)) (node (lf 17181917420) (lf 17181179964) (lf 17181917420) (lf 17181917420))) (node (node (lf 1026915284316102818) (lf 1008922875703066708) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 11806208975238779568176) (lf 9371954890327439704108) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047258149) (lf 6789149491433807593480) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 8560145024297365651492) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541666230281) (lf 3195245) (lf 801737494722134064) (lf 22541666230281)) (node (lf 59926672416811) (lf 1144046255204073488) (lf 59926672416811) (lf 59926672416811)) (node (lf 7181279307) (lf 116007604027400) (lf 7181279307) (lf 7181279307)) (node (lf 132507057627309) (lf 828750302298963988) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149536802742280) (lf 878294296514854936) (lf 882809985133166652) (lf 149536802742280)) (node (lf 16174817457) (lf 7084306415907579953182) (lf 16174817457) (lf 16174817457)) (node (lf 102762089264516544363790356) (lf 1004403883113906214) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 801732003874881574) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269907) (lf 1144021519279570988) (lf 1269907) (lf 1269907)) (node (lf 94905178124558541550665770) (lf 8265006128515753967656) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2056347) (lf 122609506697278) (lf 2056347) (lf 2056347)) (node (lf 1148555359906676926) (lf 140753327358060) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1892519) (lf 900803493189845008) (lf 1892519) (lf 1892519)) (node (lf 1153027620231053472) (lf 8855355991966666555450) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9003074085041038983332) (lf 8560081958509419560968) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244331) (lf 6494019617145101828134) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 140748628918310) (lf 1597573)) (node (lf 57728186064937) (lf 864783491727163408) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111747289221) (lf 8265060184905422045248) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789404841) (lf 8560145008904202862600) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812294652502150) (lf 3408255) (lf 8781505959779352690736) (lf 900812294652502150)) (node (lf 11879669927) (lf 8855193843688383250456) (lf 11879669927) (lf 11879669927)) (node (lf 15906513101) (lf 1004403881905946644) (lf 15906513101) (lf 15906513101)) (node (lf 17114734831) (lf 1153014973027663892) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 1144003925751349272) (lf 140753058463804) (lf 1237015)) (node (lf 7852154901) (lf 8264979101420431556638) (lf 7852154901) (lf 7852154901)) (node (lf 974871) (lf 950360688256548912) (lf 974871) (lf 974871)) (node (lf 17248887001) (lf 828759099197292592) (lf 17248887001) (lf 17248887001))) (node (node (lf 105014166282383) (lf 927847087293972544) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 738678308946083848) (lf 141302345441441) (lf 141302345441441)) (node (lf 3219847) (lf 792723698397610020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 801734196187250730) (lf 4630814725)) (node (lf 128104984289445) (lf 864793387331960848) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 8265069196502723313736) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 801728704132038670) (lf 7181262891) (lf 7181262891))) (node (node (lf 1679493) (lf 94568939094032) (lf 9002839868166017318962) (lf 1679493)) (node (lf 12819161231) (lf 8855274908481676066840) (lf 12819161231) (lf 12819161231)) (node (lf 8191291231262545068174) (lf 116011228725310) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1657386792527921200) (lf 8707691946493453205524) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 10330573011789929414664) (lf 1008913529518686238) (lf 140751448604740) (lf 10330573011789929414664)) (node (lf 12416508055) (lf 8855355976573503766558) (lf 12416508055) (lf 12416508055)) (node (lf 6510288969) (lf 140752455073840) (lf 6510288969) (lf 6510288969)) (node (lf 2056379) (lf 114361558630456) (lf 2056379) (lf 2056379))) (node (node (lf 352291) (lf 1080973874818842696) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 8855337969871575646252) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 6567779555349635563528) (lf 1892547) (lf 1892547)) (node (lf 3457297) (lf 8560118002699601379364) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617368583) (lf 3490145) (lf 8707718980185845383210) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 954873077803057168) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668971721) (lf 8855446074954330406990) (lf 128107668971721) (lf 128107668971721)) (node (lf 13429720636300764741676) (lf 1044913185855340558) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13892706443) (lf 116559171977232) (lf 1044936275599523896) (lf 13892706443)) (node (lf 62125695672337) (lf 9371864807339775852568) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080987069898670284) (lf 122606552842276) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507057660081) (lf 765702107344224292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 119309428007049) (lf 837764093187670060) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416524441) (lf 9371720700947792756776) (lf 12416524441) (lf 12416524441)) (node (lf 1007691) (lf 14966980668) (lf 1007691) (lf 1007691)) (node (lf 69826975227967) (lf 140750240350270) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 1441187619047669808) (lf 7600923351756606799930) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564549) (lf 8560036922513145774088) (lf 7852564549) (lf 7852564549)) (node (lf 3227941) (lf 1153029267752779812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79790579942186610048679940) (lf 3162479) (lf 936849889374437424) (lf 79790579942186610048679940)) (node (lf 33538393350181) (lf 7084261376612771282968) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 1062965519663857672) (lf 15772278987) (lf 15772278987)) (node (lf 8855504637150434525356) (lf 1098966279941685268) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013707411) (lf 878304192119652376) (lf 1098982770468175932) (lf 12013707411)) (node (lf 1466419) (lf 8264898036627138740254) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 950356289807319082) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 1044926383753330726) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 900827140340645946) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610995) (lf 7600959370658021179432) (lf 138001528610995) (lf 138001528610995)) (node (lf 6241820749) (lf 1062965523690389572) (lf 6241820749) (lf 6241820749)) (node (lf 17249067249) (lf 6789149506826970382372) (lf 17249067249) (lf 17249067249))) (node (node (lf 31338833174565) (lf 1008889885857349648) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 8855364999165921312826) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 936846588155150344) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 6789194543922755797030) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 8707908129171172032550) (lf 1597575)) (node (lf 97318121824421) (lf 954855485616750608) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670170696942895236) (lf 8265069192104676802624) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175145189) (lf 1044949471886901256) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171595) (lf 10939293712) (lf 1044949474571255856) (lf 1171595)) (node (lf 12819243175) (lf 7379472332187444281368) (lf 12819243175) (lf 12819243175)) (node (lf 12322920488879339946054) (lf 1044951121959649300) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040943823) (lf 936845489448812564) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268893331) (lf 878296495940796446) (lf 140753461166140) (lf 10268893331)) (node (lf 3825508373) (lf 7600923336363444011038) (lf 3825508373) (lf 3825508373)) (node (lf 1777863) (lf 1004407182319927344) (lf 1777863) (lf 1777863)) (node (lf 140753864818904) (lf 1044931881311469616) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 8191210140627843072142) (lf 1008911880586788928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 8855274919476792344620) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214564909216) (lf 828750301493657608) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3350935) (lf 8560081973902582349860) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 828755793951522858) (lf 13221568645)) (node (lf 101716705222793) (lf 1008908577555300368) (lf 101716705222793) (lf 101716705222793)) (node (lf 12101532535098123517960) (lf 8855392028460266979400) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906726059) (lf 6272631653468280750094) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 107214866432016) (lf 114361155158066) (lf 1171471)) (node (lf 855780697633505422) (lf 7600923333064909127704) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 114912858317001) (lf 129756533358700) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107185) (lf 882786895388966932) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 88520954929301) (lf 1144021518340046878) (lf 140753059315816) (lf 88520954929301)) (node (lf 104465954128022) (lf 8855392005370522796062) (lf 104465954128022) (lf 104465954128022)) (node (lf 14564368585) (lf 116010825252920) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 140749837697080) (lf 16846315707) (lf 16846315707))) (node (node (lf 1400995) (lf 954875284275494988) (lf 1400995) (lf 1400995)) (node (lf 2089151) (lf 9371864818334892130348) (lf 2089151) (lf 2089151)) (node (lf 1925283) (lf 7231862342004387381256) (lf 1925283) (lf 1925283)) (node (lf 3408153) (lf 855774093315112996) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3195235) (lf 1062963872678117418) (lf 13355786375)) (node (lf 15772000427) (lf 954875276826345488) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769540) (lf 9372026969911710318676) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057873069) (lf 1153029266276384782) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892837519) (lf 123158389325840) (lf 1153025970560024632) (lf 13892837519)) (node (lf 62126769446929) (lf 9371873814539030609944) (lf 62126769446929) (lf 62126769446929)) (node (lf 680003) (lf 1044957720103157796) (lf 680003) (lf 680003)) (node (lf 141303419117745) (lf 90170691387428) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7969822186296669536392) (lf 900827139401121836) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953526425) (lf 7600896320263237877800) (lf 12953526425) (lf 12953526425)) (node (lf 1827019) (lf 129757338239036) (lf 1827019) (lf 1827019)) (node (lf 14093884494345342271550) (lf 127557308776552) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10847144904496058220550) (lf 1144037463741677664) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 106115691323553) (lf 9371810782835944980538) (lf 106115691323553) (lf 106115691323553)) (node (lf 15638241477) (lf 765686707470549000) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 140751448342564) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014209028) (lf 3457393) (lf 1153022671488221232) (lf 79791760605869320014209028)) (node (lf 11068532865974057410602) (lf 7822131139562495524888) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 12249124504285601153092) (lf 122606285078542) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 69826572574799) (lf 6789140490831622602772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1220629) (lf 900827138058944536) (lf 1062957271447273532) (lf 1220629)) (node (lf 16308920467) (lf 7084324430306089467934) (lf 16308920467) (lf 16308920467)) (node (lf 1098997070630109332) (lf 116009885728810) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 16443662549) (lf 792727003643379754) (lf 16443662549) (lf 16443662549))) (node (node (lf 10805797013) (lf 954865386523361338) (lf 10805797013) (lf 10805797013)) (node (lf 138001260109995) (lf 7822338313941447966760) (lf 138001260109995) (lf 138001260109995)) (node (lf 778271) (lf 17181597904) (lf 778271) (lf 778271)) (node (lf 2105585) (lf 8560036937906308562980) (lf 2105585) (lf 2105585))) (node (node (lf 26940786663433) (lf 774706000279355408) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 9371900854828492554298) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 936849886690082824) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 801731997163995174) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 855775192826740774) (lf 90119)) (node (lf 31339370061861) (lf 927828389891653648) (lf 31339370061861) (lf 31339370061861)) (node (lf 97926681079912863791333380) (lf 7600959383852160712768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 114358336585736) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110511187370117) (lf 3252619) (lf 1062946276330930224) (lf 110511187370117)) (node (lf 130303739125925) (lf 6862945483724127797272) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 1062972117136277518) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503521126143666995278) (lf 747678906030800916) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10268876947) (lf 954870333587488792) (lf 129756331606076) (lf 10268876947)) (node (lf 3825623061) (lf 8264916051025648255006) (lf 3825623061) (lf 3825623061)) (node (lf 729111) (lf 1044951123436044330) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 114360619106346) (lf 8523800691) (lf 8523800691))) (node (node (lf 1302559) (lf 1080971125435793466) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 8265096200508301541416) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 140753462091886) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 765702100633337892) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3539273) (lf 7010555475006696325162) (lf 1597587)) (node (lf 97318121824393) (lf 864785690750451728) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503794375) (lf 9371900858127027437632) (lf 15503794375) (lf 15503794375)) (node (lf 16175145129) (lf 8707908112678497615880) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624270987) (lf 107212584452112) (lf 8707908134668730171440) (lf 13624270987)) (node (lf 16040468623) (lf 9371720692151699734552) (lf 16040468623) (lf 16040468623)) (node (lf 131405666967755) (lf 122606553661476) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974385) (lf 801722101559345172) (lf 1974385) (lf 1974385))) (node (node (lf 1237139) (lf 900827138461597726) (lf 1071971073275052094) (lf 1237139)) (node (lf 7852236821) (lf 7600959365160463040542) (lf 7852236821) (lf 7852236821)) (node (lf 1826967) (lf 1044951123838697520) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 97867272781874) (lf 2056315) (lf 2056315))) (node (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 1581247) (lf 7822284272944942678060) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 1044923083607834632) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 801730897652367396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 882798990016872490) (lf 13221666949)) (node (lf 8560081976655523119240) (lf 927847081589604368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 8265096220299510841420) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234301610) (lf 765690006005432334) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 109955995164688) (lf 1153025970157371442) (lf 9961376916589078724614)) (node (lf 1071961176328683662) (lf 7822320290746845429784) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353743) (lf 950352990869733412) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419363505) (lf 140747420958740) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954912905) (lf 864783498371137576) (lf 1153051262549065832) (lf 88520954912905)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 15101272217) (lf 1062965522885083192) (lf 15101272217) (lf 15101272217)) (node (lf 17248985325) (lf 129753110380604) (lf 17248985325) (lf 17248985325))) (node (node (lf 95119098552453) (lf 954876383787122766) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356260913) (lf 8855392013067104190508) (lf 35738356260913) (lf 35738356260913)) (node (lf 7315726437) (lf 1153011673687425032) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 1071946878650122276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3309929) (lf 9003074050948594499626) (lf 1122313)) (node (lf 1417261) (lf 1144030862041055248) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 950352988990685192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823917) (lf 747685509006147604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225005488064806920) (lf 139651063988240) (lf 1098992670636671032) (lf 1225005488064806920)) (node (lf 16174686381) (lf 9372026936926361485336) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 140752454975524) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1098968479770247204) (lf 1990771) (lf 1990771))) (node (node (lf 2080595979) (lf 1080958479508570156) (lf 2080595979) (lf 2080595979)) (node (lf 33539064487979) (lf 7527136365566029725736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 17180647484) (lf 1728667) (lf 1728667)) (node (lf 1153061709118423230) (lf 1062977066146562152) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 11342766215) (lf 774702701744422928) (lf 11342766215) (lf 11342766215)) (node (lf 869299194036617376) (lf 9371846811632964010042) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16443547845) (lf 792708305234821128) (lf 16443547845) (lf 16443547845)) (node (lf 3522857) (lf 1153051257985663012) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1062940778772791334) (lf 1138821)) (node (lf 57728185999397) (lf 1144001175226662928) (lf 57728185999397) (lf 57728185999397)) (node (lf 112713432342661) (lf 9371846814931498893376) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960348811304) (lf 1098953083654209544) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 900803497552822404) (lf 3416479) (lf 936853187909369904) (lf 900803497552822404)) (node (lf 15906250925) (lf 7600815246673852039192) (lf 15906250925) (lf 15906250925)) (node (lf 15906480331) (lf 1004392886789505044) (lf 15906480331) (lf 15906480331)) (node (lf 132507192058063) (lf 765693304540315668) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108257235077) (lf 1080953530968047640) (lf 1062977062656868412) (lf 117108257235077)) (node (lf 7852236851) (lf 7379535385880762466334) (lf 7852236851) (lf 7852236851)) (node (lf 778263) (lf 140751649718314) (lf 778263) (lf 778263)) (node (lf 17248985273) (lf 1098971778305130538) (lf 17248985273) (lf 17248985273))) (node (node (lf 10551960982613777367054) (lf 900827140743299136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4094124077) (lf 9372026945722454507560) (lf 4094124077) (lf 4094124077)) (node (lf 193520556818524) (lf 1152999579059339272) (lf 193520556818524) (lf 193520556818524)) (node (lf 3162371) (lf 8707628904894762926116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 9002803834970951778346) (lf 4630585349)) (node (lf 128104447402121) (lf 1008900880973791248) (lf 128104447402121) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 7822338331533634011208) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 6567707501054132387854) (lf 7449976939) (lf 7449976939))) (node (node (lf 1679499) (lf 92369915805712) (lf 1153052358302613552) (lf 1679499)) (node (lf 12819193999) (lf 7600896311467144855576) (lf 12819193999) (lf 12819193999)) (node (lf 131405666967695) (lf 122607895838776) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695729) (lf 1153019371074240532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1253401) (lf 1008893184392323102) (lf 8781713133058793504830) (lf 1253401)) (node (lf 12416606359) (lf 9371846796239801221150) (lf 12416606359) (lf 12416606359)) (node (lf 6510288981) (lf 1071979318672736304) (lf 6510288981) (lf 6510288981)) (node (lf 2089211) (lf 1098976176351641650) (lf 2089211) (lf 2089211))) (node (node (lf 1008911880453079192) (lf 954873085252239432) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564859) (lf 7600959372857044434988) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131)) (node (lf 3375377) (lf 1153019372147982372) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1071950177185005610) (lf 1543577607)) (node (lf 32438613270539) (lf 1144019866924613648) (lf 32438613270539) (lf 32438613270539)) (node (lf 114912455598217) (lf 9372026965513663807564) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429734148749317144652) (lf 1153018271159943182) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9961593097067773902854) (lf 113260637044752) (lf 855785088431390776) (lf 9961593097067773902854)) (node (lf 62125695672361) (lf 7822338305145354944536) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353737) (lf 1004400584444756004) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856689) (lf 140751448211476) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 101715631349897) (lf 1144021519011135528) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526441) (lf 7822194198753371848744) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 116011630624828) (lf 761931) (lf 761931)) (node (lf 16779215084) (lf 114361961283646) (lf 16779215084) (lf 16779215084))) (node (node (lf 8412490009117514285188) (lf 1008922877850550356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806208975238779568176) (lf 9372026947921477763116) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7852630117) (lf 747672308961034248) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 8707718976887310499876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 9002812845468741419056) (lf 40133852274697)) (node (lf 33538124898341) (lf 6198817661073102192664) (lf 33538124898341) (lf 33538124898341)) (node (lf 5167996939) (lf 122604673794056) (lf 5167996939) (lf 5167996939)) (node (lf 15906676941) (lf 87970862825492) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 774708756306296856) (lf 114361960480828) (lf 1204243)) (node (lf 132503030833321) (lf 7379454321087469649950) (lf 132503030833321) (lf 132503030833321)) (node (lf 102762974726248130400632852) (lf 116009617293350) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 828753601639153702) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269899) (lf 864793393975787578) (lf 1269899) (lf 1269899)) (node (lf 94905178124558541550665754) (lf 8855301938875533361192) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021966727823514) (lf 140751649882174) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2105599) (lf 140753864228980) (lf 2105599) (lf 2105599))) (node (node (lf 15503515783) (lf 918817891967762448) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933327044768) (lf 9371864826031473524794) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449944167) (lf 8707655911099364409352) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 765703200144965670) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8560145025396877279270) (lf 1138823)) (node (lf 57727649128457) (lf 900812289282998288) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172896167502018) (lf 8855355995265201438784) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257865) (lf 1153025967338799112) (lf 15638257865) (lf 15638257865))) (node (node (lf 900812294652502148) (lf 3473791) (lf 936856486444302384) (lf 900812294652502148)) (node (lf 12819243179) (lf 9371702677753190219800) (lf 12819243179) (lf 12819243179)) (node (lf 15906480325) (lf 116008409333780) (lf 15906480325) (lf 15906480325)) (node (lf 16175194319) (lf 6567833605142233874452) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080579607) (lf 1144021517937393688) (lf 1071986461069115452) (lf 2080579607)) (node (lf 4094107685) (lf 8855274911780210950174) (lf 4094107685) (lf 4094107685)) (node (lf 103367511432038938879508502) (lf 1004403883784994864) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248886969) (lf 96767761154096) (lf 17248886969) (lf 17248886969))) (node (node (lf 8191075032088930599054) (lf 927848738507571264) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356244511) (lf 7600896322462261133356) (lf 35738356244511) (lf 35738356244511)) (node (lf 141302345375905) (lf 747685508200841224) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227907) (lf 7010555471708161441828) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122437) (lf 3440975) (lf 8707664936990316838954) (lf 1122437)) (node (lf 101716168319113) (lf 900822184887795728) (lf 101716168319113) (lf 101716168319113)) (node (lf 12101532535098123534404) (lf 8855365006862502707272) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 87970460172302) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758734469) (lf 107213926793232) (lf 1153022671622438962) (lf 13758734469)) (node (lf 16040583335) (lf 9371783742546483036184) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125297806) (lf 14161674400) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107241) (lf 9002839851673342902292) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988180) (lf 1080953531370700830) (lf 1153049061109858372) (lf 10330573028832560988180)) (node (lf 12819259559) (lf 9371864810638310735902) (lf 12819259559) (lf 12819259559)) (node (lf 6510288921) (lf 122607492366386) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 1044936279357980728) (lf 17114816755) (lf 17114816755))) (node (node (lf 417827) (lf 1144024267454660680) (lf 417827) (lf 417827)) (node (lf 17114325179) (lf 9371846803936382615596) (lf 17114325179) (lf 17114325179)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (node (lf 3490065) (lf 8707691955289546227748) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 1153025969620500522) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 1008916274136809488) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 119311039013001) (lf 9371954909019137376334) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429734148748914294828) (lf 1062927584633257998) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10671480967) (lf 116561319460880) (lf 1062950674377441336) (lf 10671480967)) (node (lf 35737416572945) (lf 7822347312344609701912) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080987069898670280) (lf 116012436717604) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 141303419314385) (lf 792723705108496420) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6789122479188201341064) (lf 878304193461829676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515689) (lf 7084387486198430908456) (lf 1515689) (lf 1515689)) (node (lf 614427) (lf 127557509644348) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 114362363936836) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1324080283297005574) (lf 1080987066810892384) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1441187618913452080) (lf 7822284280641524072506) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 8707610875103090622472) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 1044949473765949476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 8560118009296671146032) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 7379409281792660979736) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893197963) (lf 140746615939080) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 140748226986004) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 864780748853870616) (lf 140750239547452) (lf 12013723795)) (node (lf 7718002739) (lf 8855193846986918133790) (lf 7718002739) (lf 7718002739)) (node (lf 134704470204565) (lf 1004399485335765034) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 1062940782262845478) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550660251) (lf 918841538850160698) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 7822320299542938452008) (lf 105015911211163) (lf 105015911211163)) (node (lf 794719) (lf 127558315802728) (lf 794719) (lf 794719)) (node (lf 17249067233) (lf 747687702123823140) (lf 17249067233) (lf 17249067233))) (node (node (lf 22542605918217) (lf 1080947480969019408) (lf 22542605918217) (lf 22542605918217)) (node (lf 581699) (lf 9371873833230728282170) (lf 581699) (lf 581699)) (node (lf 16040927463) (lf 9002812823478508863496) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 792724797909237798) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204363) (lf 3375433) (lf 1153049059096592422) (lf 1204363)) (node (lf 101716168335525) (lf 1008898681950502928) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172895966150788) (lf 8855365002464456196160) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241481) (lf 1062963870396416008) (lf 15638241481) (lf 15638241481))) (node (node (lf 1269899) (lf 107212584542232) (lf 1062963873080770608) (lf 1269899)) (node (lf 11879637135) (lf 7600833261072361553944) (lf 11879637135) (lf 11879637135)) (node (lf 12322848423038629232654) (lf 1062965520469164052) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17114718439) (lf 8707655917696434176020) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671562903) (lf 837759151492251678) (lf 140753863868476) (lf 10671562903)) (node (lf 7852204069) (lf 7822284265248361283614) (lf 7852204069) (lf 7852204069)) (node (lf 1777815) (lf 950367285326413872) (lf 1777815) (lf 1777815)) (node (lf 140753864818872) (lf 1062946279820984368) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575611) (lf 9371783753541599313964) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564843680) (lf 87970057519112) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 8707655926492527198244) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 3391829) (lf 8707691958588081111082) (lf 1220741)) (node (lf 128105521225897) (lf 1080966172666970128) (lf 128105521225897) (lf 128105521225897)) (node (lf 114912455614661) (lf 9371900862525073948744) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 738668408241160206) (lf 16846282987) (lf 16846282987))) (node (node (lf 17043571204107) (lf 105564055535632) (lf 1062947375842558002) (lf 17043571204107)) (node (lf 1071961176731369638) (lf 8265006119719660945432) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 123709085573325) (lf 129757338665068) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419363561) (lf 114359141892116) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 101715094462613) (lf 774711505823563816) (lf 1071986467645800556) (lf 101715094462613)) (node (lf 101167016493206) (lf 9371900839435329765406) (lf 101167016493206) (lf 101167016493206)) (node (lf 1777877) (lf 122607895019576) (lf 1777877) (lf 1777877)) (node (lf 16846250171) (lf 104464342564924) (lf 16846250171) (lf 16846250171))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 7822347323339725979692) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 936838891573641224) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 882795691481989156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134610055) (lf 3342691) (lf 1071971071932874794) (lf 10134610055)) (node (lf 129205167038635) (lf 1144026463994478608) (lf 129205167038635) (lf 129205167038635)) (node (lf 7969930299079227113608) (lf 9372026976508780085344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726093) (lf 1071971070053826574) (lf 15906726093) (lf 15906726093))) (node (node (lf 927828394254614662) (lf 131948912074768) (lf 936856486981173304) (lf 927828394254614662)) (node (lf 11216124835161333661736) (lf 8855392002071987912728) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1745107) (lf 1062965521542905892) (lf 1745107) (lf 1745107)) (node (lf 9445818464107210014896) (lf 855774099891798052) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7969822190145161576584) (lf 954857689941966892) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12416524441) (lf 8264979106917989695528) (lf 12416524441) (lf 12416524441)) (node (lf 2056415) (lf 134154579509308) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 129756332032108) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1324114368157466630) (lf 1144046257687216240) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 141300197744817) (lf 7600959380553625829434) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 936842190108573704) (lf 15638241445) (lf 15638241445)) (node (lf 3227943) (lf 8707908128071660404772) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 855780690384879664) (lf 92919001325703)) (node (lf 97318390292645) (lf 8264852997332330070040) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495245658989871172) (lf 116008006680590) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 69826438324303) (lf 738671706776043540) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46730922074131) (lf 918823944382414872) (lf 1071964470836232252) (lf 46730922074131)) (node (lf 133603213598867) (lf 7379472335485979164702) (lf 133603213598867) (lf 133603213598867)) (node (lf 1098995421161226388) (lf 122606955495466) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007269) (lf 801734202898137130) (lf 2007269) (lf 2007269))) (node (node (lf 1319067) (lf 954870335869190202) (lf 1319067) (lf 1319067)) (node (lf 855786745484361882) (lf 8265060171711282511912) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843423) (lf 17181696208) (lf 1843423) (lf 1843423)) (node (lf 2105569) (lf 1153012775078117412) (lf 2105569) (lf 2105569))) (node (node (lf 57727649128487) (lf 837756396002066448) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663171) (lf 8855446063959214129210) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 8560117987306438590472) (lf 15503777959) (lf 15503777959)) (node (lf 3391803) (lf 828753594928267302) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548875) (lf 3408193) (lf 882796790993616934) (lf 548875)) (node (lf 26940786647049) (lf 954849988058529808) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115941660810297348) (lf 7822320312737077985344) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282160193960349040680) (lf 1044909887320457224) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261111941) (lf 3449251) (lf 1071953475719888944) (lf 110512261111941)) (node (lf 15906218155) (lf 7084306412609045069848) (lf 15906218155) (lf 15906218155)) (node (lf 14027432139) (lf 1098994317085540366) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735787) (lf 6494019607249497178132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408787) (lf 1008895936929988632) (lf 130855843250236) (lf 14295408787)) (node (lf 7852204083) (lf 8855211861385427648542) (lf 7852204083) (lf 7852204083)) (node (lf 680007) (lf 1062965521945559082) (lf 680007) (lf 680007)) (node (lf 8523800679) (lf 1044928582776586282) (lf 8523800679) (lf 8523800679))) (node (node (lf 10551960965571011592206) (lf 1144016570873266234) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227823600260169882) (lf 8855392010868080934952) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 720654014831771656) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248952545) (lf 7010528450110397169700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 936845490925207594) (lf 7158066364012550996100)) (node (lf 128104984289447) (lf 900814488306286608) (lf 128104984289447) (lf 128104984289447)) (node (lf 13490512007) (lf 8855446067257749012544) (lf 13490512007) (lf 13490512007)) (node (lf 132506789159081) (lf 1153049057083326472) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476885643) (lf 89620801110032) (lf 1153049059767681072) (lf 11476885643)) (node (lf 12819194023) (lf 7084387477402337886232) (lf 12819194023) (lf 12819194023)) (node (lf 114912858300559) (lf 116010289201200) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129856946281) (lf 936846588960456724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 140751448555582) (lf 10671546503)) (node (lf 7852040213) (lf 7822320294045380313118) (lf 7852040213) (lf 7852040213)) (node (lf 1630359) (lf 1044957720908464176) (lf 1630359) (lf 1630359)) (node (lf 8523833459) (lf 855781796473192498) (lf 8523833459) (lf 8523833459))) (node (node (lf 12953329817) (lf 918844288233209928) (lf 12953329817) (lf 12953329817)) (node (lf 12953575583) (lf 8265006130714777223212) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 1062937482117349384) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 936846590034198564) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 114360618287146) (lf 13221798021)) (node (lf 8560118005452542083208) (lf 954868679756480528) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 8855392030659290234956) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 8707628892800135020558) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 109964249595920) (lf 140751448457266) (lf 9961593089371192508422)) (node (lf 1450033) (lf 8265042148516679974936) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 1004396186398179364) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507191877809) (lf 936853186030321684) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349909) (lf 900812295390167080) (lf 1153052362060709992) (lf 101715631349909)) (node (lf 4362543129) (lf 7379472340983537303592) (lf 4362543129) (lf 4362543129)) (node (lf 1777865) (lf 1098994319904112696) (lf 1777865) (lf 1777865)) (node (lf 140754267570412) (lf 130852622024764) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 125905692598437) (lf 1008919579315667022) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356228145) (lf 9371900847131911159852) (lf 35738356228145) (lf 35738356228145)) (node (lf 7852597349) (lf 6272640657369000624136) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 1098968476816998436) (lf 3440927) (lf 3440927)))) (node (node (node (lf 40133315338247) (lf 3342697) (lf 1153051258388316202) (lf 40133315338247)) (node (lf 26941055131685) (lf 1080987063388209168) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 950356287525617672) (lf 1663051) (lf 1663051)) (node (lf 16175177933) (lf 792721505279934484) (lf 16175177933) (lf 16175177933))) (node (node (lf 149536802742286) (lf 734173610880778264) (lf 140751448506424) (lf 149536802742286)) (node (lf 12953460905) (lf 6346436652957855711262) (lf 12953460905) (lf 12953460905)) (node (lf 64327135043605) (lf 950352991003951142) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679219) (lf 140748495519780) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959676955) (lf 1080971124496269356) (lf 3959676955) (lf 3959676955)) (node (lf 34638576115755) (lf 7600923341861002149928) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 17181696060) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 1099005863165591656) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15503532199) (lf 837753097467133968) (lf 15503532199) (lf 15503532199)) (node (lf 1153027620231119024) (lf 7822338323837052616762) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443547813) (lf 7231916385199915925512) (lf 16443547813) (lf 16443547813)) (node (lf 3162411) (lf 1153052357497307172) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1071947978161750054) (lf 1204357)) (node (lf 57727112224777) (lf 774711497837576208) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 7600977398250670227520) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960214593576) (lf 140746615652360) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 900812293645844612) (lf 3359103) (lf 8560145030894435418160) (lf 900812293645844612)) (node (lf 15906218149) (lf 7822176175558769311768) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 950352989795991572) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194343) (lf 8707628896098669903892) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295408773) (lf 1080947480969371672) (lf 1071984262045827132) (lf 14295408773)) (node (lf 3422855189) (lf 7527109338470707314718) (lf 3422855189) (lf 3422855189)) (node (lf 974919) (lf 140752455024682) (lf 974919) (lf 974919)) (node (lf 16443580601) (lf 140748898172970) (lf 16443580601) (lf 16443580601))) (node (node (lf 86441664369572064459407374) (lf 918839888039215168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 7084387488397454164012) (lf 4362575917) (lf 4362575917)) (node (lf 193520556818520) (lf 666607515668217864) (lf 193520556818520) (lf 193520556818520)) (node (lf 3187075) (lf 1153014974101405732) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 1153018273038991402) (lf 2483200005)) (node (lf 101716705222821) (lf 1080958476085461008) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 9371864833728054919240) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 666610814203101198) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758734475) (lf 92363473354768) (lf 828760191998033970) (lf 13758734475)) (node (lf 16040583339) (lf 7822257240352062128152) (lf 16040583339) (lf 16040583339)) (node (lf 131405532717199) (lf 14161281084) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171696) (lf 828743699323617300) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 31337759285257) (lf 1008895937332641822) (lf 1153051259730493502) (lf 31337759285257)) (node (lf 12819308711) (lf 7822338308443889827870) (lf 12819308711) (lf 12819308711)) (node (lf 5973385289) (lf 1098994319367241776) (lf 5973385289) (lf 5973385289)) (node (lf 2056435) (lf 101165807665208) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 1008916278633300040) (lf 303139) (lf 303139)) (node (lf 12819325087) (lf 7822320301741961707564) (lf 12819325087) (lf 12819325087)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 828752495416639524) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 1098971775351881770) (lf 2617319431)) (node (lf 10994520700901422022666) (lf 918844280247222288) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119310502109321) (lf 8855392031758801862734) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429734148749317144620) (lf 882783596854083598) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671480971) (lf 113254932701200) (lf 882806686598266936) (lf 10671480971)) (node (lf 35737416605713) (lf 8265060162915189489688) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322191048) (lf 1004403882979688484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303419347153) (lf 9003074038853966594068) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 119307817394313) (lf 837764092583575587) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953526425) (lf 8264916056523206393896) (lf 12953526425) (lf 12953526425)) (node (lf 1007709) (lf 122608700391484) (lf 1007709) (lf 1007709)) (node (lf 17181868268) (lf 1044939577892864062) (lf 17181868268) (lf 17181868268))) (node (node (lf 1026913085091496068) (lf 1080980469741125716) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1441187619047702584) (lf 7379562422871689527354) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693637) (lf 7010510420318724866056) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 1153025969217847332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40134926016521) (lf 3309933) (lf 828759092486406192) (lf 40134926016521)) (node (lf 59926403964965) (lf 6346391613663047041048) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893214411) (lf 1044951121154342920) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 114359947919380) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 878296495538143256) (lf 1044939574134423612) (lf 3422724115)) (node (lf 132504104607913) (lf 7527028273677414498334) (lf 132504104607913) (lf 132504104607913)) (node (lf 102762974708232082422267924) (lf 122606687060006) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16846315699) (lf 91270203015206) (lf 16846315699) (lf 16846315699))) (node (node (lf 1532059) (lf 878307492936286266) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550600218) (lf 9371810772940340330536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321749) (lf 140752455188542) (lf 6510321749) (lf 6510321749)) (node (lf 17249067249) (lf 6272640672762163413028) (lf 17249067249) (lf 17249067249))) (node (node (lf 1384489) (lf 927825091356721168) (lf 1384489) (lf 1384489)) (node (lf 1153027619828400288) (lf 7822347331036307374138) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7047274535) (lf 1153018270757289992) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 8560054953404329705510) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1044949473900167206) (lf 1204359)) (node (lf 57728185999369) (lf 918826688060915728) (lf 57728185999369) (lf 57728185999369)) (node (lf 7822338331541218279556) (lf 9371864829330008408128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257833) (lf 936856483759947784) (lf 15638257833) (lf 15638257833))) (node (node (lf 1138699) (lf 3506559) (lf 8707746005082144538672) (lf 1138699)) (node (lf 11879669903) (lf 6862963498122637312024) (lf 11879669903) (lf 11879669903)) (node (lf 1062963875027697860) (lf 122605479100436) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140203773485263) (lf 6789194534027151147028) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563219) (lf 878294296917508126) (lf 1099008059235991612) (lf 2080563219)) (node (lf 4094107669) (lf 7379562407478526738462) (lf 4094107669) (lf 4094107669)) (node (lf 1777875) (lf 116010288382000) (lf 1777875) (lf 1777875)) (node (lf 17248755897) (lf 855780696961564720) (lf 17248755897) (lf 17248755897))) (node (node (lf 8191210140627843104918) (lf 954868685058244672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956091) (lf 7822257251347178405932) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564909264) (lf 792721504474628104) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3252619) (lf 7231916400593078714404) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 9002812842170206535722) (lf 10000343173)) (node (lf 128105521160357) (lf 927843783054671888) (lf 128105521160357) (lf 128105521160357)) (node (lf 12101460469257547055112) (lf 9371873840927309676616) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846266603) (lf 114359947870222) (lf 16846266603) (lf 16846266603))) (node (node (lf 1679533) (lf 102265520603152) (lf 855781789896507442) (lf 1679533)) (node (lf 16040386703) (lf 7379562404179991855128) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 14966980768) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419363565) (lf 1153022669609173012) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330573028832560988168) (lf 1080971123556745246) (lf 1062977069367787624) (lf 10330573028832560988168)) (node (lf 12819259543) (lf 8265069173412979130398) (lf 12819259543) (lf 12819259543)) (node (lf 5973286937) (lf 1098994319501459506) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 1062950677867495480) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 1144024269602144328) (lf 1351843) (lf 1351843)) (node (lf 140200551866527) (lf 7600977387255553949740) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990891) (lf 738665109706276872) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 9002839860469435924516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 936856486041649194) (lf 10134560903)) (node (lf 12550774955) (lf 1080973869248479248) (lf 12550774955) (lf 12550774955)) (node (lf 128107132035209) (lf 9372026966613175435342) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177963) (lf 140747018305550) (lf 16175177963) (lf 16175177963))) (node (node (lf 113810124955783) (lf 123156241842192) (lf 1098979471933276216) (lf 113810124955783)) (node (lf 62126769446953) (lf 8265069170114444247064) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898653896) (lf 122609506484260) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 141303419314353) (lf 801730904363253796) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7969714099905612644488) (lf 864785697394393132) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1515673) (lf 7379535391378320605224) (lf 1515673) (lf 1515673)) (node (lf 1007643) (lf 127558314950716) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902398014) (lf 1062957274937262148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1324114368224616482) (lf 1080987068958376032) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 106115691389105) (lf 8265006138411358617658) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 1153012773199069192) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 1062963872275464228) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605869319544422404) (lf 3342703) (lf 8707691961886615994416) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 7526983234382605828120) (lf 59927477755949) (lf 59927477755949)) (node (lf 8634004080183119200394) (lf 950340894765252622) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574827) (lf 6493992585651732906004) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013756563) (lf 878307490654584856) (lf 114362363183164) (lf 12013756563)) (node (lf 12550824083) (lf 9371702681051725103134) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 950357389318963242) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007283) (lf 1098969579281874982) (lf 2007283) (lf 2007283))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 12550627475) (lf 12550627475)) (node (lf 138001528610987) (lf 8265042157312772997160) (lf 138001528610987) (lf 138001528610987)) (node (lf 778319) (lf 130856850686062) (lf 778319) (lf 778319)) (node (lf 17249067201) (lf 7010510435711887654948) (lf 17249067201) (lf 17249067201))) (node (node (lf 57727112241189) (lf 1143997876691730448) (lf 57727112241189) (lf 57727112241189)) (node (lf 614467) (lf 8265096210403906191418) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 828737102253850632) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 8560081975002093977638) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 6567833617236861780010) (lf 1335435)) (node (lf 92919941079177) (lf 1080956277062172688) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 9371873836529263165504) (lf 1630279) (lf 1630279)) (node (lf 15638241449) (lf 1071971069651173384) (lf 15638241449) (lf 15638241449))) (node (node (lf 1400971) (lf 107212987195422) (lf 1071971072335527984) (lf 1400971)) (node (lf 16040468647) (lf 7822194189957278826520) (lf 16040468647) (lf 16040468647)) (node (lf 12322920488879339945998) (lf 140751649538068) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 9002803822876323872788) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893319) (lf 878304192522305566) (lf 1153029269497610302) (lf 10268893319)) (node (lf 7852204053) (lf 8265006123018195828766) (lf 7852204053) (lf 7852204053)) (node (lf 1728711) (lf 1004410480854859824) (lf 1728711) (lf 1728711)) (node (lf 140753864687800) (lf 1098975076840013872) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10805829785) (lf 1080969474624847936) (lf 10805829785) (lf 10805829785)) (node (lf 12953575611) (lf 7379562415175108132908) (lf 12953575611) (lf 12953575611)) (node (lf 843877) (lf 855771899257929736) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 9002803831672416895012) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3473749) (lf 9002839863767970807850) (lf 1351813)) (node (lf 128104984289417) (lf 1144016568389681168) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 9371954905720602493000) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 8707601871202370748430) (lf 16040943819) (lf 16040943819))) (node (node (lf 43431850270731) (lf 105557613084688) (lf 1098976173398392882) (lf 43431850270731)) (node (lf 1071953479747289230) (lf 8855301930079440338968) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132505178595533) (lf 130856850292846) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 1044916484390223892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 88520954929289) (lf 878296496611885096) (lf 1099008065410072684) (lf 88520954929289)) (node (lf 104465954029718) (lf 8855446048566051340318) (lf 104465954029718) (lf 104465954029718)) (node (lf 14564368537) (lf 1004407182856798264) (lf 14564368537) (lf 14564368537)) (node (lf 17249034485) (lf 107762877497404) (lf 17249034485) (lf 17249034485))) (node (node (lf 1351717) (lf 1080976073842098252) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 8265069181109560524844) (lf 17114325151) (lf 17114325151)) (node (lf 1597603) (lf 8560027915313891016712) (lf 1597603) (lf 1597603)) (node (lf 3473689) (lf 114360215633956) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 140751448391722) (lf 11208351879)) (node (lf 12550758539) (lf 954876376337989648) (lf 12550758539) (lf 12550758539)) (node (lf 8560226109437932765320) (lf 950349690455752712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726061) (lf 140751448162318) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854089) (lf 131954482479120) (lf 1153029269094957112) (lf 26939175854089)) (node (lf 11216124826914660876304) (lf 9371900836136794882072) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728707) (lf 1062972118612672548) (lf 1728707) (lf 1728707)) (node (lf 8892402629997261095088) (lf 114360216453156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7969822190145161560200) (lf 954870334929666092) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 8855274917277769089064) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 134155384815676) (lf 1826971) (lf 1826971)) (node (lf 141304358985967) (lf 130855843659886) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1384615) (lf 1144046259834699888) (lf 1384615) (lf 1384615)) (node (lf 106115288670369) (lf 7822320309438543102010) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443613413) (lf 8560054936911655288840) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 1153049058962374692) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110511187370119) (lf 3506545) (lf 882802288551755824) (lf 110511187370119)) (node (lf 11879686315) (lf 8855148807692109463576) (lf 11879686315) (lf 11879686315)) (node (lf 1495254455082893380) (lf 122605076447246) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 69826438291535) (lf 936838892378947604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5704425491) (lf 918841536568459288) (lf 1098986069003108412) (lf 5704425491)) (node (lf 1089973376418857106) (lf 7527046288075924013086) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 729171) (lf 950367284923760682) (lf 729171) (lf 729171)) (node (lf 2007253) (lf 828755800662409258) (lf 2007253) (lf 2007253))) (node (node (lf 1269909) (lf 1008908582051905594) (lf 1269909) (lf 1269909)) (node (lf 1126004372998078634) (lf 8855355982071061905448) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827023) (lf 1062977069569114216) (lf 1827023) (lf 1827023)) (node (lf 2105537) (lf 6494019616045590200356) (lf 2105537) (lf 2105537))) (node (node (lf 31338833174537) (lf 864777994168942608) (lf 31338833174537) (lf 31338833174537)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 1071984270166769830) (lf 1153022668803866632) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3506491) (lf 936849888703348774) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p40368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f429451f18e721d9207bc5b70b7603dc17f51e78bae19ca8f2c63b013e0a1c13141d78be2075a053c0a70ad937ee6fd81b51b7a0c5470251e3a33e15b23f3c1bd0fcd472e31891b6a373017429451b78132094a8dac5470c521c820ebc1af03e6075a8d0c1b5239646828d9d1cd0f9d20664248818a3630e443e751af891a15b28c6c48b0ad945b63178652a2a309fc131514f884e009a8a6c3f309ce101a710c631229937ce29d85289ba301148c647f78fee218e442886282f305e40bb80269b231fac3cb81d88f1b1e3400447918f220022438c6ab0c0d10761fc8495083920061f985d309ce10223e0c1b7229d1226244856c8f3b1e743e041cf836e17740e747dd8bc61e4e0db81ce8b9b0fe420e42858bce07460db81ca836b07440da87e91c4106d60e881b7036a073c02191b71b2106d60e881b5050a179c2e68e211bba38141b283191be621c46fd41d1836a0a141af81b70fba07446fd87931be60bd4710831f10010bd60db91b283a31f740da828506be06dc17a85e703a2003c02191c51b2246d46f942f58fba06d41428e2105ea37cc7028871064a37748a88d9085eb08dc70d85c7043a37442f787dd03de06d414281b705ea0c4c6c8804303a2178c2f48e1d1c2e0fcc8a88ddd0c5e075c2d187db1116216a8a8d151036a0a141af81b7013e098a400cd91008603cc0e885a905fd1f760da8285050637743ee8df3100237ec702887186c647c2400c7dd1be606d4142835f036e381418b83191b2238843f3c0f323891f761418ddd036a0a141b28e048cab19543cdc79b10e10e4644487d8836b06dc0d881b3036a37446ee8df30fba08746fd87e71c0a0c5c18c8d911c4203cc1c847e7836237443ee821d1bf606dc8dc8d91008646ba3eec1b30b9a37723c7c1b70f1d17363f491fb10023882142c1b7050a17343c7c26523c5173614281b70b9a178c0e780431c0a479c6c845cd850a06dc3ee82850fd238848fd88011bba38742e691b11bd2177470d86ad22da21a43c787e723c947f60db80470bd2073a8fdc1b723c700fc0e44801836e381418683251be6364402180f3039e16a412b82fe8fd306dc2f387dd807e073a1c8c25723890a161c88df3050a20046fd42858fba1fa414291e2a3e71f643c788690c9d478e8d88de9046e386c70e86ad0b8a08746e885ef03de075c8d6d1ad0fb11fa63f487dd872237cc3ee80431b2246d61858e048fbb0e446f981b703a2179c710830d1c091e5e3cb87dc90bb168c3cd885c8f2706dc18283071b221e4c7104801860238123c9c0430bce07421c8d1b11bd206dc8da8d910086478c0e885dd0bc6386c70e86ad23e60e4413b8e04872307bc16e87f50f2620041c88e04a3f318bc12851f3a36a36440db804323c607442f38e21236237a47028319078a37ec8f8c3291c21478e8f891e30fd237ea8f1d1f31c0a0c648f151f78c6e47d631c856ca3e747c46ee91e50fce1e3c3f98e051c3a09940f791b11bd20c641e48e2105ba1ab470d87091c45479613291e48fd3377413281ef0fd147c68da8d9101e606dc1428257238a0bfc8f7c6ef0e9947b616e91eb8fb222243f951e982560cfa8dad1b51bba0a0c8dcd1b923ad479e19291e39c421d1471151b583de478c13291b51bf61fa610e82371ba2386c2f781d70fb61e4c3f491e584a218bc1478e1ca3c7478c6fd831f23b638828f1c1ef236237a40db821d046e374470d85ef03ae1f6c3c987e9007e07442f18e1d0c5e09ac12851e18fb6477e44587e8a3bb05bc1c051db8bce475e0db91d6a3b306dc0e851d7807e07428eac3f9008e17a420c51d387f2011c2f4841aa3a306c40eb51cf836e17740e551cd91121f9a8e5c1811b4546c614481b7236146be0e885e7235d472628e833ea38f14ec27d4817910a205a8e2c6ed05fd470e11791c1836e07228dfc1b7008e17a40e651bd90da1f4e44287d2a377190c0548262a36346c46c891b51bf608bc0e591b98bce38848dbc3251c0946d618b8e04a367179c37682ff001e07428d8c0430392074411785e71bf646be71083191c0946b63c791ab90be181a8d4c7e7111221a28d3c5390b3107660d9805303b146963d691a391221f0a8d0cdbd1c0a0c846c8519f837a05ac0b782fea33b013c2f781d88d1b17043468672904721f4411519b8afa137429c8528a33307f40f88dbea32f15f42a191958f0e166a8c9c169032946460d881af03663dba68fcd1f1a3a14a28c7c63d0d45119639e873b0b8105ce8b4819d02e6009a22fc4650a36117a8c6c3f909ea179420e518b836e17a40e8463d8c7e18f42b651898a92056a8c3c16b02da009a8c2c54902b9460e426860f911a20f2306c60f0b3e18328c0c46908f945fe23a84b88a1b144c2868756a2fb15fc211846f097612ca8bdc25705c20b028bcc73322ef095c1c151758afa131c2cb51738e661d328b8c46f092d45be3e188910f710dfe1ab854b02b9057e3ab87cb10aa225a0aac15f0a3a05521bec37f0ad60df28b6c62f0c9d45ae2f686310d0945a609181710339459e32e866d0b81459632f866f0b81458e0ba8196a2c30224230515f833e456a8aec5750a5a15bc2c5515b82d2065a8acc57108f9455e2ba85350b1d45562b891538aea161e29a8586813b0274050856ca2a316ec2d3914f808607428a6c1b306c609428a5c1af0385) (ReplayFast.packedGroup 6 0x1dec5a881c903961c843008535141e0bc416d9157194e3c644278529110e107c2218821168e01b421c529183920d1c65652198e52059c90c889125214ab69448ae71c562d149378b530732072490980fb02162d342b7915d2446214c42a880d0ef62d4450782f105b60f4c18c8f14a51b04a41dc915aa4e3033c0134e2b8392072c38e8601251a1e2c5a792ad0342069c5738a0f150614d408a871f0a7a151c9388b4d168e024c427806d110e38ac41087bd0876139c09952ada51a07241d283e8a5571cbc3a4528d8392072c9468b4f2553150c38f528d968a072c94681c924de2d4c0e58729072e4aa457381672432224438f884b0a7a45745a652a9a4de2d4c1cb87292552072c0e4871d0c0215e40cf8a0f150614d438f854724e22d1c425884f00da2244443888f10421d5c2878438a553072c0e4926f16a64aa4541871f0a7a2d348ae884b11221f0c9448ae7073204549138f53075a2d0a954c1c903964a9e2a5871ea54b132c2cb52a38a2204ca950c06d02654a7e20f8438a2c7160c8b145898a6616228b1c3a122c54a7606d819ca4d32014406889110aa1f0c429926903114a6e2c3811510ae06243e6c8110f994a667978f49063a3b6a0e4c35103914a5e1918faca52b04d4949c84f251f221c3de41c983922b9c1a18b45251e0d5c541811524de2d4c1cc85790efa2d3c29a928b07a60f3c163838916860eb40b7873307020cac94988910f86223c0c680bb0586062433a85570eb14a4e29a92919096163a947cb4503922b9c1a1926f16a60e640e59231251e2d0c1e7872902ce2014941c891243107260e48b45068649bc5a981cb0b06068c0b4819f169e283c541812925061dec5a882db22ae214c42a880d10fe0f541e9838907262d0c0ce873301b61d345a586470cf61aba941c53524de2d4c0e5928f24622d0c3948397079e2014404880d1122221c42a888f0f7a214c286813524e24a0a947c389251b1d243998b42a41348240c452318e661d220e4cb4525122b9c918926f16a60e641a18579039624f41ab8a83022a14d494583cf07122d0c0b78183007a07241d68f5106463b72945c805101a224442a87c310a606242a8858aa40b481444752898772160c094915aa2bf160c08e83b322bd4a0e07d81032505498e93187c2a50f1cdc39a85c08d171ddc2c083ab0d154a163e5925b07a14a0e5a6928189ba13ea93fc40b09ed49f626e84f6a4f7215442952458b021cb49225279821613ea8b7d16f026949de08a9226a4eb283c28e854b0a8e2a0c5a3806d01d202ec0b4819c812b109c29440938126002c04a52738e5a16041df8764a4e3152c29e854315062d345a785750ade161a937c1cb24db1cb4935c76d0e9149a6282858aa4cf18041a18722a4cb1a6434e85c0a4b31364924c10309d9491634987628d0f1dcc2c086f70dfa1cb4343468b8e5a1d92343c7630d0e1a2c2e052358a9605620e5c1cb16a6160449e893f0e5a1db43a587630c6a1a7490741cb8de6072c5a187290dfe2d34922923524922b9c1cd8167245e49945a752178a5a136408a81030312485c27652498dfe2d3437981cb1686491491a858302d24922922d25915ce068c9228b4ea4b31ca42bc839b02ce49645a7856f24cb14b4915c5792455498e448884aa4b306ac9058b45107a2a0a90cc5792431492e2c183a70252065a915c58b1096224490cc7c3111e4862909c54b2425072e37f8b4d24ce2a0c92c926524962b9c9158b4507321bcc49e86fd0396482c5a7922322ba49a4429926310aa0c844068fb9141e0f4c3bd82db16a149a69338a83024224f437e81cb0e661bfc5a692590a964994379893f24162d3c91180fb06360c5c182815b19a633447d28035013a14a417b805b004d20f61a3883ca4cf48ac5a283470dfe2d349158b4524962b9c1cc85790de620f290ec53109b24872932c34324962b9c9158b4507321bfc5a685790de620f41ab8a82a4c7492c573922b168a0e6437f8b4d24162d3c930d15d24bf0f3c92ec85324b72154406520b8afa06a490552598ade48d40d48b4e907b13642988115020604d43dc87bb112222343e1883d03121544276522ba456069c54186ff169a1e2c5a792578de648a292ac5470c461c8a915c6ff169a48d43c58b4f0a5a492c57384d90de6494c1a1835b15060454915478b8afa150c3c552538efe49461cf83e8a49f2244447524d8cce1d2a925d24b249a068c5a7524da4961bfc5a686f3248b15bc922819f1505492e0ba85830dfe2d3437992352493482c5a79223248f03ec0c152458206488a921c84b22b949060858182a47f04dc18b8132a47b09842e0523b875e04a48b1478b83561e2a91cc757111e224440283cea46f04240828026a46b15bc91852338afa166a918cb4f245f15f4905522d8846118a915c103243948a6298922189b215bc91052278af60e540b38188a443040c910478b8f16166a912c43b103f20f4446881ea4471364296922189da487e8c1915ca43b13b409a921b907a22343dd52198312144c3ab43a38e7216043bb83a30ec9485e41e888d0f89482e2a1920aa42b04740ac521382420562908c0c301d1483e37b86fd0b81483642a87caa4171df42cd5209879e481e3e19205912220128d3c57d234d070e01981c2a40714ec27c5201881613e28ffc0750fb31f64444879e8bfb)) (q (ReplayFast.packedGroup 6 0x15fc259442d87f610b2131c1bb04c512d62bf84b4896315fc25844b78afe12da25cc57f09711dae2c0876a8ec716043b141b5836a36f217fc1bd05fd0dfe090837e8337160c0cd515b8b06456a0cac5830329065e2c181968333160c0cc47658b021d923b4c5810ed14b062a0932aa5230ebc94841cb8342072a8f2c72d258146ee0dd91e4a2eb06ec8dd51698a8245d263ac58322d1166e01392370236055a2c5c59b0b1520c60d1933f026d166e2be8a990392150c2cd8787254a465c5a285971742068c5128b9f0126131457d806b0a6e31d45d18115084211a4061849d1062224440e87ad0f7210e40748213026d166e5d485430afa2a640e48a2505e201ac16c877d0b364b642cb8def0346130457d8ba30186393402a808b001a03723dec03b0115162e2c587bc89ef14f427b47bd953207241a487bca68305a4969c129110f0ee40cec58303391ef654c81c9144a01ac5d387bd110e37fc92a8092910f2e9c3bd87bd95320724512806b0a6a2ea4178915705b2213c68a92d320e6378c68988870a8e11143de8137022614a299fc11515f54cf608a810302694cee2128528a673100421b458b8b162e9a99bc1870aaa1272963c0170221161e29a8575026e4a4c2c344f789ba1bfc27d84f70e364b1408785db262e4b1c20c458ba66e2a640e4858b173e01c41a193090a6a15d409887bd110e213c2c753378a7a2e9454c81c906864ce2984c0fb02064c2293fc5470ef6188c38d52498a6a1bcc37f8ba509b215bc924458b8a8e0d0c54c85350aea072499c8ba50dfe13ec93f80fb174215c499b858aa67345740819337909e221c3de813100d6289299ac03501154b0e26e870325854cce2bf9331884614a2997c31f064e3eba98cc2031ee9111e22385289a3f151c3848451088e4c6468f532d89ce34ba995c57d098e1662416c85510594a962be92a4a653177431553278242056a992c81f08694c8e2ba858aa64312f424b531f8af604540c4531d888a024a98dc80507a14c662738d2f0a514c5e398872f0b814c562b5874c9043221c4105313a52604c2988c6612621496e29b81368f971f2c92d83ca944f01c451353118cae17023b3c72d077e1d9a8cac57d2329223e4488579111e1d5a922c77b24894c3e2a58f19194e48641bf522ba4564c36282850302bd4c2e1ab8722a61313ec5d2530789c614a2982c5810cea0eec3b5530381ce084407144eb89b213aa980c4f724fe103c33952ff80de37ba715c57b1c554bf62108438a5f703ec97cc53d09f54bde16b83d2a5eb1c8c2fbc5f70a514bce3b6871ea5e3100421a52ef8ef61c7a976c065144a0b6407451c78b021db48e352eba2fa2e8a3ccc00910921e62972c73325c94a6e2bd929aa5d3045409a52e783e23c4a972c3b50ecd4b8e0358136a5c30c8c7d852df8b02471a96ec52702ad4b6e07587b790221eda96cc1c9012604e46f747b1a51e1ec296bc89110614b5616b82d5145d4b4e0e480931bc604e6035806f153504c609c850502614b463c08b448ecf16043b352cf826a4b36947880889f7137427d527f89ba49fa900c4dd24014b2e42b880f07a91d9e3b786930ecd21ee43e887aa593147438f52c78cce1d1a962c6110e354b0e20784f6a58316043b68764a57f3d4c1e28f4a89f71bfc27d52bd900a0f4a95dc67b0d614ae63bd924ca41315ec90452b7872a04541e79207244d4ad6178908aa5670e6c0afc57902bd48e62bc9238a523160c094817503394a363799230a4eb1e0c17583e6a4df11bc2b6524b8176038a91dc6470e994866222852882bf057c0c451f18b0648ea8e3c3b123e138ae0c48b53a40e0f4a5a8d20507a12d3e26e91c68ffb22343fe4b4d89b210042744b4b806a02e2421c891108614525a4d25d07a52d1e26e810b0a7e13ea5a2c57d099a15042cb4b4386123b62407c811101d2b9e44a883790fa20da541c06d026d283e0368dfe927f15f40d1928c839307245a7877d1c550726715877f039124f608181328f870c7c09941cb82d2492a0e4cb491c56072429e8b4d22ba215c40887b70a9616143bd81ad16a214645a28a0f05b60ee493a41c9a5222a0c29a8b4524de2d4c0e481cb0e422d2c573839924322d0c0e481cb0e421f0c5a386150c3a24f449f816f10a71ccc42952ad89c215b2429c3ad07020e0c17c923c8f8738ac3bd81c903961c845a58ae725222a0c08a8535168a49bc5a983990af210bc429858f058e212c44887c3111e489c0c4818d1686155c05d8733075a1d643a686750bae0b0c94ec5f90c554a465078b451c56072c3bd8b5105b6214c2968b4d24f3137493c48539c561dec5a88b4524de2d4c0e481cb0e422d2c57383990c0215e42c7885310aa21fc35986470e9a1ccc90c8b42969718045a48e2b033e283c5418b4b16a21b543118b47012601b48d04b4b9692067c5418a0f025205a42c18b4524de2d4c16d915710a6215443f86b10cf62d2c1dc929c96932d149378b530af24a245738399255a2a0c08a92910a2e146429e8b4d0ade4574425884d112222343e18829244e06245a181610aaa072c399856d0e9a1234323848116914abe0368da2a5234ab4541853525122b9c5a2926f16a60e6449e893f25224abc2908125025648645a1816f0e66060c01e92b1813a009a90cd26f16a615e490c52af968a4ab454192911c56) (q (ReplayFast.packedGroup 6 0x65a27bd381278e20c44ab895923f213dc5d251f990624b548fc8ba6a7930ffc07d84f8a767144409b51f99062162c31293c723f216449d95381906247e42668ba7278e151c9c053c78ef620c29e2c03b01194f0e1de876a910f1a8499b4831910e068c41853b58c52187c20c53b38b1649a61aa8722906349a48fc88870b2216544188ba50dfe49f49d9874890632bec9348ba1110e15cc9e18b9f080220c29d7c16f0e664ed2418ca99144a01b42988afb022a47e42c88595275e180421d9391104a1bcc3ce871f068620c29e1d269174215cc54c811523f2221c2c885950b1618a49d75269910e068c8fc8887098e2e7c25e8ba308422a6429b8a2500da164457d8115018620d49479268a783015404653bf822a030c44553bd8eca1d8c1c98675031a127c9ddc8370f914ee602e8094a75f2a64391871b06861bcc94fc1032439221e8fc8ba7035a05a49d784d509ae4a7c9dc851d01b6221a9dcd1f927722e9437f927d091e1d3a9dcca990a6a15bc9879323109a183c924871ea76f4c5c2b6529fa3f24ebc26a8a99144a2e7c03684d708de06b40b48583174e14d43b6858f1756212c426884f249e183c410924901b64c3c94f85170a3614742b684b9033a1c9433a83930eb14a7e2c193b702521c842948601253d4ede2908886a76b1d2c3a4856d0bbe18e433953b38e621d3c2f08672a75b1c9439693ad17554e062c586290e361bfc9c053b1892602e29d7cba7153214d42c7884d0c1e46d62c59249261e46d29d6c67b0ea911f62aa847ca757486c09853a9877247a29d3c5530ea94e962ab8578a747097c1c153a1813a02e28fcd36f23f14e7e3b8872d07761d92975c0bb01864baa9cec5390b2d4e6e31685c50c1219444248860a7330dec2b6539782ea06729cac03701194e4e35084b4a72310ec40fc81f09d120d63e3883511154e3e298893ca71b1dec37f874ea5ab162c3bd862525a94e2e29e92f90dfe03ec93e813307fe4e262888436a70f00d405c8015011947e68fc8ba503024be28fcca25035a47e454c8b9f00da2e9c2b7858910ae1edc9258129035a05a444353858176221a257c63d095e11da9c0d2d517494dd696293170e914b5654c85350ade4c3c991871d109a183c92451f98b162a645d38535035a4dd45d0857126464c3c8fc8ba50dfe47128fcc58b1742212c96b85470c52213441492d52342021c0b484e527020ee40ce80bb26f247e29bacba70b1618a454c853526fe2e942b7930f264621343079374a3f3116c1ff91f8a70702b401352d58b16019496a846307fe108c8c08ba2a6f3107c2119378a703151c293845b0e4217942e6537f8a7a0604900537d884212728fcc84d0c1e47e454c537b8c0e1e544305379a6ba2e8a9bbc03b082d4dd62a3872124b31bcc92c537388e215b2448c12b11214dc62a187870b2d4dbe2a1877d0b2d4db6991884d0c1e47e29b5c6950969460e8c184e8a6d31004275847b105620fa9b3cae70eb14d96275860f109a4c8a992c57308024c9427553638246009a9b0c3bf23c94d7e2f28418a6bb11a424e535b8aaa12729acc5cb22954d5e0b78182a6ab4c8c8c184eca6a7048c07c53478ee24d1a9a8c5db08314d3e90d8132a69b19d40ef82c2a3d3077c19f41e583ca47a29a5c1df04914d2609b928f26894d1e3968764a68b213c2c75343a3464cfe425858ea66f1cb43b1532f88d2126a995c53d0e3a49f4940861f26114c3e1aa858aa613011420c5301a43613aa242c4850ad94b56314845ea5170e4c8f25269a61204ca911d28f1279485e30f8720a3f3040c27551b782062a628cec42308b5466601b803b09f1462e095915180b614a2448c125004d2236090930e911715dc99b488989ba4c02442c56f242d1a3631a868c910715d4945487d8aea49a20b9c58302e521de2b79222907b15ec41e4873807e462a435c325265d219e16492d4838717540e1485b8376454242cc1b1236d21560fd91989023080c8ce4757836647e20c5c57b031507560d881d48b1f15d42c741dd83620772129c1b304a5093e0d9824e84a306cc128425583660952202c3f30809101e1f9840688130fcc20444ef89b213ba24ec577093913b626c84ec89d3136427444f189b213c22c6c5750b1915e62bc8756831f15ec0c741878af6061a0c6c57b03191d662bc87588eab15e43aa475d8af21d72251c577094512862bb84a0893715dc24d449f8aee127a3f2c8110fc91ed642a87b480132214004479591161e523c8c88b0f21205644588148fa3222c3e84849911621aa415c87d10551ece43e87b28fc721f43f146e9911a1ba22acc88d0ab120a644688288ff722443fd4803900621da423c80310cd206e401881a8f5721243d547a390921e8a2d1c8890b451e36444878c908b222443946e991061ba22d1c8590b451e5642d85a28ab3211c2ac4515908a1452004c79500114ace39481672565076e0d881da8b1315d42c441898af60622985c169033e04740cb475b8af21d6a96cc54b2615484e1ab9212a40713749014801806220028e5c1b3239547161aa91b4a327160c8c9517f837a47126dec57f22fd10561fc841488370fe420d46f189c21bc207cc4e301f107360db81cc8b3b15f42ce45998afa16622cbc57d0b2d13f626e84fc89f3137427c447787fa11da20bc3f9082d10661fc84188967) (ReplayFast.packedGroup 6 0xf9c3798647058e13a421986b2a4b3020c0d086210d164f843bf835124b228ac5818baf178e01b42c7884b10ae468c3db93cf280a2e5a92cc56f010618841a8877f03424f848ae93e524b201b41d283e705ce072404983491bfd501e1a8877f280b0e74a00c3e7058e03aa92cc84d0c1e212c8d1868b15fa500492c9230a80718043585401976a4f3c5c853ff880243da9fec3ab0d421da29fdc5f5250d4fe60ef81e506724fd617b8026a7e71d943b493f30e461cdc39a85f50bb21702310c5470c414f9634593e527e9188604183510d1618845508bcb03422c149fc8b9907361dfc39183a521b618a41a481c8a7f325844b1816f0e660e741c1877f0e921d2c391863b22b31854907462181061a2c1a893e1010606843108a9f13ca2a94537856f22b22a5c910c16707361ca49155159953e4574428887b22b1188604181a10c424fd48ab884b10a2468c43d9221178e2c0c9e78b9722b31ccc8ac53f783be090a8acc77f0e96456439153f5a44228aa310c0830de64f948ab885110f64fd230cc6190c4217029f2c6f31456457442591a327ca1dfc91853f58efe1c748ac874ea7cb4f9451893cf14454fce3bb871ea61f030c987849ea7e318a439153ef84c20e0a9f6c0c301c54fae0618186a7d30b9c1f353cf82ce4f3a9f3c3a507cd4f960d089faa7c7081c83d53e1a7c22a7c29a8bc2a7c314c42968aa0a7bf206c3eb53dd8c4a1c729edc5e1083110b6216852889ef030c9be408389ee48bc04144f7810606a427b4b8f971e061a9ecc5e508294f5e1c991e8a7ab49ec99153d1818638da9d6c10b25f146de39c876a810713dc041810b236d4dae0ef8246a6cb108c25851b7a5f2020a8dac07d023e055a8b8c041082d2e9e02085e508352e96061818a974710849974ba18a9645c25cfc56f0a5a10049b24a25833a256606780d5004d255e25f846f26d522368c381828107020c4468b9f174e2e94296915d109e208451284f70a961dec4ac895707fe10045d0866717522e8c210843900de07248b8c62506ba1c8a5d4c4bf22e1255e3bd843b12ae01bc31281c892b31dec27b860125b11a1e343874692af4b6427b408381062e9c4468b9f174a46d451284f70a5a2ea42b78589109a183c07d84eb08022e84428887b10ae1edc427882112ae25649e881c906fe01f48db53838eda4cda9bcc3b926152eae17c86f095f7146c293815a8107060427b8a25033e2bec5d3888d173e2ea45d2852d0ade4c8c426860f270601940a7813f029a4de40e480831756105c5d084d7080213ac274831f21b92eae27b8ba7174a22345cf8ba900ca4de40e4808300fa14b42b7932310ae1edc42788211096493c96b91a312ae25648c38bab174611bc9d680e30afe255c4ac80bb09721a6c34f920f0a521c8427093d38c3e17029d6c57f083e147c21484390ada1804398920f0e412eae21080c311162eac28993aca6f314b42b7932310a221ec42b87b7109e20849bc5383944a22345cf938309ae468403781c909ee0484982538389ee4f4c98284f712ae256408f811b01664e0a9e9ca25174e22345cf8ba9174a14b42b7932310a221ec42b87b7109e20840e493d180de4de630182d9087610e407486b10802107c21080bb0cea2e845d1846f09714c162a592ed86ba056a975c5e90b992236446862309ee1dec96c52498ef6495268fc83710a12e3e288849c911b2e3c5d48a2509ee347c04481c905e20b6427b8ca91119489690991b7815a48da8dad21309ed347e1bf84f68b37047c2cd4b8f971e2e925d5d34517564c142504b8f974e2ea4512852d0ade4c8c428887b10ae1edc426860f10964b5c8d184f7033e2bec2a48b8f1a3e134c09083572666158c8da91890112072417882d91922344c18b8d16a36b03ec27686f30e421d348acc647236d347e5d48a250a5a15bc991884b23464b5c42b87b7171e2e84426882909ee15248ac8145027e02240a681c905e20b6497690a31d3641cc6918d1f0186426c5d1820d08463e648df845aa2b328948ac93792491456627b85490176030c5d184230966117423383ff22b12e3e5d48a2509ee4bac5c78bab244a4d145d184bb236a49229a2c67b0942127c288930f8aaa061a924ca25175213dc2a4924908c618a40e482f105b2428a5c7d1e50726062c0b391c7171d49268d08a25175213dc2a4876d1756489422e84630c521c540e482f1237e0b64839820b1f31489620f8423174619ec25051f98846134a8dbc6010c521acc16c81c8a36b022497681c88d331a7434c920e953318d43394197877a065a2c5c5670e9913de2c584f7153214d49178ba68b1713dc917858a906310042b9922509d5162e5d38831144a2a6437f858b173e01b49a28821251e4e2a2c5d1c50b1520c65d28ba7153215bc991884b234620c40b0816902de2bec5c7931f07260e6c8f28baa90632a6451291b50a8e2e7c036851d174e15bc991884f251e13dc8db8133022a20c457d51b5974e289454c856f2646213c9478821109a183c8da8b9f00da492498791b723f14f3e1cd931ea3f313b48fc86010e4146d65d3856f2646213430791b515314f360208418a79704540618133106b4a3c41a40d781ae464a9e3c09b01714e060948830a5ab108406192d510694d3e9a784eca5ab208421c52a3904210da8fcc43b0872139c95148318772)))) (q (q (ReplayFast.packedGroup 6 0x1f52a9bc5af0ce554d611f95338db20bc2a98c55f0aba45daa8fd51f18e2081c66d551f8412547aa97c457011d349e2d981ed004d31a66658c69041e349aa8cd5191acd54b62c0858312de26941cd8922aa572c742008b16aa532834a93c395147d54960618c7aaa471fac2f8805319d71e5c0ee4ce999d6345466581f319d133aea918cc3040a33aaa91c1f903e2333aa90c62f04a5547e10a8c608ca318b4328551d806e023a1e2c3c51a320f0c68a551b83c6090aa8ccd49079234caa8bc56f244154561cd8b6eaa270e5c57b5511809e53faa87c09904a55436249946e878b0f141e38d3caa1718c412955098d56541e2f68608aa0b014ca7f46e980a6075228ac6e90a29540e1cc8b60aa03014c0ed46b58bea15fc2c086350d6a1a8aa7fc5f103b553f604d80dca9f707648f091caa9f3014ca7bc5ef03b553d69108a84a9e716342c7854d0a021272a78c1db29df1824a76c8470fc153ae02a80dca36746cc12954e98a8a48caa73c31706363f1a6f1c209041e378aa72c5470a960242a71c02b2295538622691d4a9bf18c416f943904a5537602985ef05be47ac0ed459f8b3e168432854db80ea206c3d24ea3a9b63a8c1908fa2a9b70c2c1848e7aa9b3036c94854d79d9a3f6c18d90e6a9ab14f437f927ca9a7151c39054d18bae177c38d54cf8a66163aa66c5010a224c8c9318188912b19ec44a87550a06143c9918d1f0935225644a8897106e49ec24d85012645532e92f9322a99300ec2ed84510831531e08584f8a98b53147d98f7b03fe36faa62d4c503e6082c6e954c59bfa07d480054c390f62142a5ac5e10bca1d3a6e4cdc9041207f410a8dac9b9352d410781f71b9152d6a5a8db0a983369477981f51dc152fe0fb81fd1f2552f6396874aa977124c2695025828a022a7cad0251f2a09b483e505586ca4152a5cc7b710ad52de25e8596a96b080c7b854b384624702a58c5e303a152be29c9232a95b127ca55c54d264552a62b893229c73037c71c54a785520912a52c4cf29471b8c25686dca943010c02384f88c27184c34786e0a93f154c24d5489a2ca1d2a938d4772912456c0b48199021e049c938549d84ae0a42a4dc62708c55266309949783c617faa4ac475004d480629d9200a92718e423b54918a76118aa47c0f9004d523601e804109f1522e2eb8244a913456ca3b81690a3a049c0cc84f901360104013544b807e512aa43c8470fad521628e852708c1520e1558244a903172c8a591b103b55186a409461061e0c2c76d54819cd23c941908ed6a49b1e0c92653558ade4d52a3fd3df08094d4e0b89352a8fb40cca3dc26720d5048e0919162a8f30684a3154778246456aa3ac6710e9551ce304807528e31e8c432546f895a134aa36c469093d51ae334874aa8d3095c1be5363824e4d8aa33c06d026122162db8672831f22140c7546587561da2a31c1690305518673683091cc54f2e21093ca8e6f098c15887370ed5517e133827504e6412aa2ec26d04de4212963c00b258d516e02194598bce4762a2bc00d003a0442a2ac669052145be08a916f263d4f2e03693caa8a7153c99154518ae613b2a27c453088614a2a0dd41b096551362b784eca8370ae425852978bb2506a865c1b304ce070a7f4c26d04e640ba69ccd391fd24a5c8604fe9861a0c447e44d399fd2432c88e4ce199c234e269ac6670cd202e2447c88f26453386670830d1a69512e2f1828f23b134e67a48d391e59512601e8110a88f1ccc1c05445880213aaa21c099049d34e61848ee49a6b0c8c76b4ce19e4a0c4476d4ccd999a357c66983111a6933366708d3906463332670c30d06123382a20c5510a9e057a865c309219550fe12b8384a87b1504919543b9d4a139c85c5439a3be1fd2a1bc08906a604848c254358822043c9015433896e146c2cb54318f361942a17c6671751502e1a8940a911f223c425542d80d604c2a15c667092d289e0e4806b144d50a606d917ca84f151c311845aa69b02ec9a653e9869a4fa2a12c00d0119508e1a8871ea6d314bc9b4542185ce4d2aa0fc06b01d150760518026a837175c3a7541988de4f8606d84b8a44707245d8d1c51721188604181ab0c4122169dd84a08c431884041868b03424f843bf8351110a2f245508bc3145a2c145e5925512ca04545d88b9900da488a442c351110a2ecc551488586a21dfc34581a127c222145158b03178e2f1408a925512ca2ebc5cb806d282f4f3c0b3839b0e521f143e387fd251e49d6099923f026e0c141b64885834250444424bb3874a49d24b2c3510efe5022442c56f0aea0d443bf868b145e2c1c5e6811512ca2e6c9e781670736468c42585891766151c38f86f3110925961a8877f02de1ccc1ce92310e960e0c379863b020625949a7806d1765456602c933492cf0ff42b649658a8e4954391896512ce4562a0ac6930ed1504e03780e8a8231e24a07c35105d64f9aa06c8570f6e03a2a05c78924a950261759407873e0f9a92cd26322b9188604181ab01064f84310925915422f0c5168bb103422c14041868b1796045403694071732488e9e792230f8d501e1a8877f022a01b41ce83e7058e040c09994058f7e4f963d980eaa4b318849f080830d16496454d8a9f13ca2a942b781a10b1229bc426885710a20d4430787b710f6488454b877f0e660e74a0392310e96) (q (ReplayFast.packedGroup 6 0x36a60978da8ac9b010cb06564b81e60bfab24c4fd169e584c9e656478b5a16ec3395645998e0272b21c73104c5590606c8062ac7f445c85482731fc558f629c928126be55eab1dc44d23321062b1cc17f0ad9438e35490e2910b16a4442563784e63f92b1ac63b04c5120e1848fb688ff11fc2a68482ac67513c26b535188964d423e0c5e90f8158c60798380ac5f0d6417383e4ac5b010c0884e399b5638e4790562b884e0204230562981861272b13c055011558962f3828903a1588e19c833f024a0bfab10c1e9067d587e35084d2ac3b09fcb05561b8bca586602085ccac2f04549f54337866e14a2b0ac5190ad9584e2ef85e109f9584617583eeac1f109c231560d8bc64762b05c09f017158262f38792a8432d3ca105607a0a240bc1398f8eac0b10ac25c560380d62d72b00c257058157fea598fc8abfb095c15e44b78d2a12daafdc0d9004d57e636e8695099d57de1908fdaabeb10942ff465b8cb617021d5c3ab2829567e17583eaab1f130cacf419982d2456c0cc809b2b1d47e623091f908bd57ce2009132abe30894af7c059011d4b6e96d8856a30710048c19322abdb0df419582bcabd712d425c842309ad50868ea84fc869b0d34a1055e9825e038a444c53b1111579e9499152abcb10cc07555e38a3a5522af0c1152565577e2a084c12459577679e859521d92d4e5a9818cabb70b5c16d89e2abb31dc496f55d790ce0b3c0e455d588d2030c0c395d3a7761272ae8d5bf1e25573e16b82d1039156f6ade8f2eab9b0e2495b55cb871e0b3c1ea543f82de1ccca1f55c9ab823d12ae3c107021e009aae2c16f075a45e2ae1cf152116165484055c1a232165488255bfa0e6165483d55bda1a2165486c55bb8d260eec1615449a892060a815cf9d28ba40aa861c3b50e72391e0b791769c7f395471f826d1c8d40d681a905321860d948785035ab76412c1b09034ab770d9c1b190bcab73098c2d391d8ab6f0fec26f8528ab6b192c35755b3ab66429c36590aaab671b5436790a4ab630a7c14d876aa4f3531c29f935f24f1166e28e859aab5f0a54149833ea12f046c07c4f97a0fe3e5c13c9096ab5b047c03155ab837a06e419e55a989c20bfc19e55a7a0fe42242738e98a5bb146c96e55a5884e018aad1c5db0b99568602a90c7806a023a40fd05f218e0d9488544d989b215cc2ac407b903e10d203cc079000201eaacfc69526c956761dd91e982420d4c8f4559b81a636f2accc11f00fe055aacbc25f04ae02e2acad4c724f21c0c9e65593a6ae00f439991790706097c05c559182064c92a22c5732889563e09380f1004d53762da81b9037616ec35182bc8e6f07f4a6e40a381461cda418c52f10614c96297932485df0d641774c938c76324a693c1b91a4d409601b90249bc708346f154e7863e539aa2ec26728b9561e2c0958689eb179427a558d844a4562a59c0392965065e0948196838706bc0e1558b820614d42b784ed1076468c98f41a5823a0692abdc53909f153a60d494e8a58714ec961549f8cf6527c3ac47ff86da1ffc3fe920d112655eaac4d2850315525625b84b5085652528b1c169033e060a0d2c1a522c537ce26e8df2895f15b405284aea42b067c90a556b82ea160cab5558789be0fec2a58528912b1ca444a55858a6a14c44e655838efe1d2aac0d5812b060c641918fb4ab07435488b831d1f8556068748fe3062a445aabfc53d24f94c861fc83fd2641559629c927ca27315fcab74dd3a26e426c3549138839b08c40e64dc98e9215ac0c148559b92559442a8f7b040e374aabec3f907f61524230557b82ce55e61cd95778af255d6289818885df0bbc31282488b0f01ac2c3557385de0fba1bac3750ad955c6399874aa8f751ec7d2555d8b025572ab7c3fd09be55b60b7956b8e6615b25d2c39b174955a625f942b87f20ff4a1554c78a7e531aab3c72d0b020ff426f81690ad955966e48deb1f3607d47fb542787f20feca1355638466473aab0c53d09f1557e2a5955d89be0fecaadc1210a5155661ad9234a8770c64183943aa4b349640c44c93850219ca646cc8d192e0c5464955579cd20c447315555932210044cc49c1938226dc20089d290b7027c42d55538ee61d8a8cec4c3233955260ef83ad067d13d627a841a86d71bfc918436986d6155c1b453d38c2e4f4a94dc54f0aae4a6a67ac7cd11321d62665c1a70c41331e6658cf519fa09cc6634cf584d25522665cd19199609b467a5541873e46ea695c00b002a02e266fd54119be09cc13c8d2a99bf332c13b8cde883b01042f0841c9a6733946b382731a655536aa68cd6aaa31a3c34485c09abf077c19e4cbd995232c413b8cbc9a9f325c6af84e71a9d553e681826d1aa5343e687826d1acd52ee2bf857d297554f603280ea9b0715fc2be8d7d2976360a678ccb1197a09e46524cdb837a06ec1c24cc38c8a1702638cca9196209cc652481183622042631d53d070131866318cc319b6080c6304c6399e2318c0fb8c7099e307d41078cf0aa3f01640454c69aa3e31a2aa6cd2304e6354aaa5c1bb04c616e4013554984ce334aaa0cd5b1a3209d46694d1b8a3255021e2c3c51a35352e965915c9a37352c68d83c91a7d551e3188250aa8b46c40ea554382ce4c7aa9fc5dd2a7d55063a28720aa7f08e401c81ccaa7b0a541c2553b87320e5c58755398f46) (ReplayFast.packedGroup 6 0xe4c0618d1f0a0a14049de8555031d4d56296831706324d52aebd5d710ad5e6e210849caf330e642c7858d288314142819440a5070e649415797831606342ab850caf2b5ce4bc9c34507a95e462c6975f10955e3e299852d18615e3634f84b89117030c29985890842212c24e92d711151b8e308872307be1b8abc5c53d0a5155d631287228eb7468c92787590eb6155caba570d871e5c32bc4c399100a2034441924f24f6514ea29850caf0f0d5439057858c06389abc1c02500260442b16c0f32c594a5694a9156993f060464f5781943601b45ba577f8efe0daabbec6150e454a4e94981329943516cb26874c993f05bc2c28185035a02dc0598c9f19421ccc3bf874b2efa0c846b38d63235d5df66728ce3235d32868e0945923b20d6430f877f0e39327e399877f1942327c8d7874aaef718a41a647c38f8604dabbcc733249957deafb910aa93f1d6c287949eaeef1bcc43b534b8c4a4d2abb3c7b9251e468c4279766aeeb1ccc95c57738f7204dabb8c62908c55dbe8be82a526c95db61c1856d052e0a6428f84b8aed711bcb025769a4f64834bb3d1530aa24c7abb2c53d25014fd605680b311220cfc19d81e927e95d2e296974aa6070b648be9365097602ec152930320e557a608a88570f6e213c94795e9026d5d8e061884b23460454bb08551030d5d8629a811510ae1edc427928f00d657a42c3575fa5ae468c061935b831a062c288935aaebb04540c6525da4ba5a42931d26322a95d4e0449752aeb749742c75759871e57145dc575784e63f6abaac03f2d655d4e2a4948502b55d462a49332ae9f019457d496789be259aba6c2cf01cd5d2e379944cae93461c2b64d019aa209b46805747a22e413c1359088acbf1b3cb2f574582420d4c6af4d838c8e12342498d831af615b2ba1c3532a915d0617b9096ae7f11bc25a573d8ce21d328b0c54922c15b362b784e8ab5b11bcb6684b883c30784ad6573b87165b62b9cc2cf05aa0722937c57f24dd4d260369348a68b030c9a257378926123425855fb81a657eaa7ad4f515295cd6243856ca9b7536c202573383d60b0ab98c81510c15cbe061930eaca30b4cb28572d91220cfaadac2d32b694c3e9878511094157a6af48132ae570b4c359572980de10e29b2c46f09764d92051c0a305794fa61d293e8a95701b4074449d8f92468c41b884b2956127268fc7630eca19d41c994ad031615442aa93231a3e127ab92c5712646212c8d192d72e494ab62e0846525595c9e2a89322ae4b11a45c7c0c3171d5c8e0c3930f0aa24b5c4259152a95b1f248d18837109652b2b90c2f701f14a8e9518588a02f19d49c14e1b9c363f540fa9016ae3f0eecad8833eae3b07a4ad652b18a42047c958571b83a619d415f5719885214a29d1c1792746009ab8bc5e10b995c560b78cdaae2709bc78057119dce07c477c566d83be59b227ac04509e95c3e1c5970d85a20f42b85c80d24f6533ab84cf2107923d2ab83d16f25d21544af3570590061f82a81c3952a055c0e27c935f25015c0621094cf10964b5c9975601875a5802b7fd3d510195bf602191c0adf7459c3a6565dacba2aaa931d2632a855be692e915cadef06f40dc8340adeb0e247a556f3a9861ac2b78c39507322f92b77c6fb17555bb60fd9510add7571c5a756e9837a06ec1be56e7a96a1732b72c0432c115b5637d96d4a72702ec9c956e38bc2177c93e483990721f340c351b980c246e2b70c055004d56ee0ef95ba8af715ec0c556df82ce1ffab6ec5ab004d575e40783d090cf219caeb95cf143d5b6e0b38ba4adb30b3c1e856d7813a11da942d28503115b56932967eada7077c1dd833eada3102ca6356cfa58e4e52b66c51f0ad95b2e16d80c32b115b260ae8159067e07a4a8e52a3a546213ab63c8030fad5b162548528ad871a84b3f56c18d2a1b72b5fc2d707a95af616a83d2ab2705bcac956bb81f64d5ab5cc3ad03be0ba416155d3818611a4ae956b789c214a2b5ac2d517115ace141960aad6309949d051b7a332056a1d8c3b1236d5abe2f08414a5db048497656ad85920f32b55c3ad1c8d5aa6090808906a64622b53c2c91439565629f9594ad4b0b44ada482f905e59eab51c5410982165ab50c2912d3f191c24055d3aba60632a0ac3bb28295a763218476ad370b6c1ea56998186039a27bc46909ed5a5e1968528ad2b14e494056938a82108c260845ca29f0fec8a75681a51e0e4cb40569185a20e3c1ea568f875a0e0aa35c78128d520be07387b7105d5a36399838322f20984339568b8f5a03a2b44c64708fd5a1e3d680e6ac7b14e4a46963cad0b17842eb845aad07462c812568190120f4ab3fc3bb0ed559f60558890a82b1de4a0a567b8c9612022bdd1a501cd141e2bd8469018657540c385070ab21f12b3cc2671f9159de23484d8aceb1adc15f56738e064a02b38c7990fbd59be381866f0e9959b61d682c2acd759ac5eb839917fd59ae1ca839b18513ede86b83211f6d3a8e7518faf215e0c3c75756698ac212e2b33c16d0aca0484ad595b7231648dab32c4b90d8612cab12c2312c49598e14494b2acc32a3c03789f0a5d7011c975565f8d721d8ab2ec401155d596e0368daaacb352d420a565783561e141f747b18f6203a2b2ac0430f25594e2ef8c92aca3192c35956318e6605bc1ce96312891593e83c83231f21))) (q (ReplayFast.packedGroup 6 0xe6486340d3830e12d406981a7299e45749d68c0702420d5cb4c44b5830e314425a46f981b25daa25fc12117dd12d642591a30df2059cbb1854b034e214443d88570f6e213c41081870afe448c09083572d32303425a8c2b275a309425f86f310ee02dc07d808302b60b4ca9e44bf834e14cc4d189a50a961c84300923b0ac61cbc398852927a6107cb948b6e896b5a64606846f097e1a5425a80bb2e82062c9eb8b6e8df3327cbb181a712da25bc2a5885110f6215c3db884f1042061c237857f02420d5c37c969924964b6438f95ab0dfa1bdc19e919f22fe138c2fb93b6ad3345f49b282b705720cfa925c1a7275a2f542968bd912da25bc2a5857f179e492c39086012476158c39787310a524f4c20f972916a948ee30081a72e7a020c91d972aab572f3c5ec81df16aa563e03782d901d5492e2a5857f0dee1cfcbd3818102b605f4032924b2b591be61ab854b08de12fc34a958f096a2f3c05d86f90c4a5d1417493f70e421b7c33582f498a31a849c14bef86ae56aa0c3c18708270eec8f24187aec6069c64f818708265a648ae8bef261a4eb4628530d82ce1ca4986858e97df2fbcb6894cf17b95a6664f9763034e061c209884b10ae203cb4c979722465cec05b8bc0af2f448c60f569990ae1edc4078c9f2ec6069c0c384130a962f4c0908357275a2fbcb4c8bf305b60f441e9979101f60c6443b5791aa7a056ab4cc77b17422d6c1a296bca18f493c8d197968827104c1cd8395183d104e5e9839917e9061ebb181a7193e4eb40c3915d08262fecbcc8bd4830f030cbb181a71096215c8d1975f0f6e0e4c86381672db60e540c3811306ae0cfc0ef8b6f2e8230349248c2b05b25a62863c84b2ebe0e4c42b87b72e5e5d8c0d38c9f02420d5c19f81df218e4924bb8950305aa5a62bb8cbdb0cf62f62863c84b2ec65d7c1ab839302420cfc2a581df03d20604863815a882758a41cd839508263092b93c18d03161414b93572fa5ae468cb97541385aa504a37cc8570f6e5d045aa441386ae0e4c090833f0676152ca638b472da2042c20986f905fe056c00b81df011d5d8e0698585030a1a2c0d654ad8f9252b441b850109415d862c6858f0a9a5e7a987c0c323464b5cbaf83930ed219d4987574180de038ab96c3992d9b5d7c4259628ab9b0d1cae655e98ee249caa26c52d289905de0bb9740ab3314b4b6654458a5e5112a7ac5492b314fe61d693f8a72314bc9c8534f8a624d3aa66c06d24e90eae3bb83aa8b0f0d242c354018126468224ec39b02ce030c24e4ba58c2a1c6a24ecba5299a1272371c5330dc54dfe287875c8dc7030cbcd46458a8e132495c86670ac615742b3856b0e9e1b8c37e93b681a706142c281ad193e034c9bf8547280253d448a8913074a0d443bf94230e460f9c37e86f70c2a588c2e09167262e0a7c14984710c8953d6069937f2802151c0b381850b0a06b408a97a922ae212c8d181870176030c8be8c510efe495ca115401830a16140d683c124420e6c891856f109658a48ab97a915aa1dfc25d80b722160e34310537f81a606142c281ad193e4dfca008acb299e215c3db83a506a24c0c56f856f0efe4fa41f394f5058e5ebaa00c1850b0a06b4069937f022a14d42c7884b109e215c8d1928f0f6e550c1c9877f2bd204dc1a19400abd301b403593e916f14dfe91091230ade212ca679125158a4c0e29e97a0a24b448c099c84b22ad034ebc881850b0a06b464f81330a8e034c55a915710ae1edc9bf8bfb0ade44945fa917d084612ec05d80e32ec20194bb88b60a24b212cbaf8393018615bcbb08b6106b20b9c3bf83e6927b18a423040d3830a16140d68c9f2f52034c47988f1155e2acc8ae884b10ae468c96b87b706a24d14556930326ca2a1434d869f241e4712069c5352f5206142c281ad193e163c49e884b234604548be80bb031a0e4c0c385510976108c9b285350a8e57a4bb0806508ba118c1fc840d0c5225041a880d3056e5cb249ecc9f0a6a163c425884f251e4b5c8d181152ec64d145f7893d00ca01ac89257638a6a2fcc06197632bd22d7c032977aaf53102ca6a5125aef62d6a099d7a9193e5e4489288570f6e06142c281ad078204cc5548ab30efe02dc31082d327d22a14bd7c06f01d504ce64f91252f52213c94781850b0a06b408a85350efe02dcbd7806d269204cc3e1923f06360c14860911d05ea3f22bd7c53517be48a49f487c32f5b01ac5ab434d874a0b9c9fb834d03ca5eae01c808caf5314f40c28585035a5e863bf86ff28454b8e1a492e2af2306142c29411035955e628d8722a7cf0d449f35125a99e163c29a8aa8a247059c92791a30e5255e264fcc9f034e448c39992b92f2244929fac3990cf61d6a892c8c12f41448e8e393f4a243449489186a722414fd63998c9f034e4fd495c9790af4f1a7c34d920f2df54fd664f81a727ea0d5c2bf956f19b55e961a2906eaf475d7c921579186ae04841d695c52a92336c17883c52add58a606197910b1e15442a6850103164eecb1457a186ae336a9fad3ad0e664ae41ab93f5109645742c68c23184a30642a8854d0cf6163cbcfc50510714fd6bcf899519b705bc3998cdb075a4fd2bcfd2d7234605bc3998cdb2ebe0e4cbcf9345134a4fd2bcfc39302de1ccc66d89a127e95e762a8858c9073030c41c849e9a3f1a841d8418f8eca) (q (ReplayFast.packedGroup 6 0x281c90597ec94a7294c51c573f898a4dc2529ca532bb22992b86c61724d1294e3be893f140e0e6452996df875a43d2529c38f14a5296e0f18a5a8d0f1a1c9b75373a6e61702b2fc3b322f1584e25e973eaab3068c8f853a5845a023a343c72d2cbe1a1a95ac3452d7d49361df930a8a8b15142cc4a5f8732281c94894d90176297c2c6867b1aeb554c425487f94c21ca46ba8a630b1a21fc4254d758ef60e241e78347068a27c45d08a1a99b7298466d8d7514c5360e402978910fa493c6bbc503274935d6ae283ad14560e3c3bd90f499b7078c52d85710b1a215c40795c52e1a28aa529d5c514550bbe3bd8ba083cb04a48ad41e385de02dc51581e314c6079452382d12fe62994529922f0a861df40d194b7140e297c33d838f2c25294e0f28a4713e2298429a81e314c602dc51583472eb65a4243fd24f2ff21d62322c3b92fa10bbe0f180b703ca0bbcbf98a6514c6291c51582d1071e21fc32286f711aa048466d81df1472588c19e8729072e0ee417996df140d19165158a47071e298c168864490ff1c341ae92b485df0d5c2a581e303ca291c05b8a2b05de45cc3a68a390e621cbc1c587211456298c52382d111aa234c9e9864594360bc4bd242efa41629842a580b71456078c53181e5148e0b44bf98a6511aa234c323871f0e820bbc8b384e10e421bc430082f30c8a067c5038399193e28e4394838b2dbd1916bf98a6503c6298c46a88d3016619142af816b02fe4ac491a4645891a124c32242ef94c2152c39086010c2a294c29986b32ff621fa0f2c1e505de1dfc1ad92a68d6b0ea498542ef83ca069c46a88d301660bbc2af856b02d605fc958955885df02cc1778a3903ca069c05b8a2b030651643f3838d0efe43047e4830306b64362177c77f05dd1916937856d14be35d435a867b1aed0bbe0b7873303c60bba0f2c9f10efe1e2c530853503c65fcc532858f1096079451c873302de0bbe6c1957083cb448c0e58a0683c75fcc53288d511a6199cc00877b2ae228e439481e5148e49340d081a703561d3c3988a0713e229841cd8167022a4c7c29a87c50f8e191490787fd251e49d4032978103c60bbabfdd27b0b1d0796bf98a650cce1decab8980103ca298451c83972ff5600633398010ef61d3ac00c667016e28ac05698010306516c95c87330e7e590c51c838d300b44647e4980384de4142c00c56b25715ffe1c9839714725ff60b79178aff70e2498697f7140e067c4f857f98cf60ee4be88a5ea61b4c34891884aafef0d1c29a975b079d5fd609d80f102215fce9c1872d11aa234c3b697f18d321d22bf7c65d0e9507963c081a3035206ac50389f1148e5fb40f28a38afdb57344f841e5aae25fb4523866914561e0496881a3140e4dc436995cd071e28e484581e52e815fb60d59196ac270e643ad931aa54714cc21092a2816b175c38e40af815e02d40134d919b22216227ed61309fa4a0424a853b2799330e26f84e10ac2158c6614e739ce639b47a4831f1e5d39cebf68e6b063239cabf6c317064a3ce2b30d6612f035e04038806b14a55986b308ac4aa1f18bca8757eb88961052bf4c2650ce558667818f3d06c20d9c7804fab8bb65862781c36106ca3c0a22cc459088d3aae7d590bf2fd20c8c1848eaa9f575fac7d58fc706263e927d5c30b064a3eaabf5ce791cfa0c3474057e9a17e3a941888ec2a17f0c9c190830f217d5f9e00a800d01155f963548650afc7589c02a930b01b95f860a4814d03055f7e0a98459012554e6016953900e95f7604c91cb018e5f6e3d587ecafb31f843f797d783b600141294a838a6e2a0abeac549229e009c03f845cafa70154a8e57d18252036cbe7c16903395a1e061972f2d0d4eae9d59444a2db09bc8b650b5af9e0c6c18790b4af9f3adc1818eacaf9b07d41038ff8af975ef48fc84d6af935f24be58e8306163eb2be5c32106123ab2be4cfc91d8a0c3c86057c79c1e10cc88057c5884a1182be1c021002602e2be0c01f002202e2bdfc5e527995ef62a3854309ad5eee01987d1102a070c3258404af7311cc25c51498d561ab48a457b78cf6554aa9cd53903855ed68fe87930bba1182bd9d6992ec752e40735761aec25d8abd8c24f23c24742b6ec1b72dba1e4a0ccc181033156ae9858169034251e4a3b95aaaf5f17244088405102a1f6abd5c14d011548ee2ea88152475435e76d82671e0142ce0fc91d08907120c7d590bf062a42ca241c4831f8e0c0c86b44838602120ab08c1a706b65842ba4c15502ba04242908525023e5d22bd3ccb5196e15b2bd0c3552a9107961d681df06aa1894aa481e504924fdc09097aaaaa74b5c92793a68d231a443969552af3f150c2cb579d8c7618dc1c1579b8072073abccc059043e0242bcbcf911f6607f47b957639daa3b641098ee0aec35d8410482051e695d8678d820d1e2510b62fe842cae835ce41648a1aae571cb43b88748ae4f0b94aa886dc971f4b5c8d18b8ead3315c42c6450190f221fc96b927b0b1a163c2a685010935048e0b483a102464d5cad5d449021e06629d3c4a1093e143c9d34ae7ae5e212cbce97608ebb06340c585110a2615542ab84a315ce1d729ebc84b2e4d492e0d59232a2b7068c8ad523b8206101a75ac5b705fd3abe219840486b30d64ab94e7b9d5e3ad41918e7aa18f0b6c965858c97df059c1ca818a896b) (ReplayFast.packedGroup 6 0x4543d880c3176e2ef4c32c1032755618e212986326ae0534b0d8460b0c705246e88460b0c304740cf91932b42055a9bac53d26e9617e07d810325f22c0ac2ec3091e214dd6a6a86ff296a4dd2938c1a1075249c2523c06f0ae6291ab97d4b1050a1d3a216c33308594ff6061972f2d1549e62989278a71b53549c685e127f91ec603687b1150559c6b3894feb0b703ec08192f9178d61663d587de8d7718d435d8672ae2712449a84ed3ae263b4c3239836a31f15b4396918e9e1b04bc6d04ed39e1a3b4c138826510e63cfac2bc12f005201da9afc41726be5a54b8184d7099e146c36384b8a9db17bca7658258bda1824c12885eb0ab17bc10194ed8c1253b40ec518d808246349d0585383660264025878cb0a30994c24584f908a1a12c26c53f24f9470e10191c2a9df00d404d95a1054a5f8c9b280b89e1b3b4c13582712e26191cc1b8f151e1a07bc1188233043636747a18eef238717bc219802d0b9e5ebc408864b29dd3c3632397130f1e60da77fc2652381181643286049da75c4c1328ed31e1a3bfc780803f04ee470c77d4f0dae263b4cc1d8f0d1e014536018914cb09709944394f0d86323c32c24c5dd23ad611e132984580724702c21c2652965610602b814301155f8e15097e2a9e307dc2f7805329e160fe226850b011946b62f78053235960f6113929cb07709948ed583990361e9403b58379da63b8c1388edab06b139c7ac5833808210645a785ccb06360c4b89c2792e2560c6784826d1e89479e36691e6b05f2184432923b0f4601dac16c5ef2359073601c81ccb05700ec9ed58298c1651c403b5827a9da182ac12c3911021597ec1290d7b04e597c13490d6b04f609477d8ed304e63c02c12d44b2351608e3398731013946a68d498231e1209a47a2582384ee09ac78058218dde0bfa8d4cefb1e3a09c478a516d8ba246a48b657f38cd255c2216c1e908595776aee90f4ae870484ba15279872a059cbf9454587321d6a285d279082d14260d4854482bf142c284815ea74f1f3444c87c9106e030c33d93a6a6b7224c3e287290a1a489a419c8330f8a4d6a9f8c54706aa4fc29efc5d5080e4f7c0e1581f87321d6c95e581d8a0604dac0dc03501196066ae392f897472e8ca225817a6c614a2c0ac10b0a7e056ac09c7290eb135d66ba915cb02352e4a09570bae160f4ac07c19f02d24902c06c19f023a036c8c9580b8ce255c25d1c83b25ae2e8a9ccc379273160269668130b00f02348d047858f0a1672c00c2d501d15f5e21784012fad5ffe2fb862aa40f5d8c2c646998d324e0a1e5c3cb240e49da8fac16f23ea55c2bfdc06d01d55fe608e974105424c2abc4d163023a5d04084810512b15be6b7c83892f115fce1a397f1820645ba31fc34507a511de31f8476ad035a0409847b58f6a2032bf6c54726655f5e8b88f54afa3166c0ae4339837a06e419c4eaf8b923ababc9c5f10c625f5abc0c391239a07642d088589c375e047bc82031c355e060df820f1c355d060cf9192a35b46b40ed505787320454ae94ddda0ae10cc6ee56c988663f42b2fcefb1e2a09b476a56318cd21decab843b7876e4792addc40b092d56b62bf95acab3f02248c2555b92b20ab4a3b545dab0e269206bc11f01ad4ff697c94d5021e1062051c1df2b761a4c0515313a6264c8a053d1750c76029c1314387837a06ec1c353f389c20bfa849c2a10971065e0b48196886b11ec3538434a1230484b644867859e237a166c86701060b345b682d314250b3616582cd1495423e84790930d4e4242958c5812ab5454608f9150a20f5b5c2b650af82364ac27e7c6f310793ede1cc883c9f4714f420d4e7ba20e440c35391049bf337e4a2f945d204537e67c98fc304d63e1266dc53d0e3d2ece86c8fc903e6404a532ce7b10d63eda531c3231f452986186848294bf297c183831d1f49297e7d78311215d296e079839d05fd291e2009390947300a42e3843309ce101cb98860a943705440a08528940f052401b823b2c4d1d5696b924f265e143c3aa49f186a20cea0ccc03d03312356090833a91a758c49ab487fa1b643d418a83171f9e595476447ff86b6494a1a6c77f07d1078e43f8a4706a20d341ce816f0efe1ccca0381e32ae248c41c186fd1766324a1f6c3a92b3d0d3643f8a470efe0d321d5c72902ce0e6c3ff434d90fe291c1a6812106a24a9c1d2833b0fce069c909434d869a21fc523835114720e941d581df067e588c19c851d0dda1dfca1143ab90fe291c1d289f106a223544698a1b06920eac2a381cb140e0fb4532839b0efe436a1f6c77727e50eae4f88a1b069221fc52383a506a25e040498df910fe291c0e5878b140e0e6c53291a10eee4ff426a434d90fe291c1a88a390f12502c1d583a505d629941f68a5b13e20d3450d9781012606841a48a07073637e252dc1210a964a9c5d0833f067645fc3f381e9001e023c0ad434da8160d44312834c8ec71cb43b697f10ec528ae0ba965e90ff296c531887f248a299243fd7d110ae203c425887f2ffe0e5c1cc8a2b1472281c094838f2f4228ac50d97412f25296e52d841314c9296ebe88857101e212c43f8a5b14a629841cb8a5f147121fe52d8a5319b628e4891887f140d5f4652d8a530b1a298252dca5314c215c452d57a58a665bfeb7f83d0a7ab140c9ea5789872e0f3a529ca53127e))))) (q (q (q (ReplayFast.packedGroup 6 0x509a286c3f929aa143492c89ba8a1b0fe4a6a850d07f2535492c81e28a1b0e9c010801b01861b8c0c380dd22ba38dc4d684c913a1057e1cb935b02be1562198c9c9072e1ca4ae683a707f20fc4a6a895b113e24ac298833112664574425884f249e208494787590af22654286867f0cfa1c1449b89d3124a45bc0328071122e0d54174934a86630e5c3be83f929aa24ac0968013004a4944088834702063b241988eb692b70fe4a6a89c9072e24fcac2895b10ae277c2c793a91361277e2178e1092b7203c1d3893f07f253544e483972752277ca0989ad22ba212c927899513660ee43bd9127118e133cb9d80b712b5504e1cb8e10a2df1084c448137086e17241a5937a9c2324fc096801300360ee40468e1100e201b44e688b093bf27249d4893f072e04b4009801b1362277c1dc808d1c233854708877b09a9277e49f8071139a252a4e9c54707f20fec3bd86230b1e11844258065249e143409b834324a92726ae68413127625e449f89db22ba215c40787b71392277c3bd89d322de4ea62a3988ca2df23944db812d0026006cb9d806d011a25ac71180b7099d274e0b4839302526234472819d0a8e02ec4db9413129a27361aa93a89393104c0b489c9072604a4c4688e5033a151c16d80bb295626da4e4c41311ca0b6c1e9834306964ea44a649958e5219ec3ac497987f253544e9496787f253544e6492987f20ff424b490186965afa1e2c16f12cd0e9e4bc857d2b6e0f1448083a7132a2724ae68928939324fc4bc49c78e6645ba4e2c4011c3125e6a1589c9078a24041d38995138e50ec4bc9683138a62461a396f8a87750ac4e483c512020e9c4ca89c70a6a0fe4399916f12520e641a39707020650eaa15c5812b6e50acab38928a8570f1448083a72b9a2652265c4cb28550f161e289c7311f15f4aaf55b7aade25e21e2c3c5125254662c1955e878b152c1fc94c7138a4574425955d13920e9c4ca912312f204841ab955f2a320eb4ae297a105e20f12a8cc3570ef64b64a8c86d91af950eea6a89c4a2df160c0ba896691a315f4ab743a7ad0627141a8877f0d1627240e58929074e048496489010de623444bc81670736562cc4748d1874e1494ab743a783960e9c345877f06a20f0492889c722de25e44689406a2df1dfc8b7851928461bccb4189c524a2271c0e58929074e1a2c4e481670736562c0d38900a2df5a0c4e29251138e14b40e5892931221a2c4e483f90b7a0094aaf8901020655bc4bc82ff02ce0e6c8b7943b2b1549462be85432b6d2346468892901a655c414697c2874f1dfc1a885bd004a494417f989312520e9c09489f0b1275a0c4e2922f138e15bc3bf835124a225e43459221139162463bf96832f06557c660c1a719815e6e11c979ab11f1e2c4e35831b06260dac46c583025256dac45c5630aba14a2c44c53325f946f631685d10c9e46f4a71588783be0bc2c42c39518014b5608a92d48cb7199432d58838b8e10cc8a6588184fa0732c3bc2352c1161a6248850ab0bf119c33a95eab0b71dfc7a5574b81f65d2abd8d6090e354dd69ba968387f25352adfcdb703f63dd27fcc2051ff11d5633d87549aeb19ec6ba54538a6a0f3c4028809101a493c947927b28a604d29c6c77b26e94c6e1c497f6a59b17bcbd852a589964dba90ec6992e552eb61a383d3259a2a0a5cad1e51611283e507939f0f16020c49f8b090efa4dbc9058a31154a04541a3985b2b9a2e741b59231178e1bcc298921d25d215442a685730f722e3c5dd84bd1781294e8c591990115283e507878b0105283e9058a5311da23bc507839913ca1df49b78543172a4a949689575098a4dd45d681c8a54b294c905877d26de283c4f28399154656fc16d8a9722460e2498d4b95a54a12f455197411539294e9178a0f241606ac0418399172a1e0496881ab01064dbcaba84cb098a294c0e4938d175b0d145d64b95941e06ac04183990efa4dbc52995bf2b9a0e6408a8b9b2e820b6c1a38b9507a613044049877172156fe2be873302de0eb4ab88d6d090a4eba529d5cd14460dac9188fcf14a5283e905922f0356068c537986913f6020c58382db0afa1df42a1985f068e5a0c1aa93f12b7e1c8c57e823f141d5a0e0e482f100d634c46f796831d4161fe0369864b0d348bc0d189fb123624649058a6f0356020c352878130d201b49b784cb26ea2bfcc328b02b0fb07cc83a53a3ae2a4e8ac3dc56d090e4e82abac3552ae961e63129268b0ef4a3c541433b85f20ceac3ac545248555d62a187872ae961ce891931ab0df61bca88549fa49e4b5c33d949eae830e643ae53a7823a5d023aec67b274e030c3ae4b5196a21d62c38d1b1102161be8d894e2a6571bfca6a871d08964caa9d4c129275161961a39864a67b0d1c99e52a18a6e4a82c36c537279520d60618421022a20d4541586ba942516296ac53700da4b52c34cb0725a22bf2121c1b9036e090a03dc52f0802108403d53d788ae135a371c0c30dc65d7c9eb58678c221c8a91ed23d05812d0e7918b431e5d4fee17f833aa4b700dcb1350018bb2496a757c02d1d5d3fce80082091fe5496e3b493fb0ec93fc6038925a9fd73b441048ef286cb3fac7fa83651fe15dce27184dd0aca51225dbc03702212eb60e4973902722edc54d8bad175e0454baf85312ee52ede5db8a9d01865d7c3d69412976f) (q (ReplayFast.packedGroup 6 0x4574494885709aa1edca9e957c91171ddc1d3854d1116030c2a580130b56557c1ab812106fe5e841d69091195a32dc22b891719721e4c1068ca49117006c010877701ba31ecaaf4777a2be153235ac6b50a9a0e9c1fe84df0042006cab5956f01ba23a464f95248d6b15341fe84df2ad6006c01080dd074e15342c280130b7216cc1e28777011a222c05b8cbf0d4613549e886b4997f3844492891b00da368c6d587890db6248c1678d969117004c00d808d0a9a0f142c28c9f035a2494036977912760e9c2dc85b30d46135449b867b1c3d1dde2a683c50a6a0e9c2c285b90b66447c3518777193e06b449d89370b1e19ec425949f072655bc6c2953107c6246c1698d2c8eef16e42a683c50b66447c351801b004203741d38e110d6b24ec49b867b197e55ba33ec347026115360af83a711761ad44c284a112e63c9c42591a30a9a23cc9d4891f0186352408a867d27d625bc2a882db240d15361d3815f11761ad44c284a112e63c9c42585470a9a55744c4454da5ae468c9a2949f0eee247a250c58502be26141d388bb085e13546c388f30942212ca6744a188424b5c78184a126fa19ec33e854d131225bc44590269e07152c061912e9b0f10bc45d8013003604b403698068d6b057c45d83a7002616e4010801b223e25cc05b895504c63c0c4b786b511e602340368d8703423b4c3338da69b0f057c45d83a70042006c06e891f0186061c6c346b5874e057c45d802100361ad40d380dd123e5494aaf4f03816e255488f897307f20b3c89280fb1e065584479897d0a9615bc445891f242a0d74c3051259e4e5a0c4be856f224a23cc2a5888b225f623448f488b9e4e212c061888b096a044cac38988a24b212c96b91a308424efc8928169123d3c9e1fc8f26a24b14cc9e5891f109e215c94787b7254252ac08993849e070fe4781511f8992509a813c89f123d3c9e8ae94d512f919f633a867b0cfa2622781c0fb2ac2040c4be4ec98c064bf21e2c7390b020f1275bc2c907a538be03598009c5b0d1cae54e11aa4a55ba6a4c115018652b4b91418b8736062a5d0d047204e09cc7c443ed83420fb2531c2db07a5277e16d838907a9274e29d927c93a31ca41cb867b16a123ae1cb9452886b45744278821109a20a42b78533084211a420084352e01063e0c788ea939304a4be749798186397a051c3bb05d2028a4a4d051211609ac88c477787264c2a24ed57b28b65592198c167022a57520c7c06d00d625220afc49d0662057c0c7868b1339063e24e877702be0e9c9c186750eda1cb4345818f24e6248a4a6c52d230520e61d385b90b661a9433d86a309a64502286cf3d1e063c9a1f8c0c30e520fc226cc53729991276012835f0b7a0bfc0af833109b22534009849d12ce139408884d906622424081853102be26743bb83a70042006ca3c80dd1266059c1cd80c32fe238b41808e2e893b057c19884d9129a0e9c3bb84d902be0fe4009802529aa044428688f7120a14b42b7849d28f223a2286c5350eee1364012801307f2535408883a70e52057c41c899928f224ac0b3839b2db6045406197252ebe0fc4425850c907315bc91486f3004a0d7c2de82ff1072004c2d58eab23b2512c05b874f13221dec2348895134120e63bf8838929b0d7c1fc80130b7a00944d2891513b60bfc4bc94d50efe48a408886f310733aaca25874e906f059cb0b4777906e1ddc34588e4906f1ddc0af841313491dde0af88c10eee072c45547778eee0cc489288da9067059c29a9343263d1dde26c88a48cfb1ddca324559890615645318a5e8ab3120c18c8a5e89ff1e24b0844d98a960cc40af835f074e137c1fd8021003613644ce88c102424ac4aaf988d28ba54b449180dd0e52549427f80d3132113fe2b884690aee059c06188332e4a13fc2ac44d986be0e9426c4507817619ecaa9968a89b30d6c2de802502424fea265c3f929aa24aa198d20b02be0cc43c5893f12450cc60af83a706621e2c47b88c107f253544cc8573022a11a40b3840310721c9439486752cfe2692201c1150a0d0cc60af83310f162302198c18502be0e9c010801b01ba0cc43c5899086631df4009801b22d2023419880c30efa1e2c4c6806d1b190fc63e688990f9220dc33d839b26fe1282198c78b11ed057e1d383f9066219f4201839502ce057c1f894d50efa49444828113244e0e243e288a50186136447f84cb2d96244226cc1670aee11a426c87250e524ef448a43f1a416057e33e840307e20cc41d38909129a057c4ed83fb09be152c958415f92ce1ca423481670aee15cc0af494d87e219f42018167072a0e9c4de88db018602dc2bd82cf12c5252e1a2894a8cfb0fc41989519127e2422201c3f112660cc4c4788e887e30e9c1f884030a960fe426f83fb0cfa5354495915d1096493c4a6893712b64ac449d495b872e26524a6c77b1742557c1ab8917068a352233ec395074e100c44e867d2b0e044c91391a3109658a48ae83f9298e078a44ec395261919f61ca835f0b7a00944bc82ff2e8a0e244a6834524c1100e19883f111d20e54986841312290fc69b08331074e0fe41f894d52a32227448a89050e520e5c296856f22ba223c42587070e0a493cc4689950eb2151c488867d11f61dec1dc911f0802100c47f85a30cce21a4326912e913f0474ac346e387f253544e8467f899a) (ReplayFast.packedGroup 6 0x22c467c8ad5191d319611b81ce95ab0d7408848b19a1a3314185830d191e5b9468547c19a1a33141448d0d198a1f04142925118ca343466287c128b6323c01481ef043608bc1198ce719f2341402785ef15aa33fc21988b11a121e7a56acd0d10e633123e0d2511a1a33146858ad5198607bc10d823319ce34142e387c11a0a17bc632804f19fe10cc305885f1a130e440ed4cc39a1a5bf46624ad59a1a331456a8cf9045e47ea56ad25118ca323c0148d0d198a13742908517068604bc0ad8ad503de086c1198ce71a0a013c2f785c7147233fc8e9842f30512b569288c65025e343466281b70ac6158426e851f237e33fc2738a8f03fe085c6738d050bba0a742fc829f2b62330c68484b915be2b7433d8ad4a4b3179c39052519a1a3314a598d0d0512331291dc03b2e2d48162e581f70bde18228f5c42f0125330e36686c11985478635f946ea2d3175c365862a9a1b34341918cfa976f05245db4e1188663842686cd0b22d233e43868d0ca307012c06f8074a2df1b3c26b5169862a33ea8a6c03509be138c04d96e0a25f44bc66e8271198944be13c826d1a0d449664a812f18d5447e28b9614a12307d4813c5f12a0a3fdeb8286849fe754143ef87ab018d3dee8ea8ec3adca49f2740c6db09ad2d3626e856c94cb14bc5a64a61896a212a52fc3d3240a1d622acca651d02539c73e831d1d85120e2ac8a5f0905156653085589ee7165426b4e8194ca539c18a83191d013dc621793da9e4f462426b4f0383aa47843ab4e618c6254448f0825286eb0ddc1ba4e5f8e121d3272ec06d1c3138762198e1c9cb702ecbe74e598866101a70fc1c11711360e363946e8ef30e646c146878ef21a1a708c02d2f5d361e2ea97ba9b0b00bc91d4d718a6e4d2244fc033113d35263bd937480f715cc03d41e180fa078269fc03327bd0d663c48358929b15c44a6497589c625d2204c5d5081134b6135950e81af067c06b424184825f7a2e9c5d32299330601c9798997f1cecb774cb9807261da644c2892ac5320e14794b0815302a4b4e4c7ba642057a63cd56902bd2eae29b938a93b7157cb33482f85a620ba4e3c3ad2bd925e629a970692eb1484ad4494b8ae64da24a1c53525d110260198408927760442c4492785b64a141e885052eb5247e0f5833e91a31cec5d548b1825e01da44fc5d528fe070a445c005000655148a547778082107424a949127b51ad62e8914a8d473ecc1018f728cff1a8c33f979703f208047cd46a38d463fcc102820d1fed1a8e7b98f7104263dea33fc1f103ee61f22a6c5d129c51406290856c878b15240428156876b0b748f591d0874f1ccca35415f8a02057c1d383c5123d0e9e35a8777074e222c2a689a4831f063c45843a7876a1df4445889f074e1ad446080c30036140401080dd076a0fe435192a50cfe2634aaa8e5a913f1ad41da8501074e0fe4010801b2af603eca7488f701ba230406186a30cfe61b44c646a38ea20e9c2dc85b313421a8c33d8e6091171e2c1da47778d6a0ed40af878b12dd1ad61da815f074e1ad41e289890eee49144c247778eea15f4aaf88f31176030c16d930f0f5a03a4035806d12864fc44b946b5876a15f40af86b52ade15f4aaf83f911e62614a6a92a50cfe25f44ba897330fe22ea35ac3b502be0e9cba088d111751536aec83b4878b23441dac3c502be26042a689db076a0f142a691e513b515361e2854d133a0f14280893312ce13940af8981074e008400d956f0d6a2424bc1810301ba236c0618c788d6b1dfc660454d878a1404499815f13020e644b3854d09ca05bc1e08025035a51222a6c3ad2abe5d0c1ab894b1a7d140649f83c502be271c4c044a1842608346d84435a99e151442543c5878a128421a44cb85ca580221ac4350036008406e85010b0a057c1d383f900260fec3bd84cb099e151c311846100ca1ad4061854d123d1ad635a8777123d20e642b87b701c51ad61fc94d50d6a1dde3bd8c892add1ad64be915d10ae1edc9f644cb87f25354a1384cb01863964641956f12ea25f4200897289970fe4493891f099624942008d712add10d61d385010b0a057c1fc83fb09a61ad43bb80c3124e247c49b89230996471c16d843522ba24ec49288510cf6151c22d887b28051dde2c284d30036008406e83a702be16e42d98c830eee397c3b686a31cba19ecab789888eef55bc4c246b58b0a134c00d802101ba0e9c280815f0efe1ad44bc891e8d6b1dfc2c284d30036008406e83a70a020e8c72f80c3126e20e449d44a1878a271c0af897509421dec1fc94d512fa1614c46854712e6133caf944a1874e14042c2815f07f2004c1fd801b09a626142508f2712e621442a3845d08b621ec30086290116250c44f82d925762622358c54708c1140628088df02be22ec3bd80130042153669a95708a030e9c465815f117616141fc94d503c6471c47288390a021dfc4604501a2ba19ec428887b2d4a61d445a8a2b11550f161d383f90a9a0f1428088ab29aa078c2b7852d0d622304bba88df2646212c9fa91c711c91ac61fc94d503c615341d380130b7216cc2d583a32ef21dfc91888e511be1a8cc0586f30cf6476443b911b06423f9a280c9c70a990f162a686b51116327c2a6877711160f141d3893b2eea24dc33d81a7074e161449b850107f2248c16d94c70d621abc49586010c8e))) (q (ReplayFast.packedGroup 6 0xb6c16b8a1ca7f71bcc5f353f581f65dda9f9c6f727a540062c092d9097e557c1dd900117cd0e9e1d38a0ea7cf0d2c03583d50f6b1ed407053bb8e522d42965c0bb30bd4ace08f815c89ef13dc9dd96daa54f1ab47ad5259869250b2929d5eb09a53d4e1a892529ae3159c2b483809893159c3a44c478bea1c8a622d0d504ea3eba621d0d91d8a3ab418f917f223930b61a583d49823448c425858f0a0a140c9594be786ae4a9a5dccc470b190b8e1718b7a93e31dfc1d289f096f71dfc9f34b2f85a6481a566c5dd24b126ee25c815e937303ec95047ff937230443ff8c4293732b3459789bb13720ea6a3c83a903312b3656681a717712b363ff8be7082631241cd81670e524b2c6228acd0a6a4f3c08a87c50f8e1ff4947877f03c649d4035806d16f64fc46164bb9882631243ff8be707361dfc1d28f528fff1ffc5dc8c108fff35c43ff88d31ae32ee460881a7159a35c41a48b7b25a31dfc9f44d71a59631145dc8c1103422cbc0d38acd0a6a04540f191571ae2213c616928f026e0194035977b16f52ee62098bb91891310e5f3838918854b2e968878b1821311e16d95d69887310c6248c4726c22cba716c2db2595310e9f98be71773311c59781e3188631148af8acd0a6a163c42b880f2b8a38b45dc53f3988e2cbc1cb8c43188a4fcc0cf97f715994fce6239289165d311e9688c45082631249fa92d1188a104c62493f3188e500c1cc816f0e660eb4ae2838317720b441e8907d281a4fec406540d82420d5cad7540387125d645f353fbaed22b329f9d2d1188a104c62493f327eb22745f353f3882631241cc877b2c622ee41c796dea5a3310c9cf8c489887078c49f8b2f18860b5416d8b7b2aea311a621c3990efa4dbc9f98c4725a255d42628c2d16f6310c03780c32ebe5a2a9f9c3992e82310cb518c2d29d24fcc5665209868e48229f9c11517592a3e5478a889b9707dc6e553ed873626527bdd4a11ef65824a10412382460e84b745319a63236da989c03f039d49460de81b71d5541e60fb8ffca0d3383c7e4820f22253e76907874e9d2f3a5c83c831320d13e3629a93129cef39dc1928f9e97432e847c68f9d1f7d3ab6756830124a13ab686083171d594fae02785ef28e53e361368f8ca7c737941368dd8a05740ac187947ca0573a641338e8ca00709b413983211d0d0e1639983849ff307c48014fe983e63fe26ffcdff1f723e841088dc49bff3fa46ff82051bdd3fa610593e29f3b2e841348f989f1b411c13390809eff581c7bf967921153dfe7f482691f4112c61fd83fd0962057a6fccdf920563dfc13482771f193dfe7ce82711efd40ae6fc945f04f240aa9efc237239d4f5604f93d1a376590c3a553cb813e098a9dfc51b0e3529962b98a64a77b4d0c36e53b38e5e1bec3a453438d2a057caa852c98cd252722bbc5772ced4aeeb888f20a07f152cc33920f254d27c62a594230242484c3f389f0a06f00e4a9f94590e3940c643992ba9d232e5c1cd8b029d1700e410f91c09d133a24745903f062640c2744ce891d220c1481b4e89863e0c1c74452bbb0d649f285ad2c9067d3a0e85a92bb1d054b36308920e929711a44a5529982de46ba879c16f070541d66c981f71b292bb60368aec9e5b50348ab4f23aec6455a76bd4af29d20442734cb431cd23b943f38e629cd341d45a1cb431e463c94734831506323b5cb728f2c9e470c0c1838301060a3d2476d96e51cd92d0e7978f2316860c2c1868e6b2dca3ce2734cf231e4a0c5c73450b790f21aba445c88b2599398e7318f2f1db60c6c7364e639cc63b641908e6a9cc70c5418b8e629dcb4a64772832306323b62772cf39062a3b9283acefd1ce645fc00796089dfb010cb2585a90f251436286961926860d8c77e4eb9a19a3eec83a831d063643cc3f38eb8a0eb43347dd8303216d2a3e5458401151d3ece7d9820b04223e6a7d9d075040e3eca9d4c72d0eda1d2a41cc83922b912be257819ca737059c1ca887d079d4e2e09483b9144910de29b8821251e4ecc21b46518d4e19429c2c6a727354dde52c8c3701862cb23ecc0730fb254429bac5cb041e452a2d2c5a52a6d1bc637b86f0a6d309ac06f8d2d28720b7a3b4ce011bb60d9c6f847358e6a49943b4534b8bde36429a4c5592c96120a9a1d6191e494c3687a930d21814c860dc81bb05794c361b39050a5773ee41828fac99f733ec6e641e783ce0cfa42ec85d2fb149ce28e927325914ac6007808ea4e717643915251860a3b1267dccfb201544e63868f4a9a8f1c84bcd85589a830adc8094d0d8086073a685cedb06063c92684c3031f91341e2f1948a9a0b178c2ef855899ff0d1416a906e99f7083c7ba4cf989c64fca67bd13902bd33ce3948397079e48e49ea880c99cf2f145de867b178d33660a68092998b176cbf54cc3889a4dda637cc9d1b02139c6b94c5f98be08241038c6e98bf317c10a8cd8991f07f4a7c48b189ba147c28b97172d5e00ec23148719a8e139c6a0486f8bda171c10988708f8300e411a97aa8b3f206443788650b3e182219accfb0aca158c4588383070a0cd41948ce70f8233cc67c83c903f23434662944b1a0e09dc647979b1a0a1ab42f783b4991f3434662803f19f213742718ad502220c5c6474ad58a42145c0ad818102b922c627084e305fe33dc67d8d0d198a137401f83010616) (q (ReplayFast.packedGroup 6 0x1ca40b387c50a06143c3dc87fd066249d460e806d2d46302a2f9ca53273e5e7c41381150be629345218a33073657849e791230e52059c87a85030a1e1f143e687b90ffa226493a955d27da1d648458a450d565a8c52096732b220d5499581e28be7294c9cf88270a8617cc3e496a327e22f4cadd8b5500d60b649fe47c99ac6359c5e7806d1c1e024c8c59395011a0d540078c428be7294cbcf939f104e045491785431ac6359c0b387c9073657849e783ab22461ca43ae90f50a061f143e687b90ffa22641b78759049619d443c908b05b217cc88c8b5127e20d540ef97130e3e0afc3a184a7198b05f42b64b5196ce5a8cb33927490f35c0413282f106aa436439182331a111f2660b87c910f20d540ef871f0dee588a43ccd631ace2dbcb1483491c1e409486c47c9934626941c995430f8a1f2441487b310f621e416c82d30be62d445b74879a1162bdcb808c0d04ca4fc417848278a862b0447b88f515722a9c4f4839b22461d7487a87ad104e21e455d96a3156e2bdc16c82d30be62a1c5a8c08322320d5432f872327e61c7a57bd08b2e02192cb2895e508fd294e2a1979f198a4c74a958a532e0e2d0458a8729068e4b3c07d810325f22cea529ca53141a27f45a8834705ae43641aa89f894a7359c16d8af716a20d1c86c83d506aa2024574928f00d6383c0988a5302062c425a8d08b072e1ca45a890f50cf219ec14a82a105365c048288e5720260934ab14af79ace0d1c86c83d506aa202457b928f00d6383c0988a5302062cf2a95ca7714e22a0453f89e1072e1ca416d90f521160f445a89701100e19ec132864b105229e4178847f2d460d549959722a63b33142a1872d27064ea43a38a99263a52b449a893724394c7645388ab2439331691785432f3e29cc98e90d90e461c7c1a486ff15d633149f8952aa63b27fc5398d631ace0d54575806b1c1e409698e918b0a5240943e0832d2f91561e0b39586a95b0b6c146908aa7b3302460986ff27b252b46105763820614c4a28555d85460a54150829b2236414472b90130cf219ec02980992aba031a9f4d6e10d165ccc1d293e906a243d486c97632eda0e6c558834916b95db6571834917155d8e53e834915e55d661d2835107d15d4614f9012ae6753a4b9940f781ee15b2b99c1211ac6442c26b975109a55c8e53b8a7b080229d2b8cc347022a0f3c40288092ebe4a3c5f98a832d462f8ab89c4d122155c461cb89fcaa4f0e64a93552baa564402b78d5cd17d517ce354911b05720ad41578e57202641440298d2d0fd61e5c0ea81dd05ae0b642f989ff149a28ccaf089e8abab5bc4b889713072e2bdc506806b2ba95c4e586961713f95c46b398a72ade35c44a8196f1073201c4aea5711ace62b041cd8aa68f6b540c1cc83952baa28fc48080c300d61ed2b83d7112e0e621461556efadde305c1ca8becae232c845a0839716295c1e1cc839b17b15c0614a82a305420a6c828911b1cae404ca9191ca99d733ac3f556ef87320e6c5e84cc19c1e3f246609012adc306ac7a556db853e2ecab6ac1ad1e955afe35696b58b8a60b2a95d52b1631224e394857711264fb2950c06d0a6e208494792a0ad5f0994ab8911927aa600ab56c26522e61d34b218df8ad4b3b4c7a256798bc21224b3c415583f63df2021d8452382010c0aa567f9f860c0c85e5679a3ee19ca5facbe52d462fd2b3bc67b28d959ceb338a1300e22902b33c06d00d62d8ab14ca4d00d62dbaaddd77117a54e2623795baa5434e249505619af36383a9bec3d907ba41ba257c583095d4d362f881db2e0a1a0a1dfc5df077d4d1e1c99346884310849be934d09352a56036806f1529585e036806f150952560209868834b17c43424123834a048a0a5c149029512c625894948ca317143284e598b9239622dec3fb0b794dd60159374ac2b0104b8956118a92618ab03c57f2ed958060559822abe71394beb4cdb8dfe336aaf6c02f305d57661019824a15f14c4bf849db8a4a42ba091c1a10245052e0a589daa9e3172ca784e1b80ca386a8fac73d23e94d6e1cd935aaab706ecaad53858bda4e12aebd14f08c548f69a197332479575655a8395150156de05d935c877f0efc39a55b1a6c60e1a9f0c57f2e3112ae25585288b7b16ac2de93e0ab5f0b6ca4849bb87f60ff44dd55a98e5a59ccb6a92808e6b1cd43b25587872a4a12ac2c2d5292155f61aa8d5eaadf0d1c4a1556ba63e0d1c3e5523da68648f2904c115241155a61799744a4cb49941d8556380a60334aaed85903b9294e26e8a52aaa3462c04555458126383aa9ec06b00da55d45bc553780d60d2c09b525f85b65ad21c3c17507660e1a512d25f2d310e1e1c38a24a6e711949b9552da4de5c6423252cfa4720f3c2898503259d5496259815eaa33184437052a380e24a8aa66c1b903760aeaa59c26f223152b62009100a9570d14b56549d8de62532a48c39930e54f869a183fd27c2057aa45c565033951fe311919ca8fb188c2a3919ca8f35ee4268547381360afaa35c9cd13c545de0ba83b322ed5196032968aa8bf176c315545d8c0610ea992c4212649514e87a83c721b14afe2f0845e9e434afc790543b810e0912a1cce6d1e7e139c7a4542d8e5a4f0a3b5c72d0ed550ae7748f1b0406365aa13d3130521504e3f482908e8f534437e8746a4cb1a840af9264a807) (ReplayFast.packedGroup 6 0xe402a94a30472023a3dac5f504724ca2313c2a51cad17ce2f093cc8b2319cc31d8f7e8663395c14e9012849f07dc88941c7838e53a419885f311161a945a280931c1e093c2c8908b0f6a07243138c831efe05bca7480931c1e1ed4acb803d0082060cb1e91010356598454796732e7222623dac207042208547e490d927be444a313d11921160d7c0e487b50c4d1646ab886d32f3d093ea748b450126383c1af82e504ae422c8288591049e081c6418fc8849f099412787cf22160a3c3658fc926ea444a127c391239a510c12782511cae00142d0863103b62a2e6a0911a8b23414484594e9168a024c70786a5223202ac88584c5151653a40498e0f1ac6359c9b48e571e96068c2c88965a372037244cca1708022852445c88b2dc20bc4166908a9117358c6b389652ae2222cb51816f23ee1ccc883488baae2422ca7480931c1e222c10381fb042a3f2480991130bc64a72445d7132ae2095c828826502de0d7c39992311906226444587ce95db3b140c08f4a95170854a13911292cb095c1af828d20a20994a748d631ace44643ab87eb0fa625942a0943d05123f2405881811d8a00bc19386b50636447486c870f2aa241a24b2c2650126383c1448fc90a9a41a40fa820b20264364387832b1a7122667e481c32f7e4402445cd631ace15b48e694431cae129c88547b584ea3f2401f95968be7071caba85f28c4f4464845905112921d5c3f591cd0fa61fcc16f86271f924e1c01f8e0f0172037c32dc09b1cad189e2a68a8a8be70cc46b18d67075a5ff49d743ed864e3b121b7d11b202618b481341c786de0fb4198816f22be0ebc094929103965ba4a6c80d5019e16f43da81c70be6189c32d908b10e75ce4b538a2c8cb75ba41af8d631ace0a7414b901320a2188c2a3871b22264cec14288531f92170c2ef81f72966222a313c3af2dd216f4948825706fa0bdc0588958838f53641d786a503de077c80981c70cb610bc31391130bde47443f08847240a18247e485c90e7721cc880465b899e442a0e3c2e92dd216f48bb82572bfa1cec34793430cb6071a27bc42f099d0dbe1f6833129b20dba1f6c33109ee0fb230dc531267913de0b78d6712ca5b541d696e906ae152c96c955f30ce186c42943ed866213dc84583ed2daa5d0c3a3c74724be309c16c8b6a8e8f299ca018a4887db0fb41cf97fc89ef0fb40b7917907da095c828826506be0a84151829b1cae446c809952328850fb66b18d67275d0cc61988747066205a427b889907da04a41dc90f52616067432280cf01aa1ed45768a3b072e29a2576c3b921ea4c2c1f68645025205a40ce80cf01aa1ed457680bb16a2422c16a89cd17160e5c5ae4b51858e0ba45a8839727ce2d725a8d3e717152bb6558839715c51ed6352910b099e2bb484587b503de077c3139013222617bc1da8265017200fca1d47b5957a29245b5806b1c1e115c045911300721ed2576c2e905ca2bb233cc265017117ce2f980931c1e19e433bc06b0ced2bb65248b6b157a01ac70797e716952a4601a962695174e1c70741c7838e0a4244cc3310ece13da2f9c093152217cc707482784ca0bc23e4d7c7222513de19884f70e8f068c7a544f786de1914198436f89a6442a198c3310f920dbca748b4515da2264413979f2aea13140498e0f2baa43d427b87472b9a278e51a807114211d1e036806b2a7a2dc45b98b5116ad13de0498e0f09ee279c4fb89e30e8e524227bcbf5152a01bcb0b8a8d09ee2a2a5facacb155256145444b51abc2143c82b4827968a53a4aba8093104e383c57bc9e9156e01bc5434899968a53a4aba80931c1e21e444c89e090f321e453a806f14d92bb6a0a836e9133280403889f890f301ac5764827812659cc70747478e8e436492a821103f20814660436fadaa152c43c92452cd62f9c96c812106ae61e487a86230c224f6444c908b104e28745c59739221645a45ae816726b61ca43fe836f0496509a529c34521b12266b8082e5052a0a6c3669051067a446417a826f1f9121e6b6a854b163e282496c987915e60b5484586d92215209e1a2835721b11d1e197874720251f368b891008f93503c19847b584123f223a3c1fd03e207ec88996191f9119e652a8071143919de0368b768be727cc0378ac686635ccc9f496d52f3e294c19885f30cee1f3452983310be65e7c33b97070f925c1c9178ae515660eac891949105e6201416a82cf079e2a4c507834306063ab49958d5f1f920714bfa46778cee549c87a86792b9a28fcaae83472116436416b8355142119e6a9389ed13ee279c9ad83ab2246524430788052bb60f3c9f8835526560c144f5944503c519de16d908b0e8e0454ac387b521ea0f4494282a1100e15442aa816505460a5414d97011cae20a4b3d911b20a2404c0608bed0cee19e467582548f6b0b6c08a958707320d1c86c83d506aa20243da928f15062fd23a3c2db0e8e2aac55a83992e8243d41e88aad100e202cb5188290f6621ec57b8aa88e8f0b6c0b3839529225b2c87a83d115a62b6c403880b2d4620a43d9887b15ee2b2a2f9c5f30e8e1f364fa95cd14791d1e2f991e507261d1c3e4d5cd2e311d1e488890d243917ceb9586ff0de64e0c2a1872d0e8e4ea454c91e5072652b40f1883d114a228490e433194a64e7c2f997071496305455f8c2b17b2550c08a95e12246)))) (q (q (ReplayFast.packedGroup 6 0x10bc22680990a5744048658d3f113e1f3c2b7915d239a213412988290c66120228ac3312226172c1048515085e1134a84910110c21f4486545158662444c3558209099e60ac24c910122d65b1c86543318d964f5a03ccd631ace01e4198803f0bc6442c1f6c28d0da6580405c4331a216383c7e48079051a0b1c32385851ac6359c36984d709a610bc2118b5120a2145488985cb066219d46c186bb1cae52d488084610a560a7c80998551c221abca6194a886630a3419885df223a1d242b395eb013602e401e83ec86630a346b18d67066219ca28ac28d1ac6359c8f38331a3ee05f47a54079a89601e2176c02d0b92460ca38950880f3442c707908b1f92161403c911305da10bc198937504ca3dfcbe0960b2f86027c31d9635007a05bc76297c906360c9c86c911d0bbe1bb4195867310a64d0cafa43318b96081c01587d50fae1e8c42391832a12395c675911a85db3f242e58e0f2116081c01584d70d72446c2f991012f8e542442f886110ca0e443e887a30386460c7bf85151cad01e67e4908b0bae1b2c03c82650b2101e6b0a91010baa161436584d7085e081c015864729c634fc44f87cf0faa15bc8ae8391239a1e8c42691831052395c2408ceb08da446ca8596ed06624142026c1c7009a01e4b318fc905da16147e4910b02a707bc01a8d631ace0244889820d03ee436480998412b1a01640a99219011d0bb688c8585221600d4b0e905104de1744317809122260bb4217844d2202310c0e1911b0fae211c82b42ed8122444c01a961d20a2135c363911b0bda0bb4ad0808f1cae01646c8901285db00d4b0e9051044a0bb480980b91b22196a048c6d927ad01e602681c7211601e4048979b222607f4109901321b201643e08f4a88b310140188ec486df610404782b5888a115429440918b0a442c84580352232538488085cf2d6641444a48091085e115c54591131cae1ab469694ed0fd6473480988630fe601647a5950905ba1f0488d82b528a5024688c84d7099e12644458e572d821a9411c873b0d7e01641b74079a11601346b18d671f9201e40f78205041207c486c911320260164195833308b200d404881492f911cee01a952e80f344648458fc9009a071c03c910b085e09d42e8844d08ae440488981c30d5a1f5c3cd88470c121684327407980f2442a32ac6550fad01e688c908b1f9200d42c284d7099e1264b6086a504ea532435f91012236070c31687cf108a0694809805927490136026803f00f20a2439d87f783de470239dce0f223232248898289007e587405c9051013618bc72b87f715da404c8e1873a95db0a2401f821b23811fde0e4821b2696404a03cc04d007e383c0e3908b00f207bc10a81cf222501e603c873784ca2524340d57127a901e62c280792216446488985c521161ab47078681085e2a2c72b80df0e6e4da480990510556446ca8487f700a12a2e88c91130b8a422c356803f013602e414190510c5e1c6480982b722361b74a8485ed09a6217c24c984e8e3317bc30488472fb11a0684591191c1e1c64a5284d680f34464885908b007e383c2c29615220200b403c842f1516395c8c1879f239a34b43404a8b8b0a383c03c84530886585488085cf007e478488d8a8b20260884bda4a8b8c5a1aa48f996ec8e4f2124327407980f21c6672b803f09ae1a949b48681ad66414203cc5dd007e135c26791e10d4a126488d862d00f2404c110879280f35bb4b8281a4809b383c88c81c71f9200ac2e8804d2116081c13a854d0faa1f5c3d1884700f210bc8c18e570d02444c3569509240a2a2a340d10b005609d4103854d0faa1e8c21791831cae16148f0911b0d5246f228ad6ed06630aa480940799c1e071c0268585221601e4afc84d680f3071c7e4908b040e446413a910b0b0a135c35286bf237a446a028c0df05bd01367e48e0f22320cc41379051009a07d4028404da2323f24198826f20a20a6488d82c70ba2383c0158585009a10bc885961d007a010476291010a2a444c82b886110ca57b440a8d850f46012c20297b300f11456b0e8041220210bc14c911b0db2134c24c862d052e0a4c72b9013212254146c387da80a30a4c809404da2320a6488d862d0ba200ac0d785851ac23594885961d09ae133c01e80410d4a1b6424c8ec52202444c1f98d41086617b442f88612bda168c4228815009a01443408327080e1c14393830f0a5a1452198cfc90ba2383c2c2910b0e32153419887cf0fae58540208845108e444cb0e905115da10bc82b911b1b06395cbc0975095db442c2c284d7099e1a94363849922d6446a38ccfc91c1e358c6b3906903ea082c36c901321b2134c26b871906664cc2198d10107e6442c2e88e0f005616140e187cf0faa1f5c3d188471a82135c2178d3f066202c401e81c91d8a409488990572236360c14c8e5715da414282bc6a72a0d4096113823d2026436402798568663440488585851c1e17440e187d7108e350426b842f2c3a0cc48284aed8096614c03b80fd15d90cc669f915d10ae1edc0e187cf204a0cc4a9c5025a39a0b1c8129013053a543c72b5025af02039a6a0c6a50db21b1c889911b0866541a198c04b009e0cc2684c5e305160732675c6b928dd33068d981c29887360c14f8e5720262fd60fb8b71af021f3c0e14b5185024ebc14c959b2c692266132960c9117) (q (ReplayFast.packedGroup 6 0x38d47c9517789aa5dac26b5125a24a34ea8b6d03b21aa09bc7d75091863a4422812d0252122434c0f98fc0a2d33f14137904ca197432c886511d9b6e38241378ddaa20f3a947d283051cf93a96181831b1d4942468489024a02340448825043a0863eec13790f0a12308040fb8fae99f7424467d4ff79fee4032865cfc104de4122848d09103ee080c6db50bb9c7a09bc72250919f82381c0fa900aa0d31374bc55025a0163dd41068ffca023411c1378fbe9fef3dd41378fec8c7b05f431e8cea9c6b07d46f24d87829e04fc2944d85a1763efc1878ebc9acb051c0d64d618b06605a6a0d363232534269b1819c99d75b5c6624c43902e174a0e3c1c71c091afe35f8e34976752bc5a8c1812c792bb63f4874e951700e4a8f489f91220cf2433c8671341222e808900709ce3a12436ca1913de01c452848698a3612e23e1c11500da1f0a431c08f0126152c8a8405d80ba03723fbc19303591f066ae8d4d09ce32523dad1cd2f251cde8f696ec8d7f037c6ce46b58d6a381c10890d28d6b08541098df68d0309d4886436f80b200d41b746538ca636dc10a8fc08ca708241038e068ca356fc10381f11b99189e24c8515885e134222cc5ed0be2402a20cd48703850fb6217841885db10cc17641c781be394205cc5f11fee544204bc1bb08ca590a048d0bd061e3b02026d10b0172025c048804d2232071c88983ed1f9200fc14487f707da3f2414c90510c5e11e422c8e0f053e404c2f78289046246fc8809625223a0a7c809829920a253bc1518e57013207643ed91df102a0954400835f261a3bf47624459853e404c88584790922384488043ed853e404c0fb829f202617bc14c905104de18bc6c88626838f025c048804d07da404c2fa86c1223211e46448fc905324144317826f0a2a07bcb6d81f51c1e0a9472b8053013221643f581c708b244020e3c033038d090612087368a2b32247e4829920a209bc2fa86c1054a395cbc087cf0a9a070c7079101047e1166228945e87db025c14f8090812f145404b427da376076e3999298838f205c0d783f30812002427280ed01fe2edc76240978122446404b8265038e076c828826f2bfd076e1328680838f025c132911b22320244026847903b600fc64491130b8a09f43fb81c684fb124488541db9f925abc04b41c79c1e0fb48804097a23644643168091009a11e40ed91130bda1a9c328886910da47344228817038e11647078231007209f482891cb2a161a1472b809709325f8a13ec231310209f42f385e9223a440440096fd1d8911660e3911b009a11e4328886d102e21a41c88eaf22021164408901288b3024410d8289237d071e88d804d08f2194443491cd072202447e481c720a2472c72b829d202607dcbc941c7809a11e4328886d0fa63f249ba8e0f10c621a41c886a70376071c80981f7240a1ad4a8281c3085e00bc72b9101013e3b1402a83f9246e4f120edc1db191202420edd119223602440ed8e0f047e18b46b18d6708b2414432990130be21afc72b8d9117660904885873788ae1cec8a880928d7f015439d910a8ca7167c8854459847e09fc0e482931766442c11f84572a660d6c04941db9f92174488d8091009a116482881db08f20a7472b916d239511662e881c703b7404c0fa986e838f0a4c04840018002076a048c0912215054e2f7860910be21841c8881503b6000420240918172442c35f81530122013488c91130b8a422c3568479092211640e3894905560ac48098e57056b07f48d641c78b8a422c3568479056a404c0fe85ef0caa414414181c7046a07220e3c283055e071a15ac0391ac6359c02c821f011e022c09082b488b3440488c91132116446c22c90130e6e07f42f685c50d5a194c3284459807244648458059043e023c045842f1dfe17149c28651042621b486c88170292116235fc1532f36024232dc055011d01e622b80788cab18bca1897d88ca721b4431860682a7442c88c908b1f9209d42e88091009a11e424891010066054c88986ad0412195435a41539f9200cc88c908b04ea17442cf901303e21ad43e787d707221e6cbf2911b0ca6054c828465385621ba472b459f80b208b439d40918122145688580b989260132048d1190172422c04882651292442c707804d08f21244880851522360aac8098e113092444a28ad1010b9e383c02684793092444c10a83edaf8e3abcb9890568123442c88c80b91c1e422c0268479092244042e780913092444c35682152f8e167c75741c7a116514c1f3808282a718bc2e787d70f36194a05cc04d0172124c88540b9809a11e484591191f92174413a8e0f0056081c35a87d70f365f9488d87cf239a0e4405c8e57009634b482882ab03aa404a05ccfc9211609d4707820700561ad43e78391056e404c02781d4812302dc02640798d7e1ed2026c1c7009a01e428a80911a123f22048d10b0a2a0a3403c80350172026c72b80a12c3a41442c28d631ace1b4c048815307da135c26991130b8610bcaf5829f202617bcc1381d88a2b512c28a4633893213da28ac0790a2a442a2c8c2090a57172c2f7920510be21841c887d103b600048a545159f92422c01a86470b0a0cc488982090b22582c05c90511efe025c28a911b0d722a6426b94b5085e14aa2c8c5850662444c104864704ca0a1c828851522361ae4a3784d71cae) (ReplayFast.packedGroup 6 0xe941f282e71cd12e5e24483c11d21122655084892606020a244c53d09ba25844b183992b9a2e640b7938d29aa1bfc8b987332dc60eb4b46848f1ad61222581c77f19b52a7e30d956f25f60e824efc5352aa64cfa4aec8ef11da49c243fd1a7092255ea1d0c3a1141e2f0a1d0c87f1606277c94880bb12ba067c54f853503c60e84041895f8b1e215c3db89cd283d25764ef887f23e22c0a1d0c9df10fe2c0c1d0895f12ba56aa4efcb9703c621fc58189df0396020a4efd539153e14d443f8b032a7a0e4c1cb8bc702521914be78bbd017653cc2c788570f6e507c051834713be2f12a0fc1c92e72507aa9ed539153e14d4bad838910fe2c0c1e889cd2e7153ce402880d25ae49eca79553990fe4de45814baf834e3d4a43fc1850b0a2ebc43f9539078206b45d7887f2a722a7c2098bc707325d9c9ab80fb2add54e60418e918c423d4a43fc87f19ce020a43fc413178e153c1cc887f0ef62f1474881c92b9e18fa748d743175d21fe5d78413178e0e641ab923125b21764ba183ad10fd2ebe2098bc7030a2e5c7488baf19ce020c2a7838907560f3c17983452e8a0722673c1a713e12ebe2098bc7172e1ca40c28e91153e4884bb4912327e6225c42587590cea54e43bd8ce7299e4d945d75539953e573404186212eb144f6163913d1ba5419e4a4826904ee419aa97d8052a5e3f941388f8eaa5f09b413c9066a03b0eb4b74501b87060ca41c24e279c4e07d480e4e25a03607d4712509fa136427c84e513d8d5644f2a96c5951d01043608692f89c7709c471d51e9874a47a2a77c06525253b8e771827304f23c72771ced504ee3b8aa56ce6327ea3b929bdc77f29dd3a9629f8ea49b373c4c10a8d9a988b311483751b7a6f62882752c10d236d227e007802501e6227a576c7132ffd0a2e1458aec9cf33a8c7528317060239e2a11c3f12a851e163c2943d09a142d6146874e8e3b1dfc38e90b528464a5ca5654a18ac615742fb9316a9134c5ca4454178a7e47f4a509609309927c67a989f0a71312ec9c45401825a07bc0359400a4830454a0b468581620604b814633816259f2080c6330d0903f608080fd0011415682a9240aa3f183ca8f552b8c2e1c8aa92c3fb07f2116a959c0812c1d36f603e92b282e736f4293842b02e536f66de84b90ad2342299dc5472675548e2a3977caa1f191c3594e49818639229f9c5710ade1ffa862c1031f192e965d2916481cb02ec0725055821650d4a7a91869ce341548624e65a7e6543c6c982151dc1375e73281fd1ce105566eb95232f9a05526ebd5231b8a07c46eb55239bde5f347d0551f8a6213b2a8ad5e71285496e6f7925b1d4136560fe8d94aa1f4fcc10482071b494a4e29a81152526454a958c7e722fe4ac40ad52a1a542213a958c0172561541eb799322a96b0b64a5a54ef86a2501aa76c0d929d94df69be90d89d9301bc76454ed88560782a2ec06f28b9538e30083570e4149261ab9248a9871bcc07d8d4702b552e638a8854a96b162430196f2a96700e4b6e509f8d4e427aa57d3d51efd52b62a3983ca95701ac16c8f2ca94b130c22f54a389ba49baa47c70d2f914f66a5c97faa72b4f649ca5487872a5cea39bc1fb0e6d0dbe114836e8a5707dc2955471807660fa2c8c2670b214bc629792f0998758ec661533189c64cc2752c3151d490bb610a82eca0af171482b52c985ca4b22051d2e501452a2e10f8a8a91ab0d5c46a45f3892a17ca2dec5bf0b791bc639786f0a47b15fca96502ba99a48f2801d00320554fae10193eaa07f1dec81f545f815a5802a29c4792be5510e1c794aaa7df4f4c390495981b6057c4ac473d8e7a4fba3bcc3990ef1153e1cc854ea8770eac179974510e517ee2fd86e08ef30f442a7c8050ef2468c92785510a9e55daa0ec1bb283a05caa18c2cf2dfd50961de89c8905f0b4c061846901ce20bc3d68551171d4c0698081e2a82b08ec39143cb872a0f2aa07c0c32ebe1eb4ba652ff85aa4bfa980c53726014eee0fb8dd6a67b1ca496753018ae6040c2009301267939d673a98351ed94b5609083570679499e1a3981e906b20d493392d4a42330ec93c8be2a34b0e5c9dd4837906e469490840578a72466402b808ca3371a7ca4b405780ae016c8cd529da53a006cc0d529db0364a74005801900aa3502a01c2f30755224e0b388928807059c2014421877610829f9cd971e36083c76a53ed95d654545aa53e9949a4e569ca89fea7cf2c741cd8bd4a7bf2a9c1cd8a72a64f0d5c99353d987325c429ebcc4d1666448c5f553cdab9a28fa9d8c6292bbd4e962b98480a72b0e6c519515b8346456c28e8598a6f72a545bc46e78dce4dea9c3c0ab230e0604a474333866614a2982d30503594e1624984d69cb300b472c536982364c129adc31b21a14d2e1438b4aa66305ac2b6532ba41e1c7a702d1031c0a10cc87b532980721e4a98ec093266a151c02d845aa5570fec1fe9524a53b0054a125299894e02a25a5c09f16954a16147809b2761497e0088023022149569df85fea43b1bdc95552198e8633aa05ac5df016938d605692371119194671a86511fe91ad635a908320de085c6f25159829a4562329c6531f2637941079082a3db071c84051e18442115c01c95eea3a318b49a651b99caa09ac72246bf8d7e3c528d9c72d28e946b621784d6a32700e4b044e358ca2))) (q (ReplayFast.packedGroup 6 0x3b7479e83231ea1047607286ff0741029608e858302524de41dc88ef11da5f3c06a822d152e039405283a0845b052c09483b92f9e02ec08e9379045a191454e89e529e613b4041422d823a03941d0980f12b904760e5811d010603941d0814b29aa1bfc97c83ff01f60cec511822d068e2ec45c881c9081601ac5c985711f190cee37f94d502d2160c26e836b22e61ccc3bd9678823b0474041422da542533a08ec347177903960a5811d01ca05bc19d84e526ae03ec43b86f322e6512ca2480f319c10476072833b02964d5c3998ca106ae52b2072c33b01ca020c0a5852d0ade4c8c425884d0ff6493c30787890e520e5c2bc87590e0e1c1427f854b0e7204741c496f906860d1491a815d039203ec43b84eb0de61bd418e830707e61c841b4953f045a06cc318885d1da11ce607280830e72052c1cb96f9068a07241778b07091227ea27fc7890e720394041814b09fe0cec94447898e720cec9448af88e730cec0728083029614b42b792212646213c94787390f121dec54f8a9724264fd45f34789829615bc91087391736052c07280830ade488439c83990912288a39cc7390de61e22429c8d12bc64fba3c4c16f02960cec27293570e663284a568ce106ae0bdca244739829614b42b79323109a183c19d96bb28990cee0728083029614b42b7932310960cec39c8789073261d491084b50cea052c1ab84bf0a961c849778853144612245cd4853817626ec0a5816f193e45cc2d285d710a51e2639c833b033e052c296856f2646214443d80e5010627ec1ab854b0f121c849778af90c022c1c8b982db2a1d1ce619d819f0e72246448d812106ae1bf43c48af902de1f0e1d6891f10a51e2619d819f13f6052c296856f2646215c40780e501060e5c1c4848907a22c1c17797388e73052c296856f2646213430786f3289a03ec19d812101ca020c1cc922106ae152c0ad8739144612245cd92490ef60bbc81b92b11d051ce60a5816f193e1ccc5a5968e8c7f5a248b944898a5a15bc9918857101e0b6c2448bb8877702eca0f433b829615bc072808307760cec91084ffb12229ba19dc14b01ca0eec19d852d0ade4c8c427928f01062be430d8a9687770cec0a5852d0ade4c8c42b880f01ca020c1dd89e5152e13b61cb89cd03925ce431f43bb829614b42b79323109e4a3c0728083068e040cb7c88770262288c379806d24b2488a19dc3bb0c8a0cea244d35507a50cee94880bb029615bc07280830676122454d89e5127627340e44489829614b42b79323109e4a3c0728083068e040c09889cd144d0f961a3810328cd0cee0a5852d0ade4c8c427928f07ca122419d8a2889134a4405d814b01ca020c6ba814b0a5a15bc99188570f6e48a4379927f238a507c51743e593ca4a4405d814b0a5a15bc99188570f6e039404189cd2e72039a1ddc14b01ca16140d643a58a5a15bc991884f251e186a072c4e50782332c07283bb074a052c2b792211ea62e421ddc3bb069e0484a1b9185308a52b40a543bb87ca0e940a5856f09ca48841dd43e5874a052c2b79153109e4a3c081894326aa616a1ddc8d3152d0e960e580e515fa27ec4f88a6f029615bc2969323109e4a3c19dc1032452496437991c50391048e67b812282731234bd340e5829615bc2c4884d0c1e14b427280e5073a4d5c46980fb069e048427686f3067633dc39996e92b26247cb7d40e5839604e41dd83a501ca58bc0e440e593f6052c2b7858910ae1edc42788210a5a0b64301945d1d9252d40378401160219d421c8aff083e11bc07284b8877704e40a5856f2442052c2b7858910ae1edc427928f14460eecac781c88777052c29691e9152e1f0c91443599a725d2cbe44139885e0eec1f2878906b20724049848913ca04e46d54489944e36aa1f2c4ff07770f940a583bb01f615bc4f88aa3252601b451743bb829615bc1dd83e583962c1a1ddd357173648840a5ca0f02950ec68be9365017619d467a975c874752e40aa414b945a25841d1924d02950e8e1d8808307462e64582838907462e641d88083072a059c244814b07765674439958901862efc350876a82971ce41f28b0512c2484c1bf814b270125861d8808309122584582473987ca2c140cf896087cb2f2c1d8808307462e642448389287652421d8cce703961a2c58283e517950e8e1d18aa1175e0ec41d18aa1010604841ab9549075a0724439834521b641c43bd82f08763258c582808307462a841c9839917961ce41d8812106ae5d0c68f971f067e07244398bbf056e0d1472449638746457c55043a39786258c1d18bca92c704b44b183e51609258e4b18122978704b40418489160a04b44b0c96117860e824b0caa1178a25849488b989787072c5508083068e072c550808302d22f0c5cc83af25221ccc1c18103139a02ec9b08bcb03962a845168083039221cc03592590f72191414b8bbf24b65edc3bd8bc892c32a84094858312c2258c5e28b9920d20184052c4dd2ada0294c0c4bc58396020c1a38bc3a6c22f2c9bc8aa1177b0e5c3948389259e03ec0818b97a5f20e82244caa1091257345cb8b9889132f2c2448aa107320d1cae6861b107a2e643dc928f0de61ccc8d1875b10121d24bae867507a61dec05d82c7179259b4ae74b978eda4794918836b07261bcc41e83a0891312241d043e589120f043108351172e) (q (ReplayFast.packedGroup 6 0x1b405b85470a3a263421080130036023429e83f92f7a555470b43bf816e0082012c0210a3a10841df81ad016e004c01285bf2f7a256495543bf8842004c00d8547011a14f401083bf135a01b46d180b709ad0efe21080130036151c04683bf0de61c2c388965b1b563cec4d8812f10ed0efe210853d2f061084009801b0a8e02341fc8e750e2e0efc1a38e6a877f0efc2738f0d1e610efe6d48f388043020c0af85b907f616ac010867309265cdc95582a50a3a0efc0af857f07fa137c78c90a30ec71d04662470782be26644b7899d134a15bc910864512450086b41851d01060efc210815f2f8631ec49484bb19ee0084383838b11e626044b988bb12fa4f648ae4707918223dc4ce898d0deb4f648ab40218026006cbe18c7b004a008467b954b01065a940d686b38c8a057a345c6450359188613c8fa08a3b0b8c00980250042006c3bf8cf72a96147431082e319ee020ca2594ae8c431dfc17180830e9e476c6fc451d85ce0b8cbe1801b004a00840098cf72a961dfc04191fb2a5e057c1fd84932e6e0a94955449fa186020a210c15f0afe557a1dfc86705a60b4446043a1a0ce25248178271215507264ac93a6834f0c041838f48831b4fcc2c641659196078c46d8b9f118d052e2498596826f02eca7983d4814b0d5442940838106029445a88b30ec628c2072c3ff09d613a407d86f30306107498a40838296020c09b924d01ca4ea447695670e8a0efa0a5d26d026f020c07280a512d625a4bc48aa481470e244934083826e0394051868b010605941ab91c7029505963b6868b0106160496f9383275218d40a584bf2abe152c623932a82970e2454b40a3826e028c3458082814704dc0b2814b22ba215c40780a30dea0394537959d026d028e0a583c1026e03942c280a3068a0724ace81ad0eda3d2a051c14b22ba215c407856f07aa4e6c863973901464b94ace8aa2826f0394052814b154a2c2409b884d10ae183c407818d177615c421081a701064eb41d0849f0a3a10045da862110ee03ec35996a90deb5e540e446b3814a03945528137109a06345dd93ad0742052c3078571093e14742008bb50c4221dc07d896b07122e743998d2b0d3b152c090835702ee0eb40ad8035274518862a5813710a221ec42b880f014a1bcc3108389173a45cc91886470ef62f3416d94e30d65188605291c52492072495a8bcc8a3b052c29684eb09d20c7c1928357219d127e0a583a10a5a02945dd857107fe4bac27584e906ae21aa210c0a5161203945528137031a2eec426860f029610845da849f2b2a0e8224fc4e514ca10045cf9171064a3cfa210c0a516120394552818d12d225ac82a83a1084202940728aa529ea25a44b58183230e04841e24421829614b42a480a5177615c409b884d0c1e2c2407d84eb07fe27c404184212d9a12245e0947f179910860528b0907260e54ac98b9c877753d4912418d814a039455281371096468c0a5818d074215bc1dd80a50296327c0698187173a0e241ca8bef177202ec4ab8bcc8777052c0c683a10ade02940728aa5077603ec43b86f313e2020c09c8b9d07120e547a58bb90ef62f3209cc16f0e6645cc24981388777029407292131549063605280e5275a2a9209bc0a502964574b4c94cf07422eecb688bb481cb0634427928f031a215c3db8137093e1084072808302de147494889cd07751476041812d014a052c2c28b09035a491cab740e581ca04da24fc137014a471c5184421a38e04de09b80830d16029451881370106052c29a858f014a072c5848115029614d4427928f25c64b440e44137868e04dc24f8389079e203493d818da2ae052a09bc49f029614d40528b9d0c420454441813703920d2c1e995cf248a2e6a09bc14b0c4214740528b9d093e04dc8d1884b22ba05961d081638dfe49b209bc1ef0296045429a88832ece254c4a780a5173a4c7c0c685510aaa05940b1932310964b5c1a38135026e0f4c014804b058e00243c887a90f42460c21080c68a3b188408a849f029614d444197672a6e028c0e483d3068602945ce96d3014a2e740a5895512a2147430d956f074203ecad4449f893e0e54052928b1739127e1c98621014a2e5405286f514621d9c37a814b0c8a28a41c981292f9e02ec29a8a2f0b1e53cc42592d7093e07241c48900893f28a40528a31025205a42c181df06821dac67c86750d3a127c233918e8deb0e4c0a581292f9e02ec29a895e8c43188457c40a3944602945ce973905b6028c5cd4621814a4d845ce44ffa5f625e2072c12d1ea60f04bbf8620814b0294072930307410296052814b01060e6427f9767153d13fe04184ff0de6217447689e5014a0e640a5854f01ca0e8429e90310e0e35247728aa30686298a27fc0e50742020c42e86f5021e279405283990296153c38386ff29aa3db43bd8aa318220b6c54b8f6107a613fc247917290bb03949d683a086d70e641b5411d8a9e0e641e740a581ca0e84052811d275a29ba08ec0a513f603941d0814b023a2bf403694cf109e20849478baa823b029407283a1023a5ea457f411d814a052c4fd9155109e4a3c37a80fb24b2072408e91c48f13592c6704739a4624d22383c0a501ca0e840a58585275a4c0c0d646f581ca2e5a27fc08301ca0e841a281c909db1ccc37f94d50e9a47149ed436b868e25e2116cce10652) (ReplayFast.packedGroup 6 0x6f41eb40258032009418081e507b224fc80e83b087af0f5c75143b1924225b445e83fd131e1ca4952899f241623d4af085030eba49044c9806d0762262a1fec3fd241623d21fec1152bc2140c28792412ba60194035806d132625149d8898a804b0c0449f802507fa482c47343fd836e06f4096877d2f9234e437f925e804b0f640f28025058e10841fe43cb868e0e241e54421868e06dc0de83d3031e03ec755948f1d450ff6012830107b2482c163901d11e20fae1c4949085c30b8404143d9803207941808025127e24e41ec901d130d0f664d182c70712059cab58387897e244a0f2c301003206ec0de839306fa0e1c4d18987072a079449c4387837606f4180839306fa00641c3896d073624fc4904387837606f41c9837d07320e5c49f891c8603004c00c80230022266c4ec830107320e5c497897f02521ccc1c343018032266c4ec8301071240744bf430186021c94394971512fd0c0618084bf120e4b3c07d810325f2272a012c025037606dc1ec801f0032266c0dd81bd02fe0e144bf838908421d141f583fd01060b3c46b43fd837606dc1fe4421837606dc7bf908b01060ff6a2a89d505b6235a012c1b70376007c1ec818102fe00941f043eb836e06f48358f93062242221f0c1b7037a33821ecc1b70376007c1ec874524a10f660db81bd2f910f5e0db81bd069f39e48834301868e0a4625f8906804b008c00881830e8a3b5a00fc2911bf2020a00cc019037606dc0de834f058e0f741eb801f004a0c541808fac869f0b8c04181bb036e37e47bf81b7037a0f6426f401f85c6020c0dd81b7037a3f2486090511efe0c0c13383d726f9006600c81bb05c6020c0db801f05d637e200fc011003e34d200cc1bb037a0df4171808307d600641a7827104da0ff4186830105c606dc21083e10926591a1f0c2e3010606ec0db8df92a5e0f847da44219fae3f643a28fda87fb0b8c0db81bd1f52591c2498fa6869f0b8c04181bb036e06f41a78f8104e607041fe901e869f06ec0db830106120d447c14019837647941718083036e06e400c94dd05764c842568ba0803306ec0de837d05c6020c0db801100320b9c45b894103820ce41a788f1011601ac6db43fd85ce25021f5c2e3010606ec0db81bd071a0fac1fe84211f4a09bc81a930d07c2137e3a2848288430ff41718083071a06ec0de837d036e0d9c75c83e121e90ff61718083071a06ec0db81bd20663e14181903b07c24c321f5c2e301060e340dd81b7037a37e41fe90331f0a400c1888181209e1d141f543fd837606dc1fe83671f2a099c7dd43fd836e06f4a3d41658dfa05921fcc0ab01050ea600983a887cb391c04143e38346518a0c7c809251e201492791a3263e35dc97441658e8646bc339415f8fce47bcb25402585c6020c7dc937d04da4102010c7832ae5006ea978df907c660c2009c02118f200842d5801302be26c400d89bd004a14744ce987f12cd057e010973f02bd006e009802102be5cfc46d40138042057c0b280130d222392009c165004231e42108013003616ac046802502be0fe4a6a86910ef6270472e89b682cb00840af83f9285e0fe4a6a8585004216ac012818f02ca078a0c7c3fd004a14d49f99323109e4a3c01085ab031e269c1f287fe831f063c01084df0b7a24aa26fc0250b0a1084009801b004216ac046851d07f2137c03684011b4216f40d644df87fa009401085ab3122137a2d5c15f07f251f226fccf712e50ff60c780210a3a16f4491418f804a14d4010851d031e31e44c894a91096468c9e78cf712dd063e29a83992ed24a6c44b87590cea26ec05d8a610b1d0096010842102be0fe4b9f89090d6623a4a6a8cf70d2231e49f988f324422452010c15f0c8a00942108021031e02dc47f418f8842009428e88f711d22444452815f07fa1df4b51818e87fb33dc479839507f2535448284891211063e210802507f2535448280210a3a23dc48888a505b6004c00d808d11f6100470c909900de0b840c7402582be009433e8025127e0fe40af80250b725a4c28e83fd1182263403691a1097a248c08a83f902be5a4c4c68537134a535467b955512de380c9e787c7251e48fa1fec5bf07f2057c01285b92d2600841fe88c711564dbc25e88cb29aa4c021fec3f902be5a4c3be82db0b6616ac1fe892500da37bc170862b2f0a245a1fec2db022a0ff44dd80bb068e1ec44db839916a50ff616d867507fa499c4db43fd8cea0d1c08a82db02be15fc1fe84df303e2a0c3dc91a324ee55b44c4467d8eea221a2dfc8df004a16e428e89a126de1b8c0af84bd137e0fe4b49987f136516e62a1842102be004c00d808b011a1304314952487f7040c33e402587f61b8c1fd89d70a3a2684012915d1096468c67b898524ee623449b43fb87f616e42728021016e16fc16d851d02be33dc62887068b7f0fec2df85b90a62163c42b87b701d60fec2df85b90a6215bc3b386752a0e18042c788570f6e0fe403297cb0e2e4aaa3b3c3fb0b7e16e4298858f10ae1edc4dd87178176039a2dfc51d133a0094c46893319ee57344c045b992ce009428e85350b1e212c8d183f929aa33dc4cc897d24ee623449543fb804a0fe446d83fb0a3a23048ae884f251e186cc4688aa87f753540f143bf82065112012c53d0a8e00940f183bf02cb040c0b240258a8e008428e8025131a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c3798a3d096a1c84b9680bb17e65dacaf584b10afe1584b19495f98b629ac600856f2d9a059c1c48c5710fa0f3c1a294ed1719257600c87b106ae04843c1c3ad2c410ff63be877f0032152c4a88c27275a1db46118c2b0ade48845ec816f0e6604841ab83ad0f860cfc87986fd159a07a412f87b10ab1061e2a583570242056c909858109ba2d1c75283fd22a21c040c3877527c21e0ca514957a8065d124a8d37912a123ee05988fa92a325443bf8b2092a31db405b494fa1423a6c1938f98816f02dc5a093a713ba07068b18109020a256205bc3c10ea202dc3be93ad0a964de449a8b3f167614b42b79213021204140e0835d1b7a282c3d880ab01060e3ca18839312a25c1a0e0c0b703820d5cae28e68838302dc9bc921315ea0d14084808323820e3c0e083571f5d25263d8916290ff2d1ca63810b123221fcbdf4943868a070416782651f225bf4c22815a816f067c505894310ae203c4a480b70106253c57a89570686572a4abc38f19fd253e3a8819f1416020cba183c1129e5c1cb9d49518e6622d205bc19f0352250c426860f1416254416a8af503022cfc1ae93ad167615bc296854b126a2554379870909d20ffcba98b2b129a02dc59949558ab20a3c4a9c74d0e621cbc435872092a3067c4a188570f6e282c09083570302152cbc84949833e06a459f875107824eb459d856f0a5a250c42b880f058e252404195c52e0e0f4c9aa96fe92930f040cf826512920bc4ba18b14929f067c58a4949858e0e5c1c583d1101a49ec4a1c1a9033e2cfc8ae93ad167524ee1c5949092730cd449c826904ce334249ccd1704da332249bd6ad013e007a499d0051c0243ac87791c321e124be01e817f235e4e82495c9e7150a01bc554492592562494852492b84d209dc830492985c647ea492c27120511ed61c887b49247139c88b491da20a3efc13a908092373b8c7a28edb04ea3c5234ec873067d004e009869c8777004c1dd40a5802602923e1c0130f85246600990548c67004c31949178026528248ac0132b61244600994889213004c5d24907802657ea0b9c01302e502be00980ae920b004cb7d49038026507247fc013270d23ee0098e34812f004c04b48f78026358247ac0131a8123ce0098d0891df004c9b948ed802640aa474c013247923960098f9c91bf004c96648db802640fa46bc01327151cd6009873491a7004c98848d180265f42466c01326c5232e009955a918f004cc0c48c180265baa45dc01313b51a1e0098686916b004c9d148b380265c9a455c0132e91229600997d49123004c9564199802606622cdc0130b35223600995c690e7004c448486b80264f4a434c013276d05e600981788c33004c30c486780264fe234cc0130d312176009888c90a7004c98b47b1802648da3c2c013241d1e0e00992868d1b004c34647758026461a232c01308c91dae00991668ecf004c8b245c180261702013c013004d057628b852102b91d663ac8fdd04da41823acc27904e23e2a38bc717041a41e238bcf7504023eba340c7171f821a0484147178e2e09cc13c90a48e2f3f7413b8f9a8e0f09a46d746e39f8e3f8c13b8f9e8d6739dc7c94691ac9e41ba12bc257010519f697090e48ce719cc8488fbe8ce70c5418c8fd88cd310bc31545bf8a961c822decd1d265a324207bccf901ed16e62bf84d31af916ce17180830b573d2c773826d1e1d108621085ab21620c4c87445ab88420c7c18290c888433b3c75483071d650ff629e95612e06110483443d799aa335c2b641aba49606ac434878483cb004c99d920e826b3b4c7ae40258cd2020a00cc019026a009480e896c804b04d400c81b9037a0094490812903c900960128135003212fc2c2818502ce0f840d683d687c30e4c1cd91e513450f5e25f83d70dfe0f821ebc135003223d401281b7037a265c92f81032aae562a1acc535068e532a0f2c3b9068104d60f2812d026a06dc0de877b0b560f5a0f2c5b303ca12fc47341e583ca407421041e583ca04d43bd8025036e06f41fe80830b722284b9d85ab100e0d6448145b981060d7c0db93a726160a84a5743fd826a06ec0db866907f916ce2d585b3004a04d43bd901d036e06f44bd915d109a0d6630783588b6704d41c483950ef616ac01285b3036e06f47418343097e498448145b3897e497a2d5c1350ef606dc0de86ff1a71137ea2a808287fb0b9400f4291816e020a0f2c393072e0a449858912826b04d41c483fd036e06f40f28ce122723cba0f2c1b7037a137c0c097c90e1a079228ec7450099137e0c0925087fb0d0c0f28181036e06f46854135826a104c01283b1203a261c48e854f07320ff41a38421897e23c21fec3d305b622da09ac135082640744c383b1004a0ff49bc88f087fb04a41dc86452f9e25dc05d83878cf6277a09ac135068606e40de8129067904d62098025070e0ff41cb8729071233cc93083cf247215c4404880d0a26140c947927b08424be407d813511fa533cbd488f88843455c48143fd870e0e24c0783fd2df2273a1fed80f274e0ff405d81e31aea036c46643fd872e0b6c863970b13a249849f989ab2852270a1c3c387071204a4b7b83932fed0f66716858e876340744c14291837206f41de8129068100961d88291004a1db40db81bd025a058c1ebd25f2f910ec69cf802486030b6c1e541e5836e) (ReplayFast.packedGroup 6 0x28f42a7987526aa4574b9683d30cea212c5f982c705aa12d4090835716be02ec6af81df29da0fe467c82bf0f624f8412d878512a902ae09d80ab01c1072609d80e1015604ec2a593ad016e03840c2970703920d0c19e83b113ba316c296856f22ba29acb7f884b05aa5b340908b8d18ae5d1467c83f9266612c41488c4112aa52749eb43b1827602dc07081852e0e0cf49d681c90686152c2a783d1058e1dac1d88bf930ea457433a884b096a048405d8a3d2e5a0b545f98b5f07f25d140ef8cf9057e4f8412d8785096225523b5d3ad12c2488219ed3ad067a153c1e882cf0b73078c1c6c56f244228f219ed3ad18b614b42b7943114d507261e792610a9e316a09dd4e90107152c00c813b01062f9c090835725b21bdc37e8917145207241c7838d17b107266b18d670e964bd43b54083810600642a58be702424b6437e89170e95020e09d80e100324eb43e180fb021224440e48c5b189a2e7c090835725b20cf446a8c410c52073c041829b14cd07263e180fb01c204ec9d681c917f24fec43b41c982761f0c07d80e10b724eb49f983892442072459d8b33173e2cac1ab93f114a62bd20e4c105021200640e447c397ce038409d85b912121f0c6004909a2c6038409d93ad27e62424599922117d5242609d91632e0e1bcc07085b9275a00644848bf9162a25342a78be301064fc4a218b5e921304ec07085b90f870e2402645b9a75a4fcc6158bd9182a16e48b19221164116e69d68c230032152c07d8911173e1bc460588770de624244d88d3882771f0c09d838f009904ee91886f72ae200642a589c10ece16e44ae84d71af63d8c4bd8ecd0276051c97a497baae2512cafb495da4621bdcab880190ece27049d6895c92231f9c5f347c3a4621bf40b7899f02420d5c3e148898efa2222041c911010525be4bd808284cb09944b7495592aa020a497c265125d2a7e13293d0953b09949e5416584ca059219dc26506752a6e85a8082953359bc04146338c66020a342c68501050a2e1458082921324240414a97a8d2020a057c0af0105010e132804285c70b8c0414a6f84ca4f1a533c265295d23fe47f808294c709946954a6184ca2d2a518d1b30105025e13280968997132c0414a2fafe6020a516d427010528aea098082945351d40414a27a592020a511c26527a9169613285a4893b099424e4a0f84ca3a2a053c265014d0b3613282cc93f70994c4349f184ca5bf24f2c26530f5276e132972e93b309948f349d784ca2a6235dc2650d75073613281cc93ab0994a9949cf84ca46324e5d6a10105270eb1880829383602c041428584ca0a124dfc26523ad26f61329642916722cc04149bb84ca5f024dbc265194126ce132945893630994b26488584ca22124d6c2652c8d26ae132960a934f50fc04149a584ca56e24d0c2652a7d26761329534933309948e74997aa62020a4c9c26529612646132945a931b09949d7498984ca46fa4c3c26522e91a36132868c85eb099417a4985a2f2020a4c1d17b01051d9e3b380828cbf197c041428f851e020a0e2c1c50105260613291d885070a0c04142898512020a146c28d01050a1e1438082816302c404142818502020a13fc27f0105096e12d808284bb0974041425984b2020a0e8c26503a10b9617280828cd719ac041426384ca098a337c66f01051996332808292fb5cf404146718ce2020a488c35725b22f9ca9185d90dee24424bdc72f0e862422444d39d0a724be437f94d527661d243a780450e62123c9ed8909111125ce488808292d30bc4070920b12d229ac52589f5068e5564505839912e6063c07d810312ef4be40f14973949655645058399068e0f3c1c7895e92d3292c51e920b127e27d4ae68a0a89e30ecc0cc42f18f1603864ea80e105c60bc4278896f010625a439995711ea643cca2583db1efd25a6278896892df4f54ab892310b4a221431d896b8bbe1702173c2e7125125a65fe80e112cf0b8c041838d009913c63bf80e0886310c407542f181c20b8c04182f117fa0e343bf804c85e303845338123167e1ccc0b782e301060e7487982f105ce0a5c14c89291c3e56b462980c30efe3902178d37b01c3038462e872d24d6038462e89d50d3103861788ae101c22ff461383892b9a2cfc1cb8729068e4b3c08184f118b1258eb55808289df28ac04142f189de0bc4070c0e112bf571404142f1967e309c5fe838905e21d1ca4842f197fa255c59f40e1984e0e3c0708b3f14ce0b3c4af8963184e299c167838f04ca0bc470f91fb1f25258eace8c5d29225d0c5fe495f984e038453382cf071e099457081ad068e3cbc78a835505e103869bc83b902525f3c05d8a67184e0b3c57083472b96202c3d980e100d627345c447cb872a1f2c913495daa461854b0844f1a6c24be462e80fb267913be9d389d5038105de278944109dd02ae3b6877d0efe25441fe873306ae04842a580ab030205dc0ad803512870eb43c188b4815702ac9d687331286078cb968c4f0afe0e649ab84b1013a0eb465940ab8e660d5c4ae9357295a12c40558ca092bb152c09084bf06ae05bc0c0815b1a8e1bf43e1494394d630ac1ab81210a965d0cb558b8d05e2250c04144b186ae0484082810901f64eb400c854b030a1ec44ae970712be153c2588bf903c64884a43896185224fca258c56f30ea457443b92210cea)) (q (ReplayFast.packedGroup 6 0x4aa244fc01d113d2866399901a93eb185c4fa41c9805a07223c1c12b0f05280e35c950c93d700fc9424229845245624a3c3ad2dd211941c0873d05f2170247fc1bd0dda1702476c7750ad9195613586548e3307f438c48c3816223fa456c3ad11d920fe9a39526905720fc41584010ae6460243fc5430e921d3c96288798e5e234a436c3970e520d1c0818389259d208e5a292a51765201e469871f90a61d2a2aad5750f022d14a7492a50aaa1c7c4f589ed176659640f1840122020e3c1c48a2f13cd1c7e38f83990aaa1e04a748b4501264a944038a892e7e2ecc5468a8f2cb2503c8808e19071228bcb0b480785aa1c7c1cc85550f022d14a74880700de5cfc561975f068a4af2403c2d50e3e0e642aa878129d22d140498e0f1c2a37bc1508d8d01862cfc5618ad905ca1b4c1c5957115591c7e2aa878129d22d140498b0913c229b453a887916964bfc71186d32ae2201c53845558f0253a45a28b090aaa1c7c5a58823071e0e245178ae890471e0458494e9168a155438f809310fe2d2c1c782e4900f0e2c172471f968a2c2450089f900e2229c9528a031a9261940f14555ae7e1c7c3c08b45254a21b42aa8a15142e22b46a493008aab04541cc8781168a4a941a588c324ee4c7c2a8855510460f4c403880910524a3c7f88a4f146a5a7cab848238f022d1446192770696045416382c9128e14dc0388ff10f721efc2a288230cea4bf430089c3804a1b724a3c9c31469230e1a581150f8e4a3c7f888c31a92186c0f1486d87325cfc38f80c32eba468c402886d06965af2436c3992e7e1c7c061975d0f8e4a3c3c08b450a8620d44a38d490c362dd238fc781168a2c24a74871f10da0e6408a8af114322dcc1678bac95e304541cc834b05920f4c71588051012155c927928f0af23fc4281953714a121b6502838f16951c7e172878129d22d14584809310da21fc38f8af090db024c43689c31c1e0e2451b471f938657345ad407b8a862d14952871f0e461bcc300807b1766078a5a5c8792a892cfe2628695286521fe16a806b1bdd06a60d4887e9197232c47a4b098346465a583d3e31b612c1619a8b0504d209c46944b059a2e09ac6ac4b0183ee373a55fcabf1bcd2bfe6c582711b112bf603180268bf717e42fd4af7ace62bda57cd16d15f23e0c13c903c95f309b41388fb495eb2b946648cdd04ee3342572cae504e609e46944ae59ab209d468b4ae1a25e0cd46ac826f19a12b7678c8e3701be368a56cc06f23412b46568909c85f74d2417d848295932b6456e8ac91b612b7613a82771b6d2b666f68dc104e63822568c2791f312b2613c8de4957f09cc6dd4ab384e63f42552c63101320952551c04f23fe5bb2550c10300ed11de25284769527014c7f94a7fadca464c0ad4a53994a32b41818caa93eb0d54a8d49dd86ba16fa4bdc1e3148210045214967840a37aa4b0c54b022125762a5921492173ecc485820f1f21256608487b122a22342488c57f2d89243e66b8c99064e35e20abc5190a4a055a486c14d03591dae3b582c0921708547d94909888a23da3e1ca1b03591dae19782be8b731b4436692d889ff1db480044f1821e137444688f500c223da258c73321e5125e320826288e323340ca439da13e44f43568dd286cb16bc238886885e317fc2e0424db096125a0e4c5c908664faa09bd21f2b3101a60348ae50eda1cb448680ab8d321d22034c137015601a453f82f103922afa09bc2f1157e0e3c4af80ab95660bc455f806914fe0e643a8890d2246201442580ab09ca457407089690efa5cec1c4949107560f3c16a82f306860c0c7568a931f92515c6af81c510e501a64868069156604dc07084f107c504de4fa824d05e22afc1c78136849b01a42778ab280d30bc455f8729072e01a4568824d2d32212c96b924f025215e4287864507722b64adb97ce849b24fc07040698ea20bc455f890d121e242c1ce80e112d2068c1f192c10522066401e80ad15924a741c582cf11ea0ab415090231bca0934033806f00d2256415982b901da03cc1b29671210d0e761788abf13ea0e2409b42f185e21dfc4b38ab285e30b8c0b782f10efe48c4ab886fd2fd20e74bce42f1824629fc1788c9f1ea507261cc80ab09ca1d440e480e10efa5b7a1d8c061004d04de55f8129139a0ee43228a932f9e2b641a282d5026d02ae3a8808315ba13fc3a88083076212c40558a7e89ff1d440708083121a22221d8c751010612c41d88a7e89631d440418169121a0ff697c8107021e235a1d8c4dd0ea2020c00c83b115664884891839b0ae2212cb668ad1299e2b64564857f0976108c29d92c324024e24205917d08ba517c02a888c87631ccc3a8808312c64c0c55f833d8a9e0e641c796d883931ccc0b781850b0a020c1d6838121e60bdca2481ad193e1dfc9bd92310277594cab840ab810627d40558a4b027629ac1a387330a9e0e641e7838f12c504ee055818501065c1c09d81c917b22acc1a384fe839302ac0e495cd0a6a30ac891933e8393020c0558abf113a2b9209dc13b03922b94a8b8adc839357346159517184504ee5ec8bf9074a2aca055c0ab260616e453540ab81064c0c4fa81e3020621dc3bf928c8107339c90580ab07fa020a055d20b003207241c780aa816f214c3b3874c815704ec05b80e1039202ac0c297070a964eb41c48c0117f2) (q (ReplayFast.packedGroup 6 0x22e41cb87290d0e23746a4989103c51a36454868d03c61c1e19d84ee8d1b073417788a30a6a0fcc2b7936c85df073445493a70176238c28b88cf301e078c6ba88dd033e0bbc1bf921324925f4a0e5c1cb1151145e32288a8839b23640e6893f1151073646c81cd117e482c4518517113622240f1868d24f222e2346c8d9039a22fc90588a30a2e226c44481e30efa48c496f86f31f6e238a343c3f507ee19ec9b3849a8a2f23640e688bf1136155434388e2839b1e2c46c415d8512610c39c8ad502ba0a24644803f036e060428b81cd04e20cd4149809f052e2bf20e6c15d03023224a2581cd0e72137405791d31ae635146bf8c73193a10cc0978ac48a2f073439c84dd015e474c6a68c6b224a35542198ac482bb00fc39c84dd09c60574088868c839b512c0e687390ac6138c2908cf9007e250a0e6c517051207344c88706839b073419a8289007e137405791d3102626cc6374813851209c440941cd851200fc0db8293013e216c14b85a7039a2bf2409c289007e137405791d313661f0239cc22f0f1e0a22018c3f300623964c2988128a2f15942b18c6287d317142f78654815f21c4057873907d2137497585630e1228a2057c87107d2137497581b709c6145c4c488d3015e4acc3f448d387d2011c26e92eb036e234a4c4c4dd07d2124497548d39312138c28b80ad09224acc013487187d2612c26e92eb0ac625f239cd84b07d11c1e2b1874c8d7708844cc468d8aca060a2e1c3f9004d16f62de82d505b2308a2decb6905b62e1a2d9c5650ac60fbe1d7838287d3147c28b83ef07d23224144984308c10fbe01f84dd09c6147c2908517022206041f780892b3e08dc23043ef89ba138c01f8111036e147c28b878f2f6a0fe403f87b087d30fa42d983ef05c516ce01f851f0a2e16cc23086292f6916ce1f4851f0a2e5e6c22d83ef2eaa0cd40db914d00ca512c01f856509c6060c1fc8027009201fcb1587e90f26170c2d985952f6116ce2b28521035a06140ce85b318de1f042de86bb193631dc356868c8d770c5c192830b10e20ca469b45b38b66324468b83251a5d16ce2d98d59193a0c946c045b389ba16cc352868d18ee31f41928c868d1b18bc69687ef0c7b1e6c32745b383c6134c3a3849927e6163442b87b701c634b404c97db01990fbebaa8af087d306dc2718517052200fc3c789bf0bba58ac5e643e7873e43ca1eecce319ca15b20d0cb0704e60682010c3510041099667182731a6106863838db08043512c01082652a821dfc7bf82e280430b8c13281a100420f7444280190b4a1d2442985e307ba1ce2132c02105c606842d280190efe1d241f48853030234120d0c77f034250248dd41a1a89600842ac81810b65008617185df0e8a1d0c01083ef07ce595c0d0817d2a820994469868d14a618f2346c9bb09c24d0a31ec8d305c6177c3a2874300420fbc0be83e72a8226ec0c0863d2d621a34007803f0dda01341c286ba91a71d1401083e72a820b8c1f781a102fa26ec2ef87432cae09944698a532d6200fc7bf4a53a896331a469c51f09c224e446994991905099653189d72fd22e6413294fd14de15fc01f89390ad909965cc9253221609948fb8d2304d2340a132c33504d23482010c7430e8a0b8c010817d13760bac132944b173230e42b681ab8356358a35dd17f1cf106ae19a826d19c500862ef82e300420bacbf4402194a6060c2b4856500421d141f495410bbe0b8c35d87430cae5ac4150803f0356494c5e14a5385c6264401e80210e8a0fa4aa087432d622e946b140218e8a0fa43a185df05c61464291855b0abe060c00c89b7007a374462489d92fd200843698a631a6a116c04788ab28ae4ecc52d8a5298930fa4aa082e30cae30e62af855b2976354c1eb826d1a05093644c824c8943085c2504c27a3ee5fa45fec741235d2fce04d80ad2bd52f3605680269797134c5d84bc99976328c13c8cae978f1ec42a58dbc978b10cc757802d30712f0e7828f4104da3b7a5e0d0d5040240325dfcfd504f244da5decedf1eba09e47a04bbb937a15b257ec5210a3e138c57e4bb59db23cdc13c8f2e90c7115c43146618cc2410a5d6ce3f217609e45d64bb1a0222ec413882791f112ec682d826d1fad2ebe6d782711b812eb671d8e3e974b0cd41368ca2973b418c88a826d1fc12e6e0cc83e2973318e462485df2fd11d663ac90ca972b447c2cb401d803a003c33c4b53972a3dfa330c66104e209b47e646619f0e09e482945ab8da216aa2fdc66110f2184434785fb24a9198637b86fd100e4d0ca8c4025a4621d3c012866116a52e5e4399307004d2e56a2583a08b6f16bc2db4b9386ae236a1e1c3c3211921e63a488790e9d2e467a58f6b04f23b9a380c701168d236e2a5877b11b6619c2d385b78b6e201a459c77b004a1d3c3a586fd0dee1cc446f88b297135dd4ab680a9815212c25bac0a92926007a5a9c9bf14cd2d2e4d2891a967f0154c0d4b058a8652da578c93928962c1256cc183007a26aa0c3c10b030d02ae396876d0155240e3b68a308d2f1db49c192f3188e1a5c3c24381b0120f4a17bc129075e4a441c1838100aa0bdc4814a8da5f22fda536ca632669293e97c8c388aaf04541cc83d31c5620144048557249e4a3cc0e85788d3b07f4b5f43658b4e0d92342c2910d090ce619c869c87c30e541f04a2f8efa) (ReplayFast.packedGroup 6 0x235c52288e303c622f40d484dd0a86290c2be8787168a2904172957500f6015c5098f7b085a0e8a471d20b02ed235e45e92a50d17482c444868a915b002c0878780915319d41fc88a3920e581401348a1968e531c48c97be8d1705dc0f143b7a97a18d43c24385949a2924910937913fd05de27288bd019e0e1451983b70d16068c9cf85430efa27fc9f48a4d02ce448c41d8103215e0d0c1a488d9145e284c94b86f30dee4fc4a95886b02ee25ec42997ee8d170edc0d681691142292c9b08a49035a293434592d291432924067877b24521bcc1728024876f48bc524856f070a033c1db88418e5a1db492b8748876f29245198a4d24424a244ff4385819e21041c283b690831ccc0b780cf0a6222840d185430efa27fc3a486fd0206228c420879d25d20d0c1a48a132a56251a450c0cf0a6229242b79323070b213430788a1070a292a1dbd22f149215bc067853126450e1606781030e6605bc29884e5114629241db944d28924d5cbb986f301e645cc1c2944b050e333449748a38e66150c3be87492ae21bcca28814b14850ede52481ad076e2934948868b817635d434548a18ef65dd49188a430de65d8a0bdc8bd25f24eb40bd810f020e235c0d6468b8d16291244dc2e511591e060c1948d0ee90bae3b894bc85d346dc4518a5900d62b2a172c2e905ca1e3c175469982d2235a2dcc03f14dd0bae3bd82ea86834e54a9493e885d70d042dc82ea8b670eb425845aba2fe0ca4258450986520cac162434191425034175c50905ca0bac3bd8341035a2e441758509068206b417285ab237616cc0b78ad88b6716ac2d982930d9a1dec1758509068206b423c84951eb23da46d58e111df116ce36986cd05ca0ba445445ab85d60b942848341035a16aa1a0c16905ca04a444d877b2a5e04a41dc82eb11365f3c9c082e905ca0a74322877b0d9a1b4c1a085b30f021c6c2a38699071e442a46ed1f7235e33aa2d9c5b319f11e062c191f70cce486236cc733137914263c0939f05d20b94952850914c64cd458482eb168a4dc436984c529fa1b645d688c515ee15544519376918b44745d7827904da3782451d1b7152a01c603880ce8db34dc436c86d3254a0b945a28bb322e24e7c174850914c64cd41758293118a237457b8555236e228c67d48dd9c1e09e471445098a121b6ca7448d98a861c8a469ce531c862bfc8e18e4e919f080c7b748c989220104b0e48c7a232444c88090132386383a462cfdf1fa63df46e291c31fc922fea238295070922e645c8fef03ea377a45cc20f03ee371a457c8af202a07d470948af841e2c02454ca6d092a4c72451c27911460a4c712820f03ee3752451c27904da06fc3ac820f1bc12286a9782e490b7216c7e5489b852a0a5cbe7487184063b4242dcf77040636e2421cfbf0db63f22409d16917391d4eab88a9e8e3b03ac3d988512d311a660498af723411a362b790c48d0f3f7c7be82031b89190608192588aeb080410b8dac8a2f4c6410781f71b9913ae094819c89b7443470890fa869f0d3c75144cb86160c2464544a3847e50521a8c3511255121608f811b28e6009a1e0d07f1bca420c7088ff48753006434c438b8c8218d400f435193c6585cbd64123ab9a033a06ac1690332060a067c0cf099627da067c0cf13c203544f4812307161dfc1a88b0303c615bc91089e72ae2327c010435181aa0d444f4438b81aa27a4164c77f2eb1048e06a89e90f1627ca06ac0cf13c2136c09189e701aa27cc2aa806905a224ea06ac4db0246279c1c580cf01aa2782091c16f0e66033c4f084db071e03544f9857d0aaa1df49b795711ac612144c640d5878216143bc81ad05a23d2c3bd8068819f033c06a89e70592048c4f4858309b61dec948838f01b6358c5c442c98946035606a88a105920ea44f442c989b60e5c1c584eb03c615bc29696ff059251aa275c8a11a92033e067806889b7228426589f709b6033c459806889b7257c4f384cb13ee278426d92210ae20a444f644db85c627a44af89e7099627dc4f09123100a0e5c45089f30aaa01a42a1877d07120f3c1e883ab0686576c1798a2f2a561bc437e89728997228405544a38766279a067c0cf01ab24fc4f940cf82d2228432292d301aa27bc05d80cf1aea231c0f143f780aa009a1fac56523161dd20e6c0fb12ed072e43681e28267073409983f3039604ec0f141cba75a04ca09dc3570242152c2b7852d22ba21343079599298613aa099c13311c6226c0554133839a228c09988cf027602ec0e59155119245f4a6788c48397228c09988cf03960734425912311720eb40b781850b0a1ccc258898507ea327cbb9926e87eb05bc56c81ad0efe0bbe01095708277072c0e682ef07ea212c25a91230eb622fc45c839306a250447a98b7b0efe12c464f813b0e390fd68ab81cc85df072c0e685350aea136c1fa82ef267d04ce0e58115039a14d41fa857509b604cc42191231172468c25180bb07e60fdc3a986750cf6220c98f88dd0aa25ae426588af25462314a0588bf06963ada1fbc3f507ee4b5c24d44a3839a072c29a857509b60fd41fb813325ae0bbc251413382660732177c1152346210c3a9975c8397072c3968517119e22a40e683f507ee0bbc45185350b1e212c96b849b0cea4f0a177c1cb249a22a20e5c1cb117e145c46781cd1136238c17788a30d1a)))) (q (q (ReplayFast.packedGroup 6 0x447c8fb8b4d066a10744f58b05127a494c2ca8ce304da358a49ec939104e147c1fb893c960b131426b49eb8a3e18d44f580af28f116762ce817d17292c0e32f863b0b4e26fc5818bc287b70f6c6c24b0382fa18e431d863707ae3404aa791f69603209c5d04aff8a464cc48a74af79fb6442c136905e95e346e47254ad5807e60ec77f985122222b5411790d31e86060418f8ebe95ab6144a25910d210609ac824809f007e2694568d83b22e52a7ec108eaa94b700f433c497786b60d74471491985ca24da485c3071235166e38a874e82af137496e81570a7e166c29448d78a7e523445d46a39232078a2bac5750d45226e48589768d4753143518dcb1b691a8e10786a28c7b171431782130bde18f4bec43f7806a026c1fb487f846a4ca20cdc2b1055e066a2d2c5a5228e451435490a690b73fe47dc419d8b0605a40ce4501890e11da0cec50103391c7e9a194970b8116968a490ab0d4e1ab4856417b8efa0d542d2929710b5052e0a5817a8c3f3aec7428ebf23863b02308c491008226aa2f5c09f02fa3314b9a969c8b6f187c2f545a586aa2362262c4c5092e00649b7877d013e16943a986fd0c76124cbf444c58efa125c2a1878b0032169437e983b098a007c38f970d11c5131600c84970b4a60ec262936f245e1df490e878b0afa124c3a18b99003a331417f8521127255f447145a5a6de1df42a1874f0e92124ca6885a510a513169b7877d092e1e2c2be87330e961d24a2584930dfa5fa48fa88d70a425e84471449780321e1c43f86fd0dee201c30885b726de13142a19195254a26fc531893f29fa0b9424b8a5b113646ea52dc57d1272486400f49ed87f222343c0485daa5e0b8a315d52b0f090aeeb6481b484fb16a42d8862a819700d404f80cb030605bc3bf827d052a46ec5a5427d806a027c0c1816f0376217415d88e3046208ec73140cb94c21dfc06588e3047608fc4f68d1b092632d413e49ed813e1dfc0bf80cb11c608c453086d9179233c4b9a8bbc86ef261c5dd40cb81960ddc65e891b1322032c1bb817f13da027c2c5837586ea2eea1bbca61091a46ec1bb944b136331c4b1c8ca3194e09cc65740cb806a027c0bf81bb0196009c27180f314b626c4a2391ba9363027c65e86d92c71032e53080cb0e8a123424a817f0e82447c93e92c68197246c4d880ca93db27b465340cb813e0aec4c891728193032400280ca94db1bec38185c094b735c44c34a5398fe09dc6424a4d8daa13524ffc27704e23a1a4fbc9ff13ed29261348de092cb026c4b24a459d1e09a474e4a43a2061ab48404a33a10a4434355911493ef5d1c4fb90a893ff5d1c13b826920c927de138902c93e70c3478f46438c8658e24f7cf651eae369c7088ef493db32ec13b8cae93d346ec1bd91ae86f31d042b640a78ad6157c2b28379014d279e8cf818301e65122210c4212c7d1b8e19283271f851086371827904ea4222182c30508411cf6847873d0d5a1aa4895473d8e7a44a244cc0391131278e29e9786895715fc25549e1820e5d924dec62f0e31242628f84e105e1003e00b800f09c624240464575a98a08342ba49898a6a4a524bdc06905b6033a4bbcdfd1bc636d24b7d4d50a7a5e1c8fe494386ae16fa474c9cd11c50c16182826b1d111e0e11d88e28e7b1aac89646d7aa262ba228cc6d7047a209a131c015002e3ad413144a389aa49bc26b4305860a3a5a1d8d35311e60ec447b43db87b63a9c1908fa687b70c2c1848e7e85df1bb48cf82910e8a60ec57a8cdf003e060c183837b02cb5cd40bb414b85ca05bc1a780b3015a156417784e305221cf41ed88e302ca128c2be85432f3e052c4a197348947238c172816f069e03d427185590dda060c00c84a30bbe187c2f2952f052e0a5463a81ad2ea61354a6b44a391de14642c184a3260905960b785af2a5655c428c81648e7b05ec05680b302de0b941cf834d0e7a06042ac82ef09c60134ab88165191a0c5c1908cce85df00643c1802682f70bbc0b7801902f60d3c2ac86ed11c65e841d695e324e61cf4a9585c082f706040b782e511c62b640bd85a5016a251a1edc8e9073e0f6c1a648e988de02b400c857f11c623a40c08bc72ee655b2474cb0502de00644b795710a36149c28f8d0511d125bebb7846f05ca55c49c2973728360a64258494386f654ba1edc46f02fa0f6c39996069257121cab64307813e261c4de8cc4860b0c1c18f830520d90c1e74f83071d29247647189dd0359246608180ce892f0b949de42bb80aa016415d84970585238e172882691af55c40b78939198e47d40b248af8a9622ba45ec74f12de1d22457c35d2a55216e2a1952b145e1bdc4b9468b920e5c72216c73307c90c461888db71b860c346d94311862237d41918df086230c241888e0c87470b4c1688056870b45cc0af425f836e06ec00f41a9915e216a0bdd83105c105de48e8ad104ee09cc7eb407b80ae22f4055405782f629040d48177019e01ec0f1853d00ae292445e94d50dfe533c4278821251e2eac57b8355242e1c84984861710a612543a6417b835203ec02b8a4902ee033c03d81e30dfe5ea45218571238a284c1a4951513fe05ec94441a980f625da0bbc07b275a078a03dc17700ae29242b788bd070a28cc009c3ad0962097c39983570f061ec40094057917a015cb9f868a80af22f447181e31112) (q (ReplayFast.packedGroup 6 0x2440c08ec1061e42f4131840901b60dd41834409803e35646ad94fd094e101e662837b060d098e06c826306eb0dec2f543738092025c177c2a9003d024604b9085220a3f0cb7691b10121025e7e180971c12441402481af053a0a5c150900d209617c4a88863101361f6c3e88091044a43ec1f985d50f2a1b9400c8b8905de560447190d5048e59fc18d85d91d8200f43f3919f10e6247c4a342ef9f86025c7048049053a4034a8887db0fa2441404882250fc2211c2f8911921f61dfc28c910d0b960906219860a844b12440208a6e812f012404b8b89220a01247e18d591ab6281c11d87831d8200bc14e8297201a412c3da82410f9e4d6488640c9a10a0a748064097a1aa3f0cb3f831b00323b0407983f680a31b646624049a20a395406490850092382406f8fc3040e00ac025801f013e35646ad8051025a1f64039900d0f421f440488611044a43ec86a82ed063a443488b967f063617e42ec8ec105be025c32140519caa032484280491c12037c7e182070056012c00f809f0cea35646ad80cf00a2184487d82ed221a0bbc86a8225201a53fc55187db085e20541b9803d0cf205fc243837505850dce87d8ec10206078c204957b08f2446436a84d685df04bc76081811e89089606490851caa0124704801f0c2243ec176910d01be3f0c103822b044a24bc50f42258d4a2e241664051a10a081c01580910faa1f443d187f52306014421786a52b920a4426b4091a6ea070c886961521f5012606490851f8619d488282250092016480681f129fe1f6c3e8809105de070c87d8f4509221134bdf86e285df00d400f809f1ab2356c33c8487058644641ba817d019502467e180c9210a089402c900d03e20124a7f87db0fa2441404886a5006a007c04f807f292a43ec2ea81c30cf24a945d49119149a60b48864225a20a024401a80c9003e39548428fc30cea24bc88686dd0bda0bbc112808c85df08242e5842f09921134a848a61083243ea112c25f006a1dd48428fc30412007c04f80270f623b0484b802f044a4d6449b82ef0cf108966ac8d5b0f9e0e44a80900d063604ce1b790d48123441411281df044a07bc01a80c9003e027c72a8fc30cea35646ad900d00a653fc3ed87d106e619e4308848721f60b0c2ea8375026605fc194809086e7070c87d8491089a572426b4225806a03248428e551f860894806805303e253fc3ed87d106e6070c87d844d292a024a1b9cfc30192421480681f11caa014ca7f87db102a007c04f825f0cea35646ad8679059a184423c848721f60b0c01985d506ea10143ba842f0f1645da112c0350192007c04f825f1ab2356c02c95ef266a009c111c455088a046c29440c99caa3f0c6ac8d5b0192382401a822304fe412c8e587eb0fa61e5c882822506e640342cf95f106de443422690d50b9643ec1068033229508960f7822516f50dce6ac8d5b2a0a09ee0f981f721aa090488642238cea03247048b891caa3f0c471822303de089411f8e7b201a443402985cb3059088e0648e091caa3f0c0d7899d11c61e0c88681ef044a43542e585ed201a54143ed91df0266298400e8a63209651c43188aa521f60d7c1f987950dca0bfcb3f413383de395480695050fb6205486a80351f8635646ad8479015a124424390fb00661014204842f09ca560418d967f00323b0407986ed05fe0604b1c96cf004e0dcc8e48dbc8193019472a8b891f863824015804b035e03248828f4503023b04099827f209602648e587eb0fda1f4c40b9375221a585487d83f30baa070c3cc806f01fe101a099cb891e8a06047608fc311c604cc11e87f082673f0c72a8e0917123d14471813303023b0413d82230fe30c6c86a427b9f8619d4123830f0a1242f2099c1ef03023b040be9105058e35646ad824b11920c1c13d90fb0fe20a4c416900d2a0a0c3c18d87db217a435440a837b047a15b488684db08ce4e9472c40c99f8600ac72a804b223257245c888e303de04cc549804b05264034a8287df0f461eac03980c9025a06140d68f44952700ac0258499220a1b6c46484d509a643ec2178479152504ce0f78fc300563954025904b172a11e40998499220a1b6c24884d521f610bc549c5d529b504ce04c81ef02663f0c015804b035e2a4c063900d0f521e9c111800923be43540768b9c972b3954825809903de012c00e8b951526031c80687a70446477c86a8b9d954a59fcac08b9986be45fa5cac49917961b6c8824b9184fe0a4482597dd0932441436d84d297131dfc88c4b8789ce00c25bdd50520192d2e4cc8282960b1c5486a4b0389224412371d1170dc627ae0c08ec085bf176447f41c983920b7a3ecc1fb009e1f62497c6d52231072688681c9309643ea2d7c5df0b5e24bc49ec5bb2fd124be3a18991091a06044d84639998e24e449745af8b5e26443a281bb1efd16be2d789910e8a3dfa2d7c5af0c761e122d7c5af0e8a1a3ca8c45af8cce1d0c01e89910bbe1ae436585af14b6027cb2245af8b6a16bc27189391212027c6934637a202422c72b911322360bb470745bb8cbe16ec31d965f0c7215942af86370cbe1974b588041006a2c0c0108657104e13149c286292f9518e62dd8183007a18dc31c8b030cba197c31a8657003a52ec5378b4d24a6482ca2445bb9606197401086390cbe18d431d86570c6e16ec0be801d2976) (ReplayFast.packedGroup 6 0x84c04b8e0880bb054c14880911caa017484280c902a60a0c8258099220a037c7048049222a01e48868f452b9244643618b891ab2356c26984d729c21264254842f21f617240e4900d00a6323c3ef87ab019a06144868bc10bde5e0442f860a8393361c5454153a20a017484280911caa037c7048049222a032403c910d2b9244643618b8905960b4c166821f201a323c3f0884702a6135c217860c82a7032402e90850122395406f8e091712012488a910522321b0c166821f201a0b4c03c910d092243ec2e482b4819301748828049222a35646ad801f0716027c28080c92ada2a72064c049222a017484280911caa441400f809f0a023f0c7a280df1c12572488c86c31ab2356c14884d7085e115c2268181198a443487d8ec1041234fc39f89228123012488a95c9220a4464361946f095a02ec5c4805d210a35646ad829105a60b3c0708c1d15ce2c844a8816900d25cd44ef875f185501ce158801e80bb2e24064900d0092445414c904b1e8a01cc704804f012243540ff81d111c60724119803f221a054c2f78a6f1caa06040ec8ec10fbe00a409787a300ee10bc219805c83933d1404881c921a9074686a828903933f0c18d89ea81233d1404881c90e1e1b8a0e4c0731c1202447e18f450092445414c80c9201a44340a08153003a06047608327222e0c3c2d590bc82a701cc70480c9201a11e458184da828361c49ba4133a41601a2048c22f012101ce024911500e6446488280651e8a032480682c70092445415281330b2a03ac72a88e3133a1ecc3db8231221a21444408fc30d5e53c4a6780e082670a247e18049222a0a648258d591ab60a9472a81330282024ca4a90fb04f62dc20a0c457089a44345fa90fa82673f0c0f7823b2f0243543e795810636070c76090fb089a13d2064c049053e4452039c6c5223101768ea90fa809344140a0804903be4032024c1531c1204cc842807301be3954024805d0b72089423c985109b50176099908502a638240e98141009201cc01f80df1caa3d145c481b70cea0a0c0e4805d0e6e1a9451982372b921fdc242818105223c9a02ec1531c1204cc842807301be39547a281c900920a0c825863102822e2406482db01721264ae0809b032601743fb835303020a448c484ce839304cc0e9867500920a0c15e414182a6382409990851e8a050480696ed0fb6205402489eb007e073c8fe87e9221a43ecc419116828301243c78049007e582488b81411e8a2e2406481810522508476091fd16d2139c87d414182a63824099908500e6037c72a8f45056643c4024803f00be026c5c481b7059e0f1c86a95c9028206b446681c8828305040e4c32b118501ce7a28b8902a638240999085019201240e490d5041a284c1e390f103023b04014812f019e1f6480682b31caa012c2a580730f3e0a9c8e6904b159a07448e5420d971204cc33a820d043a015c5198a4b0ede1b7210ec21d0091083609980490cea083410e8a32841b0124106821d844240340e490d51e8a054c7048133210a58540c090fb1d8200b409787d8841b04cc84281c921aa0f1c87881531c120324024910d04920acc72a82ed21f61244baa904b0132612ca6f41c982a6382409990850192012433a820d046e0874519900d2dda0e443f981c8841b3d14ae080c91712284c1a18f450266012433a8a1d06ae06b406781690a6a163c42b880f079e0e4c969820d057a088c5088257050a45ca111c397285a2882106c32b0552271c81a8a1082a7012401c8133019219d4106904b0482088c80685f104c608e48868a3302a64f04a4a90fb0b920dcc3da91aa86e701240db824107ee00e40a993c10236026c02a8d590b72041447d9163029e12aca754153826619d40248263047228cc8868223201a0904842820d209618c4064842f089a054a131c223201a090402a8133210a08348258631009200e406486750cb61cec217844d221a28cc0a9d0fb0b92054c38c84790b71088e02481b704820fdc01c8d591ab6087c54582232bdd0906099820d2096012401c90850192395404c971b201a087caf791e1085e113488690fb0b92542442f91cd141e542a106c049050601240999085134244342f6820d046a087c86a900d0482445c437885f072242ca120c049007226ca106d847009104ce0648049041a08c4119821b1c1244348068459026654443f0884704c643ec2e4824084c7612c024420d97120244024413385120122064c049026607bc0644133809207bc099878f050504ce10690d5026619d43b5420d809200fc84281ef1ab2356c109821103f24434704900d151657bc2a48121088d04ce02481331c1207bc10680c9210908360f7821526264432099c04903de0324842809b036e0fdc1068133221908360f780392c4e015404785491ab2356c10981fd21aa4034159814d28ee0ccc21194ea82674c4c02440c997120246471828880933f0c024910501220324704805503de35646ad873b221a07dc10681332019032610381f50191025e0a690d48123356c6ac8049220a025c00f809b1e8a0244704825f07ee098c02a8373201a17c48428fc3052251c487d85d503861f3c3eb8391108e42cc86a814d167e10bc22b95092219098e01a818114c205f418389e506f64d4c84b94eb09762cfa048c373201a3d140248097003e44147e18d591ab6))) (q (ReplayFast.packedGroup 6 0xb9400c86dd06de55e49ee80b50c4a195c37b871e86df18941b787110a36525c00c887886df0b9431286dd29a21c6c370801906de0dcc24b92b90cae1bdc403871f03b21094267437385ca18944e1436f85ca189436e87430e350d4e1cc835286b70e3c3bc43538a9e0f4a07fc12f1e2a060474c40fd81fe3a6203ac01f007e012481180990366379402580bb00ee01d435f81811d32569c07e87eb13665482142c285055627c41959089204641ac74c80ef170d0d361c4834521990cb608a8a8282a7013c0a942ed836e06ec00742e380321cb43a493830a96311c1db42c990a61d22134c2a1096509964a68325173d052e012824e80431dfc0a582c905da09940b782e307be3dfc0e48d330302093c01089e92f91093e1278237846e09a47e44237846e58da127d08b046e42aa0a5c77f04ca501c13282e3073e0d343bf82ed0302052a115c6b50456249410b824e856b0ad402442eda5a224a2173cc8323510ad688986a722350ace169968684f721ac4ee426984ea0122132c2e30efe288c3bf8265001e008442e426585ce1dfc1718b530efe288c1714263803e2bd466f890a848309040248e8d04d63a62127c24f149237b2127c27104ee3762120c9ff148908ee96d9154845708ac138826920ed08de13b86208457408413b903c82e3138c0b88c268447440c82c826d1fa908360ba83ee80374fb4a8186d6801f003c1488af7092654ba007c291001e1d0400d8cc71272123466290d68037083400d8291043b0d54471420d8522003c3a287410ab218e400787450ab2120c079801b0522238c00c8495007a02b40c094d5178e0442007c291001e2ec20eec4c50359003e14881dd001e1654249983083bb199c36d801e801f006c1488493003e2b84c188493003205f405980ad11c6121c248800f0a321c243898952801f238c0ee84d50a8e003a0eed26f0e7e16dc42981d98852466a007c8e32c56009c0ec8089001e06b20ecd7c50d62148c57f88690e7e16da0d5c493091a167200dc29100360a440d587330e82299c0d581d90e661d0c397934883b306ac2b587330e861cbc1ef81d38f12060a0d5d583052212340d5877f0abe343c1ee41ab87ce0a44246933103a61dfc3a481d922fe0d3c0d5963883b30f7c0ec963906b65dca0ecd17f0efe5f220e9c48d052224e4662965e83a334041eb415582aa3ec418b8fbe82ab0c849ad415384062f120a8c70f0b35033646a829b25a903261b18f02800317bc3e9879700024d62012cf7f237603240128d3302a600849a589ab02aa010401e80cd0bbe5924755837106f6054435c82c3253207246628f211cea2da2066cf7f237605bc31d9231019a0abc34788ff288d03360a98f7f0c7646ec39989ab007a05bc0e880c9037634cc37080cd069e0dc41619299121215b2066cf7f2376054c31d8733135600f49ab81d10dc2074c918802503761e1424b8711019a0724267832d27c1074e7bf91bb02de34cc26181c911b907467bf91bb0c7606ec46f923082a3054488540c9804a3dfc8dd863b037603242eb85f90b820be406640c99efe0aa415581530dc22984308863702a63dfc15586e114c20aa40648fa103a20c5483d41d19efe0aa415591bb1a661a9432390992b6634c47d08e4d215a17541b785ed1bde083c219804b0c1257b475085af246103261398fd31b8a3f7c7f382ed1c8100967bf8153004a1b2c0ef8a61048900967bf863b01920744309802505561b8411582df0ab1009630980c91efe18ec0a981d311fe00920e9ca611a0d07462d7802482a719ac7bf91bb091a34cc0e886630cb206ec249815283a319ac7bf8d3303920334053c0a713d1054e3098152839309946b1415382de22420a8d757214503364c980c99a7216bcbe440c58f161e1c90580cf248a015c5848555141a2d1452c92a514ba208c9804097a97e420c0f88fc080f3093c7e4405d8f62425a024d5c917123d1402e807b012e031484282d100f2446402e8049222a033406780c912a1033609681ad012e03148429119019a273416640cd8092032488a40798092445488c8185035a01e48788761012e031484283a301060326361910480f306140d680c5210a025c88c805d009244540648079019a0f1c1cc90d50d2635940a6815125da2882066c77300ad032616680c905a20e64ace8a6a818b025c02e8049222a238c15190f1053203140c281ad030a567406640c9ab3a015a062c049222a0a9472a82992096026414f900d00a6238c0f7805d018a1ea43cb86e8812f017402491150192061404b9085054a0a7c14c8e55201a412c0298099018a1ea43d3879723be21642d081dc812f03240cf809703de44641488153221a1c240e48e0904222c120e4d11700ba024ca6490fb13a6078c27389ea82a7082410a81fd02a501e602491150d8a1af4842910d042a07f4104807902a738248068a8b1f85032604b9119009244540d680c90d8a1af48428079221903260d6809700ba012488a80c900ae020c16b908505460a6487880cd89620d02064d10500924454148961e812f0a4488c805d0092445404b91050d86134c0648a13143a27e450b9699109615143508a208193012488a91190522441436184d3094a025c0d684d70a9235646ad8181198a1cfc00c835d12a9025e0cf805d03023b0497c86a281231b0ca374079842a) (q (ReplayFast.packedGroup 6 0x28d44ab8a14894f04e40ee813305b6087403082d112be227455441338272102400c813300c212b42538aa900d2545c6a48ac4894f0d0c00c8751092f236c0414409803204e4204813300c212b408e838915522e4c5f1440983ba04e416d821d00c204741c48409088e28d2204c13903ba0b444af8aa8843b482c06741dd8272077422383ad08120e642a7821d09a20eb425395dc843b10242618139043a0cf433d9266843b153c09c8409073207741d68447092e607c2ab83d30cea201440491a3251e5d7405d961316a2186c10e89832cc1153e0108409030a077422381ac8813115c0ee844709860184352813912be153c53a838f29b2102426a90808a9f257c09c834709eb04e4b48880d24f6455a276c76722e5136e1a5806b0aad130e09c84c30aaa068c5958399026607741d6834709a308744af44c38272077403084ad068e0d4c1ba8b2b12be1c1c1c78d4b187512b6223837500d1129e47c8139071e0d140bd8a88892f0d1c09c41dd892e04e41c481dd0346067c0b48a351552018496989cd01760d44796449783ba068c0cf8169092e2aa409c80610c8a4b4c4e6833d01762d5ca798c2c892f04e40ee81a300c21ca41cb83d1100a2034927927b0af2140c2c741dd83ba4eb409c81dd2416018424b83530ef2482c03084a718222f7a253d20b26aa018224bc13903ba482c0308b0d072e4eb4593852d0ade0e24b7f41dd83ba2c3453a8139072e1ca41c4834710da4b3c97d8b2683bb077409c8497094e2aa42568061097b0d1c1a944ad82720e645548971027222240bd8bdf06a212a608183470701129e1f58138892f04e42aa80610ef20d4c1c48139068e2aa20eec02103b904ce2aa813288df0b6c51a4457827215540d1920b14ea115c58684c512bd115e09c801910da22245934269a4161bcc09c8269187a30bc2b98acb022a0f761a3929e84d304e416d83992e820cf44af816f0e6609a4352936f074e147c2b0877d2ae235b4698845721250e9e399816f0afa26342ca8183007a5ac2134d26f08de12f428f8d6904d23482159c6ff158904e601082b3180e1bfc010813913160acc60383a3aeca2784087869885670084159806122ba213c947813926f227345208ab70c822d8a09cc3a707464b941d183a70272127c01082b300c229046019699109a20a42b884d718160e8c58b882f2cf60cf45978467272504e601082b300c20e8c1d38b171316327c09c93570de603ec43b8c070e061bec93243a380420e9c58b82b300c20e8c64f813926ae1bcc37f80fb10ee301a1d1c021162e0acc030837518160e9c5208c030ae25a64426885112be20a443d882f074659ecada833d25965eca1d3c021162e0acc0308bcf074e304460643a78042262c05542b387ba0e9c15984d126dd0e9e010939f181a482c55b893f162e04544c58a41074e2f3c0b38729279e0e6c3e287c70ffa4a3cb9f8889180e14c4262927502f6599a1d3c4c500421df491886f30e661d2c1598c0324162adc49f8b17022a262c1d3865f0a8622246038573253e0d0c1a4862b16c5115e31a85df0d2a5fa2159c2b3097a4dba159c021127e2c5c52092a518160cf41598c0d08ae0b4c17587710c8e4cdc9878675216d115e01082b3181a1dc451842b3804224fc58b92a51816290419e867b05660a421fbc01906fe484c0828a0107ee4e9a223d01d0025035e9d380d101ad0f3e1cc848881af02ecbdb833c81a34e9c06b916301a21ec21e6c99112350876010838f20fa08748664061804230240308be1088e0f3c594816f22be0ecc5638a5509de12c4167812925a65e8459f82970cee0e3c6f24061935e115c52a80211812125c1c483cd16520eac179974500c10f3624b89af03810186010849706ae048460483890a960e5c5bb82d5068a34ec1e68d3d0a5220148918b29274e067c4ae80612a3a0dfa24bc02118122b1c1cb84a7092e2ca2253c0212b9a302224bc021158e30244e683b9012619dc1c48e00879f125c1e78ac6892f26bc00944858162170a1e7cc3f12be0e641a3838f079e063c07d8103149d115e0558c3e888f26bc0554419859e0b4452b440980422734413433d80420cf4619920b1586301449f939f26de1df45928c370aaa13442238bdd098a270219ec33d164a26a42048ac3038307049d34409804210246188c05067a2c9420c8bdd26c221b461b4419881230c48ae884f251e0cf4592873314a24a441d78129041a0aa4320833f06aa2dca204c021067a2c944d48c05301e35245618c3514a214d41a383d907120e3c4af8bdc867b10240108c05067a2f74ae68ac32a2e4eb4618433d8042301419e8ac3083230dc1cc9767074a55bc97d8c3088330cf420c8ac2867b0cf4204c409186d0cf619e959527e65e3c6188a5112be00846028399059e50c49aa8352867b00846028291067a2942223c0212b9a301220cd28b0042045429a92e5186a301444183472d22127a204c9a901550fbe301972887cf1ccc97c94d5008a1bfc65f89e309da185c48243df885e11e420087cc87bb1e1c05a43c78d921b2c88543b7812e3fd41048f74873f1bbc3758eaa87172a7400f43758ef602d20c9c193057902d605a83750f1e0dd4172814a86eb00644594373804206b473440b586e6006405a86b905ca17ea1b9c0b50d121a3c00c88e486df05a447940b58c4a) (ReplayFast.packedGroup 6 0xd3486c906f0e120a6c8124119825a1bfc0f186f3018a1a8c08c88771475046637f81e3018e21b402b40c7818a015c51f8a69018e283408c80cf0712048c0e586f30dfe48a40f141cb9442033c02b834714d223841d181e30d1a352c17482d724fe29aa091c0c7139a283208cc0c7141a23840e040c7818a28fc09180cf02ce015ca938a69030a23849d68b9303c629ac2b7852d22ba21f4425970f23461fec96b922717de144408c80bb07125bfc95a82c70e0e077cba282f306d20db412580990aa61cac15f82530cea1fb43d5849b018d031602b920b019e072c06293cc8247573402b40c583961614062896900ae048c45b920b019e20fc06284c5111205ec1a386a31422063c97b41cba45e068c4fe88a70e8e482c06780c500ae22240e54747927e28323a1c08100c113c60b4853d0306026c278473b9692455a39ac42300c11c7e085853f236a1e02383ca1d14222884a8b89f88e075fb403046fb8a820182091d20b02451be61728c928ddf06e4005801500be23ca375c54108b5008601087f68dd300843c146e380422c02370c02111d1146601085188b7b00842de434180420d0202bc02100ad1b5e010891c80f7008403d46d580421f0a166c02105990f8601083e08d8b00849ef401b8042006a35ec02127cd1ad601097068d5f00843a3469980425bba347c0212b751a2601089fa8d0b00844ea4677804259aa335c021133d198e0108b6a8cbf0084490465b8042251232cc0211335195e01088e2835b00840d646438042305a31bc02116c918d60108c0e8c63008458c462b80423052312c02118251886010898e8c37008460c461380423072306c021183d18260108aba8bf700845b345eb80422f4a2eac021163517260108c1a8b6f008461245ab80422f522d0c021184116760108b6c8b370084575458f80422da22b6c02116dd15ae0108ab88a9f008455e44f580422b02276c021150d13460108b54898700845e844ad80422a9a253c02117ad11be010896c88af00844d1444780422c7a20cc021164110260108b1c87ef008458543e780422c8a1ecc02114e50ebe0108c2286d70084615435b804230a219ec02117b5099e0108bd883432c1c0d08db704ce376a17cc8ff01f10baea60820f10e109a624a82e5309609a40b7826285c7151c7d14269b09609a424a82e5003e0ace04f86d884d3008424a848b0922010488f82690a3e138c26e80af15ea2b840dd809f1232238c0138ba70102526a057c4dd015e474a134c495091615b4c2582e519bd09760c1946102d605bc8bf407180c201bc03841e792962e8c353932483bb117c030418b82ce062a0d3c7850e9104e6044806082675cac17587710bbe1cd206ac7c90d9e3812030c41300c203541ba8c40823b0fe40588f23014702ec1b7406181aa104c0518be5136a04e40998b2d034e018408e80131595047608a83470239069e06a841301462f940998a59165a1ccc4da86a50efa22242628749138209a2099c13901aa104c52c80a317ca1ccc4da81292ab2457c1069291075e018456580bb0a6a52ac1a38b7907b20e3c12e873323ba0be41aa81e70f0a13b2051c4130d4a035409980a3165a29649bc8645139a2b2c26a940116f1028e09c813300c2104c06a839502ce028c52c41338826035409c813305b62962099c13301aa104c9058acb079604e2099c0d5082624fc596411d804204b44c481ad2d75035e3b682e281ab04cc06a922f00c1035606b9157023a1a940ee81a708de035c09c81dd034e0d1c42b880f003204cc1a983d3161a0e4c06a41a78272035c1cb931b0271047609c80d703ba04745f1886d068e0e2461d92fb11d5047609c80d702661dec7a5838903ba25c46a48bdf22ba213c947812d068e0fec79d835506a1035e09c81dd0266035c08e8aa900d21decb7a411d81ae1d441ba808281af047406b80cf027207745548389023a29d416d89d10c8a0cf206bc01901ae04cc9d683f702720e241cb801902660b6c5dc91a513a24fcc33a833d0df223ea06bc1dd161a4eb406b924317bd0476352813903ba069c08e8353071211ba0d3c139067604e40ee83f9034e0e249aa8aa9275a2f7a0d3c01903ba04cc1a18e6906b62aa4a8b83ab0566069a1adcbc724250cee168835a83bb04cc09c801926ae0dd401e81dd00c20cec223836b14ea10241a1834515120f9ca2b886686d704e41a3836b03ba018427a895e86d70cec09c81dd00c204cc9ab80fb06ea0dac595440992f60d4a19dc13323e10776917813383ba04e419d8133033e033c16a89cd151104ce099833b03ba102400c8b9314e9102609c8419033e102220cc97b02710cee09c813303ba0dd419d886d08de1ccc20c82d112bd106609c8b2b041a106412b433b86ea04b4099845703ba129c23784ad165630ec29e833b0d0912b6010813905a213bc0d6446f827211bc5f144a7827204cc22b8061072e4c6a204ca0105b62caa099c4ad094e04cc09c8399003210242aa88892421102609c834700c225e41d295cd081112b60108133025a06140d684a7026604e41cc80190aaa1ccc3be88890e923f3c61d44a7826604e41cc81dd0d4a0b6c25384ad00321ccc3be88890e923f3c0f144ad804204cc09681850359129e09c81332b9a11bc0ee440981f64be45ef413383ba04e420483c9068a04cc16d84a7088e))))) (q (q (q (ReplayFast.packedGroup 6 0x92c0e1817d041a320c00980d506d20db417c81c700f6118c916809b092a22c4291805686db0db40e14369838603541068c830496346468b854702fa035400982f923da01ec916809b092a015a17cc18109261b3c2ca836923f108a612581c30302083464182f91a32345c7c9822901aa0db404a9485092a0da21b6c54701a902560e180d5012a17f40e180d5041a05f48fb81b903020db41b981a325a60ee4322809b06f2124c36784d286f301ec24a8041083a17841d888ff2c910dce00981ad2bbe1654a7e91ec86db06e40c0815b0656400c4614229990608347c981c303023a64114831b20dd0be60dc824b03860be401a80592bde4cd40a7813f06da1b3c22282cd29764c1c242436d84960be40e182290302320c1a6d0d11f7e0c6c75e42f983860354106818102fa320c009834d0372071c5d0807b1aa6354404d805f01620a443bb841d0bc247dc0138527084a0be4b24434d8302124c1a68369883a0d463a29648869b124c36781e38b2a5f2a06ac0610be6035403d84931ee5070e1068c8300263c5476d81c30d7e0ba46ce8f410056124c36782cd050e3c040f18f430b964d643e787d70722211442388111dde0adc7a386ab2a12189c8b541e3841a3c5400981c31e821b3c16680b109260ba435f8c831db64d4479f81e3085e114c2218d3f068332c46578709287200649dc852901e212120f1c6cf03c5070e6588caf006a070c4318f408387320c76d820d1e2a004c7a181cd068210bc0e181b90376196c7778f0105b616421a0c0931e82482c249916e83870d0479f8c831db63d0c2e5820d1e2a0734217834d07f234fc0e187d7108e54247a383510e8a50e21a8ccb1195e3d0428087412c710d3601a820d059a0b9c367809f2696032c1dd810511490d062f9844d1e810b9e17390d686771ccc67542f38e1224da174cc830ca61c5417482f31bca082c7c942f3842208146db42e99bee3ebc103906e85af2b2434084331f790b46aa88d5519da07dc6684201842608047fa427da1a641bc0fe8ffc84f7060c3d8809f07f2195c00f422d886641fa04bc097076e402a106c6570519078e3be938483bb03540ee41cd9db608247a140d5878e03520e5c18302db05b401f816f134905c635486a72105059670590fd0866443a091cdcd200e10cc805407b88be38140304057803e2dd41bc401380ae257c02b816f0026060c01e873300f6195c45f80f3075a22d409597a080f7015c0b7807b0026060c2d783cc80f7015c8b9807b0b764074052407b80ae1ccc0b78013030626dc32b863915b212344d8401380ae048c0b29173289648c43bd84c50e6640740b7818109fa10742dd807b2fd2175c00983b3041a13ac5308297014a5f2c166894e8027015c09184c5203a004a03dc18100ae05948b984fd03c616ec20e92310ef601ec0918733203a05bc24680b3015a19b40b881cb071e16c46a7889082e3160c0b889148397015c0b29173030213f40f185bb083a48c43bd807b02461314209901d035a020c13d838f05a2195cad34165824660ec0b28123098a015c80e86e10027004c0d6416580ae072cab8870d0e121c2c3bd81230e6640740b78cdf003e2bd434089cf04c21e14a8d82cd1f2e059453097c5159210cc03041658246015c0e58af519be1ccc0b7816483971bf402b81230e6605bc3a2944b016a16ecbf481cb1a6607248d741cb80ae05bc09186570e8a02d4a2586fd098a1ccc80e97e9034e003c4578295052e13ac0d6418f8156020a091c95f00ad04664a684010de618fa067c18329ea0f143ba40c7b0761d32062c3351ad20d8c6a8405788260064067811906ba125c9d681e30a96048c0628a3b018e015c09093792e8a27f467c833b30ea457433a867b109628dc25a857f07f253b49f081df05c202ec29487b1057e2bec12d87851a8d033e09180c51476046402b80cf031e078c1d289cd13f9063e08c83550246015c1a380c5147600646a494d50dfe4be429e89e3147a01148e292170c2e4ed40308853299e49744be41238032046406380c500ae0d5409184970712033c1a390d90ef60384c4881cd11d5048e08c818f024601848e286f30dfe078c43b80fb2d521a8a091c0c70e52015c1cb818f299e212c92785790a1e2654c098857101e213c410889d0a66031408c812306aa00644e681df140a25d41c497f70afe0fe41e880cf0d56152c09094ed087214a43d8974e831f031c08c80c500ae0e244e68a092b9a0eacab480ce82470e5c168970f1276203493d94cf139a282208cc12326f2046409181cb03c6031c0628057019e0d1c0c78393072e272451d864501761a3451b8351070e49fc51e41cb80320e8a0cac16909e206520c7c057019e0d1c08c80c7018a21b451d8a1122ba1a3442b8351101e49fc1e982d71479048e08c80c50682072c0f1818f06ea048a0e5d4d5275a47f40d6822d06e5063e35283410232031c062805709ca1c1c1a282d703960d5c06786a310da0f4c0c789fc83970dcc090854b12862f9c0e5940d019a33e41749349001e09f4bf684d30cfa4342174d79b1a1a056a0e5c54b1a2a1a446898acd2f3634348c48aec8247031c06280e1071a282a08cc0190232033c0908b930a960d5c53f808326f2015c06286ff03c61c1c1a286ff03c6031c062805706821c1c16b812313fa0d4c51d41238712) (q (ReplayFast.packedGroup 6 0xa44ae1946e8123000c038802f051e012400280130d5a381c06f8f431ca616541488090805f01c4009824500ae012400f8005005e1ab470382b101be394a017cde521063fd4027802e80e3004c1698071048a015c024801f0c9618441e0407180260b4c038803f00260b4c537822508f20f02038c0130d7e1654038984b2f9501c623c8491078100160b890870d5a443a001c0710d9e1b6c001800501260a442438cdf04c62bd43998cc4812701c436d80030d9e001400f80490126337c3408ac904c62bd430882610676529403082d7086609d483f409380e21b6c36186cf000600142ca80490d4a024c6e68e071b6e382c2f7862d000214ac43a81008127012404990832016443c7e096ed23621532049c0490126403c8de8f7481270124027809701263f12002c91b1db63bbc6ce81411e85000e0388003254a1654266806123aa01ca001c0710006001424884c900c201ce6ce8f4308663cfa002c0710db6004c00186bf007e1b3c02486c30d4a5d5453780b9085e03e47778f43012e3d1a001c0710db6000c24884c900c20014010cde5045a420a002c0710d86000c24884c900c20594091848708f21b3c3528005004231ac6368ddb0506014604f80508043012431696ed0fb62124003828315aa17143264007a09210cc822400580e21244264806102461b0c0b2845908f21b3c02486db0d4a092c135865500e6025c2e790f8800700fc03886cf00921b0c36d86a52eaa02e421780f900063fd4807900b1fda18b422c90570b8a06cc135818110be21944238e85239a21143d187f92a42551c34182dd000e001439483970b46615c38292388007000c84190870b8a5762001c01301be008431780028043004c06f9049209a391453780968007013c1358095221e394cb7691d11cc21ed439b87db00061e7c8ef80772a8e04b41cb802121dd0256135809481f337946e68e071bb6171413589bc817301848ea84cf0246059424c862d08b202e46f28ddb034a200c13597d8812f18b42e291f3102102562e2871880e30b9403d801323da010404d8071289606dc2f486df012a4754975853b08c6575c293842702d6041c07c88c10dda4d0a04ac07b28960124352847904d20a0c840900922060fa482340739bca373470383e91bb501c6172801323da091402b80730dbd010ebb1921b07f500be02b80490b8a0a440588015005e02540218057009200540588291005e025403880fb012e5d540c9820303fa08046f2902304fa18bc0a6960919b2589c5a79089085e392c975885920fe310c3f541938bde1714a7b87e1108e064c217860a83271714c168f731485025e34e8f92812b58741448f8519a63b6c04a85170e2e053466c854705a1025631785ef29ee36443ed8e3d23be0a8415287571f763f14353934d072e1672038c07105123b6c0c08e7c80e3015c024829100e21714021cf151db61ab40fe975529ee3c043ed862f0e4d00be0fb800100861fac001802f2a42016c13f80930d3a3c52049c043005e01c60c0869d1d31016e78081811d19010e2f781f72901005602b80150086195c166899915ca3e4a021c015195e060464a84dd002602c414895a30e1235743e085bd1a2e32241938cd0802b016c38a87091ce6015c02d87130e2a1c2400a801900860fe41488cb1002600f4aa88d9d012a568c0498f3f0b32025c030807100da2a3a04bccb110e6513a04ad27d2c2a3d02049c05b00ae1c4c38a8709002a32c401e955100860a44ad1809319123b92049c71300860a440098f150d7e16f47a084d708860d02021c657059a3c5200ac019196239cc0bf8959002a0fe4021827a80b7060498987150e12156202bc77d0386015c364805b0bae06040be820d1906004c0498493270a5854198842f24060ba404a82cd0b7a02c41fc80970e8a1f0204bc6c9270a1d04a278019119a22ec0d640959a2e3e4c83f8c271a7e1d14ad34093841a42040e180570d92175c0c08013059a0a4475e874509fa60cc88485bd09ce43da02dd4bb1aa5015e106805700b6346467e8287059a1b3c6a9405b80ae070c0be820d00b6024c04a809703260a441668d1717f9064e9a59046812f124c9c28455088a4d2c19a8368812b015c0e180d5012a151c17c4095841a004c8f6807b013612540208679050e411a049c1c30302083400983e30b26165404980d523da577c04b89648127482c99a8093084e1bacb42835080b7016c35b86cf00ae070c1068c83002603540ee91ed092a01043bb8a6f1162146c2938423084e0a1ca7e8f85012a064a02dc1c30302320c02d814d0e8a156204bc51f09ba107422d405b806a5f9c69a40578386071c02b814f0a8e024a02bc1c7041a08a41258057012656849059675270a354c0e3803500ae023c02d80932416070c9c28d5106d1015e0e38065041a320c11480970496070c0c0801300ae1b3c2ca844d088a52ec90183691a2e33b46a6893919a21abc2de8b7110710da601a836880af070c0c0805708465a1422d8351892a1d14c194057841a320c125805717420a4202bc351041a320c6a9824b038605f437183f91aa2015a1a8c42f0452083464186a506a2334c68c8d570b2233ba1a8c1c7006a070c0c0817d19060d4422d919d0a3e109446e955123ee0e7c0a6801912d615621a8c1c70386060424a835124750da66c39550838f) (ReplayFast.packedGroup 6 0x124ca5d86d92ca6564c3a4859501aa134c929948508461584be786d480eb027c02686d900e71c343a64003800a003432b81ef0056000c463405b800a001c1728657047a016c03a8cd319a23ebc76d81811cfa0604a738073069d01d632b823d00b600c403a809f176a32c46578e631dca0c0c01e8f250cf21f9c243939880eb195c11e805b030215641a780750636325c64a807280eb34ec69e80738dda06ec183817d080e09841bd84870c320e9c251405b9e8206041a64007800e00ac002868900b6001c002800d00e601ec0158493127a177c7068657110a091c03a8509062101d600e8005054229bc258803d1b1e0c4c17f8df080e3175c038405b800e016c006807b00e7175c0158071801e24f202dc007005601c40068493127a177c02d80731d76060479f4073864e43fa02dc071000e124c015893d0bbe221400e805b217e16cc17f405b8062003402d806108663afc0c0807280b70034015805b092600c473681e31d89016e249801d14c626b40188181007a009c53780a124a61504a1e84610a3e0242003c071001a001402488c5102609bc82290510cae07bc03a8bad009601dc824800720ae57b402d4077809209bc28c8af90636016a03ac04904de0a741508ff723861d6428c8af9063a0c6c181904f1d1a40cc25887e680e33f140388075000a36dc5d88685044e3fdc0f7804f29fe1f7c3d1823d15f201dc2178fc9306e00142ca800f1d0101dec2b8e7d03025a9203ac00d1f7a01c402485cf1b6e00143ac84330d4e57647ba88430d1101c60068fbd1b6e0014015807100f63f0424985ed0cae24f40f785df1f8e3b6c0c08a391cf901c60188fbe80a3003c4eb402b801a001436986cd00f500360068005008201442458491309601c4015801900ea02b40c0817d223e003c1498295052e2bf40ce8cc5035a14944bb815a80eb00642be8bb1013e0a4c14b8afd198900ae159802b00a101c602884911e810146c2580410cf2028453789ab000a195c0f7800d00922314b528bb103024d449af8759085e171417280510b2a494c14f8ff70bde609c4084051808226ac006952e8057612c007402585ca0012006c4950bc20014172893c800b001400684950bc224f42f9841d0a76137400c944b004a1b2402b86cf0e821d143bb92b30a460274460402188c20182006c00d00f600142eb8021009a00147a08d531aa205f46134021800a1b24885400d80260014249802b0062014401080051f26124c2dd97e90bbe42240068679007a0c9c74c400d800a345c0068091211500c624985d70d9624f2015d44b000900863678070800b004c0a0802b01fe02bc00286bf00625d544958306800b03e401580970d760404010907f0092420c2e28de50b720adc23c9087000a3abc2f688190c0900c607c902315e202646f2804b00261afc0d9810120fe00ac04b86bb2106060412080fd006207bc11582850ed500c607c8de50096408c080907f005a0fcc01580970d760084841807500ee00c405c80ef065641aa07ecde520fe00b41f990830f3e1e843c6881501fa3962080d84b005503e601580970d7605040098051044a12443088af101be03e2057c02b0026345c057810081ff00ac0098d1930a2612c0284097812e00ac0b681713096420c7fa804901fe470c83f4171b0a200aa0b6c04901fe00ac0a0801301be2bc41128101b0a2014204bc02b0282004c308975508f2614402883c080570504009801f0c2200ac02882f3046d00ae00f809702da3a64080802a82db004c0c082a90d7d04060b68f928057012400f80970556421c0a0861120fe3e4c2e88ac90056027c01086810ca6415c4308815080a11e433c803d1d320c3c18d906b0656311204bc141003e184408080610042027c66f8af502e200f40bf809682e33e4c74c816d864e05da080cac91fea013c32880491f2617440a0801f0c2241fc04f842f020219e401e94351d3257b40b6864b240a420c0b885d302ef10847c9831b0e1e31120b8cf930056206c3d2832700ee108438780b882db00ac20287ff10361e9455041018282007c04f8cdf15ea121c080415d8ab609320a0c1773096614403d41018db2331448d40ff9bca09ac6ed40b981fe41ba049c6d90e99014603d809300a231ac63680b90926121c0248ac904d6376cab6809f02da0dda05ccc6b00f603e405c97ca81f30124564826b2eaa376a05cc5bb074e5fa48dd85e30341024e165807b012631ac6368e0f00061b3c0248ac904d600fc6ed809f05521afc0be80978db22792049c2cb00f6037c02680030d9e012413a826b0126025c2dc82ee812f1324154800700c1024e7278e5315e238f4219975509920182028c04d01be01ec16680932f96124c243809715e21afc5298c7d00a1025e03d804d059a024cbe580b300f60b3c16997cb0cd60b3404b806109aa01b4039890700d206049b440978976151cb1589cd29f9024e03d85950d7e01cc03084c70b72529cb2f40718026422c707814b01be16e472b402f805e000c03882a3012602b401f8739067101c6001802f02ba0a2401f8091009201c456a40938512057401f8091018e00fc14489ab02ba024439f96a50b2a0604a1092eb2f95024624994bb0e825ac2038d84b0d4e382c80791c321f900be0018071005e0a0c1478049000a02448418ff5204617bc3178d911c96))) (q (ReplayFast.packedGroup 6 0xa6436c80250166195c0188611090e124c3a986db05260a5414b819d00564cc404980270a3e2bf404881e10b2a032a015c6110afa148c2bf84d51cbe458401586b0812700740128031013e124c3a98297090e1b6414986db0c22195c0598299037623b42628091a2ee0204ad28e5f290900c6012801d013e1b640188753144605bc6bd8d7d235d00c600e8025052e0a5414986570166027c36c8299037600c431d866d091a46ec3a2816f23ba512c1eb8091014e242411f8afc812335e41918d5280630074012809f012602cc3868293052a0ce2015c1ad0195009600e809f0db200943a6875314c2000c33c9755008200c4384802a8063007404f80250ea600c44c384c501f900c600e809f004a1d4c14b829505261b6c33c80412eaa195c36c874d14c206ec13091dd01221bb42ca952d0c3203f42698423290a091c2b0855b272e1b52012c01d037618ec8dd86f90bbe029432b401d8cae00740568031176205940b88231024601848ea8024806302b4018818102fa195c00e85bb13b203fc57b87450e821b4427e841d020200d437486791a3602840e896b08203276411180030202468403084331bba09b47e840ff8b7627640df82310246178c0da806123aa24f4368913b086644ca056c657003a003c119823101fe512c0308135001d00c632b8013003a00c400781bf046608c410d80ff036a018403680ac826b05c4c258025804a000a056c479026a3d6c778849502a63d52018c01d1376298c01886790eea028409a8f630e825e9a018c01d007e2f0a00ec657015a1b4c0188493003a24f40b6818102fe177c2f0819b24165594a24419b807a1784249938509a64b0c2119161022105b605686d3092624f42ef85e10062195c0b697bd2f961ba490b416d8da6124c49e85df0bc60074442816d2462064e17f8eaa82db482c27e859513ce3aaa056c0ad309602b424880410cf2028453194712c2a064c1728657306216545e58bf3053e0d5412340ad832602b40b68595306105b6056800f15c2064c17286571d022f2c2bf86292f7a5f2c01a86e92d621cfc39040ad8cae08bc119983b29a660ec172819329aa4c5432b8231043608cc056920b0b2a512400e847902d902b601f898109aa3a0405684790cae08bc10d8231046606dc566851b03361b5c0b6419ba832036c151836e83271d3cc1d952e82ef12442e64171a0b244dc138910282db3b4c4f7416599122ec20a0c521291504be0978f791fb607fc38a8fb0825f082c0fa90190e2a3ffa07fd84b01fd048e644984b08bd0406bf489d9257d03fe32b82310466117a07ec6db09a60a5c14c95ea81f3180c97840ef8982018206ac25b00cd02e69478437279204c2057c0f3012e1c8204cced51b26037c71840978a7a2582048ca5b26ad01ee17296c080ef1524030407588565902033c5bb003d016e27685fb0b36508c2b64053913612847d989671b7d00be7ae8f5f0d523c62016c8cd033500966ee8271004900ae22f8061177e009413c82ba804b3874898400d8d620182003c5e32ca9001684a84332135000e002800319121ce403a85e729a600b4001802500ea179c002800d191201ec017802b0092001c32b821b03de00fc0db806109ae13540b2812300ce11e424c862d00b6014c81380f3120e362a016c003000a0034644807b00ea179c24e802d08f2131c030806700b6014c905962c805b0034001849d004a00fc00e802d24160442033c00d000a000c6448657043600ac0248ad5005e07bc009812300ce5ad203ac9bf000500be0158007000a000c0068c8900f6195c10d81ef005e0ad202dc02b0092001c0028003001a322432b821b03de380c7058e071c1a363c2e784590d4e2004b98860680a700ac0248007000a000c0068c890cae086c0f78e031c1637347038e0d1be20fcc2e784590c5a1a9c0d886e6805b00140068003191201ec003803f14de19e40509253241606dc53187750056012432b821b0e72060c2ca8e0f005a187c09782b500d100ae002800d0006322403d85e30056124c49e4007801a00140018c8900f61b1c00385e30926275a003c005001a000c64482a3054a0a6432b821b03de012446980071c06376c6e68e0707e6173c0d9862f0132014c2f794f90fb6477c40a879504aa1b941af876905ea592c7068d8f1002192cb5a40078006001c4df405181421402016c05b21a5001e002829900060034644865704360a9402488d32d4a012c15189330e7216a42f38ad500a2016c003802c80b7433c8e18ffc80a341148e18fec800f0264003402d800600140068c890cae2b5410d81ef0fb61e84408812330ae06047424007809218bc56a91df102a09541af8367000e43fc85c964b063e187a003d1c31cb23fecb25888a80070014001829f000a000c14c800d2322016c3608051009223147fb804f000e0fcc0168bb10d0a0a9403a81ef047a2eb415185a90bb22be433081d50fb6477c03b8f850c5e026412a879106be0d9c07682ff1f4901de137831d209d01d6002800305321b040078051137617d4429874d0e121d2a028c5d700a1016e0028003001a01ec363805b09261314be5807a80b7003400280030532012446287591fee470c003cfbd04de4112001c005000e016c14b800280b70014149800680070014006805b00f6195c003809f048e000c14a80752376) (q (ReplayFast.packedGroup 6 0x1cd4259412f825e386a0abc10b02ad032613880c883eb0d745e3402d837600b204ac6ad0129079603282ea80bb05ac02e41e389ca0f7a0f0c019092d00060fb800082eb05d417b40238046227a0bbc04102ed024e00180928023004445641dd9a9222220edc00309bd07660018a2683ab000c4d341d1800626120e4c0030ecd071e00184ee8387000c1fc41bf80062a620dac0030cdd023e217808e836710bc20a41b1885e106a0d5c42f082d01862318060834b116c03041a188ba01820cec41100c1066e25d80608327112c030418f889a01820c3c40b00c105ee206806082e31114030416d888201820b2c43f00c1057621e806082ab188c0304087810e01820a9c40f00c1052e30a806082871874030413588a20182092c44900c1048e22a806080ff01fc0304085810a0182088c42700c10406212806081ff151c03040fd897e061a07ac0191155039627280e481e3006446840cf800625ca05bc9db051502b600980b70cd6063c05680b7019e1cb43b6939f0eca058c0708393075e5e8c4438612819f02b40348115019e02dc33580f5109603c407e87250e66099c35a81672a861f143fe877d11120ebc065862b0aee184cb5184d900c103f605b80ad00d203d441d884b01e219ac001877d11121d2451483af0de65d8c31540f586d601a400191a3279e257c13340f1800603848aa82910c55033e3dc91a3019e01a42098082819f02dc05680b304ce550c1c991e50d69031e214978c816f02cc063877d016d031e06386b5010601a405680e1035a033c37986ff245257345fc40cf80060a44009808300d2045407085352ece54dcae6929b2ece04546008beb16be15c491591c502c201844dc8182818f1db405bc0c7019e03840789695016d03c606380cf01c202dc3a4872f2462000c3a786710a7249f4b2580311a7102de06387490e5a033c4b480e1010601a491880030e9e19c405680192b9a02dc5fc987f00c2150c45e40cf818e1d24396808300d248c435a80ad000616140d68dc9153603ecb8489788197000c14840c7875202b40018291010601a4ae686f30006032c37f80c68197045441e83dd073215cc62640c792be2fe2056c0ad126a02aa056c0ad0167000c4af40ad810601a420c8347168224d40018b150d6a0e2443680b3111202b205bd6f1166502ce5fc92b7167502b607083590aa215c490482911665029e3438e27041e4eea052c1252e41028628f9668813b18a40304093803205ea048c4cd00c102360018902808f131c0304031808e4bac0188c650dfe25ba044c003016d00c60188047276a47f2018d2eb00624752040cf1113e63c5200ec01d01024bac8ea8089282d020600e803b0006142c03f8081020a00642e14081803a00ec2858081029a050c00c80ce81030204b0d855881034eb400e407182aa01c473f83151d7901c60aa8eb0803b007401d808d0b9a179420b8441089e1d34038811101e2622a038c01d007602342e685e5082e1104227801900e2000c1fc80910102009c3a68eab01ea622a048c01d007602342e685e522e616a403887bd002e064a046c6ff003a01c43a6917301222d3c04693c4812300740c0838500e23382046c017153d0076c158441089a00ec91d8019000600746f983f910e500c629d803080e353242f492eb23aa14ec43f80318dfe1c8200ec55b0aba157cbd385830afa06b2001c07100060074018803504be0244046893715ea007c179873f0e161bdc38686fd14c2027c8c583f52e6a0ddc1b289cf11de546c98e808f11760792046c003134260ec4a1803130761d34159803130761d343c7800300620074049818100e22b44397873f046a00d48e2808d002e0bfc18240938062024a048c031003a337c018855d018d01c600e80a10063000c00e803103764d2c8dd863b0cda12340b780711342024404e88912ada17e42fa914d1a2e0b0c1b88ca71a220604265409d8926348a048c00300e2268401891bb26961234249866d0cce18ec0dd801d2a9a0b340b78617112101c60018031013e46ec0b7934b0db21234249866d0cce18ec0dd80350026007403882cf05a60b3404888912ada4cc40ec914d122a184c20c80c3190102460ae954c80e3000c01891bb26961234249801d1a42512caa6956c8063000c0188899001d00c600180350cf2007404888990007000c3be80308007000c00e824f000600745338031013a1ccc3a485df035624f2018c003013a00740188f7f1446093c0e48d330e661d242ef81db127900c6001809d003a01c405280a7015a0bb43368493092a123401880b32a9a22446138617059a3482059c16f00e102b649e85d70bc25f2c01840a7813a169c32e893c814b000c00e8cdf15ea01c4399809d1cbe55b40b789cf0062121cbe540718006007403887310e820e2a038c003013a007413191bb00e2000c04e801d2376331c00789392d620104be58ba080070294a25983b003a27dc001832504820604b2f40a5813e1b64a2580c6813b007404e877b01431d2c3988733153a0e8204ed44b0cce00740a586c90d9e2e844d580410061001622f8061000a37a2018c0030062117c0308003013a0284559800481432afc001409d88664682049c01d235102466638939013a1d047bf402b80563d02018cfd504e6426a015cedf04e63c62012c48f2e2d007600e81bb013e) (ReplayFast.packedGroup 6 0x1bcc191871b0c0208620a7c3e3173603ecb4040b980ea2fec2ab8b10812314d416a834b22ae1cec427885707264a3c3db95371c5e044c72d403b8076053c2d5403b8076032c2618075012202b429a94a9109e4a3c2b8802309a201ac29e858724b20d24089811501f602e41fb95610b060574834414f8196130c03a8091015a14d4a54884f251e008c32084d0807701d401184d100d6468403a8023025a47ac07f803b196a32dc8c593348077008c03a812d23d603fc06584c3012202b429a94a910964b5c26881ad0b0605a40a785eb25a602ecb1394ab26ba00ec034841f02aa06920a7c035029d0246048936e829f47ac39a9627011612cc2b0918a812301d401184d1012203bcb9f8069127e0fdc08a8537029e0ffca2e88250f3a4b8a0a7c09101de032c261846f029e10040ee85aa829f01d401184d100d6024409680ef23d636842ca8e1881234e7c03a802309a201ac2f5814f012201a434782d927fa24fc1fb414f8bd6150c06580750a2a1e1c584883507ed04fea5580f68047000c09f80230522130a011c0930006008c1ba806905b601d404986f5015904fe0018157027e008e1aa80ff013a01d409689cd03be0b849fb81ad0492090c0e287430eea27b41138023289104fe03a813f2aea01a416d814e82af03dc049813f05b61a9423c91ad00ea04b44e682e1035a3c620a7c35505c20d1cae8413f827e180404e807500da14dc04980ad2d32213c410928f175610ec20085aa827f01d409f806d012602b4b4c884d109e183c410928f17560efc2d5413f86aa03fc39187210de601d43be86ff015a48a42d5413b81de4dba083c01301620fe4051920681fb0d1c2ab40f9834a007403040eba3fa3b0c27c40d78b022e5a046c059011d01d60838075241602b203ac10726f2041c04680d700ca01d40018291044a01d4009871d16b22c3c1a2835309fe2fb2072c105028a1ec4242809f0cae597a06bc0650272533c42b87b700ea004c1ba806905b603aa069c533129a1004379843b0c02250a008c53f0022055a046c10706fe06040f04075802605841fb80e500ea130c04680d280eb048406b800302c20fdc23780132d32212c03a8ae70bd6314419e875b07260fe41ab81e1067e07a43d8407586ea048406b800308de19d49c1868f07f207843d881e900e903961bf80d782c20fdc00980e5029a05140a780d7298e466438080f919860fb40388139282d03e607e80d281af16ac8ae884f1042212c96b91a30a5a03940a7813f02c2053403283f708de004c001837501ae01a419e80d3268a130c2f5857f01f204ec200852900fe0876271848481cb11bc0df85ab038603943d8814900fa39a2072c52d0ade4574426860f01ca000c2378183006a0a443ba84c300fe10041328f3e837f1c7c5a3810b282e09720b0c46f038104de0e18948820f03dc10e8013020e2ab425680ad02c229c4ba0813715cd05860838aad01962aac05685710b1a212c96b816925a602ecb3b946d026f405c55a4107802608a432284ad14e202b408383cf155d041e083864514e1041e11480cb155602b42569699109606140838735000615fc47884b50a8a02ec33a83f9097215a4113810f10e641a2083c003015a23c4256864514e204dc97c810f02c2041c2b3872d156a22a421a4161826e4be408780cb037e0fb4a6a4137895a191453880ad01962aaca67884d1052212c2b88aaf2cba2e7c09b80fb0de6089c0b093150c8e11ec2a992830453314455a4227835a060a0cdc6ff03350876001821d05222aaa10ec4ad273e2ad447881dd155e1df49b7821d127e29c4ba08aad01de078c200857301262a14b0b860327220c9441842258026088e16d80f6841b54ec5f64201973e10044a68325063e433a0f0c54b264d06c639a84b6833717940d84163822214a207cc41f26721cd207bc37500d103a614883ec81c34f9440540ad815a038202bc0572115038625380f716ba0d14253801317fe03dc5ae80e11626058c55893ad17ee152c090835706ea01a4ba08bf10cee000c16a897f303e0f4c33a880910160fe441087b301962fa4074806500de056c39a8109020a1a2c3d840e98afe01a407480bb014214a420f80f90e69058e16a84da81c3129c00980f716ba0b544bf81c101c22ac207bc0f71562004c253837501c20b6c03440f781ee2c4c4bf81c081ef2ffc009897f094e152c1ae800303c25d045f8857f0242357c67c852927c210ac1fc87b125da351c37e878510a611cc07b411d82020692070c4a7068e03841e9811d100a0194036806b01fe2d7404e816317fe1db49344163813a03fc1ba8069293e2fc439a802100c2066c018835526d503861ba8069072647945ff8677162603844e6960281c3129c0b4811d01c24b4c2838bf0823b129c1a38381095203ec54640e18732191458940ad92fe02aa041c003023901a605681c70446058c056816925a6086c05d820d010601a400180130402038414884d315225ecc5bf806b2341058e001829102c6004c16a820d010601a410080e1068e088c5af8b7f171a0e241cb8a2484472734056421b81b64b4a106d3610159080e03095a30341058e0b1820101c2004c056808300d2080c1d7915d109e4a3c32089cd0b39080e05681690cd60ff20b1c20302c60eba101c0ad249a0804070884100d1080649f80ac83ff)))) (q (q (ReplayFast.packedGroup 6 0x2d1c0d681d282d715a40b588a283970b940e241c781be06b20e2c199052246b20dbc5e101d106c62f280e9808203a20ccc199034f0a4402081aa833300640ee417181960fb20b1c72102c305942944031819600c20acc019019d037e0ac8181033206f406f4159837606620abc42d004505560de81bb2dd2008c986815506c60d8481c4155837a06ecb7480231ce24c3208fc003023d053e87090e320e5038e57d8020810b0214071411f84fe0a24007411d84ae007a08dc6fb0e6a080a072c49f0045038e03f80268193095c01140b9855e007a056c11f02c5027e0e380228133047c08d409588e629b2047c10100c102062d286dd00d101d6001828c80573d8c0158edf1e820c8c18a8f610e1a3cca027c393006b0d8c017c4b1004500b6088918b00c100ae001828900060a3c78c8003005600b47828f5d005e087c11c82351de23d6c953863d1e6500be0168f05005e00e47a080751b460ae415b8f4d1de2013c064402f9e32000c01581c51e823d7c147802f01fa319411c82211e6637ec77883c90e6d00b60168f1900060a1c01c803504ae0ac41548f5f005e3bc42f88095076900d6016809f037632d47a08cb700ea000c01a82831dbe0c8c1848321062a3d847948e6f1e6603cc0138bb709e6462a016c00304fd00ae00180390522004c015802d0cb60262016c01301020b6c03481d9012900ae040802b011e007c0168257012b008c1c48f40805b00e404a86630102004c01582910c6e5a6442b87b7005a01a4047801f04be02c41fc80ad1c6e038c1588f5f05521cdc77840ad817623d42cd80c3036217ea016c081011e007c01c802b01620fe400982db005e095c15882af005a38dc7a6859b0186006c35085fa811f00e401582910102004c04a8647050e023c03482db0cc618dcb4c85711dbe3c144268829139611fc235846d1981023e01582870102076a015c02b0103320c7ae8081036e00e404780131e823ccc13b83c90522026631b94530b1e228427691eb255d023e04793131eb5025637d8598811f023c04a82771e8102561418f04811f320c30080fd010209ac04a8ef107f200fc15b807500b252cc04587e9020a39ca040c03f01023bfc3c982830b52023a04ac62f0129023e8cf8183233e2864b254081807e58247a08f61061a3ca201cc03903de023c1738a2d03de320c04080390e2a02e2040c09901020474776408f811e00e405680e50e2a047604c92e71db1039604780b981024aea056c08f01024aec01c808f0132020438a8eec8133020404c8ee9040a3b4204cc1f903e63b52047c03903de2d2a040c03900ba07bc9894067806a0484045405d80ba00e476a80671e26082c6cb859f1e31019e02e8f1503de020400182a71e2e0cac05c405d80ba019c040c32b065e037a033c0390bf201740f78067029e0b7c772407595ba004a02ec00304ae01740f78e6880bb0cac01c82a70bf206e402e91dd08ca175c48d825680bb017415381ef0552004c04c86bf040e02046cf405d83de06e402c832b00b900e60f7808f007201d40e6811d1fd6039400f82a7015a0cac00f891b0171039601c8075023a3fac732808f03de0394173803500b206e42428775011605241959096823b07f40f88ee081cb000c14340b984ae02060118361017101d6072808100ea07bc141814e81cb07bc4f881cb05cd0206047803900ea039465c811d010205541868f2a82ab07f41868eea80eb00e4047832b01ca32e403a811d9dee07f47b3407583de023c8fe803900ea0cac072c0e5042a3652072cef303f6369203ac6f30072023c03a832b1bae0c94040ceef03fa3d0a03ac0f32afe2eda01cc08f03de3c6c6548ca700ea50ac77481f71daa32e401c8f1f0b8e0204c2387dd1e3a047477d80e50c5e0d7c12887ef0f36193c78c860302e2048cb4b411d9e3e3c5412b8efd064a399a040c08f1e3601d4a158ee903ee3b5465c808081cb3c54011836306523c5a03ac08f065601d47338f1506163c4203ac1ef011e01d476a8f150656617203acf1513e20cac1978f111e2e2a5c03a408f811e3c6c789821701ca365a047c1ef2ec2320c04740e5aec207bc072808f308e0a3a072d761007207bc78a8f132c120c6478f408f83de047410997611b3607f477680590072022c04780770242056412f80e4823b0474bb08f35042207e46d28ef300b200e4045808f024201dc0ac96e506323d9a08dc11b090903f61ce80fc829f037c1978b42823b3cbc1098f4281fb1b7c03440df8a1a0df401140b9855206e405c805900bb00d404f802700ba022a05cce331e22366406f8012815b3d3c76e82091e2d01d61b080238046004a021c853034d00ee0a5811c804701d4011803b008601ac05c80ad01fa04a41ba806922ae0b6c42583470e760e4c9b097cf16c202ecbdb864516b503f607b802300ea010c0358ae9128203f40558b6081fb01d405c80ad00760b6c25e40b980ea010c036802300d600ec9cf8b610aaa01a449f8ae92e8204ec5ad4043817224fc01d80b90046010c9cf8b610aaa01a416d807501fa2ba205cc0f700760b6c05c8074808701d401d82d5008602e605692db22ad010e03a803b06960b5400c814f00864e7c00c807503ba040c05c404380ea00ec1a582d50032053c2a1939f02620e043df928f0fc620241ea877d03ba032c05c820d0086) (q (ReplayFast.packedGroup 6 0x158c033852880a7013c146829305360b9403482e1008a023c01180a10bb617e4334804500a6026a050ce7b22420d8c82d90590d4e417204dc04f008206e4146811f10a6173437f874c80a703fc029408f809e0a4c14d84b080f701149b7405d83025a52027c05d008a013c02082910b99018e148801c80bf032c00e405d808a014497c40538bf2023a028c1810055013e2f085db01f9011e15180b8808b0094022807b004a049491980470082060497c96e6808b1654917403581326052012c035050e1244012961b0e9a01ec01a81bb02ba04942ae85630c6614a2012c03504fe01ec0c78193006201441228187002601142698069024a009401a825b04b2095c0a9819d009e06ec0ae828700a60ab406d80d90e7a035c00d405380f6064c0188125031e004c012803504b6096412b8153033a061c02781bb008a134c028816b09ba057402f8dd10306018c018807b031e064c02881250026009401a825b04b2095c0a9819d030e013c0dd804509a6057425c856700be3744143808111ae1c340ad405180f6061c009804509a615fc0188125031e064c012803504b6096412b8153033a013c26e81bb02ba0aa415384b902e6159c2b48051035a060c1438dd10b15011603d8187033a054c01a80250026064c0ae818f024a00c412d825904ae013c029828704b606ec02e85c10bfe09640dd81ed008901760dd85b114da1d32029c25b0376026c02982a700b9026e12d81bb0552017617885b110a5014e2ae82e509ba096412d81bb06de0b0c39785c103da17f44f680990359013e0dd829905560abc1588477048a0dbc02786c30d264d0c71c801b02fa06046b7839f1699013e269869f014d00d601a80310922013c269869f0d3612942bf807b024a014c26e81530032214c53696392501013e172804e80a700c4248803500a601ec0c7812500ba0b9414f84d307f200640208afd0c66244202ec41d003d014ea378d83009f1ae400f4035806a1244012801307fe013c16382e105ca014c05d813d00ba039c3d787b3105221440c68b7d15e62e142bd857308f90176248804f05ca134c02980d9027a01ec09284dd003227b40d680990955014e00c807b02ba124402782e509a612e42b485670142566c2bf818f024a014c02e8177033a017c6e8818300c6235c834406391ee06b202fd281111a04ac031405d80f60574248804f05ca134c02e84b880a701ec0ae8491009e0b9426984b900a601762f085e50b15014e03d815d0922013c17284d30972159c14d80a10afe04940bb819d00a2014c0d681e913d9014646b8528809f013c16082bf0062007c20e807b0326049437f832f0e41013e00c807b00620494248801f083a013c06c84d30d9e00c4248807b024a007c20e804f01b202d4269404f8136011644684fa806b00c403d8125072600d4022804f003e0b0415e932107f2107402f888d0a3a4a02027c2e505c200941c980450962013c09e93830035013e1c9804509220b94269807b02ba0b1425c80a10372159c2b4828d0e9a01046e8805300ba060a022c035072600c42488025002601ec0c780450922007c35c8a03083a0144269804d0d7e13742bf8762806b0e4c018849100f6049401a804f01aa007c2f086b91406107402884d3299a031c053c57f10a629b45a6817f2501013e01a839309220094022c2e105ca0a9426986a1003212c400d8c75024e5f3a01ac04f072600d400c849105ca134c0348393066a01ec0c9828d0082014c022805d80f605742bf812500ba06b2029c2e5027a05ca022cf071e121a9c7854035806201ec092801f05820af499083f9083a017c44692810e8a3e3c1908e92804b01ec0c9818f0062009442a8cfb008a0a6415180a7006a06a2022c07b0326063c0188025023a01ec0c78025032600c442a8053054206a467d8297014e0d8c011804503a1029e45c8daf119e3e2a022c045035a01ec0c78025032600c4630857502ba159450d4053808a01ec0c9818f0062009442a80a70db631842ba815d023a06b402980a11435011603d8193031e00c4012811d006201ec0c9818f004a215405386db027a31840ae8125008a0a8c0a08c75003214a4093c127090904f606d849109a5011603d8193031e00c40128855014e1b6c630815d024a011414a8191001e14a405084d2808b01ec0c9818f0062009442a80a70db615d40ae82c518ea06ec1408259008a134c0bd8027119a018a022c4b90e1a162a012c1b9008a0a7414d802518ea05a43778484804b04f4022807b024a063c0ae829f053a0b940dc80250522134c2bf84b90ace15a40c18041035a22ec50d815a827b011414f829d05ca0284029c29109a5011603d8193031e00c4022803100f604940c7815d0326014a02ec0990a51014e634833300a5009602e81c500f60574012829d053e0a446e884d30972159c146874c804b00940e2818100f6064c0ae818f024a00c40298c692ee60cca02ec1c5030200c4172805c808b317c6928cc9041e319a012c29102163744022802500f6064c2df813d036107160c0807b032600c40c7811c836301ec0ae81250333622c3a6411da982079483a407b806207140e581a700f603a4332811c80f7072c0cc849109ee071401881b100820fe4b0a80e90b5216b4332801f00f6073406d88cb03024a0428d858b2cc90736020869502d6) (ReplayFast.packedGroup 6 0xe6c06384470a62040ca548b9f109607dc2ea86330e0500fe02e812d245e4a24055808f01e65dcc001803f088e16840f685310b92004c319924100da1c0a01fc05d025a48bc94480ab011e03ccbb98729038615c429a94a91066223c42584090a26040c0fb8b9f0baa1cd407f857f0a5221cc01f8989068652b2079c05d0cb2197c1f09262811f018c01a944901e6023a055c003028101760098143127e01740a281b1015605cc0bf814302d2086c96981990176081a0a2c14300061cb41de80c500d1050e02e80ab031e05140d68143005606c462880a8828b01740558173028a06440c78115012606a40e3806b280a4e3a0a2c05d02f607740558003035a0506015804529a902ae05593ad032102ae02e920b02fe05ec8ae884b109a183c0a0818f028602ac0d8414380ba05fc0018c11023f013c08f414180ba482c0bf817b22c603449d380fb033202eca2681f10de649b40d8405d80ba004a093c16102e217a4024913f06463f5a006c1350019010e2dd804281ef03dc19083231d421d1474f40f79f421d14359406f82f201bc2978401148e20c40fd8327104a1f9410c40cb8196039e0a2814302960b22065c021277e040437e86f702b1028e37d80ef014502e683983c32101003605480450e6a0032051c73501f1020e39a80a8807b05a40e18183007a020c073409181620fe405180e6810702ec238405d81060174048819d017224fc0b640b981724e7c0b740b984460fac04540918116482c00c81c1031a13fc0c9822307d50176041805d0122022a02ec58501721cb402e80c5035a00acb6180a8818b1cb40948169270650941de81e50562032c062405d80ba02e6045816f030e22740b681290172064497c8181032902e61cb81fc812313fc9d68191012205049854091a75a06440fe8397017206e2043c167072a0762041c09101ee04d405482230006011404183cb0115020e00c94d5032203fc39a822302ea020c1aa809d0e461a5c0108721010e1bcc39f8065068e48a4254816b03260e5c0934175869601ac322816b8d1a0632041c019044605dc0ba808302830e4c0fe40f78122022c0018093008a53540c8816b071203dc320928f1012078207bc93f02e9032e065814101ed08260658faa827b04f407b4135819604d407b40a981ee032c05441ab819606aa0d9c0cb036503e606580f88047032c01142038196080a00ac01501ed081e1c380f680b7016c07b420587de03da0f3c1e701ed07f624480f683f7517407b41f993a203da0fbc75501ed07ceb4d80f683e35edc07b41efab5e03da05cc0cb017107b644980f683cb032c25741e1920203da0edcbb901ed076649380f683af0fc407b41d592b603da0e9c75d01ed074695a80f6829f053c07b41cd912a03da0e5c0cb2769071e16c80f6838b19ec07b41bd8c9203da0ddc64b01ed06e60658b348363032c32141a9819618da0cec0cb159d066606586348327032c625419181961ffa0c7c0cb0c6106360658b30830f032c47e417f819618920bdc0cb0c4105e630180f682ef032c5be417581962bba0b9c0cb0ad505be0658ad282db032c53b416b860203da048c16b025a00ac9b781ad01ee032c9b782db26c205b46258091170105ae096802b26de05ac0d6416d8006027c1708389210105ae06583b90116037c1cb92f91d8e040c3ff4145a52e1bdc0a580ce804b03fc3a18111028a009403041658272038a0b1c3890115014e01a805282c3032c7b8415f82be216c83d415f9fd23e840fc8f7c82bb0a94007401d803a037a0a2c09d022200820a0c6a528dd04f63528668826b1a948d640a98d4a134a011c0a900450056352801482330464011412ba3ba008a093c175004502960528022824b0d7c17d411f92c6008a08ec35f02bd046e80e802281fb286401140d986be4d2206bc35f0d89006e1af801a818f0d7c35e40b986be1a6205ac35f1cd102ce1af8cf8814f45cc01140a1aae2008a04dc8910045023e0ea8022811b0d7c4ba408b8166008a034c3e50045018e9ab802280bb471c011405383a2008a027c7330045010617e8022806b05bc011401d8766008a007c04f00c60a5c00780010082011400e83ed0356179402e91a6803b00042be804f00c60a8402082e1008a1bec00e920b22b6589c01a820309ba259201ac11129f900760278063008a1cd400086fb0b32165c06c804105c2482c0458061023600040c087092d29003e018800e80030114015804f05ca000403182a1052e00c4022800f003a12c4011804100d200d414680a0806b1c5438495a300325d9401a81c68003013c03182970542014c02280311fb6442c80c9141224e417c71087eb0f2e00040eb913b21ce1c3c191914280f705140a6807080cf06b4015406380c601ec0298041009e0b94170804500ce023404782c501360ecc011802b0b0601140c880a70bb60b8c1fc80e915fa0582053c5db037a16d440f866901fe1c240b281988137011401581ad00320a44ad18099302a1c3c5a3408f84fe013a046c28d009d019e022804100ce00ac148818125f21732033c067009e014c02280410b5a1794015827f07f22bf407f80610a4e148c08888c30a12058a033c0450056060407481a70bca5d92029c04f05260a6c0dc804105ca01a41708045051a014cac68059011a01dc09a816d0142008c4cb81790706))) (q (ReplayFast.packedGroup 6 0xd6c27a805b0ad9001e001805d007e4e7c27a845700260004163801d05c215b4035922f03460f9c41b860d26de1df40ee804501de16dc8f589c48003104c02e803f08ae000c00081b5003e15b40038343004e16143be81dd0026009402185b7038e01bc0a580a2804f01740038343005a03ec01f801f0ada0d6c2b88027028e13d47c6806b0025009e01f801f007215b2003c0270002007c0168007007e15b422b81b502be37fc02185f9006e0164a728722804f000c000801f005a001c1fc803f0ada06d422b801d0e8a036424181250b62138402b8097004e21cc05781e9067e04f46748111066d015e02e803f003e00b43be835b2d32213c947856d021e04242db84f50c82004a016c03f003e15b40008003005a0a3c07b8056803f00040da864700ba00fc049835b013601cc2db8b9f129a0c7c00f407380064be437f94d5021e0114093401f80ba13941aa8401173e25340d98325219d0006039809300ba00fc00085b700e60d6c00f803101360d54100401f807e01cc0018457003a035400f808106aa18cc4fa808d067e01843c282af0ce6053a040c1df00e500060018073016200fc22b81dd29aa00c402f80010396520c00f4073800600fc22b801d0ada01cc2db81dd0a7a4be437f94d501d60474022805f0002007c18882ab025d01ce01f856d00e6150c07f80ab06b501ce02e803f0ada000c22b8073010204fc3a5874d0efa1bcc37b870914560d6c12d894d0b820404010919303d619fa040c03f0ada01cc22b801d0e621cbc05a80810e7e036404e88530bba1c82040c8e501ce311c04040b580ba000c01f840101560d6c905936f0efa13d4022834921bd01ce02e803f0ada000c0a88073016a028c1ad840102f24dbc3be8045226901ce039874a814701742b9801d007e1c9405a835b241624fc00980a309ea0f9c201860c816b00fc2b6915d109e4a3c00983570c8213d2055c05d22ba213c410852d080207ec009409d82961c8204dc03f013a026c2db86ff13c5026e02e809d01fe15c401f852d22ba2134307835501361bcc274944d2ec60ffc07d816509e9026e04e80ff0e41003609a809d00190146078818102b50106b4c805c807701742b88106805b071c009401d8006007402780e5004b017400c803f06b6482c2a1893f03ba1df49b780130e9213d41f385b7008a1bcc08a85730206031c9a7401d8006039402e802d0b0a00fc00e80ab2ac216dc8ae884d1052014407f8457019e000c3238571006a013c0da85bb00261204054808308ce15fc998809b090a052c010802500ca02d2016c0ab00a203fc00e803f08ae033c001803b036a16ec0e480430f0a1384378828f01620fe4020802700e2243c38a802c8157007406792f9083901460678003036e01742b88589109a20a400e803f2ac204642db401d8b0a00740548050803b033c01f801d07ce02ac00183f90e6a017407f80fb007e115c0018571051a060401c856d013a07d401094ef09e902ae0c080aa819f017401f80a1014e4ea437986ff0e121c2c38685b722ba2534426860f289a5664bb180fb07fe13d4071801300ca04e405ac71d038e15b2055c5850155020e09a8082807f017404580b5007e034c06b8121003201dc9d681430ae605640a2857f0e6a5adcc458113027e033a0acc05d007e482c05a819f011607b40a08446828b00fc90580b5033e022c2e492210ba9044e04580b5007e034c06b83570242006403b920b311604fc044852900c2354c6a180f90e120c646bc40898242000c1ab84e309c207240448b99011a23546af82a7053628aa06bc121003201dc90581010296000c07c800d00c201fc05988c281a700fc090835701a6531c752870102e1034e02e80b5007e050c2008003034e482c09a90f706ae43740c083171d9500fe045803f016a034c0d183d902ce035c00981d32246182440e8159112e48340c581890176044c2828511028a03bc381856103fd056601f80b501a6004c04581a301ae0f640e986090e5215e409d850f0a06022c05a803f01a6068c1ec9123103a004c0a2c205012613b2069c05d011600fc2a7857102824884304864507b102d6045803f016a48bc2a78c1125120f6205ac0b5003206fa05ac143038602d48ae884f1042006402e837f2426019408280d3010902d6045920b0cb2070c1ab921303ea02d20a1d20b0116168460881410812603430d414180ba15c423481cc827f06d437e874c81e7027c0d64061826a1c0c054403f807e004a02dc06b047500fe079805b025a00fc0d681692682086c05d80610cc617240e3806b03e25a2a030c13f040e17ea010c061008a0082079c05b025a00fc4e681ac80b7016c04540c780ca01b4065405b80ba0064001936f008a53543be8543007e004c0d18751018e15cc08180f301de039c02d809300361c6c32086f32a3e1eea079c05d020601b49d588310686180446c405b80ba00fc0d180f326de000c02294d5018e1ca400987510baa071402d87b925ae493c9bf932e80b704b4320809300b503ce9b78003008a535406380190efa150c0098115279e1f143e3860f251e03cc0658065271d03ce02e832d14ca0d0c3798a2e818f1ca401f8013034610240638115279e059c3e287c703ae1ff4947861b09b203ba055c135005500fe02e80ab000604b49179289011e1ca40799773007e) (q (ReplayFast.packedGroup 6 0x6009800d001600240018005023600041c98033000e038403686fb26de1df400a400580161df40028001001e0024005800305c20a8c1508295053602dc012801d1a7256f482890132236395c387807908b253ea007c00900160004194802500210016057800a8003002c01980530156002c02980b30006002c004800502aa04cc029800101f60b8400d803700d604c49478809003a0202002c77d00150006001800b001e00cc000804f005e018c095828704fe028405385950dda0014690802323c5000600580330156002c3be8003001200041a1803302aa01d43a7801d0102442c38880e1002b01140634001800200340058011803a56f2000c003001600cc0178063050e09fc05085950001003e2be800a801b0094004400b801a002c09483b90012004c01997cf01763c8a006c00b013e00240068413002600cc0078b8b003e1ca4008802500e100462098b8b001607143228b82801f00240098033006e01ac070801d002100364e6800b8016000c03381ad00325dcc3198060801704b4004c0090056002c006801514f2003c09d40158056002c00484131502022c0098033003a0232007c02b0016002404588e7001a077453d877d003a026a006c003001600ac0048a7d08262a040068a79000a0114a6a8a7b0116007c04a8012801b000c0a0811e8017000c00980330012002c49f8019013e19141dc80910f5a00ec9278ae300de2b5a005c0092bd2065c06280f2801300ac00980032416009c00a800b002e022c00480770222008400780a90afe0074026800d0e121c540e780d909c202b2007c077040606845a3810b00622e641ed4009a41604d4007920b026a001400a800b005a2cdc0048b39035600e200ac003003200fc00a8035014a121200ac03f241600b400c8137004e00740148135002900a600181c3126224b401980052342420475e8b3701ba00a4728848504fe0a3402580bf01da411c02487990fda548200ac00300ee482c013801d007e020c010804d25da005201fc0030032041424240278032009c9d39163038601543d840278006009c0588040804f00b4905805f298e2ce403f807d026a011c5798027007d0106001802d2416017ca638b3900321dd410e97e100822cdc054803902722bcc01390d1003a047a020c121241615fc0028083026a048c294403f80be43dc86e801d029205340314039807e14bc023809700b2027419284e8805b000c04580130072163442b87b7005a203c019920b08260104054801d00e64204170805b00350106001920b00ad00b6019819f003200f2015c02d0056004c03d8003002600cc2a580190082215c407804f00d20e4c0038343000600cc05883f90132017403280508057010c0c281ad0026000c016802b008a5354047807b803a021a016c0030086061401681ad00ce0114a6a808f008600b400980330826028c571400d800604d409c800c805b104c001802d00af00141fc81350106152c00c808b02420d5c030988b09c6158409f808501ea035c044402d802600b40198c550146022a016c0330186022c0168167003a015a021d39f008600cc009404380f6022c0b380a30006004c37d920b12264dbc3be80ef008a2b6c065804301862e3ca32407b8116000c9058019003a4dbc0ee8093002601148f5807b15be2a540238e0281670074aee40af806602ae00e95c2800302e400040a387d60002043c0870001017638e805c813b20ac02e409b83c6017204bc1e700b902560fe8000811b07e4000408183e6000203dc1ef000101ce0ed800080e3297c000406f83aa000202dc1d1000101669ff805c80af5624000404788020172021c46900b900fe2b9805c807315c402e403786960002019c223000100b61ca8000804f0d140004025868e000200fc397000100461ea8000800f0f4c0004005800e036c00280030161001600281ff08ea158400c88cd0e05001e00380050e6a01dc00881a1034a5e6c03d802a8023001403b87350022082407c401180060fe40028153168e137403b87350afe03e402f8019002202640be85f7122e02545a6400f833e00aa002cc51000900265a394c7021a066a002c01900260024068920b000a4eb40008003034e003c1c9816300ba000411190f708022ce42b897a4801f000c0ab800100ba0e2487690f7072e100459e40098c8a001e9b78066800b004c01581810012001c002800305110016000805d0446420484e8e9b037600c40588317064a41cc8508c6519720012004d44b000f001c03a8008800f000401581810012000c003800f02ba011c00f856700d20e541c490ec803f07fc25980e9034e146c2f29280801300040158223210200247cc40078002088c0038f99210200ac004c18106423a6a003c003000e0a3402e80010056000c111801f21ee3efc728804907e606bc01980c1017a06f40c0827f1d7a411c12987eb0012045c18d87cb0115007e015801d0006032401a818101fa01c200ec3890001001e00080bb0446001c1ca81670af5001e15080528003000400397f900ba007c003920b0026007401f8413275a0d6c1f3860d0b6e059c2969724803f104c0038001003a0484066801f01661c0a00fc05d000e482c01f835b2d32215c3db884f1042004c00082c70a66000c170856d040a10c40fd400780ba004c00082c7007e001c00182e10826) (ReplayFast.packedGroup 0 0x5800900020f8c06f83930346004c0198019007a1ecc4058025000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40368 : (runProg 6 (evenMask 217) (s40368,get4 s40368 0) p40368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h40 h64 h70 h72 h78 h87 h90 h91 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3599,Z7526,(R u1 Z3 1)⟩,⟨Z998,(R Z4775 u72 72),Z998,Z998⟩,⟨Z1742,Z5749,Z1742,Z1742⟩,⟨Z2628,(R Z6848 u94 94),Z2628,Z2628⟩⟩,⟨⟨Z177,Z3832,(R (R Z7654 u40 40) u94 94),Z177⟩,⟨Z1125,Z4936,Z1125,Z1125⟩,⟨(R (R Z1967 u6 6) u40 40),(R Z6146 u40 40),(R (R Z1967 u6 6) u40 40),(R (R Z1967 u6 6) u40 40)⟩,⟨Z2808,Z7200,Z2808,Z2808⟩⟩,⟨⟨Z474,Z4096,(R (R Z7781 u64 64) u94 94),Z474⟩,⟨(R u26 Z1308 26),Z5215,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2212 43),(R Z6426 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z2986 124),(R (R Z7323 u16 16) u94 94),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4536,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R Z1515 u94 94),Z5396,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6694,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3304 126),Z7412,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,Z7568,(R u65 Z30 65)⟩,⟨Z1019,(R Z4798 u72 72),Z1019,Z1019⟩,⟨(R u43 Z1789 43),Z5774,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2670,(R Z6872 u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3974 u72 72),(R Z7676 u40 40),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1182 87),Z4961,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R Z2021 u40 40),(R Z6232 u64 64),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R u87 Z2833 87),(R Z7237 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4214,(R Z7803 u40 40),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u26 Z1324 26),Z5273,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2234 107),(R Z6470 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R (R Z7342 u16 16) u64 64),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u78 Z806 78),Z4576,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1601,Z5465,Z1601,Z1601⟩,⟨(R u49 Z2495 49),(R Z6772 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R Z7433 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3715,(R Z7596 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,(R Z4859 u72 72),Z1035,Z1035⟩,⟨Z1867,Z5813,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R Z7081 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z305,(R Z4012 u72 72),(R (R Z7704 u64 64) u94 94),Z305⟩,⟨(R u87 Z1198 87),Z5020,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2080,(R (R Z6292 u16 16) u64 64),Z2080,Z2080⟩,⟨Z2873,(R Z7261 u94 94),Z2873,Z2873⟩⟩,⟨⟨Z597,Z4270,(R (R Z7841 u40 40) u64 64),Z597⟩,⟨(R (R u91 Z1412 91) u123 123),Z5309,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u107 Z2273 107),Z6542,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3186 126),(R (R (R Z7364 u16 16) u40 40) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4648,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1625,Z5493,Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z6789,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3439,(R Z7456 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,Z7623,(R u65 Z127 65)⟩,⟨(R u87 Z1083 87),(R Z4889 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1887,Z5972,Z1887,Z1887⟩,⟨(R u126 Z2771 126),(R Z7171 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R Z4046 u72 72),(R Z7755 u40 40),(R (R Z374 u6 6) u16 16)⟩,⟨(R u87 Z1228 87),Z5047,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6344,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2891,(R Z7302 u16 16),Z2891,Z2891⟩⟩,⟨⟨Z618,Z4350,Z618,Z618⟩,⟨Z1467,Z5372,Z1467,Z1467⟩,⟨(R u109 Z2322 109),(R (R Z6597 u64 64) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3246,(R (R Z7386 u16 16) u40 40),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z968 87),(R Z4734 u72 72),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1669,Z5720,Z1669,Z1669⟩,⟨(R u113 Z2554 113),Z6814,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3506,Z7483,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7533 u40 40) u94 94),(R u1 Z18 1)⟩,⟨Z1002,(R Z4779 u72 72),Z1002,Z1002⟩,⟨Z1756,Z5756,Z1756,Z1756⟩,⟨Z2651,(R Z6852 u94 94),Z2651,Z2651⟩⟩,⟨⟨Z187,Z3866,(R Z7658 u94 94),Z187⟩,⟨(R u70 Z1133 70),Z4943,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1975,(R Z6168 u64 64),Z1975,Z1975⟩,⟨(R u87 Z2817 87),Z7216,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u78 Z496 78),Z4104,(R (R Z7785 u40 40) u94 94),(R u78 Z496 78)⟩,⟨(R u26 Z1312 26),Z5221,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2217 43),Z6438,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3089 124),(R Z7328 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4552,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1520 26),Z5408,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6735,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 Z3308 124),(R Z7417 u40 40),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7573,(R u1 Z37 1)⟩,⟨Z1023,(R Z4806 u72 72),Z1023,Z1023⟩,⟨(R u107 Z1827 107),Z5782,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u124 Z2674 124),(R Z6880 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3983 u72 72),Z7683,(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),Z5003,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2028,(R Z6248 u16 16),Z2028,Z2028⟩,⟨Z2844,Z7244,Z2844,Z2844⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4228,Z7808,(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1387 91),Z5280,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6478,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u45 Z3121 45),(R (R Z7347 u16 16) u40 40),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u78 Z816 78),Z4594,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u87 Z1606 87),Z5469,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2508 113),(R Z6777 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z7440,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R Z7600 u94 94),Z88⟩,⟨Z1040,(R Z4863 u72 72),Z1040,Z1040⟩,⟨Z1874,Z5827,Z1874,Z1874⟩,⟨Z2737,Z7108,Z2737,Z2737⟩⟩,⟨⟨(R Z324 u23 23),(R Z4019 u72 72),Z7728,(R Z324 u23 23)⟩,⟨Z1212,Z5025,Z1212,Z1212⟩,⟨Z2087,Z6302,Z2087,Z2087⟩,⟨Z2877,(R Z7271 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z605,Z4280,(R Z7850 u64 64),Z605⟩,⟨(R u26 Z1427 26),Z5319,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2277 107),(R Z6568 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R Z7368 u16 16) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4672,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1636,Z5499,Z1636,Z1636⟩,⟨(R u49 Z2525 49),Z6794,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3464,(R (R Z7460 u64 64) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z154,Z3810,Z7633,Z154⟩,⟨Z1097,(R Z4897 u72 72),Z1097,Z1097⟩,⟨(R u45 Z1892 45),Z5984,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2775 126),(R Z7177 u16 16),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4056,Z7764,(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1234 87),Z5197,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2176,Z6356,Z2176,Z2176⟩,⟨Z2916,(R Z7308 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4366,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1487,Z5376,Z1487,Z1487⟩,⟨(R u109 Z2326 109),(R Z6606 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3262 u123 123),(R (R Z7391 u16 16) u64 64),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R Z4741 u72 72),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R Z1674 u94 94),Z5727,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u113 Z2558 113),(R Z6823 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3519,(R Z7488 u64 64),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R Z7537 u94 94),(R u65 Z22 65)⟩,⟨Z1006,(R Z4788 u72 72),Z1006,Z1006⟩,⟨Z1772,Z5762,Z1772,Z1772⟩,⟨(R u124 Z2659 124),(R Z6857 u40 40),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z191,Z3881,Z7663,Z191⟩,⟨(R Z1143 u94 94),Z4947,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u70 Z1982 70),Z6186,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2821,Z7225,Z2821,Z2821⟩⟩,⟨⟨(R Z509 u90 90),Z4108,(R Z7789 u94 94),(R Z509 u90 90)⟩,⟨(R u26 Z1316 26),Z5262,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2223 43),Z6450,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3094 124),(R Z7332 u16 16),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z756,Z4560,Z756,Z756⟩,⟨(R (R Z1543 u14 14) u62 62),Z5455,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨Z2479,(R Z6758 u40 40),Z2479,Z2479⟩,⟨Z3319,Z7424,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7578,(R u1 Z44 1)⟩,⟨Z1027,(R Z4812 u72 72),Z1027,Z1027⟩,⟨Z1841,Z5796,Z1841,Z1841⟩,⟨(R u49 Z2694 49),(R Z7053 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R Z3988 u72 72),Z7693,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1190 87),Z5007,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,(R (R Z6260 u16 16) u94 94),Z2043,Z2043⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7251 u40 40),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),Z4235,(R Z7819 u40 40),(R Z586 u16 16)⟩,⟨(R u91 Z1392 91),Z5287,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u43 Z2246 43),(R Z6490 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7355 u16 16),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u91 Z1611 91),Z5476,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2512 113),Z6781,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3394,(R Z7447 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R (R Z7604 u64 64) u94 94),(R u1 Z92 1)⟩,⟨(R Z1064 u23 23),(R Z4869 u72 72),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1879,Z5842,Z1879,Z1879⟩,⟨Z2757,(R (R Z7139 u40 40) u94 94),Z2757,Z2757⟩⟩,⟨⟨Z341,(R Z4024 u72 72),(R (R Z7735 u40 40) u94 94),Z341⟩,⟨Z1216,Z5032,Z1216,Z1216⟩,⟨(R Z2098 u72 72),(R Z6314 u94 94),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2881,(R Z7293 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z610,Z4326,Z610,Z610⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5323,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u45 Z2301 45),(R (R Z6578 u40 40) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R Z7375 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z934 u90 90),Z4680,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5709,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6800 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3489,(R Z7468 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z161,Z3817,Z7644,Z161⟩,⟨Z1104,Z4926,Z1104,Z1104⟩,⟨(R u109 Z1924 109),Z6012,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u126 Z2780 126),(R Z7183 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,(R Z7772 u94 94),(R u65 Z434 65)⟩,⟨(R Z1253 u72 72),Z5201,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2180,Z6384,Z2180,Z2180⟩,⟨(R Z2942 u123 123),(R (R Z7314 u16 16) u40 40),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u109 Z657 109),Z4518,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,Z5382,Z1503,Z1503⟩,⟨(R u45 Z2331 45),(R Z6632 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3293 126),Z7399,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z990,(R Z4745 u72 72),Z990,Z990⟩,⟨Z1678,Z5733,Z1678,Z1678⟩,⟨(R u49 Z2588 49),(R Z6830 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3533,Z7501,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7556 u40 40) u64 64),(R u65 Z26 65)⟩,⟨Z1015,(R Z4792 u72 72),Z1015,Z1015⟩,⟨Z1780,Z5768,Z1780,Z1780⟩,⟨Z2664,(R Z6868 u64 64),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R Z7672 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1178 87),Z4956,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1996,(R Z6212 u40 40),Z1996,Z1996⟩,⟨(R u87 Z2828 87),(R Z7229 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z530 43),Z4194,(R (R Z7793 u64 64) u94 94),(R u43 Z530 43)⟩,⟨(R u26 Z1320 26),Z5269,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2227 107),(R Z6460 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3098 124),(R (R Z7337 u16 16) u40 40),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z774,Z4568,Z774,Z774⟩,⟨Z1582,Z5459,Z1582,Z1582⟩,⟨(R Z2483 u110 110),(R Z6768 u16 16),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3325,(R Z7428 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R Z7587 u64 64),(R u65 Z64 65)⟩,⟨Z1031,(R Z4853 u72 72),Z1031,Z1031⟩,⟨(R Z1862 u40 40),Z5802,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2713 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(R Z4007 u72 72),(R Z7698 u94 94),(R (R u70 Z296 70) u72 72)⟩,⟨(R u87 Z1194 87),Z5013,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2048,(R Z6276 u16 16),Z2048,Z2048⟩,⟨Z2869,(R Z7257 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R Z591 u16 16),Z4250,(R Z7834 u40 40),(R Z591 u16 16)⟩,⟨(R (R u91 Z1408 91) u123 123),Z5298,(R (R u91 Z1408 91) u123 123),(R (R u91 Z1408 91) u123 123)⟩,⟨(R u107 Z2269 107),Z6528,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3147 109),(R Z7360 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4626,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5482,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2516 113),Z6785,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R Z7452 u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7618 u40 40),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R Z4875 u72 72),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1883,Z5853,Z1883,Z1883⟩,⟨Z2763,(R Z7152 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R u87 Z345 87),(R Z4031 u72 72),(R (R Z7740 u64 64) u94 94),(R u87 Z345 87)⟩,⟨Z1220,Z5038,Z1220,Z1220⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6330,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2885,(R Z7297 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z614,Z4332,Z614,Z614⟩,⟨(R u124 Z1457 124),Z5365,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2312 45),(R Z6586 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4706,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1658,Z5713,Z1658,Z1658⟩,⟨(R u113 Z2550 113),Z6806,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3498,(R Z7477 u40 40),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z166,Z3826,Z7650,Z166⟩,⟨Z1113,Z4930,Z1113,Z1113⟩,⟨Z1943,Z6104,Z1943,Z1943⟩,⟨Z2792,Z7191,Z2792,Z2792⟩⟩,⟨⟨Z455,Z4086,(R Z7777 u94 94),Z455⟩,⟨(R u91 Z1293 91),Z5211,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R Z2203 u110 110),Z6410,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z2975 124),(R (R Z7319 u16 16) u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4528,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1509,Z5389,Z1509,Z1509⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6668 u40 40),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3298,(R Z7405 u40 40),Z3298,Z3298⟩⟩,⟨⟨Z994,(R Z4768 u72 72),Z994,Z994⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5739,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2605 113),Z6840,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3551,(R Z7511 u64 64),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7530 u64 64),(R u1 Z4 1)⟩,⟨Z999,(R Z4776 u72 72),Z999,Z999⟩,⟨Z1745,Z5753,Z1745,Z1745⟩,⟨Z2647,(R Z6849 u94 94),Z2647,Z2647⟩⟩,⟨⟨Z181,Z3835,(R Z7655 u94 94),Z181⟩,⟨(R u70 Z1127 70),Z4937,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R (R Z1969 u6 6) u40 40),(R Z6148 u40 40),(R (R Z1969 u6 6) u40 40),(R (R Z1969 u6 6) u40 40)⟩,⟨(R Z2809 u23 23),(R Z7201 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u26 Z475 26),Z4098,(R (R Z7782 u40 40) u94 94),(R u26 Z475 26)⟩,⟨(R u26 Z1309 26),Z5216,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2213 43),(R Z6428 u40 40),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z2989 126),(R Z7324 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4538,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R Z1516 u94 94),Z5398,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6700 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3305 126),Z7413,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7569 u94 94),(R u65 Z31 65)⟩,⟨Z1020,(R Z4802 u72 72),Z1020,Z1020⟩,⟨(R u107 Z1815 107),Z5775,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2671 124),(R (R Z6873 u40 40) u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3975 u72 72),(R (R Z7677 u40 40) u64 64),(R u65 Z232 65)⟩,⟨(R u87 Z1183 87),Z4962,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2022,(R Z6234 u16 16),Z2022,Z2022⟩,⟨Z2834,Z7238,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z551 107),Z4216,(R Z7804 u40 40),(R u107 Z551 107)⟩,⟨(R u26 Z1325 26),Z5276,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2235 107),(R Z6472 u40 40),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z7343 u16 16),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u78 Z807 78),Z4586,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1602,Z5466,Z1602,Z1602⟩,⟨(R u49 Z2505 49),(R (R Z6773 u16 16) u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,Z7434,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R Z7597 u94 94),(R u65 Z69 65)⟩,⟨Z1037,(R Z4860 u72 72),Z1037,Z1037⟩,⟨Z1869,Z5817,Z1869,Z1869⟩,⟨(R u113 Z2726 113),(R Z7086 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,(R Z4014 u72 72),Z7708,Z309⟩,⟨(R u87 Z1199 87),Z5022,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2081,Z6296,Z2081,Z2081⟩,⟨Z2874,(R Z7263 u94 94),Z2874,Z2874⟩⟩,⟨⟨Z599,Z4272,(R (R Z7842 u40 40) u64 64),Z599⟩,⟨Z1413,Z5316,Z1413,Z1413⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6548 u40 40),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u126 Z3189 126),(R (R Z7365 u16 16) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z906,Z4650,Z906,Z906⟩,⟨Z1626,Z5494,Z1626,Z1626⟩,⟨Z2522,Z6791,Z2522,Z2522⟩,⟨Z3460,(R Z7457 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3795,Z7627,Z139⟩,⟨Z1093,(R Z4890 u72 72),Z1093,Z1093⟩,⟨Z1888,Z5976,Z1888,Z1888⟩,⟨Z2772,(R Z7173 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),(R Z4047 u72 72),(R Z7756 u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨(R u87 Z1229 87),Z5050,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6346 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2892,(R Z7303 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u45 Z631 45),Z4352,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1468,Z5373,Z1468,Z1468⟩,⟨(R u109 Z2323 109),(R (R Z6598 u64 64) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u123 123),(R (R (R Z7387 u16 16) u40 40) u64 64),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4735 u72 72),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1671,Z5721,Z1671,Z1671⟩,⟨(R u113 Z2555 113),Z6819,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3512,Z7484,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R Z7534 u94 94),(R u65 Z19 65)⟩,⟨Z1003,(R Z4780 u72 72),Z1003,Z1003⟩,⟨Z1768,Z5757,Z1768,Z1768⟩,⟨(R Z2652 u60 60),(R Z6853 u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z188 u72 72),Z3868,(R (R Z7659 u64 64) u94 94),(R Z188 u72 72)⟩,⟨Z1134,Z4944,Z1134,Z1134⟩,⟨(R u70 Z1976 70),Z6174,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2818,Z7217,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z498 78),Z4105,(R (R (R Z7786 u40 40) u64 64) u94 94),(R u78 Z498 78)⟩,⟨(R u26 Z1313 26),Z5258,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2218 43),Z6442,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z3090 124),(R Z7329 u16 16),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4554,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1521,Z5411,Z1521,Z1521⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6739 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3309 124),Z7418,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,Z7574,(R u1 Z38 1)⟩,⟨Z1024,(R Z4807 u72 72),Z1024,Z1024⟩,⟨(R u107 Z1828 107),Z5785,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2677,(R Z6883 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z3984 u72 72),(R Z7684 u64 64),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1187 87),Z5004,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2029,(R Z6252 u16 16),Z2029,Z2029⟩,⟨Z2847,Z7246,Z2847,Z2847⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4232,Z7809,(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1388 91),Z5281,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨(R u45 Z3125 45),(R Z7348 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u78 Z819 78),Z4598,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1607 87),Z5472,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2509 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3388,Z7442,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R Z7601 u94 94),(R u1 Z89 1)⟩,⟨Z1042,(R Z4864 u72 72),Z1042,Z1042⟩,⟨Z1875,Z5831,Z1875,Z1875⟩,⟨Z2750,(R Z7109 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R Z325 u23 23),(R Z4020 u72 72),(R Z7732 u64 64),(R Z325 u23 23)⟩,⟨Z1213,Z5028,Z1213,Z1213⟩,⟨Z2089,Z6304,Z2089,Z2089⟩,⟨Z2878,(R Z7272 u40 40),Z2878,Z2878⟩⟩,⟨⟨Z606,Z4296,Z606,Z606⟩,⟨Z1430,Z5320,Z1430,Z1430⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6572 u94 94),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4674,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1646 u16 16),Z5502,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2526 49),Z6796,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3465,Z7463,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z158,Z3811,(R Z7634 u94 94),Z158⟩,⟨Z1099,(R Z4900 u72 72),Z1099,Z1099⟩,⟨(R u45 Z1898 45),(R Z5994 u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2776,(R Z7178 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z379 u6 6) u16 16) u40 40),Z4060,(R Z7769 u94 94),(R (R (R Z379 u6 6) u16 16) u40 40)⟩,⟨(R u87 Z1236 87),Z5198,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2177,Z6364,Z2177,Z2177⟩,⟨(R u113 Z2924 113),(R Z7309 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4368,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1488,Z5377,Z1488,Z1488⟩,⟨(R u109 Z2327 109),(R Z6608 u40 40),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3263 u123 123),(R (R Z7394 u16 16) u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R Z4742 u72 72),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R Z1675 u94 94),Z5728,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨Z2574,Z6824,Z2574,Z2574⟩,⟨Z3521,Z7489,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7538 u64 64) u94 94),(R u65 Z23 65)⟩,⟨Z1007,(R Z4789 u72 72),Z1007,Z1007⟩,⟨Z1775,Z5763,Z1775,Z1775⟩,⟨Z2661,Z6858,Z2661,Z2661⟩⟩,⟨⟨(R Z192 u72 72),Z3882,Z7664,(R Z192 u72 72)⟩,⟨(R u87 Z1175 87),Z4948,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1985 70),Z6196,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u87 Z2822 87),(R Z7226 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z512,Z4118,(R (R Z7790 u64 64) u94 94),Z512⟩,⟨(R u26 Z1317 26),Z5263,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2224 43),Z6454,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3095 124),(R Z7333 u16 16),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z758,Z4562,Z758,Z758⟩,⟨Z1572,Z5456,Z1572,Z1572⟩,⟨Z2480,(R Z6764 u16 16),Z2480,Z2480⟩,⟨Z3320,(R Z7425 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R Z7579 u94 94),(R u1 Z45 1)⟩,⟨Z1028,(R Z4849 u72 72),Z1028,Z1028⟩,⟨Z1853,Z5797,Z1853,Z1853⟩,⟨(R u49 Z2700 49),(R Z7057 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z3990 u72 72),Z7695,(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1191 87),Z5008,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2044,(R Z6262 u16 16),Z2044,Z2044⟩,⟨(R (R Z2866 u40 40) u64 64),Z7253,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4236,(R (R Z7822 u40 40) u64 64),(R Z587 u16 16)⟩,⟨(R u91 Z1394 91),Z5288,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2247 43),(R Z6492 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7356 u16 16) u40 40),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4608,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1612 87),Z5477,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2513 113),Z6782,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3395,Z7448,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3762,Z7608,(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R Z4870 u72 72),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1880,Z5843,Z1880,Z1880⟩,⟨(R Z2759 u62 62),(R Z7140 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4026 u72 72),(R Z7736 u94 94),(R u87 Z342 87)⟩,⟨Z1217,Z5035,Z1217,Z1217⟩,⟨(R Z2099 u72 72),(R Z6316 u94 94),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2882,(R Z7294 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z611,Z4327,Z611,Z611⟩,⟨(R u91 Z1447 91),Z5326,(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u45 Z2309 45),(R (R Z6580 u40 40) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3229,(R (R Z7376 u16 16) u64 64),Z3229,Z3229⟩⟩,⟨⟨Z936,Z4692,Z936,Z936⟩,⟨(R (R Z1650 u16 16) u64 64),Z5710,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),Z6801,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3491,(R Z7473 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z162,Z3818,(R Z7646 u40 40),Z162⟩,⟨Z1106,Z4927,Z1106,Z1106⟩,⟨(R u109 Z1930 109),Z6014,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2783,(R Z7186 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z440 65),Z4080,(R Z7774 u94 94),(R u65 Z440 65)⟩,⟨Z1254,Z5203,Z1254,Z1254⟩,⟨Z2197,Z6402,Z2197,Z2197⟩,⟨Z2946,(R Z7315 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),Z4520,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1505,Z5383,Z1505,Z1505⟩,⟨(R u45 Z2334 45),Z6638,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3295 124),Z7401,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z991,(R Z4746 u72 72),Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5734,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2590 49),(R Z6833 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3545,Z7502,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z7557,(R u65 Z27 65)⟩,⟨Z1016,(R Z4793 u72 72),Z1016,Z1016⟩,⟨Z1781,Z5769,Z1781,Z1781⟩,⟨(R u124 Z2665 124),(R Z6869 u40 40),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z3895 u72 72),(R Z7673 u40 40),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u87 Z1179 87),Z4957,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2017 u40 40),Z6214,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u87 Z2829 87),(R Z7232 u40 40),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4196,(R (R Z7795 u64 64) u94 94),(R u107 Z542 107)⟩,⟨(R u26 Z1321 26),Z5270,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2228 107),Z6464,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7338 u16 16),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z775,Z4570,Z775,Z775⟩,⟨Z1588,Z5460,Z1588,Z1588⟩,⟨(R Z2484 u110 110),(R Z6769 u16 16),(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨Z3328,Z7429,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R Z7588 u94 94),(R u65 Z65 65)⟩,⟨Z1032,(R Z4854 u72 72),Z1032,Z1032⟩,⟨(R Z1863 u40 40),Z5803,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2714 113),Z7069,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,(R Z4008 u72 72),(R (R Z7699 u40 40) u94 94),Z300⟩,⟨(R u87 Z1195 87),Z5014,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2076,(R Z6278 u16 16),Z2076,Z2076⟩,⟨Z2870,(R Z7258 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z592,Z4252,(R (R Z7836 u40 40) u64 64),Z592⟩,⟨(R (R u91 Z1409 91) u123 123),Z5299,(R (R u91 Z1409 91) u123 123),(R (R u91 Z1409 91) u123 123)⟩,⟨(R u107 Z2270 107),(R Z6534 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),(R (R Z7361 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4628,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5487,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2517 113),Z6786,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3433,(R Z7453 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3767,(R Z7619 u40 40),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R Z4877 u72 72),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1884,Z5859,Z1884,Z1884⟩,⟨Z2764,(R Z7157 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u87 Z346 87),(R Z4032 u72 72),(R Z7747 u64 64),(R u87 Z346 87)⟩,⟨Z1221,Z5041,Z1221,Z1221⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6332,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2886,(R (R Z7298 u16 16) u94 94),Z2886,Z2886⟩⟩,⟨⟨Z615,Z4336,Z615,Z615⟩,⟨(R u124 Z1458 124),Z5366,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2319 109),(R Z6588 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3236 u64 64),(R (R Z7383 u16 16) u40 40),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z960 u27 27),Z4708,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1659,Z5716,Z1659,Z1659⟩,⟨(R u113 Z2551 113),(R Z6809 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3500,(R (R Z7478 u40 40) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z167,Z3829,(R Z7651 u64 64),Z167⟩,⟨(R Z1119 u6 6),Z4931,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R Z1964 u40 40),(R Z6108 u16 16),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2795,Z7192,Z2795,Z2795⟩⟩,⟨⟨Z459,Z4088,(R Z7778 u94 94),Z459⟩,⟨(R u91 Z1296 91),Z5212,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R Z2204 u110 110),(R Z6414 u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z2978 126),(R Z7320 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u78 Z698 78),Z4530,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1510,Z5391,Z1510,Z1510⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6670 u40 40) u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u126 (R u124 Z3301 124) 126),Z7406,(R u126 (R u124 Z3301 124) 126),(R u126 (R u124 Z3301 124) 126)⟩⟩,⟨⟨Z995,(R Z4769 u72 72),Z995,Z995⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5742,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6842 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,(R Z7513 u94 94),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R Z7531 u94 94),(R u1 Z8 1)⟩,⟨Z1000,(R Z4777 u72 72),Z1000,Z1000⟩,⟨Z1754,Z5754,Z1754,Z1754⟩,⟨(R Z2649 u60 60),(R (R Z6850 u40 40) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z182,Z3854,(R Z7656 u94 94),Z182⟩,⟨Z1128,Z4941,Z1128,Z1128⟩,⟨Z1972,Z6156,Z1972,Z1972⟩,⟨(R Z2810 u23 23),(R Z7206 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u78 Z486 78),Z4100,(R (R Z7783 u40 40) u94 94),(R u78 Z486 78)⟩,⟨(R u26 Z1310 26),Z5217,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2214 43),Z6430,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),(R (R Z7326 u16 16) u40 40),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z724,Z4540,Z724,Z724⟩,⟨(R Z1517 u94 94),Z5403,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩,⟨(R u126 Z3306 126),(R Z7414 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3660,Z7570,(R u65 Z32 65)⟩,⟨Z1021,(R Z4803 u72 72),Z1021,Z1021⟩,⟨(R u107 Z1818 107),Z5778,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u124 Z2672 124),Z6874,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3976 u72 72),Z7678,(R u65 Z233 65)⟩,⟨(R u87 Z1184 87),Z4965,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2025,(R Z6236 u16 16),Z2025,Z2025⟩,⟨Z2840,(R Z7239 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4220,(R Z7805 u40 40),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u26 Z1326 26),Z5278,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2237 107),Z6474,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,(R (R Z7344 u16 16) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z809,Z4588,Z809,Z809⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5467,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u113 Z2506 113),(R Z6774 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7435 u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7598 u94 94),(R u65 Z70 65)⟩,⟨Z1038,(R Z4861 u72 72),Z1038,Z1038⟩,⟨Z1870,Z5823,Z1870,Z1870⟩,⟨Z2731,(R Z7098 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u23 23),(R Z4015 u72 72),(R Z7711 u64 64),(R Z321 u23 23)⟩,⟨(R u87 Z1200 87),Z5023,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2083,Z6298,Z2083,Z2083⟩,⟨Z2875,(R (R Z7264 u64 64) u94 94),Z2875,Z2875⟩⟩,⟨⟨Z602,Z4274,(R Z7845 u64 64),Z602⟩,⟨(R u26 Z1424 26),Z5317,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2275 107),Z6554,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3195 126),(R (R Z7366 u16 16) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z921,Z4652,Z921,Z921⟩,⟨Z1627,Z5495,Z1627,Z1627⟩,⟨(R u49 Z2523 49),(R Z6792 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3462,(R Z7458 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7628,Z141⟩,⟨Z1095,(R Z4893 u72 72),Z1095,Z1095⟩,⟨Z1889,Z5978,Z1889,Z1889⟩,⟨Z2773,(R Z7174 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),(R Z4048 u72 72),(R Z7757 u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨(R u87 Z1231 87),Z5053,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2155,(R Z6348 u64 64),Z2155,Z2155⟩,⟨Z2893,(R Z7305 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u45 Z633 45),Z4354,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1471,Z5374,Z1471,Z1471⟩,⟨(R u109 Z2324 109),(R (R Z6599 u64 64) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3260 u123 123),(R Z7388 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u91 Z970 91),(R Z4736 u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1672 u94 94),Z5724,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2556 113),(R Z6820 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3515,(R Z7485 u64 64),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7535 u94 94),(R u65 Z20 65)⟩,⟨Z1004,(R Z4783 u72 72),Z1004,Z1004⟩,⟨Z1770,Z5760,Z1770,Z1770⟩,⟨(R Z2653 u60 60),(R Z6854 u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z189 u72 72),Z3875,(R Z7661 u40 40),(R Z189 u72 72)⟩,⟨(R u70 Z1137 70),Z4945,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u70 Z1979 70),Z6176,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2819,(R Z7218 u94 94),Z2819,Z2819⟩⟩,⟨⟨Z500,Z4106,(R Z7787 u94 94),Z500⟩,⟨(R u26 Z1314 26),Z5259,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2221 43),(R Z6446 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3091 124),(R Z7330 u16 16),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4556,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1524 26),Z5414,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6747 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7576,(R u1 Z39 1)⟩,⟨Z1025,(R Z4808 u72 72),Z1025,Z1025⟩,⟨Z1833,Z5790,Z1833,Z1833⟩,⟨(R u49 Z2682 49),Z7042,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z3986 u72 72),(R Z7686 u64 64),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1188 87),Z5005,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2032,(R Z6256 u16 16),Z2032,Z2032⟩,⟨Z2853,(R Z7247 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z565,Z4233,Z7812,Z565⟩,⟨(R u91 Z1389 91),Z5284,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2243 43),Z6484,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7351 u16 16),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z828 u72 72),Z4600,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5474,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2510 113),Z6779,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3392,(R Z7443 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R Z7602 u94 94),(R u1 Z90 1)⟩,⟨Z1050,(R Z4867 u72 72),Z1050,Z1050⟩,⟨Z1876,Z5834,Z1876,Z1876⟩,⟨(R Z2755 u62 62),(R Z7117 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4022 u72 72),(R Z7733 u94 94),(R Z326 u23 23)⟩,⟨Z1214,Z5030,Z1214,Z1214⟩,⟨Z2092,Z6308,Z2092,Z2092⟩,⟨Z2879,(R (R Z7282 u40 40) u64 64),Z2879,Z2879⟩⟩,⟨⟨Z608,Z4312,Z608,Z608⟩,⟨(R u91 Z1444 91),Z5321,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u45 Z2299 45),(R Z6574 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7371 u16 16) u40 40),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z932,Z4676,Z932,Z932⟩,⟨(R Z1647 u64 64),Z5505,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2527 49),(R Z6797 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,Z7464,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z7641,Z159⟩,⟨Z1100,Z4921,Z1100,Z1100⟩,⟨(R u45 Z1899 45),(R Z5996 u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2777 126),(R (R Z7179 u16 16) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z406,Z4062,(R (R Z7770 u40 40) u94 94),Z406⟩,⟨Z1240,Z5199,Z1240,Z1240⟩,⟨Z2178,(R Z6366 u94 94),Z2178,Z2178⟩,⟨(R u113 Z2928 113),(R Z7310 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4514,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1489,Z5378,Z1489,Z1489⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z6626 u64 64),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 (R u124 Z3291 124) 126),(R (R Z7397 u16 16) u64 64),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩,⟨⟨(R u87 Z981 87),(R Z4743 u72 72),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1676,Z5731,Z1676,Z1676⟩,⟨(R u49 Z2576 49),Z6825,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3524,(R Z7492 u94 94),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7541,(R u65 Z24 65)⟩,⟨Z1008,(R Z4790 u72 72),Z1008,Z1008⟩,⟨Z1778,Z5764,Z1778,Z1778⟩,⟨(R u124 Z2662 124),(R Z6862 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z193 u72 72),Z3884,(R Z7667 u40 40),(R Z193 u72 72)⟩,⟨(R u87 Z1176 87),Z4951,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u70 Z1988 70),(R Z6198 u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u87 Z2823 87),Z7227,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4120,(R Z7791 u94 94),(R u43 Z519 43)⟩,⟨(R u26 Z1318 26),Z5264,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2225 43),Z6456,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3096 124),(R (R Z7334 u16 16) u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z772,Z4564,Z772,Z772⟩,⟨Z1575,Z5457,Z1575,Z1575⟩,⟨Z2481,(R Z6765 u16 16),Z2481,Z2481⟩,⟨Z3321,Z7426,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3683,Z7584,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1029,(R Z4850 u72 72),Z1029,Z1029⟩,⟨(R Z1858 u40 40),Z5798,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 Z292 70),(R Z3992 u72 72),(R Z7696 u64 64),(R u70 Z292 70)⟩,⟨(R u87 Z1192 87),Z5011,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2046,(R (R Z6270 u16 16) u40 40),Z2046,Z2046⟩,⟨Z2867,Z7255,Z2867,Z2867⟩⟩,⟨⟨(R Z588 u16 16),Z4238,(R Z7826 u64 64),(R Z588 u16 16)⟩,⟨(R u91 Z1397 91),Z5291,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2249 43),(R Z6500 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R Z7357 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4618,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1613 87),Z5480,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2514 113),Z6783,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3397,Z7449,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7611 u64 64),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R Z4871 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1881,Z5846,Z1881,Z1881⟩,⟨(R Z2760 u62 62),(R Z7141 u94 94),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4028 u72 72),(R Z7737 u94 94),(R u87 Z343 87)⟩,⟨Z1218,Z5036,Z1218,Z1218⟩,⟨(R Z2100 u72 72),(R Z6326 u40 40),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2883,(R Z7295 u16 16),Z2883,Z2883⟩⟩,⟨⟨Z612,Z4328,Z612,Z612⟩,⟨(R u124 (R u91 Z1448 91) 124),Z5363,(R u124 (R u91 Z1448 91) 124),(R u124 (R u91 Z1448 91) 124)⟩,⟨(R u45 Z2310 45),(R Z6582 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),(R (R Z7377 u16 16) u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4694,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5711,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),Z6802,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3495,(R Z7474 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,Z3821,Z7647,Z164⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨(R u109 Z1931 109),(R Z6027 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,(R (R Z7187 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),Z4082,(R (R Z7775 u64 64) u94 94),(R u65 Z446 65)⟩,⟨(R u26 Z1261 26),Z5204,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨Z2201,Z6404,Z2201,Z2201⟩,⟨(R u26 Z2966 26),(R Z7316 u16 16),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u109 Z660 109),Z4524,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1506,Z5384,Z1506,Z1506⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6656 u40 40),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3296 124),(R Z7402 u94 94),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z992,(R Z4747 u72 72),Z992,Z992⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5737,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2602 113),Z6837,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,(R Z7503 u94 94),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3652,(R Z7560 u64 64),(R u65 Z28 65)⟩,⟨Z1017,(R Z4794 u72 72),Z1017,Z1017⟩,⟨Z1782,Z5770,Z1782,Z1782⟩,⟨(R u124 Z2668 124),(R Z6870 u40 40),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3898,(R Z7674 u40 40),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u87 Z1180 87),Z4959,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z2018 u40 40),Z6218,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u87 Z2831 87),Z7234,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z545 107),Z4210,(R (R Z7796 u64 64) u94 94),(R u107 Z545 107)⟩,⟨(R u26 Z1322 26),Z5271,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2230 107),Z6466,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z7339 u16 16),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨(R u91 Z1599 91),Z5463,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R Z2485 u110 110),(R (R Z6770 u16 16) u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨Z3339,Z7430,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3708,Z7593,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1033,(R Z4855 u72 72),Z1033,Z1033⟩,⟨Z1864,Z5806,Z1864,Z1864⟩,⟨(R u113 Z2718 113),(R Z7073 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z302,(R Z4010 u72 72),(R Z7701 u94 94),Z302⟩,⟨(R u87 Z1196 87),Z5016,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2077,(R Z6280 u16 16),Z2077,Z2077⟩,⟨Z2871,(R (R Z7259 u40 40) u94 94),Z2871,Z2871⟩⟩,⟨⟨Z594,Z4254,(R Z7837 u40 40),Z594⟩,⟨(R (R u91 Z1410 91) u123 123),Z5302,(R (R u91 Z1410 91) u123 123),(R (R u91 Z1410 91) u123 123)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6536 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3151 109),(R (R Z7362 u16 16) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4632,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u91 Z1617 91),Z5488,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u113 Z2518 113),(R Z6787 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z7454 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3774,(R Z7620 u40 40),(R u65 Z125 65)⟩,⟨Z1077,(R Z4882 u72 72),Z1077,Z1077⟩,⟨Z1885,Z5865,Z1885,Z1885⟩,⟨(R u126 Z2768 126),(R Z7160 u40 40),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4035 u72 72),(R Z7748 u40 40),(R Z348 u72 72)⟩,⟨(R Z1223 u23 23),Z5043,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6334,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2888,(R Z7299 u16 16),Z2888,Z2888⟩⟩,⟨⟨Z616,Z4346,Z616,Z616⟩,⟨(R u124 Z1459 124),Z5368,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2320 109),(R Z6594 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R (R Z7384 u16 16) u40 40),Z3237,Z3237⟩⟩,⟨⟨(R (R Z962 u23 23) u27 27),Z4718,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1660,Z5718,Z1660,Z1660⟩,⟨(R u113 Z2552 113),(R Z6812 u40 40),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3501,Z7479,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R Z7652 u94 94),Z175⟩,⟨Z1122,Z4932,Z1122,Z1122⟩,⟨(R (R Z1965 u6 6) u40 40),(R Z6134 u94 94),(R (R Z1965 u6 6) u40 40),(R (R Z1965 u6 6) u40 40)⟩,⟨Z2801,(R Z7193 u94 94),Z2801,Z2801⟩⟩,⟨⟨Z463,Z4090,(R Z7779 u94 94),Z463⟩,⟨Z1299,Z5213,Z1299,Z1299⟩,⟨(R Z2206 u110 110),(R Z6416 u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R u124 Z2983 124) 126),(R Z7321 u16 16),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4532,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R Z1513 u94 94),Z5392,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6672 u40 40) u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 (R u124 Z3302 124) 126),(R Z7410 u64 64),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩,⟨⟨Z996,(R Z4773 u72 72),Z996,Z996⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5743,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6843,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3591,(R Z7522 u94 94),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7532 u94 94),(R u1 Z14 1)⟩,⟨Z1001,(R Z4778 u72 72),Z1001,Z1001⟩,⟨Z1755,Z5755,Z1755,Z1755⟩,⟨(R Z2650 u60 60),(R Z6851 u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z183,Z3861,(R Z7657 u94 94),Z183⟩,⟨(R u70 Z1131 70),Z4942,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1973 70),Z6162,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2815,Z7215,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z492 78),Z4102,(R (R Z7784 u40 40) u94 94),(R u78 Z492 78)⟩,⟨(R u26 Z1311 26),Z5218,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2216 43),Z6434,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3016 43),(R Z7327 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z746 u16 16),Z4550,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1518,Z5404,Z1518,Z1518⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6732 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u124 Z3307 124),Z7415,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7572 u40 40),(R u65 Z34 65)⟩,⟨Z1022,(R Z4804 u72 72),Z1022,Z1022⟩,⟨(R u107 Z1819 107),Z5779,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2673,(R Z6877 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z237 65),(R Z3982 u72 72),(R Z7681 u64 64),(R u65 Z237 65)⟩,⟨(R u87 Z1185 87),Z5002,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2026,(R Z6246 u16 16),Z2026,Z2026⟩,⟨Z2841,(R Z7242 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),Z4224,(R (R Z7807 u40 40) u64 64),(R u107 Z556 107)⟩,⟨(R u26 Z1327 26),Z5279,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2239 107),Z6476,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3117 45),(R Z7345 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u78 Z815 78),Z4592,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u91 Z1604 91),Z5468,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u113 Z2507 113),(R Z6775 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,(R Z7438 u40 40),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R (R Z7599 u40 40) u94 94),(R u65 Z71 65)⟩,⟨Z1039,(R Z4862 u72 72),Z1039,Z1039⟩,⟨Z1873,Z5824,Z1873,Z1873⟩,⟨Z2734,Z7103,Z2734,Z2734⟩⟩,⟨⟨(R Z323 u23 23),(R Z4016 u72 72),(R (R Z7722 u40 40) u64 64),(R Z323 u23 23)⟩,⟨Z1201,Z5024,Z1201,Z1201⟩,⟨Z2086,Z6300,Z2086,Z2086⟩,⟨Z2876,(R Z7266 u40 40),Z2876,Z2876⟩⟩,⟨⟨Z603,Z4278,(R Z7847 u64 64),Z603⟩,⟨(R u26 Z1425 26),Z5318,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6562,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R Z7367 u16 16) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1630,Z5498,Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z6793,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3463,(R Z7459 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z148,Z3800,(R Z7629 u64 64),Z148⟩,⟨Z1096,(R Z4894 u72 72),Z1096,Z1096⟩,⟨Z1890,Z5982,Z1890,Z1890⟩,⟨(R u126 Z2774 126),(R Z7176 u16 16),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u16 16) u40 40),Z4054,(R (R Z7758 u40 40) u64 64),(R (R (R Z377 u6 6) u16 16) u40 40)⟩,⟨(R u87 Z1232 87),Z5193,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2175,Z6350,Z2175,Z2175⟩,⟨(R u49 Z2902 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 Z634 45),Z4356,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1477,Z5375,Z1477,Z1477⟩,⟨(R u109 Z2325 109),(R (R Z6600 u64 64) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,(R Z7390 u16 16),Z3261,Z3261⟩⟩,⟨⟨(R u91 Z971 91),(R Z4740 u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1673 u94 94),Z5726,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2557 113),Z6822,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3517,(R Z7487 u64 64),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7536 u94 94),(R u65 Z21 65)⟩,⟨Z1005,(R Z4784 u72 72),Z1005,Z1005⟩,⟨Z1771,Z5761,Z1771,Z1771⟩,⟨(R Z2654 u60 60),(R (R Z6855 u64 64) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),Z3880,Z7662,(R Z190 u72 72)⟩,⟨(R u70 Z1140 70),Z4946,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1981,Z6182,Z1981,Z1981⟩,⟨(R u87 Z2820 87),Z7223,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u78 Z503 78),Z4107,(R Z7788 u94 94),(R u78 Z503 78)⟩,⟨(R u26 Z1315 26),Z5260,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2222 43),(R Z6448 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3093 124),(R (R Z7331 u16 16) u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z750,Z4558,Z750,Z750⟩,⟨(R u26 Z1530 26),Z5454,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6755 u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3318,(R Z7422 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,(R Z7577 u64 64),(R u1 Z43 1)⟩,⟨Z1026,(R Z4809 u72 72),Z1026,Z1026⟩,⟨Z1837,Z5795,Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7044 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z283 70),(R Z3987 u72 72),(R Z7688 u94 94),(R u70 Z283 70)⟩,⟨(R u87 Z1189 87),Z5006,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2038,(R (R Z6258 u16 16) u94 94),Z2038,Z2038⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7248 u94 94),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z579,Z4234,(R Z7814 u64 64),Z579⟩,⟨(R u91 Z1391 91),Z5286,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2244 43),Z6486,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7353 u16 16) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u91 Z1610 91),Z5475,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2511 113),Z6780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,(R Z7444 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R Z7603 u94 94),(R u1 Z91 1)⟩,⟨(R Z1063 u23 23),(R Z4868 u72 72),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1878,Z5839,Z1878,Z1878⟩,⟨(R Z2756 u62 62),(R Z7138 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4023 u72 72),(R Z7734 u94 94),(R u87 Z340 87)⟩,⟨Z1215,Z5031,Z1215,Z1215⟩,⟨(R Z2097 u72 72),Z6312,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2880,Z7288,Z2880,Z2880⟩⟩,⟨⟨Z609,Z4325,Z609,Z609⟩,⟨(R u91 Z1445 91),Z5322,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u45 Z2300 45),(R Z6576 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7372 u16 16),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4678,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5708,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2528 49),Z6798,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3488,(R Z7467 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z160,Z3816,(R Z7643 u94 94),Z160⟩,⟨Z1102,Z4922,Z1102,Z1102⟩,⟨(R u109 Z1918 109),Z6010,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u126 Z2778 126),(R (R Z7182 u16 16) u40 40),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4064,(R Z7771 u94 94),(R u1 Z414 1)⟩,⟨Z1245,Z5200,Z1245,Z1245⟩,⟨Z2179,(R Z6368 u94 94),Z2179,Z2179⟩,⟨(R u113 Z2937 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4516,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1490,Z5381,Z1490,Z1490⟩,⟨(R u45 Z2330 45),(R Z6628 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3292 126),Z7398,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z989,(R Z4744 u72 72),Z989,Z989⟩,⟨(R Z1677 u94 94),Z5732,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u49 Z2579 49),(R Z6828 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3525,Z7496,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7552 u40 40),(R u65 Z25 65)⟩,⟨Z1009,(R Z4791 u72 72),Z1009,Z1009⟩,⟨Z1779,Z5767,Z1779,Z1779⟩,⟨(R u124 Z2663 124),(R Z6863 u40 40),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z194,Z3885,Z7669,Z194⟩,⟨(R u87 Z1177 87),Z4955,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1990 u110 110),(R Z6200 u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2827,Z7228,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z525 43),Z4192,(R Z7792 u94 94),(R u43 Z525 43)⟩,⟨(R u26 Z1319 26),Z5268,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2226 107),(R Z6458 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3097 124),(R Z7335 u16 16),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z773,Z4566,Z773,Z773⟩,⟨Z1576,Z5458,Z1576,Z1576⟩,⟨(R Z2482 u110 110),(R Z6767 u16 16),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3322,Z7427,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7586,(R u65 Z63 65)⟩,⟨Z1030,(R Z4852 u72 72),Z1030,Z1030⟩,⟨(R Z1859 u40 40),Z5801,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2712 113),(R (R Z7062 u16 16) u40 40),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R Z4006 u72 72),(R Z7697 u94 94),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1193 87),Z5012,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2047,(R (R Z6272 u16 16) u40 40),Z2047,Z2047⟩,⟨Z2868,(R Z7256 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z590 u16 16),Z4240,(R Z7833 u40 40),(R Z590 u16 16)⟩,⟨(R u91 Z1398 91),Z5293,(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u43 Z2251 43),Z6526,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),(R Z7358 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4620,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1614,Z5481,Z1614,Z1614⟩,⟨(R u113 Z2515 113),(R Z6784 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3399,Z7451,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7612 u40 40),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R Z4872 u72 72),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1882,Z5849,Z1882,Z1882⟩,⟨(R u126 Z2762 126),(R (R Z7144 u64 64) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z344,(R Z4030 u72 72),(R Z7739 u94 94),Z344⟩,⟨Z1219,Z5037,Z1219,Z1219⟩,⟨(R Z2101 u72 72),(R Z6328 u40 40),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2884,(R Z7296 u16 16),Z2884,Z2884⟩⟩,⟨⟨Z613,Z4330,Z613,Z613⟩,⟨(R u124 (R u91 Z1449 91) 124),Z5364,(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u45 Z2311 45),(R Z6584 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3234 u64 64),(R Z7379 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4696,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1656,Z5712,Z1656,Z1656⟩,⟨(R u113 Z2549 113),(R Z6805 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3496,(R Z7475 u40 40),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z165,Z3825,Z7648,Z165⟩,⟨Z1110,Z4929,Z1110,Z1110⟩,⟨Z1939,Z6102,Z1939,Z1939⟩,⟨Z2789,Z7190,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z449 65),Z4084,(R (R Z7776 u40 40) u94 94),(R u65 Z449 65)⟩,⟨(R u91 Z1292 91),Z5207,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R Z2202 u110 110),Z6406,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 (R u124 Z2973 124) 126),(R Z7318 u16 16),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨(R u109 Z663 109),Z4526,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1507,Z5385,Z1507,Z1507⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6664 u40 40),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3297 124),Z7403,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z993,(R Z4750 u72 72),Z993,Z993⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5738,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6839 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3547,Z7507,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,Z7567,(R u65 Z29 65)⟩,⟨Z1018,(R Z4795 u72 72),Z1018,Z1018⟩,⟨Z1784,Z5773,Z1784,Z1784⟩,⟨(R u124 Z2669 124),(R Z6871 u40 40),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3906,(R Z7675 u40 40),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1181 87),Z4960,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2020 u40 40),(R Z6230 u64 64),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R u87 Z2832 87),Z7236,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4212,(R Z7802 u64 64),(R u107 Z547 107)⟩,⟨(R u26 Z1323 26),Z5272,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2232 107),Z6468,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z7341 u16 16),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4574,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u87 Z1600 87),Z5464,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2490 49),(R Z6771 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,Z7432,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3712,Z7595,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1034,(R Z4858 u72 72),Z1034,Z1034⟩,⟨Z1866,Z5810,Z1866,Z1866⟩,⟨(R u113 Z2719 113),Z7078,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z304,(R Z4011 u72 72),(R Z7703 u94 94),Z304⟩,⟨(R u87 Z1197 87),Z5017,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2078,(R Z6284 u16 16),Z2078,Z2078⟩,⟨Z2872,(R Z7260 u94 94),Z2872,Z2872⟩⟩,⟨⟨Z596,Z4256,(R Z7838 u40 40),Z596⟩,⟨(R (R u91 Z1411 91) u123 123),Z5303,(R (R u91 Z1411 91) u123 123),(R (R u91 Z1411 91) u123 123)⟩,⟨(R u107 Z2272 107),Z6540,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3185 126),(R (R Z7363 u16 16) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z883,Z4636,Z883,Z883⟩,⟨(R u87 Z1618 87),Z5489,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2520 113),Z6788,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3436,(R (R Z7455 u40 40) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7622 u40 40) u64 64),(R u65 Z126 65)⟩,⟨(R u87 Z1082 87),(R Z4883 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1886,Z5970,Z1886,Z1886⟩,⟨(R u126 Z2769 126),(R (R Z7162 u40 40) u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z359,(R Z4036 u72 72),(R Z7753 u64 64),Z359⟩,⟨(R Z1224 u23 23),Z5046,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6336,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2889,(R (R Z7301 u16 16) u40 40),Z2889,Z2889⟩⟩,⟨⟨Z617,Z4348,Z617,Z617⟩,⟨Z1466,Z5369,Z1466,Z1466⟩,⟨(R u109 Z2321 109),(R Z6596 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3239,(R (R Z7385 u16 16) u40 40),Z3239,Z3239⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4720,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1668,Z5719,Z1668,Z1668⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3505,(R Z7482 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z176,Z3831,(R Z7653 u94 94),Z176⟩,⟨(R u70 Z1124 70),Z4933,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R (R Z1966 u6 6) u40 40),(R Z6136 u94 94),(R (R Z1966 u6 6) u40 40),(R (R Z1966 u6 6) u40 40)⟩,⟨Z2804,(R Z7196 u40 40),Z2804,Z2804⟩⟩,⟨⟨(R u26 Z469 26),Z4092,(R Z7780 u94 94),(R u26 Z469 26)⟩,⟨(R Z1305 u90 90),Z5214,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2210 43),Z6422,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 (R u124 Z2984 124) 126),(R Z7322 u16 16),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4534,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1514 u94 94),Z5393,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6674,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 (R u124 Z3303 124) 126),Z7411,(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩,⟨⟨Z997,(R Z4774 u72 72),Z997,Z997⟩,⟨Z1731,Z5746,Z1731,Z1731⟩,⟨(R Z2626 u123 123),(R Z6847 u64 64),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3595,(R Z7525 u40 40),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40368 ok40368)
