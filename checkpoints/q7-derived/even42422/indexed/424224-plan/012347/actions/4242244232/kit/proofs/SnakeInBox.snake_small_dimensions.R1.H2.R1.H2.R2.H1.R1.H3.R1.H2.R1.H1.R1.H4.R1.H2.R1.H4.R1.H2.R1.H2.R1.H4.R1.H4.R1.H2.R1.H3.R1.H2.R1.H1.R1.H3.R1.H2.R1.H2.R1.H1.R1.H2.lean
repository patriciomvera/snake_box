import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27293 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210267) (lf 3589) (lf 3589)) (node (lf 87715) (lf 6767239608948760) (lf 87715) (lf 87715)) (node (lf 101959) (lf 8741143242129472) (lf 101959) (lf 101959)) (node (lf 119401) (lf 6202638773266444) (lf 119401) (lf 119401))) (node (node (lf 52765321) (lf 21915302928) (lf 52765321) (lf 52765321)) (node (lf 8200149517) (lf 12806265531420) (lf 8200149517) (lf 8200149517)) (node (lf 10892384841) (lf 15972885909516) (lf 10892384841) (lf 10892384841)) (node (lf 12955422593949744) (lf 8386956077071372) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 6581131785) (lf 42794030) (lf 6581131785) (lf 6581131785)) (node (lf 10774259140674578) (lf 7895476791712798) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 114327) (lf 15971281588260) (lf 114327) (lf 114327)) (node (lf 64084188) (lf 23932729394) (lf 64084188) (lf 64084188))) (node (node (lf 5047131659050690568) (lf 11839088900112) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 21723960603692) (lf 15418957791278) (lf 21723960603692) (lf 21723960603692)) (node (lf 115297) (lf 31193878588) (lf 115297) (lf 115297)) (node (lf 197927) (lf 13491852310570) (lf 197927) (lf 197927)))) (node (node (node (lf 99987) (lf 201065) (lf 99987) (lf 99987)) (node (lf 10351222040579618) (lf 7049676660438040) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 5912387943877872648) (lf 15421642156108) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62248651) (lf 11288799365132) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 26212367384) (lf 53302923) (lf 53302923)) (node (lf 31856089741) (lf 28476217372) (lf 31856089741) (lf 31856089741)) (node (lf 25469513) (lf 29967808526) (lf 25469513) (lf 25469513)) (node (lf 65399525) (lf 11426507803662) (lf 65399525) (lf 65399525))) (node (node (lf 28097979023) (lf 17068651507770) (lf 28097979023) (lf 28097979023)) (node (lf 32795871380) (lf 23118502956) (lf 32795871380) (lf 32795871380)) (node (lf 56994457) (lf 15348110221354) (lf 56994457) (lf 56994457)) (node (lf 199555) (lf 11704337454116) (lf 199555) (lf 199555))) (node (node (lf 15482395) (lf 7259819748120592) (lf 15482395) (lf 15482395)) (node (lf 8471207455) (lf 17072526508078) (lf 8471207455) (lf 8471207455)) (node (lf 118501) (lf 6202088480577544) (lf 118501) (lf 118501)) (node (lf 199987) (lf 15966568214576) (lf 199987) (lf 199987)))) (node (node (node (lf 39131781) (lf 211321) (lf 39131781) (lf 39131781)) (node (lf 61170313) (lf 7895475986406424) (lf 61170313) (lf 61170313)) (node (lf 20747787) (lf 58500668) (lf 20747787) (lf 20747787)) (node (lf 29152847) (lf 6696731814679564) (lf 29152847) (lf 29152847))) (node (node (lf 11839114384516) (lf 11841668929566) (lf 11839114384516) (lf 11839114384516)) (node (lf 8468059687) (lf 7048715393062942) (lf 8468059687) (lf 8468059687)) (node (lf 108227) (lf 28363538470) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 13490531108884) (lf 64874167) (lf 64874167))) (node (node (lf 40708755) (lf 14595423774792) (lf 40708755) (lf 40708755)) (node (lf 16929599868054) (lf 7894516598079532) (lf 16929599868054) (lf 16929599868054)) (node (lf 113363) (lf 14523746509872) (lf 113363) (lf 113363)) (node (lf 197903) (lf 13491047004196) (lf 197903) (lf 197903))) (node (node (lf 10069198377858070) (lf 7894512839983120) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 98881) (lf 8741141899952182) (lf 98881) (lf 98881)) (node (lf 30724709) (lf 7329637663262728) (lf 30724709) (lf 30724709)) (node (lf 222127) (lf 14319173532732) (lf 222127) (lf 222127)))) (node (node (node (lf 6977933276680327) (lf 26210220048) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8245948021818506) (lf 13217241782300) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14919441935) (lf 15344344246284) (lf 14919441935) (lf 14919441935)) (node (lf 29153841) (lf 18806239244) (lf 29153841) (lf 29153841))) (node (node (lf 27821153931) (lf 13217267744812) (lf 27821153931) (lf 27821153931)) (node (lf 17064495) (lf 12528184224798) (lf 17064495) (lf 17064495)) (node (lf 45639) (lf 31197053032) (lf 45639) (lf 45639)) (node (lf 128635) (lf 22322114598) (lf 128635) (lf 128635))) (node (node (lf 14430743) (lf 15421642156099) (lf 14430743) (lf 14430743)) (node (lf 16524801587) (lf 15416281317420) (lf 16524801587) (lf 16524801587)) (node (lf 25475661) (lf 29977243698) (lf 25475661) (lf 25475661)) (node (lf 215325) (lf 15965226039334) (lf 215325) (lf 215325))) (node (node (lf 30249665183) (lf 8741136799678480) (lf 30249665183) (lf 30249665183)) (node (lf 35395) (lf 15418160365626) (lf 35395) (lf 35395)) (node (lf 64342725) (lf 16373517940744) (lf 64342725) (lf 64342725)) (node (lf 216397) (lf 8388200543854660) (lf 216397) (lf 216397))))) (node (node (node (node (lf 69253) (lf 207763) (lf 69253) (lf 69253)) (node (lf 20079520533026) (lf 7470927055968280) (lf 20079520533026) (lf 20079520533026)) (node (lf 54366919) (lf 14595394672712) (lf 54366919) (lf 54366919)) (node (lf 33481412297) (lf 8384069859026956) (lf 33481412297) (lf 33481412297))) (node (node (lf 3938827) (lf 11841667356696) (lf 3938827) (lf 3938827)) (node (lf 14645746213) (lf 24984450076) (lf 14645746213) (lf 14645746213)) (node (lf 13040393801) (lf 16385202773004) (lf 13040393801) (lf 13040393801)) (node (lf 32302643) (lf 8388193027661836) (lf 32302643) (lf 32302643))) (node (node (lf 9575653213215756) (lf 14182432414774) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 49112723) (lf 14589768542238) (lf 49112723) (lf 49112723)) (node (lf 8670640303869078) (lf 16383598451748) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 6885977045520137278) (lf 31717382200) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 21649239689) (lf 15412515321872) (lf 21649239689) (lf 21649239689)) (node (lf 8740697647) (lf 17069305270318) (lf 8740697647) (lf 8740697647)) (node (lf 15491736383696) (lf 31999188028) (lf 15491736383696) (lf 15491736383696)) (node (lf 207143) (lf 16378081343530) (lf 207143) (lf 207143)))) (node (node (node (lf 5509637) (lf 203117) (lf 5509637) (lf 5509637)) (node (lf 48057991) (lf 12802256827416) (lf 48057991) (lf 48057991)) (node (lf 28104297097) (lf 30097850444) (lf 28104297097) (lf 28104297097)) (node (lf 62772907) (lf 8174063136557068) (lf 62772907) (lf 62772907))) (node (node (lf 10342373899) (lf 26221245468) (lf 10342373899) (lf 10342373899)) (node (lf 16241464267916) (lf 15420836846620) (lf 16241464267916) (lf 16241464267916)) (node (lf 30253883081) (lf 16385203297294) (lf 30253883081) (lf 30253883081)) (node (lf 65399509) (lf 6697281838933006) (lf 65399509) (lf 65399509))) (node (node (lf 23798817421) (lf 26222827584) (lf 23798817421) (lf 23798817421)) (node (lf 7664854567) (lf 7260510700989484) (lf 7664854567) (lf 7664854567)) (node (lf 65385161) (lf 28364535850) (lf 65385161) (lf 65385161)) (node (lf 207763) (lf 8315216164049956) (lf 207763) (lf 207763))) (node (node (lf 49100435) (lf 12526286298128) (lf 49100435) (lf 49100435)) (node (lf 17062194735) (lf 8738530559816758) (lf 17062194735) (lf 17062194735)) (node (lf 117411) (lf 5991119685426184) (lf 117411) (lf 117411)) (node (lf 198969) (lf 14317294483504) (lf 198969) (lf 198969)))) (node (node (node (lf 51718789) (lf 221561) (lf 51718789) (lf 51718789)) (node (lf 31184735368) (lf 14588963235864) (lf 31184735368) (lf 31184735368)) (node (lf 16108059722890) (lf 29972566024) (lf 16108059722890) (lf 16108059722890)) (node (lf 33349167) (lf 8315212942824460) (lf 33349167) (lf 33349167))) (node (node (lf 23122482308) (lf 13426109218846) (lf 23122482308) (lf 23122482308)) (node (lf 14914706987) (lf 11840989452318) (lf 14914706987) (lf 14914706987)) (node (lf 15725791765) (lf 29976772656) (lf 15725791765) (lf 15725791765)) (node (lf 16271600185) (lf 16376749153300) (lf 16271600185) (lf 16271600185))) (node (node (lf 11416121877) (lf 28496930892) (lf 11416121877) (lf 11416121877)) (node (lf 16255315481) (lf 8739491290320940) (lf 16255315481) (lf 16255315481)) (node (lf 114387) (lf 28366108720) (lf 114387) (lf 114387)) (node (lf 216337) (lf 16377276037156) (lf 216337) (lf 216337))) (node (node (lf 21650814607) (lf 7261743893483536) (lf 21650814607) (lf 21650814607)) (node (lf 8740696625) (lf 8738943413551162) (lf 8740696625) (lf 8740696625)) (node (lf 28625477) (lf 11700580406280) (lf 28625477) (lf 28625477)) (node (lf 204101) (lf 14319978842172) (lf 204101) (lf 204101)))) (node (node (node (lf 9804452357) (lf 26210229264) (lf 9804452357) (lf 9804452357)) (node (lf 8200149547) (lf 14591636559900) (lf 8200149547) (lf 8200149547)) (node (lf 6020685853485730830) (lf 15346760174604) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 56913) (lf 16786373242892) (lf 56913) (lf 56913))) (node (node (lf 7258857692533894) (lf 14594746656812) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 12868113) (lf 7894102402167838) (lf 12868113) (lf 12868113)) (node (lf 36375) (lf 31999213678) (lf 36375) (lf 36375)) (node (lf 128755) (lf 12254925841450) (lf 128755) (lf 128755))) (node (node (lf 48050839) (lf 28505341012) (lf 48050839) (lf 48050839)) (node (lf 25684694683) (lf 15417615608878) (lf 25684694683) (lf 25684694683)) (node (lf 24418845) (lf 55343160) (lf 24418845) (lf 24418845)) (node (lf 210207) (lf 6274935689863210) (lf 210207) (lf 210207))) (node (node (lf 30249665169) (lf 13214557419544) (lf 30249665169) (lf 30249665169)) (node (lf 104131) (lf 8739493974675520) (lf 104131) (lf 104131)) (node (lf 29151847) (lf 8317823746088968) (lf 29151847) (lf 29151847)) (lf 213327)))) (node (node (node (node (lf 99973) (lf 217441) (lf 99973) (lf 99973)) (node (lf 88741) (lf 13214557428760) (lf 88741) (lf 88741)) (node (lf 102985) (lf 7895894745720904) (lf 102985) (lf 102985)) (node (lf 61197001) (lf 21511565324) (lf 61197001) (lf 61197001))) (node (node (lf 37558923) (lf 13425302336536) (lf 37558923) (lf 37558923)) (node (lf 23801976485) (lf 24997557276) (lf 23801976485) (lf 23801976485)) (node (lf 13040393745) (lf 15346492262414) (lf 13040393745) (lf 13040393745)) (node (lf 125557) (lf 8390117173024780) (lf 125557) (lf 125557))) (node (node (lf 21647138445) (lf 24470420534) (lf 21647138445) (lf 21647138445)) (node (lf 8527424342803602) (lf 12530044394540) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 23374361) (lf 14523475451942) (lf 23374361) (lf 23374361)) (node (lf 65121) (lf 31180509244) (lf 65121) (lf 65121))) (node (node (lf 14864921996436) (lf 10877016751120) (lf 14864921996436) (lf 14864921996436)) (node (lf 8740695583) (lf 33317492782) (lf 8740695583) (lf 8740695583)) (node (lf 15491735330976) (lf 16385215880254) (lf 15491735330976) (lf 15491735330976)) (node (lf 203051) (lf 8386960103603242) (lf 203051) (lf 203051)))) (node (node (node (lf 9705989) (lf 216433) (lf 9705989) (lf 9705989)) (node (lf 43862665) (lf 13214573690904) (lf 43862665) (lf 43862665)) (node (lf 8177645701663940) (lf 14596210993230) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28625485) (lf 6203875723856908) (lf 28625485) (lf 28625485))) (node (node (lf 10346570253) (lf 27700010012) (lf 10346570253) (lf 10346570253)) (node (lf 6589011471) (lf 28487231516) (lf 6589011471) (lf 6589011471)) (node (lf 30119664840) (lf 14523470733332) (lf 30119664840) (lf 30119664840)) (node (lf 126583) (lf 14312731080718) (lf 126583) (lf 126583))) (node (node (lf 28093784713) (lf 15419385626688) (lf 28093784713) (lf 28093784713)) (node (lf 5588619561984085014) (lf 6768204365984812) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 47691) (lf 14527771484202) (lf 47691) (lf 47691)) (node (lf 201993) (lf 8174890991509540) (lf 201993) (lf 201993))) (node (node (lf 8194894349) (lf 15412515331088) (lf 8194894349) (lf 8194894349)) (node (lf 25954186911) (lf 13218600222774) (lf 25954186911) (lf 25954186911)) (node (lf 124651) (lf 7328538151626760) (lf 124651) (lf 124651)) (node (lf 210235) (lf 16791205083184) (lf 210235) (lf 210235)))) (node (node (node (lf 10228231) (lf 210303) (lf 10228231) (lf 10228231)) (node (lf 5370334616419582986) (lf 11840967949340) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14651005453) (lf 15348101308424) (lf 14651005453) (lf 14651005453)) (node (lf 32139496654) (lf 12113433092108) (lf 32139496654) (lf 32139496654))) (node (node (lf 6316368399) (lf 14182426123294) (lf 6316368399) (lf 6316368399)) (node (lf 14910508559) (lf 21226347550) (lf 14910508559) (lf 14910508559)) (node (lf 6128982939130169364) (lf 55394364) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 31773241) (lf 12114507882516) (lf 31773241) (lf 31773241))) (node (node (lf 55913107) (lf 51182668) (lf 55913107) (lf 55913107)) (node (lf 10985779033828376) (lf 23118518316) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 128723) (lf 15350796159024) (lf 128723) (lf 128723)) (node (lf 199957) (lf 8600951750447140) (lf 199957) (lf 199957))) (node (node (lf 7824008820896910) (lf 15412515346448) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 17070641) (lf 14593515624506) (lf 17070641) (lf 17070641)) (node (lf 26511909) (lf 7330462296989704) (lf 26511909) (lf 26511909)) (node (lf 211273) (lf 16245742149692) (lf 211273) (lf 211273)))) (node (node (node (lf 9293625257364484) (lf 13426105548816) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 6051088909) (lf 24441805852) (lf 6051088909) (lf 6051088909)) (node (lf 28105870991) (lf 15348102357004) (lf 28105870991) (lf 28105870991)) (node (lf 28627505) (lf 15961736378380) (lf 28627505) (lf 28627505))) (node (node (lf 14177456166022) (lf 26217610284) (lf 14177456166022) (lf 14177456166022)) (node (lf 46488209) (lf 8738939655454750) (lf 46488209) (lf 46488209)) (node (lf 111303) (lf 14522669618212) (lf 111303) (lf 111303)) (node (lf 65918651) (lf 15965777612842) (lf 65918651) (lf 65918651))) (node (node (lf 48053911) (lf 30115953760) (lf 48053911) (lf 48053911)) (node (lf 17205419664538) (lf 13768878748718) (lf 17205419664538) (lf 17205419664538)) (node (lf 114271) (lf 31193878584) (lf 114271) (lf 114271)) (node (lf 218399) (lf 7330466860392490) (lf 218399) (lf 218399))) (node (node (lf 15418974878864) (lf 20434139160) (lf 15418974878864) (lf 15418974878864)) (node (lf 5840188786643076100) (lf 17068231530560) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64869095) (lf 8390116636153864) (lf 64869095) (lf 64869095)) (lf 211285)))) (node (node (node (node (lf 75403) (lf 204131) (lf 75403) (lf 75403)) (node (lf 85543) (lf 20434148376) (lf 85543) (lf 85543)) (node (lf 10890807817) (lf 17069306867784) (lf 10890807817) (lf 10890807817)) (node (lf 28628523) (lf 16239308101644) (lf 28628523) (lf 28628523))) (node (node (lf 40705675) (lf 14594741413912) (lf 40705675) (lf 40705675)) (node (lf 31855040165) (lf 15420031537180) (lf 31855040165) (lf 31855040165)) (node (lf 10891858449) (lf 14523469160462) (lf 10891858449) (lf 10891858449)) (node (lf 65399539) (lf 14315163262990) (lf 65399539) (lf 65399539))) (node (node (lf 23794622089) (lf 14182433463354) (lf 23794622089) (lf 23794622089)) (node (lf 64309909) (lf 23105395756) (lf 64309909) (lf 64309909)) (node (lf 31765017) (lf 29974100006) (lf 31765017) (lf 31765017)) (node (lf 62017) (lf 16381584137284) (lf 62017) (lf 62017))) (node (node (lf 79387) (lf 11839089432592) (lf 79387) (lf 79387)) (node (lf 17062723103) (lf 27681922094) (lf 17062723103) (lf 17062723103)) (node (lf 58983) (lf 16386432490600) (lf 58983) (lf 58983)) (node (lf 198961) (lf 8389846321647658) (lf 198961) (lf 198961)))) (node (node (node (lf 18106885) (lf 200053) (lf 18106885) (lf 18106885)) (node (lf 61165193) (lf 15413589088280) (lf 61165193) (lf 61165193)) (node (lf 8177645701663880) (lf 8741145926484052) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62245549) (lf 6204150601765900) (lf 62245549) (lf 62245549))) (node (node (lf 4830535840238408708) (lf 30115938332) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 14911036967) (lf 11840968480798) (lf 14911036967) (lf 14911036967)) (node (lf 30119661712) (lf 16247765915668) (lf 30119661712) (lf 30119661712)) (node (lf 6741826535768509494) (lf 8386956345506830) (lf 6741826535768509494) (lf 6741826535768509494))) (node (node (lf 7330463521249416) (lf 26222853184) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 33201942183) (lf 7050091661656108) (lf 33201942183) (lf 33201942183)) (node (lf 63051) (lf 16247771682858) (lf 63051) (lf 63051)) (node (lf 199949) (lf 15964957601828) (lf 199949) (lf 199949))) (node (node (lf 9998691925767180) (lf 12526305176592) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 13219823971486) (lf 7473267544726582) (lf 13219823971486) (lf 13219823971486)) (node (lf 100003) (lf 14315161690120) (lf 100003) (lf 100003)) (node (lf 205117) (lf 31703726136) (lf 205117) (lf 205117)))) (node (node (node (lf 43848327) (lf 217471) (lf 43848327) (lf 43848327)) (node (lf 25144153739) (lf 21239446556) (lf 25144153739) (lf 25144153739)) (node (lf 5984585725245949964) (lf 16383591111688) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62770382) (lf 8174887770284044) (lf 62770382) (lf 62770382))) (node (node (lf 4866634042318787590) (lf 17068644167710) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 8737021485) (lf 21239454750) (lf 8737021485) (lf 8737021485)) (node (lf 8600134121530516) (lf 28371402820) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484826840) (lf 22053679140) (lf 33484826840) (lf 33484826840))) (node (node (lf 14588969297028) (lf 17070130262094) (lf 14588969297028) (lf 14588969297028)) (node (lf 8471737899) (lf 7895890987624492) (lf 8471737899) (lf 8471737899)) (node (lf 128667) (lf 16247773255728) (lf 128667) (lf 128667)) (node (lf 214297) (lf 8315216432485414) (lf 214297) (lf 214297))) (node (node (lf 25946308249) (lf 14175572630544) (lf 25946308249) (lf 25946308249)) (node (lf 25953919136) (lf 7895892866672698) (lf 25953919136) (lf 25953919136)) (node (lf 61196965) (lf 13487288907784) (lf 61196965) (lf 61196965)) (node (lf 203083) (lf 16798721298492) (lf 203083) (lf 203083)))) (node (node (node (lf 20573393541) (lf 14590444349456) (lf 20573393541) (lf 20573393541)) (node (lf 14641550861) (lf 27669322780) (lf 14641550861) (lf 14641550861)) (node (lf 8389164252632206) (lf 15349981412364) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 53841) (lf 6909212438330380) (lf 53841) (lf 53841))) (node (node (lf 10876100109) (lf 26894700590) (lf 10876100109) (lf 10876100109)) (node (lf 91699) (lf 15414394394654) (lf 91699) (lf 91699)) (node (lf 126675) (lf 28362962980) (lf 126675) (lf 126675)) (node (lf 65661164) (lf 23664291888) (lf 65661164) (lf 65661164))) (node (node (lf 7656974857) (lf 6062176698642448) (lf 7656974857) (lf 7656974857)) (node (lf 8740173341) (lf 17067426214958) (lf 8740173341) (lf 8740173341)) (node (lf 48671) (lf 29980392508) (lf 48671) (lf 48671)) (node (lf 202021) (lf 8597104265027626) (lf 202021) (lf 202021))) (node (node (lf 22051) (lf 8736602387921944) (lf 22051) (lf 22051)) (node (lf 14595424355460) (lf 14182015081536) (lf 14595424355460) (lf 14595424355460)) (node (lf 62770887) (lf 9776971914252) (lf 62770887) (lf 62770887)) (lf 221525))))) (node (node (node (node (node (lf 5639) (lf 212315) (lf 5639) (lf 5639)) (node (lf 91811) (lf 7048714587756568) (lf 91811) (lf 91811)) (node (lf 20746823) (lf 15418965672000) (lf 20746823) (lf 20746823)) (node (lf 27576905) (lf 6273007517968396) (lf 27576905) (lf 27576905))) (node (node (lf 52769417) (lf 26210270224) (lf 52769417) (lf 52769417)) (node (lf 14645748269) (lf 15417615608860) (lf 14645748269) (lf 14645748269)) (node (lf 13040393805) (lf 16246153205772) (lf 13040393805) (lf 13040393805)) (node (lf 124531) (lf 8316999649232908) (lf 124531) (lf 124531))) (node (node (lf 10876099081) (lf 51182638) (lf 10876099081) (lf 10876099081)) (node (lf 49114803) (lf 14177451678750) (lf 49114803) (lf 49114803)) (node (lf 126663) (lf 15972892200996) (lf 126663) (lf 126663)) (node (lf 33355375) (lf 41973816) (lf 33355375) (lf 33355375))) (node (node (lf 9857679021583368) (lf 19339425808) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 21723960596508) (lf 17068231524398) (lf 21723960596508) (lf 21723960596508)) (node (lf 12391577405141072) (lf 31197024316) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 200999) (lf 14316489177130) (lf 200999) (lf 200999)))) (node (node (node (lf 6836920372497540) (lf 207209) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10351220965000198) (lf 7471889128649752) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 5912387943877871624) (lf 17070915889228) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62248619) (lf 11288800413708) (lf 62248619) (lf 62248619))) (node (node (lf 7118946179815563) (lf 26213891100) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 31855037069) (lf 30089975836) (lf 31855037069) (lf 31855037069)) (node (lf 13040390673) (lf 15349981936654) (lf 13040390673) (lf 13040390673)) (node (lf 65399509) (lf 6696457205206030) (lf 65399509) (lf 65399509))) (node (node (lf 21647137417) (lf 25007291450) (lf 21647137417) (lf 21647137417)) (node (lf 32795871380) (lf 6767929488075820) (lf 32795871380) (lf 32795871380)) (node (lf 59093705) (lf 14523744937002) (lf 59093705) (lf 59093705)) (node (lf 201607) (lf 11704338502692) (lf 201607) (lf 201607))) (node (node (lf 41760403) (lf 7893138450438160) (lf 41760403) (lf 41760403)) (node (lf 17062196783) (lf 30097850414) (lf 17062196783) (lf 17062196783)) (node (lf 120549) (lf 9638996088840) (lf 120549) (lf 120549)) (node (lf 202035) (lf 16791205081136) (lf 202035) (lf 202035)))) (node (node (node (lf 43326085) (lf 213369) (lf 43326085) (lf 43326085)) (node (lf 23665920136) (lf 14176646372376) (lf 23665920136) (lf 23665920136)) (node (lf 5948486421909898250) (lf 15343269451784) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 33349223) (lf 6907838048785420) (lf 33349223) (lf 33349223))) (node (node (lf 19364385924) (lf 13423424854046) (lf 19364385924) (lf 19364385924)) (node (lf 6319525391) (lf 11840976345118) (lf 6319525391) (lf 6319525391)) (node (lf 124627) (lf 29974151206) (lf 124627) (lf 124627)) (node (lf 64868023) (lf 14315164835860) (lf 64868023) (lf 64868023))) (node (node (lf 47000211) (lf 17069324955720) (lf 47000211) (lf 47000211)) (node (lf 16930540702870) (lf 8738941534502956) (lf 16930540702870) (lf 16930540702870)) (node (lf 113355) (lf 15348380230704) (lf 113355) (lf 113355)) (node (lf 206095) (lf 14315683870756) (lf 206095) (lf 206095))) (node (node (lf 10069198377858062) (lf 8738937776406544) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740698681) (lf 15417623494710) (lf 8740698681) (lf 8740698681)) (node (lf 27576901) (lf 11425702497288) (lf 27576901) (lf 27576901)) (node (lf 198981) (lf 15968447265852) (lf 198981) (lf 198981)))) (node (node (node (lf 70153) (lf 13421542128656) (lf 70153) (lf 70153)) (node (lf 16105366963338) (lf 13766999693340) (lf 16105366963338) (lf 16105366963338)) (node (lf 6020685853485732934) (lf 28361955340) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 56937) (lf 15961736376332) (lf 56937) (lf 56937))) (node (node (lf 27821153927) (lf 13217242578988) (lf 27821153927) (lf 27821153927)) (node (lf 12869137) (lf 6768202486936606) (lf 12869137) (lf 12869137)) (node (lf 45591) (lf 31730778220) (lf 45591) (lf 45591)) (node (lf 33355379) (lf 22322116646) (lf 33355379) (lf 33355379))) (node (node (lf 14433815) (lf 15421668114516) (lf 14433815) (lf 14433815)) (node (lf 5660817894048289818) (lf 17065548771372) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 25475613) (lf 28366633010) (lf 25475613) (lf 25475613)) (node (lf 217373) (lf 16240104994854) (lf 217373) (lf 217373))) (node (node (lf 25946305169) (lf 15412523221008) (lf 25946305169) (lf 25946305169)) (node (lf 36419) (lf 17067427819578) (lf 36419) (lf 36419)) (node (lf 64342693) (lf 7331424369671176) (lf 64342693) (lf 64342693)) (node (lf 218445) (lf 8599306777960516) (lf 218445) (lf 218445))))) (node (node (node (node (lf 71301) (lf 211297) (lf 71301) (lf 71301)) (node (lf 10280714512909316) (lf 7893139524179992) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 60658375) (lf 15420031539272) (lf 60658375) (lf 60658375)) (node (lf 65393383) (lf 11291505739788) (lf 65393383) (lf 65393383))) (node (node (lf 11278859) (lf 13423423281176) (lf 11278859) (lf 11278859)) (node (lf 14641547789) (lf 14181197181980) (lf 14641547789) (lf 14641547789)) (node (lf 21274185) (lf 16795909023756) (lf 21274185) (lf 21274185)) (node (lf 64349875) (lf 8319473550413836) (lf 64349875) (lf 64349875))) (node (node (lf 9575653213215752) (lf 14594749278262) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 63796915) (lf 8741138678726686) (lf 63796915) (lf 63796915)) (node (lf 25473621) (lf 16385209064484) (lf 25473621) (lf 25473621)) (node (lf 65145) (lf 32791128120) (lf 65145) (lf 65145))) (node (node (lf 21649238665) (lf 17061789054992) (lf 21649238665) (lf 21649238665)) (node (lf 8740697631) (lf 26876612654) (lf 8740697631) (lf 8740697631)) (node (lf 7931769028452512) (lf 32002333756) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 208167) (lf 16790399776810) (lf 208167) (lf 208167)))) (node (node (node (lf 9703941) (lf 209261) (lf 9703941) (lf 9703941)) (node (lf 60649127) (lf 7472301445513240) (lf 60649127) (lf 60649127)) (node (lf 31325522569) (lf 33319088204) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 8314800625960972) (lf 65918635) (lf 65918635))) (node (node (lf 3896777221) (lf 26222821404) (lf 3896777221) (lf 3896777221)) (node (lf 16241060825228) (lf 27681922076) (lf 16241060825228) (lf 16241060825228)) (node (lf 28105872017) (lf 28361959444) (lf 28105872017) (lf 28105872017)) (node (lf 64342741) (lf 13075775778830) (lf 64342741) (lf 64342741))) (node (node (lf 28093784717) (lf 14182435036224) (lf 28093784717) (lf 28093784717)) (node (lf 8470687271) (lf 7893829403307052) (lf 8470687271) (lf 8470687271)) (node (lf 56988313) (lf 14525355555882) (lf 56988313) (lf 56988313)) (node (lf 209815) (lf 8385584908751908) (lf 209815) (lf 209815))) (node (node (lf 49100427) (lf 12801165253648) (lf 49100427) (lf 49100427)) (node (lf 17062194719) (lf 12806283359286) (lf 17062194719) (lf 17062194719)) (node (lf 120551) (lf 9776435043336) (lf 120551) (lf 120551)) (node (lf 201017) (lf 15966568216624) (lf 201017) (lf 201017)))) (node (node (node (lf 51726981) (lf 199555) (lf 51726981) (lf 51726981)) (node (lf 31184734344) (lf 8741137873420312) (lf 31184734344) (lf 31184734344)) (node (lf 10354461197) (lf 15346490689544) (lf 10354461197) (lf 10354461197)) (node (lf 29138479) (lf 8385581687526412) (lf 29138479) (lf 29138479))) (node (node (lf 23123270276) (lf 13770109259806) (lf 23123270276) (lf 23123270276)) (node (lf 14910510607) (lf 12528165346334) (lf 14910510607) (lf 14910510607)) (node (lf 6128983214411523140) (lf 29977296946) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31779433) (lf 6204151675507732) (lf 31779433) (lf 31779433))) (node (node (lf 9712814068605956) (lf 28505319500) (lf 9712814068605956) (lf 9712814068605956)) (node (lf 16257413657) (lf 13767013863468) (lf 16257413657) (lf 16257413657)) (node (lf 128735) (lf 29976721456) (lf 128735) (lf 128735)) (node (lf 220433) (lf 8316590553594916) (lf 220433) (lf 220433))) (node (node (lf 25677872783) (lf 7895062595801104) (lf 25677872783) (lf 25677872783)) (node (lf 17071673) (lf 13219137093690) (lf 17071673) (lf 17071673)) (node (lf 28625445) (lf 7330049980126216) (lf 28625445) (lf 28625445)) (node (lf 206149) (lf 15969252575292) (lf 206149) (lf 206149)))) (node (node (node (lf 9804456457) (lf 13424763366416) (lf 9804456457) (lf 9804456457)) (node (lf 6588487181) (lf 15416273426460) (lf 6588487181) (lf 6588487181)) (node (lf 6020685853350202382) (lf 14522663326732) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 56881) (lf 13075507345420) (lf 56881) (lf 56881))) (node (node (lf 14175577117830) (lf 15416291016748) (lf 14175577117830) (lf 14175577117830)) (node (lf 17064465) (lf 8738527338591262) (lf 17064465) (lf 17064465)) (node (lf 6165082517612825622) (lf 32002359406) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 128747) (lf 22858985514) (lf 128747) (lf 128747))) (node (node (lf 41758355) (lf 17072537792608) (lf 41758355) (lf 41758355)) (node (lf 33738815147) (lf 17066889341998) (lf 33738815147) (lf 33738815147)) (node (lf 59095765) (lf 58488888) (lf 59095765) (lf 59095765)) (node (lf 213279) (lf 12117459623978) (lf 213279) (lf 213279))) (node (node (lf 13215790084240) (lf 20421031960) (lf 13215790084240) (lf 13215790084240)) (node (lf 100933) (lf 13769698218048) (lf 100933) (lf 100933)) (node (lf 27577895) (lf 8388192490790920) (lf 27577895) (lf 27577895)) (lf 215375)))) (node (node (node (node (lf 71303) (lf 220075) (lf 71303) (lf 71303)) (node (lf 84613) (lf 14588952206360) (lf 84613) (lf 84613)) (node (lf 14112034373) (lf 8740319682144328) (lf 14112034373) (lf 14112034373)) (node (lf 65393353) (lf 21511567372) (lf 65393353) (lf 65393353))) (node (node (lf 40704651) (lf 13426107645976) (lf 40704651) (lf 40704651)) (node (lf 23801976461) (lf 15418957791260) (lf 23801976461) (lf 23801976461)) (node (lf 21274129) (lf 15346760698894) (lf 21274129) (lf 21274129)) (node (lf 16271074901) (lf 11015017736206) (lf 16271074901) (lf 16271074901))) (node (node (lf 23794622093) (lf 26220231734) (lf 23794622093) (lf 23794622093)) (node (lf 47008405) (lf 12804923350060) (lf 47008405) (lf 47008405)) (node (lf 25473561) (lf 15348109172774) (lf 25473561) (lf 25473561)) (node (lf 65089) (lf 31717382204) (lf 65089) (lf 65089))) (node (node (lf 14863981684872) (lf 6414432739015696) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062723127) (lf 33069102) (lf 17062723127) (lf 17062723127)) (node (lf 52837) (lf 16247778498628) (lf 52837) (lf 52837)) (node (lf 211245) (lf 8317003675764778) (lf 211245) (lf 211245)))) (node (node (node (lf 18094597) (lf 218023) (lf 18094597) (lf 18094597)) (node (lf 61165221) (lf 13764329508888) (lf 61165221) (lf 61165221)) (node (lf 7614145052117128) (lf 8741145121177678) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28613165) (lf 11426239368204) (lf 28613165) (lf 28613165))) (node (node (lf 10346576397) (lf 28496930844) (lf 10346576397) (lf 10346576397)) (node (lf 14911036971) (lf 17072526508060) (lf 14911036971) (lf 14911036971)) (node (lf 28105609360) (lf 15348104454164) (lf 28105609360) (lf 28105609360)) (node (lf 33354359) (lf 15962004813838) (lf 33354359) (lf 33354359))) (node (node (lf 28097979017) (lf 17068242825280) (lf 28097979017) (lf 28097979017)) (node (lf 25683650215) (lf 7894104281216044) (lf 25683650215) (lf 25683650215)) (node (lf 63069) (lf 15971283161130) (lf 63069) (lf 63069)) (node (lf 206089) (lf 8315628480913444) (lf 206089) (lf 206089))) (node (node (lf 9996488740972556) (lf 17061789064208) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25954184863) (lf 13768356040758) (lf 25954184863) (lf 25954184863)) (node (lf 120515) (lf 11703821554696) (lf 120515) (lf 120515)) (node (lf 212283) (lf 8600953361059888) (lf 212283) (lf 212283)))) (node (node (node (lf 18616839) (lf 211867) (lf 18616839) (lf 18616839)) (node (lf 5372024291182269986) (lf 21226339356) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14649952781) (lf 28355622920) (lf 14649952781) (lf 14649952781)) (node (lf 62772454) (lf 12113434140684) (lf 62772454) (lf 62772454))) (node (node (lf 10611335695) (lf 14590448019486) (lf 10611335695) (lf 10611335695)) (node (lf 14914706959) (lf 14177439079454) (lf 14914706959) (lf 14914706959)) (node (lf 32939281045) (lf 58540092) (lf 32939281045) (lf 32939281045)) (node (lf 6777679273082794040) (lf 7330463907602452) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 40184453) (lf 14596220692558) (lf 40184453) (lf 40184453)) (node (lf 21456599675416) (lf 7895478670761004) (lf 21456599675416) (lf 21456599675416)) (node (lf 108187) (lf 15352406777904) (lf 108187) (lf 108187)) (node (lf 206101) (lf 8390120394250276) (lf 206101) (lf 206101))) (node (node (lf 7824008820894862) (lf 17061789079568) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 17068593) (lf 24997566522) (lf 17068593) (lf 17068593)) (node (lf 62247653) (lf 7330599735944200) (lf 62247653) (lf 62247653)) (node (lf 213321) (lf 16383181627452) (lf 213321) (lf 213321)))) (node (node (node (lf 20573393543) (lf 21915277328) (lf 20573393543) (lf 20573393543)) (node (lf 14641550885) (lf 24979725340) (lf 14641550885) (lf 14641550885)) (node (lf 32132931215) (lf 28356671500) (lf 32132931215) (lf 32132931215)) (node (lf 55889) (lf 16236615333900) (lf 55889) (lf 55889))) (node (node (lf 74257) (lf 24445217838) (lf 74257) (lf 74257)) (node (lf 25950509713) (lf 13215378997278) (lf 25950509713) (lf 25950509713)) (node (lf 126681) (lf 15347303339044) (lf 126681) (lf 126681)) (node (lf 65923821) (lf 16240655521834) (lf 65923821) (lf 65923821))) (node (node (lf 48049799) (lf 33328790648) (lf 48049799) (lf 48049799)) (node (lf 17205419660442) (lf 14181197181998) (lf 17205419660442) (lf 17205419660442)) (node (lf 49759) (lf 31730751544) (lf 49759) (lf 49759)) (node (lf 220447) (lf 8174891796815914) (lf 220447) (lf 220447))) (node (node (lf 15418974875792) (lf 6062590089247768) (lf 15418974875792) (lf 15418974875792)) (node (lf 5840189336398889988) (lf 25802872896) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61198023) (lf 5780013988191244) (lf 61198023) (lf 61198023)) (lf 212309)))) (node (node (node (node (lf 83595) (lf 207203) (lf 83595) (lf 83595)) (node (lf 7394315783) (lf 6556820569615384) (lf 7394315783) (lf 7394315783)) (node (lf 14112033289) (lf 14596199980108) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 16376747056140) (lf 29152811) (lf 29152811))) (node (node (lf 44899979) (lf 15419375140888) (lf 44899979) (lf 44899979)) (node (lf 31855040141) (lf 17069305270300) (lf 31855040141) (lf 31855040141)) (node (lf 25469517) (lf 15348102881294) (lf 25469517) (lf 25469517)) (node (lf 65399539) (lf 16376747580430) (lf 65399539) (lf 65399539))) (node (node (lf 28089589385) (lf 14593536337978) (lf 28089589385) (lf 28089589385)) (node (lf 46745748) (lf 14179318127660) (lf 46745748) (lf 46745748)) (node (lf 59093717) (lf 15349988228134) (lf 59093717) (lf 59093717)) (node (lf 31769153) (lf 15970877886544) (lf 31769153) (lf 31769153))) (node (node (lf 8141339) (lf 6415394811697168) (lf 8141339) (lf 8141339)) (node (lf 8471211567) (lf 15421642156078) (lf 8471211567) (lf 8471211567)) (node (lf 58987) (lf 16386969361516) (lf 58987) (lf 58987)) (node (lf 201009) (lf 8390121199556650) (lf 201009) (lf 201009)))) (node (node (node (lf 37032581) (lf 205173) (lf 37032581) (lf 37032581)) (node (lf 46484105) (lf 17062862821400) (lf 46484105) (lf 46484105)) (node (lf 8177645701662856) (lf 15421650026580) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31871060140) (lf 6274519346467852) (lf 31871060140) (lf 31871060140))) (node (node (lf 4830535840239196676) (lf 33337176092) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 8468585999) (lf 6415396690745374) (lf 8468585999) (lf 8468585999)) (node (lf 43603) (lf 16383594257428) (lf 43603) (lf 43603)) (node (lf 65400563) (lf 11703824700436) (lf 65400563) (lf 65400563))) (node (node (lf 13380115) (lf 26894702664) (lf 13380115) (lf 13380115)) (node (lf 13081309170838) (lf 13217244938284) (lf 13081309170838) (lf 13081309170838)) (node (lf 38427) (lf 16383600024618) (lf 38427) (lf 38427)) (node (lf 203021) (lf 16239836557348) (lf 203021) (lf 203021))) (node (node (lf 9998691925764108) (lf 12801169978384) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25819968670) (lf 14180672904246) (lf 25819968670) (lf 25819968670)) (node (lf 8530729332999330) (lf 15964429144072) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 209815) (lf 31972685880) (lf 209815) (lf 209815)))) (node (node (node (lf 39657095) (lf 219519) (lf 39657095) (lf 39657095)) (node (lf 12804953031818) (lf 23097530396) (lf 12804953031818) (lf 12804953031818)) (node (lf 5984586550283113484) (lf 16385201724424) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 32139496654) (lf 8315625259687948) (lf 32139496654) (lf 32139496654))) (node (node (lf 4866635141830415366) (lf 21918972958) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6589012497) (lf 6556821374921758) (lf 6589012497) (lf 6589012497)) (node (lf 8599858840176788) (lf 27959273040) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17144231350488) (lf 22053681188) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 77335) (lf 27700034638) (lf 77335) (lf 77335)) (node (lf 16525326907) (lf 8740315924047916) (lf 16525326907) (lf 16525326907)) (node (lf 8811378329097370) (lf 16383601597488) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 220441) (lf 12116923801638) (lf 220441) (lf 220441))) (node (node (lf 30241275545) (lf 7895887229528080) (lf 30241275545) (lf 30241275545)) (node (lf 50691248) (lf 8740317803096122) (lf 50691248) (lf 50691248)) (node (lf 64346853) (lf 14311925774344) (lf 64346853) (lf 64346853)) (node (lf 211277) (lf 16386939738172) (lf 211277) (lf 211277)))) (node (node (node (lf 38081157) (lf 14594739316752) (lf 38081157) (lf 38081157)) (node (lf 8200149541) (lf 30089960476) (lf 8200149541) (lf 8200149541)) (node (lf 8389164252630158) (lf 14526153000972) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 53809) (lf 7331424906542092) (lf 53809) (lf 53809))) (node (node (lf 6581132809) (lf 30107549742) (lf 6581132809) (lf 6581132809)) (node (lf 15450531347) (lf 17063668127774) (lf 15450531347) (lf 15450531347)) (node (lf 108183) (lf 29973575716) (lf 108183) (lf 108183)) (node (lf 65661148) (lf 23664293936) (lf 65661148) (lf 65661148))) (node (node (lf 9855475836790792) (lf 10464707751952) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8202770973) (lf 24997557294) (lf 8202770973) (lf 8202770973)) (node (lf 115423) (lf 28371355708) (lf 115423) (lf 115423)) (node (lf 204069) (lf 22832771114) (lf 204069) (lf 204069))) (node (node (lf 26147) (lf 10878111464472) (lf 26147) (lf 26147)) (node (lf 15694935983236) (lf 7895893671979072) (lf 15694935983236) (lf 15694935983236)) (node (lf 62770855) (lf 8313288797461516) (lf 62770855) (lf 62770855)) (lf 210263))))) (node (node (node (node (node (lf 9735) (lf 217435) (lf 9735) (lf 9735)) (node (lf 84517) (lf 11840171038744) (lf 84517) (lf 84517)) (node (lf 27038279) (lf 17068233125952) (lf 27038279) (lf 27038279)) (node (lf 31773257) (lf 10189288777740) (lf 31773257) (lf 31773257))) (node (node (lf 7047339141565572) (lf 26212317208) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600461) (lf 17066889341980) (lf 14642600461) (lf 14642600461)) (node (lf 21274189) (lf 16247763818508) (lf 21274189) (lf 21274189)) (node (lf 30729779) (lf 8177086793555980) (lf 30729779) (lf 30729779))) (node (node (lf 10884489737) (lf 13426115510326) (lf 10884489737) (lf 10884489737)) (node (lf 48064147) (lf 7895889108576286) (lf 48064147) (lf 48064147)) (node (lf 102039) (lf 16246159497252) (lf 102039) (lf 102039)) (node (lf 33355327) (lf 27959271480) (lf 33355327) (lf 33355327))) (node (node (lf 9857679021582344) (lf 12801165244432) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 97855) (lf 25802866734) (lf 97855) (lf 97855)) (node (lf 30257029793) (lf 31730751548) (lf 30257029793) (lf 30257029793)) (node (lf 202023) (lf 15965762910250) (lf 202023) (lf 202023)))) (node (node (node (lf 68101) (lf 209257) (lf 68101) (lf 68101)) (node (lf 10351222038742022) (lf 7894101596861464) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 31327621831) (lf 28487231564) (lf 31327621831) (lf 31327621831)) (node (lf 65920747) (lf 6696319497816076) (lf 65920747) (lf 65920747))) (node (node (lf 72205) (lf 24470383644) (lf 72205) (lf 72205)) (node (lf 12117892221068) (lf 33317492764) (lf 12117892221068) (lf 12117892221068)) (node (lf 21271057) (lf 16247764342798) (lf 21271057) (lf 21271057)) (node (lf 127733) (lf 11701385712654) (lf 127733) (lf 127733))) (node (node (lf 23794621065) (lf 26221280314) (lf 23794621065) (lf 23794621065)) (node (lf 64047252) (lf 7049404466883628) (lf 64047252) (lf 64047252)) (node (lf 65389273) (lf 28364533802) (lf 65389273) (lf 65389273)) (node (lf 203659) (lf 7330053738222628) (lf 203659) (lf 203659))) (node (node (lf 41760395) (lf 8737563386861584) (lf 41760395) (lf 41760395)) (node (lf 17062196767) (lf 33319088174) (lf 17062196767) (lf 17062196767)) (node (lf 124645) (lf 7327988395808776) (lf 124645) (lf 124645)) (node (lf 210231) (lf 13080339183664) (lf 210231) (lf 210231)))) (node (node (node (lf 51714693) (lf 214393) (lf 51714693) (lf 51714693)) (node (lf 31184735396) (lf 7895888303269912) (lf 31184735396) (lf 31184735396)) (node (lf 61710027) (lf 15343537888264) (lf 61710027) (lf 61710027)) (node (lf 29150799) (lf 7330050516997132) (lf 29150799) (lf 29150799))) (node (node (lf 11839114384516) (lf 26213899294) (lf 11839114384516) (lf 11839114384516)) (node (lf 14910510631) (lf 7893140329486366) (lf 14910510631) (lf 14910510631)) (node (lf 108179) (lf 28364587050) (lf 108179) (lf 108179)) (node (lf 17075645566134) (lf 15964432289812) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 7400970914441363) (lf 26894728264) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8739122713) (lf 13217258045484) (lf 8739122713) (lf 8739122713)) (node (lf 128733) (lf 28366106672) (lf 128733) (lf 128733)) (node (lf 211217) (lf 15964957603876) (lf 211217) (lf 211217))) (node (node (lf 10069198377856014) (lf 13213499949072) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740698673) (lf 17066890948662) (lf 8740698673) (lf 8740698673)) (node (lf 27576869) (lf 7329775102217224) (lf 27576869) (lf 27576869)) (node (lf 200005) (lf 16243326221372) (lf 200005) (lf 200005)))) (node (node (node (lf 3359904263) (lf 11841665259536) (lf 3359904263) (lf 3359904263)) (node (lf 88621) (lf 23105394716) (lf 88621) (lf 88621)) (node (lf 6020121941324106766) (lf 29972568076) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29151825) (lf 16236615331852) (lf 29151825) (lf 29151825))) (node (node (lf 27824824975) (lf 13426112888876) (lf 27824824975) (lf 27824824975)) (node (lf 8737020433) (lf 7049677465744414) (lf 8737020433) (lf 8737020433)) (node (lf 42567) (lf 31733923948) (lf 42567) (lf 42567)) (node (lf 33355371) (lf 16377557605414) (lf 33355371) (lf 33355371))) (node (node (lf 40185491) (lf 17070935568468) (lf 40185491) (lf 40185491)) (node (lf 5660817893911712794) (lf 12806265531438) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 24422989) (lf 29977245746) (lf 24422989) (lf 24422989)) (node (lf 218397) (lf 16377544472614) (lf 218397) (lf 218397))) (node (node (lf 30241272465) (lf 17061790674960) (lf 30241272465) (lf 30241272465)) (node (lf 101059) (lf 13769685110848) (lf 101059) (lf 101059)) (node (lf 60132005) (lf 7331836686534664) (lf 60132005) (lf 60132005)) (node (lf 221517) (lf 8390124689217604) (lf 221517) (lf 221517))))) (node (node (node (node (lf 75397) (lf 213345) (lf 75397) (lf 75397)) (node (lf 20079518696452) (lf 8737564460603416) (lf 20079518696452) (lf 20079518696452)) (node (lf 60661447) (lf 26876614728) (lf 60661447) (lf 60661447)) (node (lf 61198025) (lf 11703822603276) (lf 61198025) (lf 61198025))) (node (node (lf 19667467) (lf 26212326424) (lf 19667467) (lf 19667467)) (node (lf 14645746189) (lf 15418152481820) (lf 14645746189) (lf 14645746189)) (node (lf 10892382737) (lf 16797519636492) (lf 10892382737) (lf 10892382737)) (node (lf 64874163) (lf 8389842295115788) (lf 64874163) (lf 64874163))) (node (node (lf 9575653213214728) (lf 15419383005238) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 63792787) (lf 15414402269214) (lf 63792787) (lf 63792787)) (node (lf 23374409) (lf 14522670142502) (lf 23374409) (lf 23374409)) (node (lf 33354337) (lf 26348652604) (lf 33354337) (lf 33354337))) (node (node (lf 29167530633) (lf 19360397328) (lf 29167530633) (lf 29167530633)) (node (lf 17062723131) (lf 28476217390) (lf 17062723131) (lf 17062723131)) (node (lf 15491736383648) (lf 32804497468) (lf 15491736383648) (lf 15491736383648)) (node (lf 197931) (lf 8175853869497386) (lf 197931) (lf 197931)))) (node (node (node (lf 18092549) (lf 205711) (lf 18092549) (lf 18092549)) (node (lf 15829951136902) (lf 7894513913724952) (lf 15829951136902) (lf 15829951136902)) (node (lf 31329723081) (lf 7895895551027278) (lf 31329723081) (lf 31329723081)) (node (lf 61707947) (lf 8385169370662924) (lf 61707947) (lf 61707947))) (node (node (lf 6047408653) (lf 26894700572) (lf 6047408653) (lf 6047408653)) (node (lf 16241464264844) (lf 15421642156060) (lf 16241464264844) (lf 16241464264844)) (node (lf 30253883025) (lf 14521860114452) (lf 30253883025) (lf 30253883025)) (node (lf 125669) (lf 13075775780878) (lf 125669) (lf 125669))) (node (node (lf 28097979021) (lf 14594751899712) (lf 28097979021) (lf 28097979021)) (node (lf 15988453943) (lf 8738254339730476) (lf 15988453943) (lf 15988453943)) (node (lf 65385113) (lf 15349989276714) (lf 65385113) (lf 65385113)) (node (lf 222127) (lf 12116655366180) (lf 222127) (lf 222127))) (node (node (lf 12803069781130) (lf 13213483686928) (lf 12803069781130) (lf 12803069781130)) (node (lf 17062190623) (lf 7894517940256822) (lf 17062190623) (lf 17062190623)) (node (lf 124647) (lf 7328125834763272) (lf 124647) (lf 124647)) (node (lf 205113) (lf 16241447172144) (lf 205113) (lf 205113)))) (node (node (node (lf 69127) (lf 201607) (lf 69127) (lf 69127)) (node (lf 87595) (lf 15413596962840) (lf 87595) (lf 87595)) (node (lf 14651005509) (lf 14522662278152) (lf 14651005509) (lf 14651005509)) (node (lf 17074804271) (lf 8596687921632268) (lf 17074804271) (lf 17074804271))) (node (node (lf 73231) (lf 26213914654) (lf 73231) (lf 73231)) (node (lf 8468057615) (lf 12803044301854) (lf 8468057615) (lf 8468057615)) (node (lf 6128138514200037396) (lf 55394360) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31779385) (lf 11702191019028) (lf 31779385) (lf 31779385))) (node (node (lf 9716662896174084) (lf 30115938380) (lf 9716662896174084) (lf 9716662896174084)) (node (lf 21449081646104) (lf 15416273442860) (lf 21449081646104) (lf 21449081646104)) (node (lf 114331) (lf 15349990849584) (lf 114331) (lf 114331)) (node (lf 212243) (lf 8317827504185380) (lf 212243) (lf 212243))) (node (node (lf 7821947101064334) (lf 13763255767056) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8740172337) (lf 7472855764734010) (lf 8740172337) (lf 8740172337)) (node (lf 30722629) (lf 8315212405953544) (lf 30722629) (lf 30722629)) (node (lf 202055) (lf 16244131530812) (lf 202055) (lf 202055)))) (node (node (node (lf 9290325648739332) (lf 13425300239376) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 14642600491) (lf 17065547159580) (lf 14642600491) (lf 14642600491)) (node (lf 28105873039) (lf 15347297047564) (lf 28105873039) (lf 28105873039)) (node (lf 55913) (lf 13487825778700) (lf 55913) (lf 55913))) (node (node (lf 14177456430730) (lf 15419380383788) (lf 14177456430730) (lf 14177456430730)) (node (lf 10700453750265872) (lf 12803062133790) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 111315) (lf 32804520052) (lf 111315) (lf 111315)) (node (lf 128699) (lf 22858987562) (lf 128699) (lf 128699))) (node (node (lf 48049811) (lf 17072546181216) (lf 48049811) (lf 48049811)) (node (lf 13081846043802) (lf 24460684334) (lf 13081846043802) (lf 13081846043802)) (node (lf 115421) (lf 28369779768) (lf 115421) (lf 115421)) (node (lf 215327) (lf 12117460672554) (lf 215327) (lf 215327))) (node (node (lf 15414813339792) (lf 15413589063704) (lf 15414813339792) (lf 15414813339792)) (node (lf 11428729413) (lf 14594320930880) (lf 11428729413) (lf 11428729413)) (node (lf 29150759) (lf 8599298724896776) (lf 29150759) (lf 29150759)) (lf 216399)))) (node (node (node (node (lf 75399) (lf 221537) (lf 75399) (lf 75399)) (node (lf 117413) (lf 15413589072920) (lf 117413) (lf 117413)) (node (lf 9816541705) (lf 14595405686856) (lf 9816541705) (lf 9816541705)) (node (lf 17073763371208) (lf 14315162738700) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 44898955) (lf 26212341784) (lf 44898955) (lf 44898955)) (node (lf 31856089771) (lf 17068231524380) (lf 31856089771) (lf 31856089771)) (node (lf 13040392777) (lf 14522663851022) (lf 13040392777) (lf 13040392777)) (node (lf 25579782202468) (lf 21512089614) (lf 25579782202468) (lf 25579782202468))) (node (node (lf 28089589389) (lf 13426116558906) (lf 28089589389) (lf 28089589389)) (node (lf 64317093) (lf 13217241783340) (lf 64317093) (lf 64317093)) (node (lf 31765065) (lf 28363485222) (lf 31765065) (lf 31765065)) (node (lf 33342017) (lf 31985818684) (lf 33342017) (lf 33342017))) (node (node (lf 14864921996424) (lf 8736601314180112) (lf 14864921996424) (lf 14864921996424)) (node (lf 8740691487) (lf 14596199980078) (lf 8740691487) (lf 8740691487)) (node (lf 54885) (lf 16385220598864) (lf 54885) (lf 54885)) (node (lf 219437) (lf 8317828309491754) (lf 219437) (lf 219437)))) (node (node (node (lf 9710085) (lf 219505) (lf 9710085) (lf 9710085)) (node (lf 46485129) (lf 14176633788440) (lf 46485129) (lf 46485129)) (node (lf 8177095005538440) (lf 15420844720206) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 12814616116631596) (lf 8314938064915468) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 4829408839209325572) (lf 28505319452) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 8468586023) (lf 30097850396) (lf 8468586023) (lf 8468586023)) (node (lf 30119664784) (lf 28358766612) (lf 30119664784) (lf 30119664784)) (node (lf 31780407) (lf 16236883769358) (lf 31780407) (lf 31780407))) (node (node (lf 28097987217) (lf 17068653080640) (lf 28097987217) (lf 28097987217)) (node (lf 25683650199) (lf 8738529217639468) (lf 25683650199) (lf 25683650199)) (node (lf 47643) (lf 15972893773866) (lf 47643) (lf 47643)) (node (lf 208137) (lf 8385997225615396) (lf 208137) (lf 208137))) (node (node (lf 9998687764228108) (lf 19360406544) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25684700831) (lf 14592978753590) (lf 25684700831) (lf 25684700831)) (node (lf 120483) (lf 21510516744) (lf 120483) (lf 120483)) (node (lf 198973) (lf 27938289720) (lf 198973) (lf 198973)))) (node (node (node (lf 10231303) (lf 213375) (lf 10231303) (lf 10231303)) (node (lf 5372023466279846922) (lf 15414394371100) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5984586550283113540) (lf 14527762571272) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32139496654) (lf 6908250365648908) (lf 32139496654) (lf 32139496654))) (node (node (lf 10615529999) (lf 14594742986782) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897855681550) (lf 15414394379294) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8600134121530564) (lf 28369829950) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17144231350488) (lf 8319474624155668) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 55915157) (lf 14596229081166) (lf 55915157) (lf 55915157)) (node (lf 95803) (lf 8739903607184428) (lf 95803) (lf 95803)) (node (lf 128715) (lf 15972895346736) (lf 128715) (lf 128715)) (node (lf 211225) (lf 6204154091426854) (lf 211225) (lf 211225))) (node (node (lf 7824008685366414) (lf 19360421904) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 11263474171670576) (lf 7473268081597498) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 64344805) (lf 14311925772296) (lf 64344805) (lf 64344805)) (node (lf 214345) (lf 16248963387452) (lf 214345) (lf 214345)))) (node (node (node (lf 38081159) (lf 26210244624) (lf 38081159) (lf 38081159)) (node (lf 8199099917) (lf 25786604572) (lf 8199099917) (lf 8199099917)) (node (lf 8389164252632262) (lf 29967284236) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 55857) (lf 16374054811660) (lf 55857) (lf 55857))) (node (node (lf 2285640201) (lf 26221245486) (lf 2285640201) (lf 2285640201)) (node (lf 50684561) (lf 13765134815262) (lf 50684561) (lf 50684561)) (node (lf 111255) (lf 15348108648484) (lf 111255) (lf 111255)) (node (lf 64346845) (lf 16378094476330) (lf 64346845) (lf 64346845))) (node (node (lf 78361) (lf 33337179256) (lf 78361) (lf 78361)) (node (lf 17205014647962) (lf 14593515615278) (lf 17205014647962) (lf 17205014647962)) (node (lf 48719) (lf 32002333752) (lf 48719) (lf 48719)) (node (lf 198949) (lf 8315629286219818) (lf 198949) (lf 198949))) (node (node (lf 18979) (lf 7469964983286808) (lf 18979) (lf 18979)) (node (lf 5840189336935760900) (lf 7895481355115584) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61197991) (lf 5991120222297100) (lf 61197991) (lf 61197991)) (lf 214357)))) (node (node (node (node (lf 99979) (lf 209251) (lf 99979) (lf 99979)) (node (lf 13838868007) (lf 12527378918424) (lf 13838868007) (lf 13838868007)) (node (lf 5912387943877872708) (lf 15420836846668) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62773995) (lf 5992632050796556) (lf 62773995) (lf 62773995))) (node (node (lf 53288587) (lf 17068642594840) (lf 53288587) (lf 53288587)) (node (lf 23801973389) (lf 26876612636) (lf 23801973389) (lf 23801973389)) (node (lf 13040392721) (lf 28357193742) (lf 13040392721) (lf 13040392721)) (node (lf 64349909) (lf 11289068849166) (lf 64349909) (lf 64349909))) (node (node (lf 23798817423) (lf 14594750326842) (lf 23798817423) (lf 23798817423)) (node (lf 64054436) (lf 15416273427500) (lf 64054436) (lf 64054436)) (node (lf 56994505) (lf 16385209588774) (lf 56994505) (lf 56994505)) (node (lf 49729) (lf 11429460593700) (lf 49729) (lf 49729))) (node (node (lf 15481371) (lf 6767238535206928) (lf 15481371) (lf 15481371)) (node (lf 8471211551) (lf 17070915889198) (lf 8471211551) (lf 8471211551)) (node (lf 58915) (lf 16799286225004) (lf 58915) (lf 58915)) (node (lf 203057) (lf 12255704933424) (lf 203057) (lf 203057)))) (node (node (node (lf 39129733) (lf 203659) (lf 39129733) (lf 39129733)) (node (lf 61170341) (lf 20434163736) (lf 61170341) (lf 61170341)) (node (lf 104011) (lf 17070917480532) (lf 104011) (lf 104011)) (node (lf 122479) (lf 11701116228620) (lf 122479) (lf 122479))) (node (node (lf 23257750155) (lf 42794012) (lf 23257750155) (lf 23257750155)) (node (lf 14914708015) (lf 6556134180149278) (lf 14914708015) (lf 14914708015)) (node (lf 42515) (lf 28363014180) (lf 42515) (lf 42515)) (node (lf 65400551) (lf 21513662484) (lf 65400551) (lf 65400551))) (node (node (lf 13383187) (lf 14183106911304) (lf 13383187) (lf 13383187)) (node (lf 16930540709030) (lf 7261197895761964) (lf 16930540709030) (lf 16930540709030)) (node (lf 6237280849675981850) (lf 16385210637354) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 206093) (lf 16789594468388) (lf 206093) (lf 206093))) (node (node (lf 81439) (lf 8738525459543056) (lf 81439) (lf 81439)) (node (lf 25819966622) (lf 7895892329801782) (lf 25819966622) (lf 25819966622)) (node (lf 117349) (lf 16239307053064) (lf 117349) (lf 117349)) (node (lf 213313) (lf 32779565112) (lf 213313) (lf 213313)))) (node (node (node (lf 43851399) (lf 221567) (lf 43851399) (lf 43851399)) (node (lf 16105367230114) (lf 12530044393500) (lf 16105367230114) (lf 16105367230114)) (node (lf 5984586550283110412) (lf 15343538936844) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 29153897) (lf 8385994004389900) (lf 29153897) (lf 29153897))) (node (node (lf 4866635143709463558) (lf 26213940254) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 12869165) (lf 6767927609027614) (lf 12869165) (lf 12869165)) (node (lf 8600133718083732) (lf 28374548560) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33484820696) (lf 16239850215460) (lf 33484820696) (lf 33484820696))) (node (node (lf 6565395) (lf 15421642156067) (lf 6565395) (lf 6565395)) (node (lf 8202774059) (lf 14591647590444) (lf 8202774059) (lf 8202774059)) (node (lf 113245) (lf 16385212210224) (lf 113245) (lf 113245)) (node (lf 211229) (lf 13078997006374) (lf 211229) (lf 211229))) (node (node (lf 25946308241) (lf 8740312165951504) (lf 25946308241) (lf 25946308241)) (node (lf 50691232) (lf 14593526638650) (lf 50691232) (lf 50691232)) (node (lf 62245573) (lf 15961199507464) (lf 62245573) (lf 62245573)) (node (lf 212301) (lf 16799526607932) (lf 212301) (lf 212301)))) (node (node (node (lf 40182409) (lf 15419373043728) (lf 40182409) (lf 40182409)) (node (lf 6588484109) (lf 33317477404) (lf 6588484109) (lf 6588484109)) (node (lf 8389164117101710) (lf 15350786721804) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 27566641) (lf 8175849842965516) (lf 27566641) (lf 27566641))) (node (node (lf 10876100105) (lf 30115938350) (lf 10876100105) (lf 10876100105)) (node (lf 10770410849977362) (lf 21239470110) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 114375) (lf 15349987703844) (lf 114375) (lf 114375)) (node (lf 65657052) (lf 16378899782704) (lf 65657052) (lf 65657052))) (node (node (lf 9857674860046344) (lf 8736188997316624) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740166173) (lf 25789759534) (lf 8740166173) (lf 8740166173)) (node (lf 114383) (lf 29981968444) (lf 114383) (lf 114383)) (node (lf 207141) (lf 16240641863722) (lf 207141) (lf 207141))) (node (node (lf 84643) (lf 11840163174424) (lf 84643) (lf 84643)) (node (lf 8036632260609156) (lf 8740318608402496) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 60657319) (lf 8383657542163468) (lf 60657319) (lf 60657319)) (lf 214359))))) (node (node (node (node (node (lf 4650039322884967428) (lf 221531) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20072002503684) (lf 7259820821862424) (lf 20072002503684) (lf 20072002503684)) (node (lf 5876288089845695494) (lf 14183076239432) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 12674634408839240) (lf 7328538688497676) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 71179) (lf 13421544225816) (lf 71179) (lf 71179)) (node (lf 8199096845) (lf 24460684316) (lf 8199096845) (lf 8199096845)) (node (lf 10892384785) (lf 16383592160268) (lf 10892384785) (lf 10892384785)) (node (lf 32304755) (lf 8317824282959884) (lf 32304755) (lf 32304755))) (node (node (lf 9575649051678728) (lf 26220206134) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 63794867) (lf 8740314044999710) (lf 63794867) (lf 63794867)) (node (lf 126615) (lf 16247770109988) (lf 126615) (lf 126615)) (node (lf 33349183) (lf 31180509240) (lf 33349183) (lf 33349183))) (node (node (lf 21649239701) (lf 13213483677712) (lf 21649239701) (lf 21649239701)) (node (lf 8740697655) (lf 15420031537198) (lf 8740697655) (lf 8740697655)) (node (lf 30255981217) (lf 31733897276) (lf 30255981217) (lf 30255981217)) (node (lf 204071) (lf 16240641865770) (lf 204071) (lf 204071)))) (node (node (node (lf 3412485) (lf 199021) (lf 3412485) (lf 3412485)) (node (lf 5299825684776764422) (lf 8738526533284888) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 31327621829) (lf 17072526508108) (lf 31327621829) (lf 31327621829)) (node (lf 62772939) (lf 7329638200133644) (lf 62772939) (lf 62772939))) (node (node (lf 3896777227) (lf 26220194844) (lf 3896777227) (lf 3896777227)) (node (lf 16241464267940) (lf 33069084) (lf 16241464267940) (lf 16241464267940)) (node (lf 25469457) (lf 16383592684558) (lf 25469457) (lf 25469457)) (node (lf 65399525) (lf 12113702576142) (lf 65399525) (lf 65399525))) (node (node (lf 28089588361) (lf 13770118172736) (lf 28089588361) (lf 28089588361)) (node (lf 93751) (lf 12530050165804) (lf 93751) (lf 93751)) (node (lf 59093657) (lf 29975146538) (lf 59093657) (lf 59093657)) (node (lf 206083) (lf 8174478674646052) (lf 206083) (lf 206083))) (node (node (lf 49102491) (lf 11839110404112) (lf 49102491) (lf 49102491)) (node (lf 8470158879) (lf 6768205708162102) (lf 8470158879) (lf 8470158879)) (node (lf 117443) (lf 8313150821636104) (lf 117443) (lf 117443)) (node (lf 214327) (lf 13492657616944) (lf 214327) (lf 214327)))) (node (node (node (lf 43330181) (lf 215971) (lf 43330181) (lf 43330181)) (node (lf 31182112904) (lf 8740313239693336) (lf 31182112904) (lf 31182112904)) (node (lf 54367883) (lf 28361953288) (lf 54367883) (lf 54367883)) (node (lf 33349199) (lf 8174475453420556) (lf 33349199) (lf 33349199))) (node (node (lf 23123270282) (lf 13425303909406) (lf 23123270282) (lf 23123270282)) (node (lf 8468059663) (lf 8737565265909790) (lf 8468059663) (lf 8468059663)) (node (lf 109141) (lf 29975199786) (lf 109141) (lf 109141)) (node (lf 127609) (lf 16239310198804) (lf 127609) (lf 127609))) (node (node (lf 76309) (lf 27700010060) (lf 76309) (lf 76309)) (node (lf 16257413687) (lf 7895066353897516) (lf 16257413687) (lf 16257413687)) (node (lf 113307) (lf 29976719408) (lf 113307) (lf 113307)) (node (lf 213265) (lf 16239836559396) (lf 213265) (lf 213265))) (node (node (lf 5155429569463331854) (lf 13763242659856) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17071677) (lf 7894518477127738) (lf 17071677) (lf 17071677)) (node (lf 30726757) (lf 6204150064894984) (lf 30726757) (lf 30726757)) (node (lf 202053) (lf 16380765699132) (lf 202053) (lf 202053)))) (node (node (node (lf 9804452359) (lf 13423421184016) (lf 9804452359) (lf 9804452359)) (node (lf 6588487205) (lf 14179318126620) (lf 6588487205) (lf 6588487205)) (node (lf 6020685853485732878) (lf 15346491738124) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29151793) (lf 16374054809612) (lf 29151793) (lf 29151793))) (node (node (lf 10877042234502) (lf 14591657289772) (lf 10877042234502) (lf 10877042234502)) (node (lf 17064493) (lf 7471889933956126) (lf 17064493) (lf 17064493)) (node (lf 60999) (lf 31985818707) (lf 60999) (lf 60999)) (node (lf 33355323) (lf 12117486886954) (lf 33355323) (lf 33355323))) (node (node (lf 41759383) (lf 28496952404) (lf 41759383) (lf 41759383)) (node (lf 25684698795) (lf 13218583964718) (lf 25684698795) (lf 25684698795)) (node (lf 24422941) (lf 16385212734514) (lf 24422941) (lf 24422941)) (node (lf 220445) (lf 8390120662685734) (lf 220445) (lf 220445))) (node (node (lf 30249665177) (lf 11840162641944) (lf 30249665177) (lf 30249665177)) (node (lf 102083) (lf 7895069038252096) (lf 102083) (lf 102083)) (node (lf 118375) (lf 8177086256685064) (lf 118375) (lf 118375)) (node (lf 210255) (lf 8601369972890704) (lf 210255) (lf 210255))))) (node (node (node (node (lf 83589) (lf 215393) (lf 83589) (lf 83589)) (node (lf 10280714512909316) (lf 11840184145944) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 54365831) (lf 7895482428857416) (lf 54365831) (lf 54365831)) (node (lf 65393381) (lf 12116139466764) (lf 65393381) (lf 65393381))) (node (node (lf 11279883) (lf 13424765463576) (lf 11279883) (lf 11279883)) (node (lf 5408123594653062156) (lf 17067426214940) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 25469519) (lf 29972569102) (lf 25469519) (lf 25469519)) (node (lf 8813030826419378) (lf 8600948529221644) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 19499129481) (lf 17068650459190) (lf 19499129481) (lf 19499129481)) (node (lf 32664022707) (lf 17063669723166) (lf 32664022707) (lf 32664022707)) (node (lf 31765077) (lf 15347303863334) (lf 31765077) (lf 31765077)) (node (lf 33354305) (lf 27959271484) (lf 33354305) (lf 33354305))) (node (node (lf 11015690987656) (lf 6062589015505936) (lf 11015690987656) (lf 11015690987656)) (node (lf 8740695599) (lf 30089975854) (lf 8740695599) (lf 8740695599)) (node (lf 15491736379552) (lf 16247776925758) (lf 15491736379552) (lf 15491736379552)) (node (lf 199979) (lf 8316591358901290) (lf 199979) (lf 199979)))) (node (node (node (lf 5511685) (lf 211313) (lf 5511685) (lf 5511685)) (node (lf 46485157) (lf 8738938850148376) (lf 46485157) (lf 46485157)) (node (lf 31327621769) (lf 8740320487450702) (lf 31327621769) (lf 31327621769)) (node (lf 121453) (lf 5992769489751052) (lf 121453) (lf 121453))) (node (node (lf 10342375949) (lf 51157020) (lf 10342375949) (lf 10342375949)) (node (lf 6589011495) (lf 17070915889180) (lf 6589011495) (lf 6589011495)) (node (lf 30253879953) (lf 14522665423892) (lf 30253879953) (lf 30253879953)) (node (lf 125653) (lf 13488094214158) (lf 125653) (lf 125653))) (node (node (lf 23798817417) (lf 15418975371328) (lf 23798817417) (lf 23798817417)) (node (lf 5588619561984091158) (lf 12530063273004) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 48733) (lf 14526160865322) (lf 48733) (lf 48733)) (node (lf 198921) (lf 7330466055086116) (lf 198921) (lf 198921))) (node (node (lf 8194897421) (lf 19347299344) (lf 8194897421) (lf 8194897421)) (node (lf 25954186935) (lf 8738942876680246) (lf 25954186935) (lf 25954186935)) (node (lf 118467) (lf 6906325683415048) (lf 118467) (lf 118467)) (node (lf 207161) (lf 16378886649904) (lf 207161) (lf 207161)))) (node (node (node (lf 3936775) (lf 213919) (lf 3936775) (lf 3936775)) (node (lf 7931189803) (lf 17062864416792) (lf 7931189803) (lf 7931189803)) (node (lf 10891856397) (lf 14523467587592) (lf 10891856397) (lf 10891856397)) (node (lf 17074789935) (lf 6274931663331340) (lf 17074789935) (lf 17074789935))) (node (node (lf 6312697351) (lf 14177439090206) (lf 6312697351) (lf 6312697351)) (node (lf 14914706983) (lf 13215362735134) (lf 14914706983) (lf 14914706983)) (node (lf 6128983214411523092) (lf 58540088) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16271069753) (lf 7330051590738964) (lf 16271069753) (lf 16271069753))) (node (node (lf 40184467) (lf 33337176140) (lf 40184467) (lf 40184467)) (node (lf 21456599675446) (lf 17065547175980) (lf 21456599675446) (lf 21456599675446)) (node (lf 108235) (lf 14526162438192) (lf 108235) (lf 108235)) (node (lf 198933) (lf 8319476771639332) (lf 198933) (lf 198933))) (node (node (lf 7824008820896918) (lf 14175560046608) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17070649) (lf 13768892911674) (lf 17070649) (lf 17070649)) (node (lf 30722597) (lf 12112897269768) (lf 30722597) (lf 30722597)) (node (lf 204103) (lf 15970863194172) (lf 204103) (lf 204103)))) (node (node (node (lf 9293624183622660) (lf 13216054804496) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8199099941) (lf 23118501916) (lf 8199099941) (lf 8199099941)) (node (lf 32132931271) (lf 14523468636172) (lf 32132931271) (lf 32132931271)) (node (lf 28627537) (lf 14312462645260) (lf 28627537) (lf 28627537))) (node (node (lf 14177456430726) (lf 23128243244) (lf 14177456430726) (lf 14177456430726)) (node (lf 50684589) (lf 7894514719031326) (lf 50684589) (lf 50684589)) (node (lf 114393) (lf 15346766466084) (lf 114393) (lf 114393)) (node (lf 65922747) (lf 13491876431914) (lf 65922747) (lf 65922747))) (node (node (lf 41758343) (lf 30107565152) (lf 41758343) (lf 41758343)) (node (lf 17205419664554) (lf 13219120837678) (lf 17205419664554) (lf 17205419664554)) (node (lf 113365) (lf 29980392504) (lf 113365) (lf 113365)) (node (lf 217375) (lf 6908254392180778) (lf 217375) (lf 217375))) (node (node (lf 15418974878872) (lf 17062862796824) (lf 15418974878872) (lf 15418974878872)) (node (lf 13576213061) (lf 15418957797440) (lf 13576213061) (lf 13576213061)) (node (lf 62771943) (lf 8319473013542920) (lf 62771943) (lf 62771943)) (lf 221519)))) (node (node (node (node (lf 99975) (lf 197987) (lf 99975) (lf 99975)) (node (lf 45435525) (lf 17062862806040) (lf 45435525) (lf 45435525)) (node (lf 14112034313) (lf 15420039413832) (lf 14112034313) (lf 14112034313)) (node (lf 120427) (lf 15964430192652) (lf 120427) (lf 120427))) (node (node (lf 53287563) (lf 14182424550424) (lf 53287563) (lf 53287563)) (node (lf 23264578189) (lf 25802866716) (lf 23264578189) (lf 23264578189)) (node (lf 21273161) (lf 15347297571854) (lf 21273161) (lf 21273161)) (node (lf 25579782195284) (lf 21512091662) (lf 25579782195284) (lf 25579782195284))) (node (node (lf 21647138441) (lf 26221254714) (lf 21647138441) (lf 21647138441)) (node (lf 64317077) (lf 13766999694380) (lf 64317077) (lf 64317077)) (node (lf 23368217) (lf 28363487270) (lf 23368217) (lf 23368217)) (node (lf 62049) (lf 32791128124) (lf 62049) (lf 62049))) (node (node (lf 14864921995400) (lf 10877037722640) (lf 14864921995400) (lf 14864921995400)) (node (lf 17062723119) (lf 15420836846638) (lf 17062723119) (lf 17062723119)) (node (lf 54887) (lf 16248993536104) (lf 54887) (lf 54887)) (node (lf 216367) (lf 8319477576945706) (lf 216367) (lf 216367)))) (node (node (node (lf 18098693) (lf 199029) (lf 18098693) (lf 18098693)) (node (lf 61170343) (lf 14588952221720) (lf 61170343) (lf 61170343)) (node (lf 8177644761352328) (lf 17070112174158) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248621) (lf 8385306809617420) (lf 62248621) (lf 62248621))) (node (node (lf 4830535838627795972) (lf 30107549724) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6589009423) (lf 33319088156) (lf 6589009423) (lf 6589009423)) (node (lf 15421268398224) (lf 28358768660) (lf 15421268398224) (lf 15421268398224)) (node (lf 33353271) (lf 16374323247118) (lf 33353271) (lf 33353271))) (node (node (lf 6203464102779016) (lf 25812597824) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 33201942195) (lf 12804941181996) (lf 33201942195) (lf 33201942195)) (node (lf 63059) (lf 16246161070122) (lf 63059) (lf 63059)) (node (lf 198925) (lf 22027464740) (lf 198925) (lf 198925))) (node (node (lf 9998691925767188) (lf 8738250581634064) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 13219823971486) (lf 24460695606) (lf 13219823971486) (lf 13219823971486)) (node (lf 124611) (lf 21510518792) (lf 124611) (lf 124611)) (node (lf 203069) (lf 31165806648) (lf 203069) (lf 203069)))) (node (node (node (lf 37556871) (lf 215423) (lf 37556871) (lf 37556871)) (node (lf 5372024290913567754) (lf 17063668104220) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5984022775292528652) (lf 16247762769928) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772430) (lf 7330462833860620) (lf 62772430) (lf 62772430))) (node (node (lf 10615537167) (lf 15419376713758) (lf 10615537167) (lf 10615537167)) (node (lf 90673) (lf 17063668112414) (lf 90673) (lf 90673)) (node (lf 7755433910044820) (lf 29980442686) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484826856) (lf 11704364717092) (lf 33484826856) (lf 33484826856))) (node (node (lf 55913093) (lf 15420862808142) (lf 55913093) (lf 55913093)) (node (lf 8471737907) (lf 14179330726956) (lf 8471737907) (lf 8471737907)) (node (lf 104091) (lf 16246162642992) (lf 104091) (lf 104091)) (node (lf 213273) (lf 11704606938150) (lf 213273) (lf 213273))) (node (node (lf 21650813585) (lf 7895474912664592) (lf 21650813585) (lf 21650813585)) (node (lf 25954181793) (lf 14181209775162) (lf 25954181793) (lf 25954181793)) (node (lf 61196997) (lf 16785836371976) (lf 61196997) (lf 61196997)) (node (lf 216393) (lf 16386402865212) (lf 216393) (lf 216393)))) (node (node (node (lf 40178311) (lf 14182422453264) (lf 40178311) (lf 40178311)) (node (lf 14645746219) (lf 19946524) (lf 14645746219) (lf 14645746219)) (node (lf 7825252091006094) (lf 14525347691532) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 28615217) (lf 16786373244940) (lf 28615217) (lf 28615217))) (node (node (lf 6581132813) (lf 26222821422) (lf 6581132813) (lf 6581132813)) (node (lf 25816291472) (lf 14589757528094) (lf 25816291472) (lf 25816291472)) (node (lf 108231) (lf 28362960932) (lf 108231) (lf 108231)) (node (lf 33618516188) (lf 16790411339818) (lf 33618516188) (lf 33618516188))) (node (node (lf 7656975881) (lf 10464695169040) (lf 7656975881) (lf 7656975881)) (node (lf 8740173357) (lf 15418152481838) (lf 8740173357) (lf 8740173357)) (node (lf 65119) (lf 28369779772) (lf 65119) (lf 65119)) (node (lf 199973) (lf 8385998030921770) (lf 199973) (lf 199973))) (node (node (lf 20003) (lf 7892177451498520) (lf 20003) (lf 20003)) (node (lf 15696547384002) (lf 8739906291539008) (lf 15696547384002) (lf 15696547384002)) (node (lf 64872167) (lf 6202226456402956) (lf 64872167) (lf 64872167)) (lf 217429)))) (node (node (node (node (lf 83603) (lf 199017) (lf 83603) (lf 83603)) (node (lf 10347922430116870) (lf 6768201681630232) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 5911824443228325896) (lf 27681922124) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 65919723) (lf 6203738284902412) (lf 65919723) (lf 65919723))) (node (node (lf 44906123) (lf 21917400088) (lf 44906123) (lf 44906123)) (node (lf 31856089765) (lf 27669338140) (lf 31856089765) (lf 31856089765)) (node (lf 21273105) (lf 28357195790) (lf 21273105) (lf 21273105)) (node (lf 125683) (lf 8314800894396430) (lf 125683) (lf 125683))) (node (node (lf 28093784719) (lf 15419384053818) (lf 28093784719) (lf 28093784719)) (node (lf 64054420) (lf 17065547160620) (lf 64054420) (lf 64054420)) (node (lf 65385173) (lf 14523476500522) (lf 65385173) (lf 65385173)) (node (lf 197891) (lf 6204153822991396) (lf 197891) (lf 197891))) (node (node (lf 8140307) (lf 11839097296912) (lf 8140307) (lf 8140307)) (node (lf 17062196791) (lf 28487231534) (lf 17062196791) (lf 17062196791)) (node (lf 6381115388755739682) (lf 5990982246471688) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 197939) (lf 23638077488) (lf 197939) (lf 197939)))) (node (node (node (lf 51712645) (lf 205175) (lf 51712645) (lf 51712645)) (node (lf 61164169) (lf 7473263518194712) (lf 61164169) (lf 61164169)) (node (lf 20748875) (lf 17072528093280) (lf 20748875) (lf 20748875)) (node (lf 33349227) (lf 11701117277196) (lf 33349227) (lf 33349227))) (node (node (lf 23257750149) (lf 51182620) (lf 23257750149) (lf 23257750149)) (node (lf 14911036943) (lf 6767240414255134) (lf 14911036943) (lf 14911036943)) (node (lf 109267) (lf 29973626916) (lf 109267) (lf 109267)) (node (lf 65400503) (lf 21513664532) (lf 65400503) (lf 65400503))) (node (node (lf 4938833749578622995) (lf 14595415386184) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16930540709014) (lf 7472304129867820) (lf 16930540709014) (lf 16930540709014)) (node (lf 114397) (lf 16795916888106) (lf 114397) (lf 114397)) (node (lf 208141) (lf 13078728570916) (lf 208141) (lf 208141))) (node (node (lf 10069194215795726) (lf 12801183085584) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25684438174) (lf 14592989767734) (lf 25684438174) (lf 25684438174)) (node (lf 28627557) (lf 11288263542792) (lf 28627557) (lf 28627557)) (node (lf 215361) (lf 16248963387448) (lf 215361) (lf 215361)))) (node (node (node (lf 52240007) (lf 13420736819216) (lf 52240007) (lf 52240007)) (node (lf 16103487915146) (lf 12804923349020) (lf 16103487915146) (lf 16103487915146)) (node (lf 106063) (lf 14519710525452) (lf 106063) (lf 106063)) (node (lf 56941) (lf 8597100238495756) (lf 56941) (lf 56941))) (node (node (lf 21378702987) (lf 13217241782307) (lf 21378702987) (lf 21378702987)) (node (lf 8737021457) (lf 7260508821941278) (lf 8737021457) (lf 8737021457)) (node (lf 48729) (lf 29985161296) (lf 48729) (lf 48729)) (node (lf 33484296408) (lf 11704633152550) (lf 33484296408) (lf 33484296408))) (node (node (lf 8139287) (lf 15421659725908) (lf 8139287) (lf 8139287)) (node (lf 8202774043) (lf 8741140557774892) (lf 8202774043) (lf 8202774043)) (node (lf 25475669) (lf 16797529073712) (lf 25475669) (lf 25475669)) (node (lf 212253) (lf 14315952306214) (lf 212253) (lf 212253))) (node (node (lf 30241275537) (lf 14587889494032) (lf 30241275537) (lf 30241275537)) (node (lf 50684064) (lf 8741142436823098) (lf 50684064) (lf 50684064)) (node (lf 62245541) (lf 16236078462984) (lf 62245541) (lf 62245541)) (node (lf 215373) (lf 8177094309748804) (lf 215373) (lf 215373)))) (node (node (node (lf 27017945737) (lf 17068640497680) (lf 27017945737) (lf 27017945737)) (node (lf 14642600485) (lf 33053724) (lf 14642600485) (lf 14642600485)) (node (lf 107089) (lf 15971275296780) (lf 107089) (lf 107089)) (node (lf 41521) (lf 8316587332369420) (lf 41521) (lf 41521))) (node (node (lf 10884489743) (lf 33337176110) (lf 10884489743) (lf 10884489743)) (node (lf 10774259678340642) (lf 7473264323501086) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 126687) (lf 15352403632164) (lf 126687) (lf 126687)) (node (lf 33618516188) (lf 23932727346) (lf 33618516188) (lf 33618516188))) (node (node (lf 9857679021583380) (lf 10464720859152) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 11122667829090332) (lf 14182002491438) (lf 11122667829090332) (lf 11122667829090332)) (node (lf 114335) (lf 29985120316) (lf 114335) (lf 114335)) (node (lf 208165) (lf 13079533877290) (lf 208165) (lf 208165))) (node (node (lf 85667) (lf 6415395885439000) (lf 85667) (lf 85667)) (node (lf 15696546595972) (lf 14594331945024) (lf 15696546595972) (lf 15696546595972)) (node (lf 8671741968485542) (lf 5991532539160588) (lf 8671741968485542) (lf 8671741968485542)) (lf 221527))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1284f3f3ba80666e080623adc0666e08e470fa840d36fcb8a7f44daf024a02d1facdae2798dbd019c7ea0199ba21198cf66f34e430d583520114b3702e84591faceb6019a04a6e29b960fc8f3e6ea87ea3909ba619484423c18e463c78f426ed86ba8328b361294e430199baa6e8a03a10887ea8138eb6019a04a6e29b963cf9ba26ed84261899b6281f9bd230c8e723908f323da85da3d1870581fc0661248bb281f8c3a834c42231d607f6f580663359ba139cc3f23c08f1a111800612a4e4b4268e711fac4221099bb639280666e28b2e6ea8eb68129b960fc8f3e6e8879a1fa84aa001843e3c08e423d49642385869d1fac0666e89baa1e68e4a6e28eb68129b960fc8f1a3c78e423918f523c1869e10f80061fa9ba618a8d9a6f64e4b3ad80668129baa2cb9bb66e8879a8139b960fc8f3e3928e423c684aa045811e6d29b5a58a87be0888189392c0666e89baa6e29bb61e6a07e6d8a04e3ada04a3cf8f323da85da3928f4707983620609b49392c0666e8879a3cf87051faceb6019a04a6e29b960fc8f3e2cb8b3212a8f1e3c88e463929baa3c18f4619487ea10f604f108a04d833cb62329604f0438eb6019a04a6e583f23cf9ba281386aa1288f1a3908f6a6ea9bb61e6870181fc62681f9ba5813cf3e3ad8066812810e6e29b960fc9ba26eaa04e6f58c362f684aa3c68f1e3908e463da8f06110a06e1949b5a6e981221899b4a6d89bb60d8879a1c1604f0198eb68129bb63ad9b9610a80666e8a04e6e9862a37ca07730e8c7538fce3e0034eb76ea80666e88eb680ec79a6ed4eb71088f3e0199ba20fe8eb66f1a03a6e2a076009812a04d9b4a09c9b5a07b93324ce857e6f58c522fd84ba1d7845981de03a8349b8980eceb66f184226ea83fa81d86526e986ce12d8eb66f19baa81d86526e986ce19384220fe803280e862181dc4223cf80666e8a07604a81366d282726d681ee15b933181dceb66f184223cf80666e883fa12d84be3149bd615c962a1d796213adc4226ea80666e883fa3ad8e423c0a0ce6e283ee15a8656110843e2f680aa81d60cf834812a04da0cd834c4666f384220199ba20fe8ce28259bd1833db4a1088f3e0199ba209c9b5a07b85764cc4eb73cc8eb63cf80666e8812a04d9b4a6d685767f6c1ee1764eb73da80668338eb63149fd93adc4223ad60cf10883fa31184c23cf86aa1c09bb5832c3ee19485fd831d07a3db60c30e59b713cfc4ca0199ba20fe9bb614084d21419b4a6e59bd204aa0953adc3fa12f4e5b4258f3d380ce5a3ad4df337c8a8a38060bf3668d2d82eccea6f460b73e4a0b3416907582bc7ca1ff50574268f35395ce5641560ab4258f013c2ce4a3c2503b2cf8e5640e60a730c84a5828cc3e3108ab5827cf06826d09a3c7609731184bd824c27617e4bcb1609b96167859a81d4067019847a6f340971f280962f287f5019c0668248cda6f460932ef8c7630e8cc66f5608f1f280962f287f9413c7ca0258bca1ff4ea74139b71394ce523a9608b4258f1962acc4631d504f08e85ed3e3c2526dc47eb00286010a6c02612f41730e583d5019c0666f28bca14f9bd26ed853a6d285226e5842e0458c3213281726d8829a6e9862a62a87e939ed01239e47eb1f287f61ff8a3a2b789b10a6c05e0d887ca04583f21ae827612b8f1a3908e9e0a6898e1ff417330c83f218986326ea9ba66f686ba2e38d0a12b8f1a3c88e423928f6a41b8f461c08d2a1a385fd019c53a6d285226e5811614f9bd230c83f26ed84ca2e488a60199ba61ae84ae4138f19019c0661f0862618a9b626f6836226481721fa8e7641e8f8d413ce424138c69821c08606260831eb9b7181fc6526ea607b41e8ef181ddb5a6f5813681ccc5212f606f0fc80aa1618445819ce8a077d0a63b441db076802607753934e4894a24ba0654e4e06e819890a4e4606f24f8926603606b6ed879e6ea60674e789164e360630288bd6111605f12484862ec8c29816cc2a11e8ba61555baf3688d966eb605704d8c4613160532fd8c3a32d604f13486ba5894faf4198fad812db8a6e8855e6e560472bd8a4a2c660032bea001810c12a14981816a8cc5232a5a9f6a89a9e28458ef63b98f2284603f1b386222d884c580ecb6212e60371de99f9313cc4e32860331ba8de33788dde2dd48771e6869921ac876278886980bc7ca2698bc21ff4c4f3138c4a2ad602b2958325809d09e3f960232b3899a0daa01f3faa01b4238ec1805cac60da8b06804cebe4279019803c87e22b600b2918af62549ffe2a18b11801cbde329600320488f57ffc8122bd895223b4cb331484c532bccb22d58cad1b7ced24298ea90cbcee240990b50c7c32e27a831d1b6c6de2ac86d97fecbaa30a46ef7fe951a1bb94d57fec6f21be96657fdc5d624f9ff305782117fbcaf20cd8a5d7facc6e31c8b757f9c34e0e75fe328189e6041886d297c7227f749bf25d89be297899d7f7c2c60e05fdb6f59bd23309ba17f5c3f216486b21295fd30fa8415) (ReplayFast.packedGroup 6 0x6e2846e3319bcd3c6c44205c84060199b820fa84b612e803204d8b62314862280f9b5a6f5864e6e285a202a843d3adc40680e4c6b6f38bf6116802a31a444f2ed8df5110c4428389b4a065c1723e3818f06380160654443110860611344a38318ef1113c44e11080666e084a26d280623ad44a33c6844e17a84421aa9bc605c9baa0199b820faa0420609b9604381226d6858e58884a21958f226e2907a11b8ef26f38b8a1044f1b11384420128eb71e086aa0199b820fa840e3d19bb5346ca5a0c9444f1109bc605c9baa6ed8786181964658a87525a2429b2fd8c520a68459110dbc66ed840606e87fe3ba90963c69baa1e18066110848e6f381726e0844e6f484ae6e586b27f596266f5858e2fd9b5a02e845a2f2c64e3ad444f10181ba1ff8ef241e8f6e6ea8786113a1066e5444f1109bce05c840612e8c5211344af31184b9110c46e6e29bb610181722f29baa19580666e083ea06e87fe3ba90963c0a0ee1109b962f69bd631484b9107cd1a36c41bb019a0ca6e0417306e9b96132852a6f485266d281720ba841e12b9bd9107c0666e083ea6ea8b96018841e3bb909a3d5a06a36686a512bc1ba6e5862e41441bb01984ca06e9b8a1ff8eea425848e3c79bd62f784ae30b8ca512bc1ba019848e1329b8a6ea9b826ed87fe3ba90963c79bd605c82ea3bb909a3d5a06a1a98d9a6f68baa345869a1938bde1788ef241e8f6e3c68b2a6d6849a10183ea3cf9b4a155811630e84ae2dd86aa01086213cfc4ca10181221c086aa061801a1884f1f30d8e7106ec0666e09bb613283ea17887fe3ba90963c681ba2fd8f3e6f59b5a341cc36165811e12a41bb05c82ea6ed84ca6ea80666e087fe3bb909a3d581ba3ba90963c6846e6f384060fa845a00a80ba6d6811e31a86aa12b8c326f48da23c74c6b01984061888d161929bae34141bb6ea864e199869a1e19bc505cc40605c9b8a06e846e6f380ba31a9b961329baa0199b826ed85e23cf845a19386666f187863ad4f3f02e87fe3ba90963c68b5a1158bf66f58c367f59bc63cf80328304f3f10180666e083ea18886aa12b810e830444f32e9bd506ec1726e2844e31a9b966d681ba1659bd62fd8ca53c7c4ca6ea87fe3bc907a3db879e1509b4a1c187020d886aa3419b6106ecc6a6e5811e05c9b8a11384ca10180666e083ea6ed8f1e19987fe3ba90963c68e8212a84a230d86aa6f58bf632a845a22f85de02681ba0de876d1ffc0666e083ea1ff4f1f13280666e083ea6f186b21288f223c6907a4258ef23cf84126d28b961509bd105ccc6a6e584ca6ea80666e0a08205c9b5a2cac0aa16183ea2ca84462c98b2e104a0ea83f4b2b0fa8f023c190964268eea3c784122caa0fd820c0666e084ca0fa9bc61959bb683b90963ba87ff104a02e1038b966f687fe6f4607f07380b6284417382081726dc4f734168f71341c28610180666e086223418d166f68b9e81fa02d3adc3ea2e28da2104869e3bb909a3d5444f31a9b961329baa0199b820fa8c2e3ad9b4a1509bd26ed8b968409b8a1048eea4258f023c6844e6f1a0a683f9b5a08985de844876a0f59b71844db72843c3961dd60ff047858612a60a71328c6a6e5a1026e29baa0199b820fa8eb66d285426f48b966ed84123ba90963c08f1a1139bc61779b7230ba0a61619b5a0e58779829c0666e083ea12aa0a604786aa83f4e731628bda39c610b81a8701113c65611361030199b823ad9b4a1509bd22e58c6a6e584ca0fa84126ed8c2e13280666e083ea3ba90963c6a10a12b86aa840610b3bc907a3db9baa6ed8b5613284060479b5a02e845a1999bc61e1a1071ac8701840cc2e0199b820fa84ae1aca1066f14eb730b8c6a6e584ca0199b820fa8062045a1026f48c3a6ed9bd63ad8eea4258f1a12b84aa7f586aa1629bc66e2a107199a0493adc4ca3ad610331a80660528c5e155417308e817183fdb5a0e5876d83ecad626c60bf35f90772948c2636d4c6b31a90531499b4a6ed9b620d884ca14a9bd20199b820fa8b960189bb61078ef241e8f6e81a870531ac0666e083ea132852a6f48b961499b4a0189bb6107a0fa3bc907a414840618b9bda31a907580fc406199862280f8b5a009845941dc2860199b820fa8b960189baa1078ef641690760ac898e82f5bcb0fa859e1104c6b0199b822e580160249bca2298c6a30b84c583ec0666e083ea2e580626ea841e3bc907a3db86aa1b39bc61e1870183dc13612f60f32b78df583bcf023c6844d830e0c207360eb8228ee9839c0120734f974048f95838c0666e0850e6ed60df82a8ee9836cbd630360cb14384de1449b4a6e59bd204a8c46832444f16086b212984a22cb800611360d730c8c69832c526130607f3bd905a41d8d29813c7c226487e53d0c5620478f41812c4062d58b62116802a1885fd730d9fd580ec02600c845a2d686211ffcbb60199b82012807201a9bca6d887ca26987fd80bc3ea2e784113dac11207b81693d1cef241e8f6e1c04f430fa84ce)) (q (ReplayFast.packedGroup 6 0x265c976265438f2bc838d0dfcaf20df438b2bc8389384caee38448d72ba88d5234caea23448c72ba88c5233caea233441b0fa84193b2d0263b2480f41e880d398d07a398500b42690713e2d09a3e24ea34268ea13bbd09a3bb4fc34198fc13a4d0663a44e9b4238e99401d08e4224f9b4278f9909fd09e09f4fbb4278fb93ecd0a63ec4f634298f613ddcf764124e874048e85399d0123994d734168d713d6d05a3d65003425900138fd09638f4e834258e8135cd07e35c4b3f40c8b3d400d02e2cf4fff40d8b3d29ed00e29e4ffb4028a793ecd00229e4f9b4018a79275cffe2754e9b3fe89d5221cfb2221480f3e6880d09fce9a09f62472f5844b0fb8449890c2c60e0caf20e0623f2898b072b98b050e7c2ce0e74a5f2bc8a5d06ec3fe06e4d070fc8d0583dc40283d4f1f1008f1d815c402815623b2fd9aa132cc40232c47ef1f287ed1fec7ca1fe4d1f2618d1d0a2c98a0a2445b0ff845912dc40212d4b1f2bd8b1d2c6caf62c64b172bd8b152c4caf62c449bb25f89b926bc97e26b49b725f89b5224c7d222447f31f287f11fdc7ca1fd48ef2be88ed2c8caf62c844c710084c512ec40212e44bf10084bd23ccafa23c48eb2be88e923dcafa23d48fb2be88f96e9c1726e9462310186210e9cafe0e9439b2bf83990e7cafe0e743a32bf83a185bc76a85b44c310084c188dcc021fa623335087e90eacafe0ea622f1c2a20d88ac81628462270df8a762326133204895621c4f3f2898ae60c1a1323cf46630b086610d2cafe0d261933e98eae0be89d20af884255f894a8644fc74098fc5888cd221fa621f201a00e20f9bd36f48fb9886dbd620e4f9f3e7880d885c3b681c62133008c5e340620f2bc82be0e0620b2b3829284162073898e325b14fab3758dd22dd4f834238fa9266c9760a4a10680789993b3cf823b36203296a1c987fcd4a1fa61172bf8812255a11587ec7da2116153290a15187dc14a22d61f325d899987bc15e0dc61eb2b3a1e70a49bc9878cfce3a261df5a28e165a1467b2b48679855e1560bf96b20a38f8d874ce4e874a1db38996c1875ca5a36c61d338e8e4d873cd7e872cd4a36c61c70fe8639870c7da20e61bf2b796761f6967d393d6823889689003c00e4048e4d854cd5e85461bb0af82fd86dd34e05796a1593d336057964d7f7caf21d59fdd86cc9760a3899d86bd68286ace2e5a161a72bc874e7f761a33af8e8d867ce3255f4e973e08e953f3d0a63f3619b3768d4a37d6197376a0c9825cab637d8dfa2ed8c4231d430b100a0950bdc30a27182f5864c3be4ce618f2b6a15b2bd83b6856618b057890e08450634199061861c9ea2838db185fca22855615325f8ade85441bf0b38afe0eb839a0ca832206fa17d860c29259f8f8f3528f8d85fc29e0394f2f4198f2d85ec2920db617725fa151806c2fa2b4815e3acceb2806836985cc2ae0a8804585bcafe0b8834e0ea467b057836919dc676283867985acace0a482be6f261672a28a8e1b849b325f8d5e26c60732bfa071858caf685640f323981d9039c0f203980453d9d09e3d9615f25d87da2654f4b4298f49856ca4e2c64ff74298ff62754fdb4198fd983ccd5e83c61570a482fd6e0caf66e061530aa89b1853c6061a0614b3748df5851cd7e36c614327482f984fc0d60be5fe72bf9fe584ec3460115fe71d89fe53e3c97e3e360fb25fa0f93b9cf823b961372ac8df53d3d08e3d36133407a12f4238eb184acd7a35d8b75849cada848cdda37d60c30b0873a84860bb2b983422c1901642982be1d0a0b93b4e0c23b461232898ae60d086de0e0611f00c8191846c5967d7611707288ed844c97e26c49ab25f89a9842cc3a39c61070ce86f20db61033af8ead83bc3360af90560e046df1b782fd83acada37d5b970a489766e560e318186d9832c6061b860c72968321830d0a640560bb3b483816f3cafe1d982e20e7434b0d281be0e65bcb28889766f24fe76f38fe5428d0a642860a707a8369820c60619f60731da82e27f95ba32bd9ba181ac81221c603b2bc87160d083817ffc8466f5cfe66f4d09e3e95b8b2969b893fad08e3fa5bcf42790a96f2c99e0bf9bc73f9909e3ab5baf3f9909e3b55ba32929b816e5c99e3fa908e3b0836d6e2c3b20b38321350cd323508b753b8d0263b84ebf4278ebd6e0cada2c65b6303182156d6c3367fb90570db90533b490a63ae4f8f2b78a3e26c4f3f2898b05105c0721054f232239ffd3c7c12a81c4f1b3148ca53c0c0820644ef304a81813a9ce5a3ba4e732e98c75065c2260604173065806605c8485130cc4604a8536130419705c9ba206581726e8a0ba31acbf62cdcc3a32944434158eed103c6562f69bc906ecbea2cd41973359bd505cc0666e081966d280620fa81721aaa0e21038ef241e8f6e8429bb505cc4066ed81ba1ff8eea4258f023c69b960199b8231a9b8a2ca9b5a11081726dc87ae3a94c6b1019bb606e87fe3ba90963c08f1a6e58e726f58442199846e31a4e7330d8e72) (ReplayFast.packedGroup 6 0x59860235008a223faa2222675e3741e94c2500829228880ce4ce96760579bd623f8c02309967203587da6f4a191782cfda3b75d87348a1b1760cc0621b5bd741e8ada58aa1dd6f4cad23af8fba0da8a7622b5b73020818166dcd821838d1d472c34e0ea51c32119bd626550733b68fd641c507b03383e53ffc07606280260424f2320188c91ffc07e1fc40cf03388fe3ff87fe6ea4d9304881911ffd6763ff94c250083be55f82be03391c2472892e242967259e8a46040881284c8c265a18a323c88ada364967e1ff907a0bf86925918d5e844a1720b9845207180c10b6c2e60b64f230708f2158aca4a2c44d935008a323ff83be55f82be53080ce23f8d920a4907a0be51c70af83360df4fff3ffa1ad423d016077837d3ffd6823ff80cd41fc36a414d0520df4fff250891e59c967a0bdc1022948c2684c42ef1f6a1f222a82bb3f08fed034caca41f40cf03382ee03496762579672256967a5008a2e0bd968630282ba20194c22b48ffe41fc7da886a1f10aec28e2b682ba5304fff59f8d7328d9b81358c83a6f488a90bdc2ee0339ba10bbd68238b82ed0b5c2d601142ef500968228980d203391c247282ee58a901e84b82f603180ea03d82360be82b60af957e0d2a13a0e642f75a082ee0bd967e3439685320cd462b7908d0bdd6865308ac65008a2658a901a809899e87c8d221f5908a0bd96712b9c7da76042ef5a194020a3a18253040d30348ada0338b1e03441738098e9a20aa1f1034d68286a8c820339d86034967e500968228991c247294c2427901e84b81726dc82fa03a82b60af957e0d2a17105cd4025a080ce05c80d259f94c2427901e3e090162898ae60bb8ade28f8d5241f967266d89aa1f58d723fd883a3588c0236d4d7359c8d5228f882e35c9e35320d68238b828e034967e3e39685034d6825008a263ff80d205c8abe2c1901a80991c5034d6825a18c823ff8abe5008a260339b722c18102406901e59ca0263e0a12e26782fa34889d20344c835a18ffe5a08abe5008a2603391c247280c62c1901a809899e87c8d221f58c8259c883678d8c16307a1be6f6cfaa37d5bab2b68b1d6e5cc962344fff50082925304f3f29d88c905cde0a033c1725309402033968628ca0222c283be257895a2c3957e59d967259e833630288063ffa20e3b68f8220e87d61f6967e3a9cd5e26a4d2726e809619249b33178df11b0c6c23ec47ff0a389b10cfcad20a4a17e1f6833d0bdc7da59d41735309402033968628c9b9605c83be2b6957e0cd82be3ffa20e3b6a12e0be828e0aec29259f8a3626c41736e594c250080ce5a18a325a08ac6427901a407a0263e0a12e0bd86923cf82fa27482ba1ff967e357806604096723688841019c17201986391ffc99e3498d9e21096720409ba61ff8ea61804f3f50080ce5a196820bd869259194c2427901e3e083de6e58a3247091ca0a3829259f8ade357a11226e89e228e87d659c883e2118806367967a0259bda07288ee19080ea03d888e18280450bdd402530909e407a12e3e08ac66e580ce5a18a323cf82f6274828e0a4967e3578ade26e9baa1f5810220f96716e5d4c2033968680883be55f9b96364d4020af83362bc8a3225d8ace0a4907a85fa0ba59c8ffe8838ed63b9a02687c899e20a8d9227560bb2b6a0932918b1141ec3363aa81de41e603f2eb87f580dccba2316023033a1ad805dbc60be5b9759f968b2b58a362c4562b88f8ac259d51c7366899d46fc87e23150a718984661a0509f2b1a23d426c60619d507f0408c2641f8871425cd46423ca3e1fa8d7326aa1123078659033c0ce343ca3e3518d721fa8c1e3e38ade3434d7330987e9343c65a26a4c072818db9196c0921fd415328f828e354a111033d4c2500967e2888ace0a480ce054826209a96761968b065a083be257957e59c82be1f682fa0cfdbc687c415303394c2500967e0a48ace288967635c810259c87da87c8fee3fc8fae380a14220f40d388d8841033d4c2500967e0a48ace288897636391c646f80c659d8d7209a865a2c196820ef895e256957e59c967a2bc83360af80ce03487da201887e412a1f20548fe23fb8ff20778fce3ec8ff63eb8e022318d0e20ea17e301833d196d676500967e0a48ace288901a809a1f2267865a1f68d2259c908b2948c2621b907f2818db535cd4c250082922b38a2235ca1f23f8a026077901a2c196820ef957e0cd82be41ec3823ffd62a1d6968935cc7d61f68c8259c4c8b32388c5320cc2621a465b41384963098bae1fb433f3228c8e3208b3e35c8ffe196800e0cfa20d0b6c2da01150732baa225419caf283b505b2b39b95412c97680850372b9a01540cca2682e502f2bfa035105cba210550271b3a03d12bc40212b50130fba0fd0a6c4020a6500f0fda0910e1caf20e1443f0fb843d180c3f618045ff0fd85fd17ec3f617e44470fb844512ac3f212a44a70fc84a51f8c7c21f847e71f087e5268c97626844130fa8411232caea232499f25d899d))) (q (q (ReplayFast.packedGroup 6 0x366a17e3ab8ebe86d8369321ca4a85149b30af833628882922b3a0162678fe23fc81de3b3a0a60df411b84ba13d029cace0f083d22b680a64ff92f24f982c6507a26e3b58fba809811a501894a286940a05787da26588ba203cd2226c417328682ed046c3362918b125028952057a27250340a72b68ace0f083d20a48a223218e1602995764c7958e0b08a4a046a016035a286560411b46191823488db21fa8d7a3079bd9029ca220a48ada2b383360af80a64cd965259280d65938eb20be40a70af83362bb8a220a48ace25d8d6e1d59fde3b58eda3b88ee63afa02684b8e9a42d836a267a1f20be87c634881720298df63708a7a384811a225880d321c3c25648ada321965e0af82922b386928089bca3aa8d22077a1225a1966d594c2be0cd8a462c4964e254836a5989651321c2be28882922b68ace32194c2596907e5a480d680582fa3488eaa84881de5a1966941fc3362918b125a78952057907e5aa56630699051530c2be0cd8a220a48ada2b383d258aa1b65a8836a41287da3ae96960778952598837d321c3d24d3415305496b231fce225ae415305488878a694c1203cc8e3218c7e20388855afc8963ec54c389f96bd054d4a239380ce054a2d605483da530a2c5855c75e1ed54c3388941e5648d4a35f8ace36c8a528b3969659b894240c9641054cace05483ba530941659593460a482c2855a016035968e8a1cc2687f61570a483ba4d18d221fa8c02309968e25280d67ff9699830cba637c54c32b38e224d3941e597894e0a482c2531901a407a02684b899e0be8d2203587ea3099695054cd4a0f681e62b38152505958a59582925308336855a2c1054ce2250781e653087ea8a182922b3a2ca1c2965e564966e0cd83828308ed63b681de809a12e40582fa2c181528b6c9425a56287376a12237c965e5648a8e2e9833631d96a231189361b994c61c2a2858b5cd4a0b88d7e1d9a2d31a187ea11b87b58b1d4165628d4a0af82925b08ace8b3966655fa1573b58eda809a12e87ca1568b182f98b3c75e8b2c5ea1ed62c7054968e1f696998b0dfde5b0421717182158afcc2625c62bb31484bd8adc6ae1c062b378288d18abca862c462ab031843212462a724ea2a35a88e1a5a761fb58f8e1a59061df04a84bd533c7d22ad54cb06b837d209c82636954c72af8b05528c0ce87793ce52894d152fcd2284854a352894da52ece1653754a30f094a20f4930229294de52fa1ce52e54bf2b6962a23f8a2235b875686694be55f8dce3b68ee23e090b63848cc632394ce25494c653280d687e629f37d8c1e3058fa98a6ce2e38896c58a5ce2e5ad629317181a2085628f2f78baa2dd628b1d381a20e2628740581de89062835358e2e536627f38596c1820c9ea279875e820627b1d08385877d4d684cce225375cf30d3a195308cc1a3088b7559fc1de55f567b2ed967730e8b75500c1a650088cd59ccc2636e566306996ad591c1a60df415303182f2054908955fc34284c54c30b082be4cd83ba55d4e4f393941228996b1393ca222859415033ce4e0338a4e6e09097425a1dd4cecbba1fd509759e8e4e2b6909659e96723938ada03383ca530933a59d815e06383b655f8a4e59f87da87fa19a8738c1e59896461fb873a1dc9cf159ec0ce3938a4e2b68b120f294c24ce967624f815e2b483b655f8336254810659e887e069a2720ad89d280a88ca0a3a2775a08fd189cc93e21f81a60df8ed63b78fba3f688b632f88cd89bc3367f7626b0cd838141fc1a641f4f230698f21899c9960ae88b9898caca80382ba265625f3ae81de3f3a0ff83f837d896e18a33088b505cc9762bc82c67f78ed605c8ed9895c81223a625329c88b5893c87e3ec624b35d8d1d88dc08a1fc6227069838546fc80646f41c70718045888c0ba116621b3768dfd86fced22c161b303e832986bcc5e37b461f1878d1d86acc1e2dd6193041a029860ca0e0ca61730b3832984ee13a267614387ca13b809901a2c160ff27488c95a1c73a0d0a241500ca760df507b2048969054c7d687c40cf033933a054893e59d4153054907a2b6a0fe41e81526e8968684e9402033933a530967e0a4a14259c80d63029ffe59d614341e815282fcada82e56833af8369211cdda37e41535a0a1aa211967e2b7940253080ce4ce9682253909e4068d4628f815226a87d659d9bd30579bd1808c2c21a4a17d211d68286a94025a08a2653082922b180ce4ce894e427901a809a1f21f5899e348901e84b8f822119402422a0be03196460b082f9211d6720358846300a02184ed07a5008a2628c96826e896857ffc7da2b29ffe87c61331d2a20d83fca362c650730af81a60bea12e41c60ef0488189805e01626748472118842264a14182eca462c660971158d862ff5e3722d9bd73f08ec541ee1de6f5907a2c38b0a78d967e3e38d4626a80921fa8c2630787f578dc0ce4ce967641e94c20578ad26f58b0e2c28af6500829278d8dba27ca0223b0836a0cc833a8258dda) (ReplayFast.packedGroup 6 0x30c902e3baa0aa82298861039fd6341994217881d9103c40e32e9a69103c46e693840e687588713299e67f598da1509a7140bc3ea13284163918412015806a2e28b9e2e5990262b854263e9886630902e64658af62b99726ce9b2640bc9a62154c33001902e8f48c31640db2e1509901679db0e15098e930cc4ca2be8afe6449a7a6cc9b161508b8a1ac9b361048c323baa08a129858e65492f308981d940bc006132a3d26449a7a6c585421ac9b3630c8b961048eea822a32a11b9a39001c422633a3b62bf92f267999ea67d80061e2902d679d2f22bea39e6798cae685639f28089de094824a0caa3bd679d9f66798afa2bf81da8f399228f085968e787764d586b267e52f31e085de001d9e61328afa2bd8afe67aa3d26858c361598006076992204792f207f896a67f40071598c361328afa2bf81e605e92f217680060478f3a6488f0a07880ba677a3d72f684458f4cafa32b63cf6798afa2bf81da648a3c6163902f67e902e8f2e39e1dd63c72be8afe56c973206993698f0ca9a2a58afe40b877a1b996e72bf90914d5cafa2bf959a5b981a64d563bf2bd8afe0f7997d88ecafa88e63bb2be8c522f78cb58edc42263385368e563b309184858ebc13632c63ab0cd8ac60da63a70c983dd8e8d016531639f2a68a968e754c728594c58e7c6061ba639b18a8dfd8e5ca9629f8df98e4cf763c5638f02b81d14bcd2f2176638b0188e458e1cafa2bf813602e81e18e0ca5a36e557b1d1875a55e637f0159fd18decc4614aa0f58ddc0627f452f34bc84a98dccc9624788cd8dbd2964a48045603c936603636b2428916605580f2478942603636728f8ade35189a9215c8562eb807e1fe601f267a01e19e566328696610a0c28204c80453b4c9c22748b063b483818d8dca679685167d6635f12e84c604a85598d6c07e2eb88561fd63573118bbe14c8c758d4c52e02181918d3d21a44d91726f292c58d2c01e00d81918d1cbba2f08df1839e0e60615e637989f0a7a284ce7d55e6379884d213d9e4d798de621379ee58d0e3427a29ce213e9f558d0e34272c84f671463431438502798633f8cf9e861389cdd8cfc4ea1379c4d8cedf06722850e7926337192a3330a186218bfe3328bf9c7e1399c458bfc4f28bf63337399e8e1389f0d8cbe32e13a850e794632f72484de715632b16084a58c9c4f27e861eb348a1e98c8c01600c82b18c7c01200a82b10e4c39204c81cd7c7e31e8c89f1e13a9cfd8c8c4ee1469c818c7df8a7bf84f2735631b17787b58c5df9e3369fa184eca1684e63133689cc18c3cda27bd630b3a5902942dca1642d630705782194ddc3ce6e0530b4c2816605693758c0c2922035c1770684de705530b4c2816254462ff1459e45474d1d23b560138048371888cc5212e43772fda2210d9c36629a83758bec8ce8bdca622c162f304a81858bbcb5e2d98ca98bac6da1b8835612f62e75a08ed58b8ca320bf62df2a28a8e1b9488f22380458b1c7620d386e10e8c34e0e862c383784458ace0f61b9629b1d883a189fc936059903589cca162b18ed60778ebe80990160daa1f22278b05203ca162b3893a0578b0640d901a29d8fba80988b6203899d899ce66411622f2398969879c07606161b721f88cd80dce1652642df38593c50b5c2de0b54c8b24b887e2018c890bbc92e21fa0360bb46df0a48a220cd86dd830c95a2c760a73279d35826ce164f8601735a8d665435ef36188c965cf5cf73e08d9620e4b23291895e2c85bcb2b382c287957530cda20d5b5cb6231d566b8ac838d598caca1f6a2651b7c2c61b7a241596c806216565381e8e75588d62259696527b6850e71c565b13384fa13d9c7d594c4de1389ca5588d6227969c3e13a9e3d588d62270e8502791564f13384fe13d9f0d592c4de1399f59588c4d61349c4556bdf6272f84ea7bc509342495ae1d6874656d55af565874a5b2509341c873e1d59599420d0825d4978a1d196d5420d0725bc873a56b50731d387361d495d920bce165f0482725d88263f88ff28098ff638090860c0882e36949bf0af86de88349a3385943920ace16524482725d89be268882a0c08eaa3808ff6424882520ac82a20d8ff64208da5216c0d641c484b216884a28455832f98be228454c30af86dd528caca22d82ba2674bab38597851c1cbaa83044a310484a21c1540f2bf877d501c2c20bf53ff1f6a1f14cdc5360c2531f17785594bce09a3cd51d33af8371473c2be55f8eda366a12e85f51871d5875a58851832a3875e86550b73b494c541fdd123839cf53b8c93a05790353b3ce1a4d24eaf2fa8459054e22e1ed40a705480a62b691ce47496ba38596b6352a29e1fa411b0058109029c0ce05483c20f494a20298eae385811a3ac9419046c11a5638eb3292a1cd046ca220a48ada2b382be3ac89b2348a122321966a41f957e5a4811a3b64eb30cd8a220a48ace4d28c86348899e3f881de883875a4cc4eaf2b383c20f4941e4d395920a489b20cd82be53096c6)) (q (ReplayFast.packedGroup 6 0x9e8006052842215a854a15d837602687926a587866a345772bf86ce1dd456b0dd990232c85e263e99a666b8786667437710880061328afa2bf837617898fa0768cae65f991e675a38a3baa0aa82298ae3419986663846e14a99c232e99c90ddc27a10880060528afa2bd8afe156854a1b0837663e83de183a3d203e802e00e804212181e2409872d0ddd9922b886061b399ae15e856a15d99d666183766474ae32bf877681599ae15d991d1b0c0060528422152855a09e84ca2bf91ee18386c212c95be1dd99ad183cc461018af62bf98fa0f780fa12184962e98bea2dd860e1858eb6131472f1cb857b2b8857a33e4ae333b9a991cbd9526c885766ae46c32be8afe65f99928e28eee3cd85da07982021cba38e30c427b1b0827a1088ae235286392b8caf66018e1660046c3001814a1088ae263e85e215284021568c4609e8afa38897f25f98ac26208e2e60246bf1af86c1620d27218d863a0a38d223548d425ff8c1684e849624481025f54ae309e842200184ca65fa38a3bd8f7266999961328afe8ad870266b86aa1dd427b2a68a9663898fa09e98ee1b885e22b880995afcb9e56dcd0a34a4ae32bf8ae2344c7321c9871a56d4ae32bf8ae25d587165704ae32bf870e1c895d9026c09a6a6427b2b889fe280827a19f4ae36b2879e6b0427b2bf87761aa8cb219398e210880061328ae227f8a0218d863a1a0828e8e198fa079994a67d988265080628e281123ba8efa3968e7a17f85fa05b816a344827a2b4836e36b8eba5af9af9652d902646c79e1e89a8d640ca9629f852a37e58fb2bd8afe0f858ef2bf8779638d9a61e7999d636ca9a2a589fe2808afe1b886821de58d36b587a66a5589318a868156fcafe5b7959e1d2970940bcafe1dd4f43028a3d533ec5a616799368e19a2533bc57e15c99468e19a3530ccaf62bf81e60f898911cbcaf62bf81e607b83e264747131d0874657945372bd8afe09783e1103cafe1cb872a1c495d9001cafa10398da2be8cae00144a70288449026c7a26bc4007132809a1038cee00180563918eea82a8eee3cd842282284a614d8cea6cd44a716b84ca153854a33e902e30ca3d22be8af62bf9b1668e80a210f84461938b2e12986aa1ac9b221dc878217681e608298e130ccafa2bf8c322bf98d26c5995207d8f4217686aa1ae86b21e09ace6c886661dc502f8f49a7933ecafa2bf902e04881e207680ba0889986157998d33bc40e02685ae001842233b8cfa152502f2be902e81495be64b855e64955bf158856e687502f69e85626544cfb8f49a7a62d902e13295be6548b2a68e8afa2bd84726cc8cfa638c96a6ca55bf2be8afe56f58d32bea05133bc40e33b85368f4991133bc40e02685ae1088cee15658872be8afe02b81e133bccee8f498b640bc2466754cef2be8af68f498b66cd8ce233b9b326ca885e25b47931e287926b54c3302e8122078440f335809b00189fa27f8a02277840e30c902e3baa0aa621852a149990a63b809a634a23a32f9911026c5262be809a62e98ae636ccae64458af02a85a28f5409b1498afa2bf813607681e2179809a1de8cae19399122f68449621c00630c902e3baa08a10384ca2be8afe62198f2696a3d26c88d064bc9945621c00640b8eea8228afa2bf8cb217987ae076988632b99d5621c4ca6218d0662e854232f9949621d8da1508cbe69c4cb32bfa3ca1de4c3300184ca2be8afe6388cb26908c323baa0aa822a3d26ae8d0664d812207880ba0269a26162a3d556fc21e0764cb3638800613285366a598866ac8b961048ef63dc812a6a595be6ac8cb232f9ab9621c79e6a355bf1aa8701103c00610884ca2a68a962bf870a10386aa1b986e218198866389a9614d9ab22e584123bd8f7256f98ae5b695961cc870162bcafa63e87565cc99926a38656689a38688e99366aea3c623098ad63eda962bf95b21c9870156fd5be6a38656689a38688e99361699ab956fcafa2bf98fa56f95c23279aba8eea23a12258fb2be8afe1d6977606b99366648222076588714a852662198fa640875a1ca931e5d8590363e8afe570931e1cb95b963ecafe1d4874e1c79919621cafe62198fa56c872667958fb1d5872263e58872bf96da565931e1cc96cd103c422103988614a852664099726a796f61ca931e5e55a9f65c99021cc875a4c796dd65cd9022bf95da566872e4c795c5640cafe64099721d1871a679d31e56759736408afe56c8712646d31e57959031d287161d098fb4c79709630c73a5bd5887103800613298e26a585366ac8b961048eea3bda0aa3d6988562bc2566a9588704a84021318cb22d58b622d99aba6219a268e1993616998ae00a845218896e66a186ae5bd58af1c289fe280845a193867e6a3860a1e1869a011807602098a20bc9965621cafa2bf8bda167844602680aa0789935103c0061328afa1039a966908c323baa08a7f58cae6ae4c330fa89fa27f8a022778416391a02e6a7806a6af8dae659440f00184ca2be8afe) (ReplayFast.packedGroup 6 0x45c802200e802e4a6818605791fa32981ce32481a26fe4a973528df21f2a36600880420aca0d219249fb2dd89fa280d26227fce264b849fb2dd87be26992da1778d4a31d8df126bc47a1fa49a738b8e164b848c349487da496479319d84521158e4237886e11e1c42218e42ef2018ad228b87da0a4a1f20348fe23f382ed1cbcad626b472726987f9183cc1686a45f72889059169cbde3128b7515dc57658d81a24d0457706b81a64cc456b04da2b9062c0120098189110c08a103cbba82b4377388966d097c0c6086419f2be8a9a2a5825e103870a11086e60dd819e17d857617a845e32b860e169856a65084de648456b2be8cae2bf93568f186b21d2856a6c545a72be8cae1838afe64b9a7a4d5a3c6323874a56945772be8afe1c9419f2bf96e6067857641c87425d5440f103825e1698cb21eb8afa2bf991e1c9c5ea07645a72be8afe65181da08e99ad103c40e09785a68f487261659a5a1e18cb11c9da7a6c585861379a3a1179a15169ca962bd8a7e37d8d4a14dc7923888e165d0440f09780062bd840e5908e2258e440f0668afa27f89de8f4840e1658726693846e36e9a6a36896aa32796c5103da7a1619a3a11b9aea2be89fe2bf89de6cc8dba36896aa06b958d097c5360018a96103a396311a3d212ea2ea12f86aa185803a04a89fa09799fa6bc98f2143872d097c0068e5a3d231184ba1038a968ba861612f803a27e812a8de8442230825e648850e62e425f8e5a3d20018c4612f812a12e840e2a5a2ea185803a27e84422308a02169825d280d9121439a15097c40e0978e0e8b2a3c527ec47a27e48c38f4a37a6509b162808e0e2bea3c65cc88c2669826a6bf4a03169859a6c5a23a68c44430018afe110957259091861d2809a58944430018afe2809592110809a55e4a03001875a1d0874e59b809a59745772bf819e41c96e657044432bf959255c875255d425f103800609785763c78a0214d99ae675991e169844127ecc4610089fa27f845e2ef8bfe2dd4577097840e2a58a9a15d86e22f4a3d20018c4612f803a185840227e89fe32e8bbe11e8b761178bfd2f4ca7e00185360338a968e68bd115dc00614d8576033425f0018536033840e63e825209785770dd84ba63c9af2311851a6c7425f63e825e1038a9a2a58a7e1b88f0a33b440f2bf840e1eb877615d98da10387ae15d8afe1de800614d9096100845e18e98fa0948bd231184be00e8bb61158bc92f4cbd263a98ce1449909280cafa2bf92f1103c40e8d5a395103cafe40b840e17a919e1b3863628090260418af62be896e400502701e8a7e0018a9637e8c4640984bd467c00612ba39540bc46a28086661b3940d280ca02277832a0018a9618da39631184be005902700ca0f20ac50034e499bd32ec00614d8cba0334f4704a93353cec40610086e93ccc3ee8184e4b1818779341c08a82b440f103877932ed8ca65f850e669471308e81d914dc712638878214d98e21e08cba3418a9629f8cee3928f0b18b8df5392c7822a68a9640b863a1ba80062a58a7e37e8d5a62a4d0763e825e33b862640b845e6364cfb0d0a20d33bcaf62808afe277a3a52f4cbd2145850e6c34ccb3be8e660364cbb32e9af21e79add32ec78e1e59ad5326ce663be4c332d58c752f4d9f61469a0d2f2cd3e2dd4ae3549952a386952d1c4d91a634440f27f8a021a1868215d8cb10ddcafe0dd840e1c484411e4d74a38b97451e1c7ae66347271c985a2162992d1c9d9261659a1d17dc9fe2808685103c5f60ddc40e0dd45f72bf8442571875a5e544432bf970a56f809a110456b32395a5110c442567872656544431cc87565b343772bf83765bd873256643772bf87161c695b1067cafe5b995b263096d9026ca9a2a5a0c9001c786026800605284ca10885de152a3d22b8819e6548cd664d419f1e4a38a3be8e660188afa2bd837606781ee15b857e68e8cf633f9b326ca847225898b6208809e037419f0dd87928e28efa3998e7a3bd8f723baa0aa018814a2be8af62bf9aba6a598ae689819e62881ea02780de03688220ba99920f6896209c419f6ae811201883ea1e08afa2bf84726aa856a2e28bd21bf816a1aa81a206a819e503960646786663268e3e6a185f640043771e4a38a3bb8f363be8e663bd8f723baa0aa01887821109fda62b9a8e6a59a260dd84726aa856a1bf86aa2f2940d15adaaa0d89992659831615a43777f698a207a809e03682ea0dd99911e4d9ea685992215f87912b8e38604d9886121479368599ea1e08afa2bd81127f681ee3ce8f323cd8f0a3988e8239298ae6778792625804e02780de05b81b6208890225899fd1e4da1667a84723339a051e1e31a02644431109ab91cbcf468e246c307a809e036432f0cb8e11183c60e64b85a669e460f164858e654457b18a8df5110da16654a38a1109fd915acaf62bf83da0988cca6a943770dd9936622820217643772bd8afe0f6814a2be8af6079827217698a202780de208896109ee0de62b409b)))) (q (q (q (ReplayFast.packedGroup 6 0x240a21d0bbc90a0bb5bfb35e9bd73048da9273c9ce3845b7b28f9b796e5cc2621b5b7b351a145301c9e23015b3b38e8e224e25b372fd8f196ccc9226cca3a11ccc7221cc977d6a1c1a66a188cd6ccc9220e25b2f1429c456cacd7a36e5b2718384956c8cc1236e5b1f38898096c5ce225275b0f388986d3cfcd7e18e87ea36c89ea429438b3f381de069838a0e189d23cf5aff2efa0d114bc08614b574f1d0974d533c98253358ef10198ed50dc69650d45ab17181a21d68c9216a5afb1a497556bccf8a4105403069940227488d1085c1a20855acb0d09ac940ccac240c5aeb3b781de3f690168bd88c96b7c87e6b5c1a683f5acf3b781de3f690168be5acb068a2796b0c6f65e35abf279a1816aec6f60335ab30a4899d690c6f6690489722598956aac4e6776472782a8445124c0921c9429f12490a6121428b0a78289621c7326215aa735799fd28ecade28e5a9f1be9a416a6cfae4085a972ee8bb626a5a8f02082b16a1cfde3b9837d59ac91620181ae59a5a7b1d0970959ac742325966969cc8066e55a6b02b8045696c15e1f690490d4c056106428b0d48289298ca620dc5a4f01e82b1690cad2059837167dd9f60e144b312c86e9378c3423785a3b0568371265c7da26591bf24091bd68dc87e6f588ad68cc1a621fa25e0dc59a70579e3662049976698995689ce963fc49972878aca2654ef3361a22914bc52e3bc5a1f21e88f9685cbba1fb5a0f0b4a1912f2cd5a2f259fb24ba1c13f2c93e0588fca67e59df29199dd224cc5a2245a07243a00d3c8c6061e1493324c887e3c859ff28da0f9204ca4620489522194fcb0848e963f256e703596e567ec93e0588c6622d59f7819821167acaf221f81a624398ce0df89ca679cf9a3b559df2548b11675c102672cba630a40eb10885e203a59c321f9895392c6ea39286e5003c00e3c458e324281ae63859bf126854966bc90a06b838e78298e1669cfda3fb599f3f68ff9665d9965e387325f059971c5874a60159932d78b6e362817d663cb4e2d78c29661c48606e84954bccb5e1f38b661f492f165fc77e1ee5973048996702b81cd654c5de1ef594b31184c5651e3461fb59432ed8a9964dc422192592f8cd8639649c1220734b6b3618d827fa4b532d48b6a31d56d731985d20589cb5114cb4a5b540eb03a8452121591f0fe840215248bb1258c2264748b322c8a6222e4a3b3578a39648c9e627a8681647c4961218bea7fe531f108931d646c84e80f591314aa2dd642c1a21718211640d4921f69465341de1276382f26de4bc32f08d05071c2be59141c307081c563ed8fa1d2875a5bb58fb5f087425d1507b21b907a21a58f323c88fa204897128eca3a8444d271d786061ed8676117863528eca3a34958ef0fe863563ac1a20e146c712786c5173c5c217393f9621c7221c59755344cd1262195d9638cc9686d58db004801607358d3291895281a58cf21f81a60df98cb78288c9299ca6689458c37998f9e7ba58bb108848505fc7ce2608a1105ec17a05f80450a2c6120a242cb72f8992700428b0b2828962dc4060ff868162bdf4e7d8899276858871c59885628c8722198bae82b53af24f893624293ad625c9762b28f99452d16645a8045318d14e45280451f7c92e31887de22a56e724b8c0a5b9588b0b4a1b1345c64a18d8d161884aaf2568b1627889ea23b8aae0e653ff2b293fd621c70e1c695c1620cad287b56e72869ffd034ca1a034559728c95952a6cc462a6564b247a3693e7c4ce592497b0b1a28909fc97a09f47c71f18f9d1c9cbc21c956db04aa3511dac13612d44171da9cf10fac3ea105567f14a84ad59bca162afa141566c2ce566472f28d872d4ddca4e4dd562b2b6962956fcdda83c488f23d88f2207888d1e4c60610a84261e455a70f38d71566c3b27f9559735a8692369434b0d38399085c0d608540e70eb82ce0ca834a039557b23e896155dcd4a37c540f17a87bd4d5ca362b589a94cdc7d22d987ce2d7895a4cd53431f287ce291895e04088654cdcca623a52f332988f92accab237e5277325919f3239205461e33e8ce50b717987bd425d67e3f85073102a2fe144a32d1b4c6d22ad505b3689e4d40be35e15350273768ab5378c74a8894913244890624a9279244d28e244927503fc7ca1f380fe295886527ec9fa38d8cb338a92e927ed26a3869271067cb7626989fa38e8e220679271312c62218f419f2dd8de24ba92d245f8cb246e833631294c640581de409870a1ee819e1ed5027883a24245092263c7ca5a873419f3528df21eb819e3c7924a8668a9a8b74cb345f92d201090260ec83ba45091060a48cb1409cd4a1fa87ba1ef87661d88622400c47a18e4f1f2af94c640581de5a1922632e914240c92053c2c34227f4de31f2a3664ba4cef0ce85f532eca5a26087ce35f82d22844cb320392a1312c9364a849ff42d838127ecb7627f89f92f4c7ca8d94a9b14a8c752a5ca5259c49ff26992da27f92622a583c60ec91ae43e92e2) (ReplayFast.packedGroup 6 0x8948d9e77b84ea78b625377884ea7885e0777584ea781621f8879de613a9e25887c51a13c9dd9707dd828879c1d892d3a60599315887e21e14084d6776621f70984d27065c1f7609dce70784ea77d5d83132818d298d2ee05893d5172c1a60cd815a17282123a28e8e6b58ebe298567329189528aba2553e4ca527604f872948d7e59c4e3f02e81d52cee21e4ff46df1c8868a1b747e32b382921c586f241942d70b58a1109fc7c22e687e23e18f9282c8d2a2ce8d0a09f8e3d88eda8a6a086526885fb337499b516dc5b67ec45b31be85b21ea622b0a4a1f1889cd4e77c621f3f88fce46f61130f4a045806cace6ac49ab2928ad65a28d5284489aa0aba01987bca7652861e3357935573cc2922889cf1870c28e6a961b30f09fe627aa0b586ac0760428026061436b2b382920da6193348a125860e1a20d96177291a0b70f09b81681cad20579a05806d91a1fa5fff0f29ba17f7dfea55d43af0b383ae0d241bf29681bd7f6cd7a35d9fe9290cd522905a330cd815e2439a317ecc15a086590303e832563ac72a63a56df30f8c75054c33605456cf2398cad58fcb867ff50132cc84492cbe0aa822a06e2cb901158edf0a7b08586759563721f9902232563358b93fa562562f3578ade4d58df237d8bba3758c754fece2256443532e783514ccd6de567873a5b3434758e93320d193f9589cada2c4434759083460f3957338980cd4ccd63a4cc80ce38996414ccc2ea0d187820f483c2029933255c94b65a282be58b962658f96360d194b60f095720cd82be0f4933228b80d6806963158dc2ea0d18782029828e35499fd58bd62e25496368079631589c2ea0d19e5a1e080a60f095722b596265905e5b38c80cd0d1dba20d1963d785cada8585e1309482260e64f9f784964e3e79ed9784de5a7a384da7915df328f8ade2f84f336bc97423528f315c3c7621d986213cccf3277c85de58e4f333cc970e1fa97424efcda24ef570f177963a17a93625d18e165d08c265c394f62528972063815a7375e0f1c19dff2f78c3a0674f33177963a1eb8f3253d5df36bc974213294f61bd96ee1d8875e56f9fda848974656a96d25cd942a2ae83360a4971e7f781668b95af338597454efcd9a7ec51c31f691c134dca5a59c461734d861689247130e587111f9c0522e0883626487e66bc8c0d4eecb96145a3754edc3c28a650f70b383b60d250f343d90f277043a74ef83a64ed90f643c9dc238593b9770ca4a2b695763528d4e2f843a738893bd02bc0ae0e95db30f09ba175ec9362c146c70ce86f61b148d73b58ede3e68fda27288d574acada8664be337d87ea36c8be23ea42ff0b086920bf5b6b27d89da0c94d4f3538ba61fa4f337818f3277c84d214185026da4f333cc9db214484de1439b6b7849dd63d19c213cccf326da9c2213a851a775a3567845b6b021845e17a9dc283ba04274a85867754f333cc9d7a0d89c2217a818d3ccc6327858626117847611e9dfe7709b6a7838d0a3cc8b823c1900a3658d296aec6f26ae4baf2e6a0b51fecbae1fe489b22688321f861431328c7582dc992813a0b634b613b096818d600d80238c8e2e385980509ec27a10660ff23e896583ec182049839970ee2fe8cb851a13b9c39837cb8a10642831948281501c68a50160d70ef8b21824c95e82460d30f2a161832cac224ea23d82bc3ce8585adf3f381de0cd9add68dcad267f93560a387d668d8365282c95a28258cb06b872a0e18ed2632606b139a0d5818c2760a5507b6c7907a25c5b1f2948a4a25c488b22288f9600d8023898e3a61f58036c79801814d6163859619812c3fa0ff8485414c336414a3a980fc136131602f0f190b50c8e30a084428382a8e5a1298b3218040af296832a0c880ae01e82810e3c3420b1873a0e35b2f027804e07a80dd473cb863cc87e23e28f0513fc4fe6cb4a43290a175425ca222b391ce4259ab1589c0ce0f483ce52d93324fe80a65a288fe357a12267f9356589828e1f5957e3b59bd258c47931d78791715c7661ee4c3f3118c3e1b9481f23a88f220781cd05ac05e0d8816970fc11205b444702a856e11144ff13f9c3e13d84fa7395c3f13f9cb6143a36113fc51214584fe7295b2f7159b2e70f851a8d85b2f1419b2d715de6671585027a34c5731584b96b5cfce0779ad5233c87e24381aa2339903878a1892abd90251e4a0b0728aae0ef8a862a388ee2828399807c87e24381a62b4815e0cd837e6a18ed63b78fba3a4a259803c04e2df88a67ffc8361f85fdb376a1222a38f3a37c8a5a36c87ea2838d7a1c19fd60f187ae0638c762d98c4680c962211f86260c95fd71ef9f631209abd78dcade351a1210d1ce1659041bf06f83460394c5b31684bd763c29226f5acf0a49065621ce225ff54033889761360cfce0779401270cede6b38fda27088d1344d8863444aaf0ef8aad187cd8218753ff28693fd3adc6661b38eb681284c5209ca2e20947930fe879173ccace80751c328691c10cfca220cf5cbf)) (q (ReplayFast.packedGroup 6 0xdda18e15d87c688183762c0834615d87c6506837635c96b62b691d682e9692432934a23f94da1718e4e5a750cb28296aa5a782ee53647c71f1957276c837515dd346444911603394d643390ca15d54d70dd8ada844511738987c5444d1120ba81e60dd9ba258b9115272cad20cd8aee21f890e63396466a189ca3b58e063e651170f5878202951131f18e2603394d6445911215d54d74dd83754d1d58e0dd934658b96b5505ca2e84f53475a796c60dd898e38980ce4dd80a62b6a0ba5a491d650694da1f68a220cd82920bb904a5aa815e2569349478c2be0cf51df58b80a5475c3765a280a62c751d32b3a179297cad205783364748a5d3a6dd8e1e79acd393c29203593fe689a30531fc33606899f51f1d1e24778577770837510dc2ce564437715d837687487c60ec83c6393a28210d8c7e0cd8e9a87e81a247594c6405902a0778e960e1870a1ed85ae7fca2a1475e1d239385760dd87c60f1a2a631f4e9b3938376854a29615d4e4f15d8e220dd8d4a8758d7635e8a068749576353a18687f8f1e29687c60f183b2854857647891de5ae94de564934e5978be22dd82c62a18c3a5a8a01e20396ae0a388ea346888721789711f1c7c635288851f1c8860dd87be87f9f6287545770dd91d647696c215d96561f1888629694d63529576872a1fe86184523538a0677f8be22a19fd65a683b20f1958a4d182c60cda26e8078ed65a98ebe23a867a36bc9720a3885e80a47c755c96c115dc3763c7888510eca0e7f8810636ba0290ddc376033a1da0dd9df510dddce56343771e083760298d5e37c843a47891de10d443b38887820dd80a647591da3578df210de22622143770dd857650582c25b08d6e2bb91da47587ba1c287be19387822218d4a55d87ea8618d4e1149dfe77c96b23938976400846e4fe86aa7f9834656294d6324969a6b382920cda26e77299ae1c08ed63b6843610e8f728098e9a4ff87c54fee33211e864915dc7be0dd864e2218d4a55d87ea114857678d8f8e3b3e33240045772218d4a55d845235387ea1ee87be0dd864e17a847a309864a18e82865c3a3324fea1222a1a31e0ac897281d801620781ce15d939274c4c7f3b3934d0ddd66678196660dd93fa1e0876631f80a61ee4c7f2638c7d599c3761e096565629c560299b7a22143770dd965653587822219b7a02994165ac96c278696661d287ba1ef8f3216b8e4e0af8ace0a4a26a3b58eda3b7a02684b90628738d4a55da22a0be8a521fa8c5e5a38c0232488323404377781837631fc8866de8c7d0ddc78226380a62218376388941d0ddc7ba1c29e1a0dd83420af8cfa27f8ed68099e2e348a1462948e228b65e2f2af8a166aca131786c75e1ee5e07388965d4c0c3c64c05e032b1833686fa1a577dce3a0335cf71a29df53f5dcf63f55df70b09def882a10285f563f016963d67dc5c605799f5779c37e40589c62c15de37ad9d4e1619ed9763c3362889d8d777c03a010835a5335dd738596a1774ce165ae5dcf5648e1a56256331e080a60f096316f1c3d283043036f183016b3cace6b349bf0cd89bd70cc5be32788cd6aac81e0764b8f6aa8b8e3179d7d2e3cb8e13684ee31784ca70c9df611e9e2284e8cde7875dbb1aa862176bc24e0635d773678bad6d9c22606355b720d805a31991cd2ebc06e2eb4e6b01ba04d2e3daaa76b8b8e6d9847e11d8e692e3ddd66aa9dae56d88222e39dee18c862a75d9dda77480520bc850609d9dce1179dbe0289e014f5ce5e0384b8f6aa9dae2e39dbe117846639addce3389de12e3cb8e6aa9dae56d882202893d675d80520bc80e239a8f767768506773847a7788d9e836428309d82814f5cb8e6aa9dae56d88221899dda77485061949dce11e9de23678bd64f5a24556ddaaa76b95b6777506f82a906d56ddde66aa9dae11e9de21179dbe2f59dba6d980a2775805a20d95b677b863218a9d7677482f209d9e03038828239755b720d8b7e36787e63039d76410862640295b67745de777385067765ddf0259ddd76edaaa76b847e7789dba3389dcd76edaaa11d9dad065c1220655c338879c2670684ee70c5d7f76b9dba13b9db50d4cb9e20d83523bd8efe82c8f7634a8b323035b6f6db9aab1449aa96dbdde61379e2526bca6226b9c1e11d9b6613a9b6d26bc9ae298ca6276b850e7764a6313a84e276d49af70789ae413a25a3638a6213a9e1a75f863278b8626117847a2e69e027819dc6897a25175fca6213a80c675f9e060c792f5899cc0e89980e1298c9ae4139dde89e9dee2e6a25a3639c1e7818a62189845e11e9dd276f9de2897cbd619488368974a637819dda0319d760c78a6189eddda031a289896c0c68969dda89e9dee8a2c63275d831e7818a630d882f2298627b8969dd6707a25a11e9de2367a249896c4ea707847a892a25a788625f12993d78e48c0d4bdc2f24bbd2f605881664bb52f74bd815a4f549af35789ad896cda278149af707a25a26ba24b892815a0589549896dc1e11e9e06) (ReplayFast.packedGroup 6 0x3b990ba3b78fda323874a27388d10b8c2e22448a4a1c58c62873911d318c7162448af6476916219f87ca008804200e802e32ea3667ff8c6248590d61bc8ace68c920d1c5c67e0b891da458891247d864e1e086aa7ff87722bd86aa2b6802e00e81d2010835a1c5867e2608b5e3898c4e44181a649d9d7147dc3422ba87ca8d9913245096863738ed66709129476c2e247691df3899141476cb662db8b722d78b4e06791a30ed9ba143bcebe6a742e32db8b722d38b662d791a2067909647691de2c08e2645f90ee0b851df38992d1476cb020b08e260b851a3389916244b87e245f516338991b9191c64610891d944bc7ca8d992d1251c7ca44b42e34b892260b8894544be3664b151131f28022010803a00ba36645250ef1a29ded425c7ca3549355251cd7e2514827376882526dca3e35489b519fc67e4958e264ad48272bf834e533467f2098dda19f92b2444912e47792121a491f64aa90964808d2243b92ae2bd94ce458834e85a91a1425c67e4ac92b62b69095480e12220951f756f8825477c8261f291828208ea6209911200880420ac8d25444d2b619f92b24dd909738692ad209d2b619f92b243b92ae4dd912e28c909648482c21a48ada35a80422db862248c80222bb873e458911226f91a20f08d7282e92aa0ac927a2098d2218f509742590ee4ab50974dd912e48c867e4ac916244592aa4ad909646883c271551171f2a1e143bc67e4ad8e1a4ac49472bd8a4a05f49176db9d7d19fc67e3528c864ad8e224ab467f19f91a245891f62f492aa0088b6e01092121888d4a18f828e0ac93764ad92ae477928d19fd1f62f4867e0108b6e1888022352863e0ac83b2245467f24c90ee2bf802200b8d7e32e82e21d9911644b867e2928a5217c92ae49e810a035894625b9ba547de19a2b68911216c3ba21651df0cda27289b51d735f91172bf82e205f49132d98b6e2dc8b5e2d3819d03fc8fe03f8911444c7ca0a382921cb92a9433ca7e2a09581432c1a65cc43230c88b0542bc6f668e4ab32a38ab13fdcdda3fd504b5fc8c965c24ff78598df9246c16605693a9200dcd23689d1d09fc256063422f08b8d963669f4279c84fa731422f08b827e3689e7a13e9cd109fdea213e9d1d08bdf663689f45055c7b61ef822e0e59965053c7621d9870a24c891a0f083b20e5904a5b491f65bb91fa5d1936253d942a3738aee35b833a0b08e165d095763528d4e77c973625d8ace288814e3848c7a323972e0558eba3fd8fb22009a1d055c29219e971d053d0aa42ba12e8098ebe5d091fa47d95763528d4e77c97362b382920da8a2219ea1f226794160be815605380cb032827d412cfa6388920248196f653f943238b974a55d8d4a35387ea77c8c265cf97163cc97253e9ce224da491b3e9891a3abce2e6bc491b2468fa63ab974238897493abcfa6351a3661f2a34677c920238891f5246cfa63ab97465cf891a3e997462af8a1624c936a2538b0640a8e961ef8d4a16ba18653f904a2a3839a5c9819a7fc504b1fa9206480a29d3abce223e98ead40ee25270b4fa782f903a3e98e165c5503b3e99ba285d97113e9d04a24c936a40e8fa65c9937650c8f3253f504b3e9903a6e8937638589324d9942e5c88f3253e503b35c973e3859ba25ce4fa71d896f66e08a4a38596f10c0ca1a0c093fd3e8c16605893053ccc33a28b87da05782924124eaf3cc87bd24cc3ba503491b38b97490fbc3ee2f69039245cd4a1fa90021ef48cb1218eae125485b1d887b920fcd3e7ec47c706985d680789d258d45773ed88b50ddc08284782b1034c57638583762b680d215d9696291a0ba82487c62c4934e2548e325ab80ce4dd941e58c94ba0d1c2be80740d315d8d8e88183760d182ea47780d10d1c3762b6911615d8d8e0dda0ae43340d30dd80d22b683768589115034c3762b683762c78576385837635c80d215d94de5ae96ae0a4895a4d396e61f140d3201857628a83762c090ca034885a24680d620f8fa23f3834606a88d22328c9e21f96a1216c0d2432880615d8a2a0dd885a537934e38c8c0a24580ce20e83d23e98d7280996ba5a882924ff485b3858575034c576034885a15d837647583764d384372b6a0d1034d112432857628a8376034828e4458a4e4cf94de2b4815e6819cbe3ed80c63f3832624c8435445c576216ce1650740d315d837621680d235c911650793e638783c203351170dd8d7215d95a60eda19d034c91a44490ca201857628a91164cf94de03496b94cfc5760dd91d7387937603351172469112432880615d8a2a50493ce034c0d20578d96898485b432885a44591134449409445c9323f48fba8099a064ff94d1216c85a444941d216c37635c968a2b5891a4328576387885a033893282b8fd26f493cd432c3761f5a1e2432485b44488fe201857628a837638780ce0f083d25029586216933d444c37615d91120f39e59444de160dd50cb15d9dd21f687c7775857715d87c60dd90ca0f090cf88180cd432c576))) (q (q (ReplayFast.packedGroup 6 0x3f89122bd81d6032867e48a91520cd9376448909648e8ace2b6a11277790da37088d248b49233b5a26d078c0fe2448eb207847230f59ba10f2caf61f489822b69025078c1e238992250e1c3360e141e324480fe03281e274a91e9078c02e2d7845a00e81d607887221e0867e2db804206b83a2188876e7549d461949d550e8c91274a80fd0cbc75635b832e89b41d7485867e0f281d60e890fa4b891724a69c3247e43a307580ca389924a0d2cada20941d70f280fe2448a4a82d80ca48a89220d291264388022010803a00b9156425925a0ac829207583a1248d0e219f8926032922a008804200e83b644990960ac91564968292061925205789c270349070a49c110f2c0fe0f285bf6e889110f2c3be24443af46e8c9e462434b0b3803a00b81d60d243a319f9d268bb81aa4679d91074c70a89a41c70a4940503fc1d2032924203f92da2bd8a4e07191b20b3835b8859991071c1c60f2867e032924247f83a22d9803a2d7802e0de81e232a925503fd1760329242074835a46c833600e802e19f80ca49081c64a781d247f835a07891b22b080fe2c083a221f98ca49a83c674c83ae29589610ebd1fe487a1a6782a3710d6d59a0d643a306681ae0eb91b1074c67e4a7887e07180ca490913a07492da241917642790160778fce16f91fe1f191b28dc819a0e887620d647c70af833653245bf44e929e19f81c607492da2419176427901607785be0ee91b20af83360df81ae47f45bf19f81c607492da0d6ccb249a41d345d913a4a793424a182ee44592c9071c0ca490867e008803a43f81c644e9176074926a249835a4a781861f1815e46ca072487868a708435b07181d20f590fe49a867e03292420d685d62499176008803a4a7818605785be2918922270cb0a20949231f287ce72b8866120886116fd17643f929e057802200e818619f81c6249913a00b928604289664a341d30d6802e00e85be07480ca86c924116fc67e032924243f835a071913a45d85be46c82be31345bf0d393b50d6c35a19f90fe06a91fd0d6c03a00b81d603292420d691b285b921e071867e24885be0f987624ba89c247f49234b69176071913a19f90fe248909e4058fce31ea1b64a749c3327875275c45bf74d91fe32792e90d6d0fe071913a4b6867e24881a60af91760cd908e42741c719f81c60d691b243f92da24881a645d833616f89c2313d2ea272929d270c9c62749aea0e18e0e4ba45bf2b1833624881a62708d82779435b43f81c646c867e069802e00e81d247f835a0f3926a45d85be0cd98ea3b78e92862929d0d6d1fe19f81a62d98b5e4ba8cb682941c7032924200e802e07192da07590f5071d2ea03292425668e2a49a40cb2d98b6e2dc8b5e2d3819e19f80ca07191a20d691b24ba8c8e2d98b5e328a0b60f08a464a18d724b287ca78c87da4a7435b03281c645d8b662db8b722d78b4e067803a010837a1aa835a46880ca071867e00889822d78af64dd91162b6913a4b282b231392ea0a48c8e55f9d921c583d243f41c746880ca19f89a64dd8e1645f9116385802201082b22b691424b48292071a0ba663928a3029d89071c29228c83c20f491ba44189b20718d9a530528f0359b49484dbce484528344591a946bce1a46b527b7c49eee13d9e5549ddf067b884f679252573259d35295ca56622523338792e13a9c7ca2b78ea5485cb0224452130b39991468d1a2032921238992e9484ce3246852031f689991cbc72e18c9355476c34259a51a3032916349a9113385927141cc0d641c8a5249350731f287ce03180d66e5924d29ec33a2b1909e05686f680447170698dce2498715071c3420714947034907270e46bf86fa2690b8c2e245c8ace25140cb03289110e3c7ca8d992810b8cac62af9111032c2e219f80ca1af838e7ff90e10e3c38e46891910e3caf632e920a1aa8aea1f2837a0d081a60e38ee68d98ada4559dde4968dc225d8ace29e887e49446bf4dd80cb29282e219f80ca1af9096458a0b646a516319f80ca0b886be45891da21f802242580420ac8af61aa8aea00e89762b29ba20f083d24518186431833a0a4890e057867a7038eba2c28fb23709ddd47dcd6e38451db292a0b6443516319f80ca0b886be292a0b646646bf46492521aa9096496897644991560a48ace0ce8a4a47580422db862200882b22ba803a21f8c624388186243815e19e9c063ae86be66990eb3179575318c3be6e840cb0b8867e1f280ca8d98ada318912649690ea438a09245582ee49350eb1f2a3664968aca0d088d23739271318dba22b687ca8d983420de8af61aa83d27778dc231890ea44490f22b488d143ac87e0d08aea2b298962348ed655f9105318c87e0d08aea44c90be45098963b58de1234c2be67a40cb0b89ba2032888349483d243a40cb58a88fe2b687ca8d983420de8af636386aa19f8aea008804200e802e44aa36e0af89762889646777915e3b58eda3708ace26c8292809a12e3e6a22a59682fa220805a0324717) (ReplayFast.packedGroup 4 0x29383b636392122a3a0ad0ccc33207543a32b78825083c0c6083433303f8d8e27e80fe38680ca49280fe386959a45f914221688264a891062b7a3024b441d703f81d646b91b9075c1d646481e338c80fd075d282466914619f83ae07591964d090c6057802200e81862638b660108b5e4dd910e0ac8ca224141d72ce82924dd910d03fc1d603280fe0e8918d03fc1e20cc92720cc89c224480fe45f9ba24dd8ada848912e0f4914234889b244143332448ada0cc437f0f48b210ccc88207880fe2448a4a19f8b12272925a0cca0d22579126455924e0bb92510ccc1e2220891203f8a4a2c488fe272925a2708af6075867e43881a60f287220cc8cba48282c60df9251272cbd203f488303f891219fa11282b909622090f244c82be45a89ca4a5488303f89122928b1223fa0ae844867e220910a430915e323867e21f82be24489c26a183320f2488324480fe81189c2078867e2958882844a0ae42f829228882be2b3833625d8aea21f8ac23b5a26e89a90d63218d226ac8fe23828fb12b0e02652f899d0dfc87e2ba837e3b58ede6258fda381a1b5295cace24480fe82b8a4a2c488fe270867e295887e6b7815e3ed88b63178845295d12a52f89b1270c1e2)) (q (ReplayFast.packedGroup 3 0xcc92e22b693760f4917e37d9116450910634889b24b4433338580fd0bfc9a603f40cb03282fe03f41d703f80ca07582ff3859249075c3320d6834a07580fe0eb9262105917244d86960e892c60a4802201082b228c921a8d38d6a0b082fe3488eaa84b8f4a3df91fa1c7865e16c85f219143af03f83320d6834a44d81d60e891724b18292105921a1a482c20d38dda1d886e217c92e23598a320bf8eaa3d2865e1d491f90d2c34a075435b0758afe03f8d8e0b383ae0f28a4e0d643cb07583ae566833203f923249843af0758332032923e032924a03f83ae38792290ebcafe) (ReplayFast.packedGroup 2 0x32cada03281d603f867e858802201091160ac83ae49c91264968c8e0a49d910ebc02244580420ac8ada8488d263488e1648991424b4869285a435b389917d0ccc1e20cc911203f433303f8e2e0cc434b05682110ccc0ca37681d6)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,114349),(3,5316572067735800836),(25,16795505303560),(37,52529829),(38,29980456631),(41,7470928281763884),(43,1177662016856293062292118),(50,4295357511403339805),(51,25814925356),(52,88108),(57,3897947000169374865),(58,24607269511),(60,16452047937679),(63,54101624),(70,7047339142091398),(83,25954172462),(84,10076016906877465),(85,13286518887561),(90,4830008073718340106),(92,997784500822728020500),(94,3500891359399975558),(95,16934844335766),(98,23123270279),(99,45162637),(101,12186470390404),(103,8530729333014690),(110,31320526479),(111,8774262013637265),(112,3735817411837107844),(113,5047133657292880409),(116,19679414073878),(118,27690344591),(119,211743),(120,54101569),(131,9579574518357004),(133,4902736167184380433),(139,4403688127314588205),(151,9579574526485004),(158,3912342493732356),(159,28096676493),(160,13690644608068105),(162,49099411),(166,16448427742887),(167,4437992890372270728),(174,174925),(178,2253678528049456635916),(181,595841864647958121852769412),(182,6838365632402564),(183,15412521910288),(184,33479034461),(187,2996110820129305),(189,33474581137),(191,58825923),(192,785376304128700459016),(194,31854777994),(199,21515020424),(200,896327513966534466572),(203,4476813809827357),(204,54101665),(207,1533938094002418198),(209,2784860963090961),(210,4902734448928498190),(212,4230178940406281),(214,51151388),(217,19524392069132),(218,9998206727893516),(221,14591654439565),(223,30251778705),(224,19662099985430),(225,19662099986958),(226,14536653850295825),(227,17138044414024),(228,11084677324422),(230,11016497343630),(231,13078217176217),(232,28639590047),(233,28491950096),(234,13078081645710),(250,39209687077),(251,7335878853892539431),(259,31865277060),(260,39217813541),(261,49114783),(262,39217809924),(263,17143962644659),(269,59060881),(270,17006655017625),(271,20210785996294),(272,31865277069),(273,20217229233679),(274,20217230544390),(275,33616677596),(276,63822508),(278,30917873286),(292,32935873173),(296,3522843454229020),(297,20217230544393),(298,10492233332577802),(299,31858448555),(300,8808967500543115),(301,25009673866),(302,31455795371),(303,31452124810),(304,31858448013),(305,31455794826),(319,16241461893165),(331,22994559117),(333,65126446),(346,32123213455),(349,7425738431041672204),(350,33612195493),(361,4530145099213014178),(362,10634414063631889),(364,5766898775356103197),(365,4902734380209021448),(367,65373856),(370,739295191544033458705),(371,11840168157720),(381,4087236378506265),(382,21035958691346),(383,21043475934259),(384,21043474884114),(387,8777570231616674),(389,33619830459),(391,17212682106551),(392,16655125669522),(406,30654171797),(408,5588619561984085017),(413,25549431974),(414,9997656972077073),(431,896327513968417192470),(432,9290325515571716),(433,5660817893910927901),(436,2309849960702910756523),(438,25550480554),(439,2995145783654937),(443,7894104281219645),(449,119525),(452,14181894275727),(453,10106652781723153),(457,26745578737158),(459,30254925989),(460,7471605118959135),(474,25009673871),(481,64054445),(484,13357531623077),(497,10068165572442649),(503,11688164568896585),(504,2995146320525849),(505,2165851621925595657),(506,65399016),(507,30657319109),(508,28506688132),(509,30654171780),(510,16040144767620),(511,28506688137),(512,8600948530538508),(515,3418735590516753),(516,15489718126728),(519,4294759446736347274),(522,14588961925144),(523,15418159054906),(527,124599),(529,61978811),(530,4439755275993715350),(533,31328406153),(538,15970888681608),(541,10981723644387864),(545,16041757712521),(546,16386830994574),(547,2198916836179791387780),(548,27702154890),(549,3848347209169083053069),(550,5840507096467247620),(556,11688643994617868),(558,1173410981631639040377992),(560,7472512969771584),(561,11759150178276422),(562,12530610147462),(563,1984368699292531217),(564,1126911498020117295633),(565,1356446416869584292819982),(570,16383207118022),(571,14321487285390),(572,16383207117966),(573,16383207115918),(574,16383071587470),(580,114883),(581,16240656597037),(582,9912527895053),(584,28604362407453),(588,50675345),(593,16240926607500),(606,19661164658193),(613,2183831177381321289),(614,850138489812765391385),(615,11970670340647444),(616,12527377607704),(618,65389269),(619,11703823653389),(620,4087232486191633),(621,33476151444),(622,16797136160916),(623,1587452352362983956),(627,13449173914914366),(629,7786378383466204182),(639,1750392832935080982),(640,30115987552),(642,30253334161),(654,109204),(656,33477995161),(663,1389399799974607377),(664,11704364718605),(665,11689678545656332),(670,1750215465683399185),(677,65400009),(678,31869461163),(683,7472851212339736),(684,120987),(696,17072545366044),(697,3536461789303968276),(705,24202299093072),(708,30256771280),(709,15491466895520),(710,30256771232),(711,30256767136),(712,30251761809),(714,3029438581263),(715,26737793322511),(717,62773990),(719,7173748923172946978),(724,62216355),(730,8706852508228258),(739,22859012653),(746,15417622183990),(747,8262059592213),(752,32939018893),(754,16867739141282),(760,4494185913276007586),(769,65392839),(776,8530729728574626),(780,31870273708),(783,16318107055770),(786,8601641915328658),(789,33737496747),(790,27291375242),(792,33479278225),(794,62773927),(799,1443865344333330961),(800,65383112),(802,22969371630153),(806,150281),(811,122574),(818,10310672439315460),(827,4087236386372121),(830,19662107328025),(833,8314526829172761),(835,127701),(836,12806291751487),(837,12806293366930),(838,17131724417160),(839,17212950832818),(845,33484804761),(848,8777776389260450),(851,65395429),(856,261619953289292855430646852),(860,59091616),(864,14538715573272081),(868,23123008132),(875,4205250535002546197),(879,20080191621636),(888,10071468409634321),(892,125164),(896,221977),(900,13449173917031486),(911,14178664390282),(912,6838640511356036),(913,39203129860),(914,8809312305101978),(915,785430489233037210129),(916,207637),(917,208749),(918,199475),(920,203529),(921,207625),(922,11407790176242197),(924,31871062700),(926,207629),(928,199439),(929,207631),(932,217873),(933,221969),(934,2995146723179033),(936,201493),(937,56732355),(939,58782254),(940,65389239),(941,25682597543),(943,213789),(946,219933),(947,4404043891009479317),(948,1750639124755791386),(952,1750498175462418449),(953,221983),(955,201509),(956,4169151857939541654),(960,23124581002),(962,1750392832942423574),(966,62770347),(967,65367705),(968,32798240429),(971,217903),(972,1533938094405071377),(974,33603536538),(975,17143946896533),(976,20218436406793),(977,62215821),(979,215863),(982,204601),(984,211771),(985,213819),(986,4829585862192536068),(988,204605),(989,208745),(992,215881),(993,65376951),(994,201541),(995,65383060),(996,17142341011592),(997,207685),(998,7516303143849202714),(999,8315629300906029),(1000,9905951496717),(1001,19352804368),(1002,17279518606498),(1003,217929),(1004,7444245549811274778),(1006,213837),(1008,217933),(1009,219981),(1010,1660038951218717198),(1011,211791),(1013,3092013497195602152516),(1014,217935),(1017,196437),(1018,215893),(1021,31725287090),(1022,7642403933415576602),(1023,7048714606680713),(1024,32810296497),(1025,215929),(1026,201589),(1027,21035958691349),(1028,20218975374854),(1035,8319617181244068),(1036,1750216704517750297),(1037,1750498381620848652),(1038,8174478147244077),(1042,14182015098432),(1043,55675557),(1044,1748489366777371660),(1045,10104245042033684),(1046,4185333083704415268),(1048,217969),(1049,1659510221278818836),(1051,191271),(1052,4492459384154366473),(1053,33484826825),(1054,4493763424451371144),(1055,4294758270175584268),(1056,8738530569809983),(1058,17143951624328),(1060,12806291783231),(1061,33479305923),(1062,25550483110),(1064,211839),(1065,8671391777107093),(1067,5119330199421596689),(1069,25949454481),(1074,7256645486518799),(1075,16042700419222),(1082,127597),(1083,14677183296715290),(1093,59091651),(1106,3824198903642761244),(1112,33337212992),(1120,29712807607),(1121,7330053753970733),(1135,22967089928777),(1136,1071787896534285455880),(1137,19657938711054),(1138,13081841052814),(1139,969825696179090625028),(1140,9998210889430041),(1141,17140191948447),(1142,2784589848002070),(1143,26212336152),(1144,1533938094002944537),(1149,13449173914909751),(1152,435270907101345798175257),(1181,3753199043803634218),(1182,4293630999095958058),(1211,10464699625485),(1212,54363790),(1213,2743259046077536777),(1216,3482841708711917584),(1218,12801165253133),(1223,31726066316),(1228,3465321335197040174),(1229,30253352593),(1230,31862131332),(1237,32808217284),(1245,59081369),(1252,27701354577),(1259,15420849431117),(1262,39220169229),(1263,16798722586681),(1269,13656487396379652),(1278,4404043891009480369),(1279,23376050819604),(1280,13218592620598),(1283,50675857),(1293,1718831175732067594806),(1320,548792224456107534854156),(1329,47270111824),(1373,127724),(1374,4295322534139759758),(1375,19670831480345),(1376,8213862748890262),(1381,13237654558633497),(1382,25953123993),(1387,4401717386933198893),(1389,1967268544432590345),(1391,109243),(1416,12117487982637),(1417,59093200),(1418,65389264),(1422,4185333223974271023),(1423,22279223282185),(1425,10068163423644689),(1426,30117241423),(1427,16240626391589),(1428,150285),(1432,2093475991198667276),(1435,6677218756628),(1436,32002907849),(1437,4367909821669803170),(1438,4422058708693517474),(1439,31858451115),(1440,14678209252042764),(1441,38401764895),(1442,59091664),(1455,25579782170149),(1459,62759567),(1461,8315625251559953),(1462,44911245),(1463,8354389776226458),(1491,1774244517161117179423),(1492,19662099986969),(1536,65126592),(1539,27701330513),(1568,9997661133616145),(1569,14594324342848),(1572,8672216411097750),(1576,3898583485611839620),(1578,31869458603),(1579,4402421487757457456),(1581,33065617046),(1582,23667756168),(1584,4257602202076471341),(1588,15973171958408),(1590,21244223109),(1592,22962928639519),(1595,83604),(1596,8389301556027534),(1598,15418152484383),(1600,14863981684881),(1602,9575653082669580),(1604,8353908739891885),(1606,31327619716),(1607,23667754636),(1608,29173310630),(1609,10877042236038),(1611,16800081865892),(1613,64051860),(1616,32945562283),(1617,55677125),(1618,31858448010),(1620,50682528),(1625,10877042234505),(1628,10877042236041),(1631,13287871299742),(1633,12530610151048),(1637,7894518477127199),(1639,6039122466071680026),(1643,1425850945823847446),(1645,33618519735),(1647,12117890635819),(1648,7516303142908893722),(1650,17074301029576),(1653,8742042127114889),(1655,30256766665),(1657,5174431337616544794),(1662,5912387944550011462),(1663,32808217236),(1665,11686650724760081),(1667,27025814164),(1669,31865278661),(1677,1154336520415557232638476),(1678,5119330268141073425),(1680,9997661003594266),(1683,14588969297033),(1686,813190677333598021649),(1690,3500503231390880388),(1692,11757088458169870),(1694,6764066701604383),(1697,1016014860589587770385),(1699,14588969297037),(1701,16317309628629),(1702,181065),(1703,9997661808900634),(1704,32138435755),(1705,59091604),(1706,4294759097229713034),(1710,13217241003549),(1711,33193800328),(1712,2069500651668174559773),(1714,19661701529105),(1715,2994940296313369),(1717,7442766772962079761),(1719,7442766773364734481),(1726,3357090353393463833),(1727,62248101),(1731,17070110589518),(1733,17062862832152),(1735,33477206672),(1736,17144227934409),(1737,2300987368114446484616),(1738,33481150168),(1739,18151609473545),(1740,3418735867608593),(1741,62740135),(1742,25807602192),(1750,1659615777616837140),(1752,9579574526485006),(1753,23801699981),(1754,28360124552),(1756,11839786261130),(1758,65383095),(1760,59093152),(1762,17137095488148),(1768,65389216),(1770,59089056),(1771,174879),(1777,15491464528529),(1778,4087235848452633),(1779,13287462878874),(1780,7514824228755220497),(1781,8777846451187913),(1782,8600822928737442),(1790,17143959498953),(1797,3068228997557279244),(1799,12117486936109),(1807,4830535838628321796),(1813,25952075935),(1852,2092666194026312209),(1853,2995146326817305),(1866,65389243),(1885,4123796761244181),(1886,24202299093069),(1888,37820973),(1889,11979542804607061),(1891,2994939759442457),(1899,28096666249),(1900,33479295647),(1902,16654587995195),(1904,33479296162),(1912,3176526907431739439),(1915,1533514919464677910),(1916,8777706860020898),(1920,1750498385116020253),(1922,171807),(1923,8531073871233186),(1924,6238580965450381),(1926,25953136288),(1944,8174891812573229),(1980,14596211007060),(1991,8316591367289901),(2036,20079520532996),(2038,8777914221419170),(2039,8777569684511394),(2042,8530935482505890),(2043,19662508932637),(2045,9575449339634190),(2046,17075374771400),(2047,33479275153),(2048,16383207117454),(2049,62772457),(2050,30253355662),(2051,11407241090701833),(2053,24459406876),(2054,11970669802961433),(2055,2784860963089425),(2056,9859950664497689),(2057,213845),(2058,13833189533832),(2059,25949450897),(2060,2125489689979423114394),(2061,15413595652120),(2062,19662509981206),(2063,31455794831),(2064,12186336434820),(2066,46220936),(2068,17072536469534),(2069,31858448015),(2070,2291601726165971457164),(2071,8741556647447688),(2072,9714395154229764),(2073,147217),(2074,12814615305016869),(2075,20217227660815),(2077,32140282028),(2078,203557),(2079,1163753641890538370178698),(2081,11841933744778),(2082,199467),(2083,28506688165),(2084,30256763537),(2085,16386434632887),(2086,20432828440),(2087,153383),(2088,8354875116201114),(2090,199463),(2092,204661),(2093,30255710879),(2094,30256763552),(2097,17132664728724),(2098,24202295128593),(2099,63823590),(2100,30256738961),(2101,30251761297),(2103,39219120644),(2104,25550483114),(2105,10877042236042),(2106,65661153),(2107,11839114910340),(2108,128213),(2109,31452124815),(2110,1589307898742986840708),(2111,4294794287253102734),(2112,146201),(2113,9998692604721684),(2114,32140284588),(2115,13219823960719),(2116,17141406466705),(2117,14252096437905),(2118,4293623424367744527),(2120,64075963),(2121,64078523),(2122,8777913827689634),(2123,215833),(2125,64075931),(2126,28097992845),(2128,31871060013),(2129,33484288183),(2130,64087772),(2131,16930138049686),(2132,109209),(2133,25953136304),(2134,30256742041),(2135,6128983214411520585),(2136,30256742553),(2137,29712021170),(2139,25146769038),(2140,14864923570824),(2144,18768477825036),(2145,65398935),(2147,59063961),(2148,59078261),(2149,25550483098),(2150,65386683),(2152,146193),(2153,19661164658202),(2154,13764334262921),(2155,33618507885),(2156,30249678495),(2157,11759150178277902),(2158,9857679023157780),(2160,59091477),(2161,64054435),(2162,65400024),(2163,65384631),(2165,33484826777),(2167,31452124813),(2169,19364385929),(2170,8626019841094166),(2171,548792224456107522533388),(2173,5985748735685073482),(2175,127720),(2176,65399961),(2178,9998211568384537),(2179,19662099985433),(2180,12964166746284080),(2182,32811104443),(2184,32126884011),(2186,6128138514196347417),(2187,16454074572943),(2188,8777020206580898),(2189,28506688141),(2190,7436158243466800),(2191,24202299088921),(2192,19662106279450),(2193,20217633197574),(2194,17061789063693),(2195,3811453721503374023194),(2197,16383207118025),(2201,567654273000263379061764),(2203,19670830431773),(2204,5173551107811849236),(2205,11793090740758540),(2207,1750498177610691604),(2209,127689),(2211,4422058708291650722),(2212,9575653082669576),(2218,31184670217),(2219,30255718603),(2220,4511845852283745423),(2222,32123213450),(2223,17142481265296),(2224,20148508970502),(2225,17205822317727),(2226,50691217),(2227,25953136273),(2228,4494257377901112982),(2229,33470901919),(2231,29712021162),(2232,9859946764315668),(2233,10104240880494604),(2236,22989052548),(2241,4902736442195976712),(2243,11698578946090),(2244,9636994643980),(2245,16248989589564),(2246,50691245),(2247,28494080647),(2248,28494080651),(2249,4258721903255246349),(2252,16655125669525),(2256,8174891000975405),(2257,117445),(2258,45172365),(2261,62215845),(2262,61180553),(2263,8319617181243044),(2265,65383108),(2269,20079520533005),(2270,31856088719),(2271,20079520533001),(2272,33484820633),(2274,39203129869),(2282,9999031630833676),(2283,32126883471),(2284,6203878974759565)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27293,get4 s27293 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27293 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29a1a11a989a01586226948caa39185fa3bda0b23dc8f5a1e089862629a661289a5e1a99a7e36796be2ce9a451a9c97e2f044a30029a1a1069a7611a989a0159a5232a8e463be8e663e59a6e20da00e22698d66988ac264a809e1284623694879e0029a1a1069a7611a989a2fd83fe261898227b89f2276849230e8b762e98bb62ee9a6669f8db6697886e36788365f444a32c98c99124caa22a08df9106c00a686846e3319a650c5c82220da236697406b36887a61a9400b002897e01a8efa39983162e88b962e78b8a6979a6e69f9a661108856635989a01880a21fe80de03688220bc8492657431701a8efa399841a69780720c598d6128865269184061888d2662680a21ff8122002998a0e5a0e5188c31663586ae18882466624623662806a12886526918986193898a1889a521aa8ef63dc877668f879a13d87011ddc06a00284a21949a46261864e262862269486aa3bd8f721dd46af01a841a697807264a80aa00284a21949a46261864e262862269486aa0c598d63be8e663bd8f726268cb21ab81f66629a3e1ddc7ae17b84ca32e46af1dd86ae0364cb325f898a0798776036995e0ba9a8d128c4a269447ff079822a037883269844a30c598d601a8ef63d68eea82a879e1a682ea328995e63b82f26268d2664a80aa891843e699856e1209a3d0c5d98a1ff840a0c5898a192807a25f8cb10c5c40a1ff9a521438316691862e65783621e784a10c5c4322a98aa225f898a27c89f617c86821ba8cde657807a0ac83166624cdf262828e3454c5b25f898a01e8cb11ffc06a1069a5e01c8efa3998e7a002843262680a21fe80de662989a20c9a621fe8072102897e694850e121826a02f83a664a87da70f47f325f87f117ec556034441b3be8e6610698d6316897e17e8cde62688521ff4cdf018800a25f898a02887fa1dd80da65782ea0ac47fb07a87f9316c00a01f8092626995e02882f21dd86c21fec20264a998a02f9a3d17ec41a635806269885fa01f8092626995e02882061dd45fb69898d63be8e6617e8cf269945fb25f88561fe989a20880a2316441b3bf8f763be8e6625f808a17e9a621069a6621587fa626882201580a20388b2719186af0ba85ff328995d17ec08a25f991a6998bc21fc8bd669f88223678c0d106c97e1108cde69b406b01a897e17e400b25f800a3c18eee10685fb2e88b966979a6e11098d68e2850e694441b0028f063bb806b106804a015806a626995e32d9989002da56195897e0028e5a3ba85fa891844a6998b2610680720159a5e215989917ec97e00080a2106a0de6268ba26998856697400b6949a5619589f227d84321a18aa62a8898626286e61889a461ab85fa17f800a4044d2701d8982262812269a4cbb1e7870132dc97e2628cb30c582b132ac5121379a6d328c97e2629a8d293d96e0bc98a5236d9620bc989d1ddc0560bc8cca10647130a08e5d19cc4d273943930e4867271c84ee729467314684f27b6439372d9eea13a9f590aac2aa5f9417f2d08b4632940ff819a29103bc02e00e81cd02fc3961eb8776376817e0e587ae03f80be08e83d61c483e21de867227c85ee2c288da2be8ab60e480ee123853e37e417f0e587ae1de83961eb80be08e83d61c480fe0f88a4e17b8b0a23880f22be82d282598b605f8a121dd89867fa884531fca1a8574c7b31e893e24d939531ed38e25398150c3c93e31f40ff0e587ae08e80fd0aace32615413b04d81cd03fc0fe0f8413300a803207340bf1eb823a12087120e583d60f88a4e02f832627d80b60e481ce04e8ca102fccaa1eb823a0e5871202f813604c813a3288aa239240bf1eb823a0e583d60c38caa11b82aa02f89f2853877902fc39608e81ce02f8caa1eb83d60f88a4e12085ee63687122be8a125608c7a32c8a862c2818623a98a23c6a05932ccc7a17b98da32c4c9b0158e4632680e132ccb122be88da25486d2061a05932ac7ae8434ca30f88afa2b68ab63768775321c3ea0f29f991b5cc3616286d531ecd7e1de46d73d0a09e12a46d31b586d1316c2060374c4f73a9e921459fb52f4c2860ac42cb0b29ca92e4c91200e802e22488820738b9247b83c26e880ca24487ce1f48b662d78ca623a895247c88824348bd244680d600b8022042803a22481ce2e491ee0f08b4e47f8c2a3029b752f4c9122e4937647b4b9338992050d2c5d20d24b3b1a787021939db92b0c12208a88e638f4a57344933127ec05a47346c301386c1272ca2288a489b2e48899270cb9681a49a70879971241ca2280648bb2e68e69224d2f203248834cd80c9050c142224485b0508c59209db2622e47231748fc905ccaca05c46bf2b186bd1a5c6fa68e467f01da0ed187cdde18744ff13f865f15680d1191c2f203843cb2e59fd10ebc3ae59493b90ebc06222881f205b433379c8d9679e42ff2e5a37d078c1e2772856676f41e315c855e77a41d729683b285c40ff2b68b1e5898a4e0f540cb0bf833203f8b662d78ca207880ca385917d) (ReplayFast.packedGroup 6 0x908a1219099b9193cb4230c464328482260908a8208c886608e8b1617a988e66c883222797ca38e9815089c22608e98c5180c6025c08e325d0460338b8e3a5c145ff294886517eccea32f9df9156c33a4159ac914cc4561a144fb035a30510cc7420c3440b82483d50fdc5861659ec90a6c54a05ad622034410f1538f9e034405f296a145002c29a0fd85ae052865e017800a1e884f9002c05e0028cd665d400b0a685fa0fd840a3918ef63dc805e00286aa19084f9002c00a000805e0fd829a17e840a3918c463be8e7a81584c6043843207b816a13eccd66c444330178cd6653440b0a6805e3359a110fdc29a13e400f02a800d0a6ca820a683172a88df90a6c00a8d580010a5c532034406b10089862608c462ef8b75017c06a017996901ac05e6b482960d887a201a800a000856a8eb805e13286aa1bf829a3db42970a58362140806a17e805e64e8f6a39d829b81ea38a67b42970179ad101ac05e6b4805e01a9ada65a800a00085ae25f85020d8878a108856a033993a1ec81ee4c080a501ac00a000840231484320179ae265a9ad2140836201a85323389ae501acc521008986260856a88894b664e86ce15b863e68a8bc601a405f0028002314840227c89f60c5840a15684ca140850a15a84320a6a22212f86ce043996e6c2993e6c09ac60a5805e0fd827668b868215b80aa1118652479800d0a6c00a000831615684ca2a98aa20a6862a1b8a22110cc9862608bde2ec8b750a6c9f227d800a000855a13285020a684321a185ae27687a636c9b1a6bb87b636686565d7429b18f9a2e88886060a6455b19183170028002314840216b814a180864a15685fe0c58bf612246430d886fd180c00a0008c5210085ae18d864a88886060a685fe12244fb13e850267c45ff26189828a345fb018805e656407f25f89ee276840e685807e21c457b2398965112c97e413400b00284d612685ae05284a10c5c98626096790a5cc5e30e898626083fe2fd8b7610a86422ed9a0901acbf62dd400b10884d6034400300299e21888001014caa217f40032a88a8237e800a678800269485da68f89f227d9a4a1e6805218a9a4601a847e1189a6668686821948d4a368975d01ad95e00299e2014862a69182762a88aa61ba8002193854669485da68f9a4a1e680ce25f8442697806e27d89da62683260bc943e1bd8d4a0a5945e3a78da20a09a661199a19014da521769a3e692879a193897e1109a5e000995e27d89da69f80522648b9a515806a0c9400300299e22a88a8215e800101ac64e1769a3e00299e20fe8d2611f846264a9a666868d9e111906e34b4053692864e2a8897e2a08052697844237f405369f8aa22a08dfe00299e219382f2626998a09182ea151847e3ff9a662089d75000d95e6918002692878219385da68f800a67883fa0bc989a349846211f992a6869a6619484463c38f5a368869d000c3166579a4609d9a4a1e0805268686521a68f523d5a0aa3968ea2180a0622cc800211240530c59a466579a4a1769a3e00299e211884666269a66014a0623948f5e01a431700299e2108995e6948aa22a986ea6919a4a19389f627680d21bd86a61949a1a1188466626832669985fa0bc831651046a700299e2692878269485da68f900e3968f521a7887636882f2699847e626464f1769a3e69498d6140800a678864710880d1188caa218c85ff2a08df517ec97e27b89da413886d176c5da626800a67885fa18c995e014845e11e9a1a6929a660288bd617f9a5e20d8646397a0aa112865218a9a4517fc0a200299e218c995e014897e823882218a86461c49a4517ec5da00299e225f9a7e17e845e11e9a1a6929a662e08d9e4139a662f5989a028800a6789a5e20d8c0e40fa0aa11286521899a4517eda4a176989a657805200299e225f82f2117847a6869a660288bd62e08d9e1f99a5e823882289945db002847667844472f58445116c5723d0441b2a089da2c444132f784590d4ca82276825a0948b150c5c97e0c541bb20d89f902cc2520f9400b692840a0029a1a0ff9a520d49a3e1e684f602c8bea1048ef63bb8f5a3cd841a17681ba64a857e69d85fa116c9862608ba659d41bb6949a3e1e6897e06e864e11c869a62682ea0bc995e6628ca215280a5106da3e116992a02e9a521e68419116c1f611c9899106cbea1168472193989a1a682020ba82f217f98d5104c35268f9a5213d8e46104841a2e59a6d02cc35268f9a5213d840a02c85fb15380d102cc0b2662441b25f80720189a5e11098d502cc41a626897e02c807e10340b3106989a0d49a3e69484f6699840a69780b2128c54a03440b30029a1a02c835268f9a5213d8b8a1048ef63d680760918cb665784a2208810a0ba8069128c35268f9a5213d8b8a1048efa3e5800a68683fe261898233388ba69d9a7e2fd9679106c35210280c612543530029a1a0ff8986260841a69d8bf611a989a1288c3a2dd8ba62ed8bba6999a7e6978d9e0d444a30029a1a11b840a)) (q (ReplayFast.packedGroup 6 0x10c973e3858aed22ed82a38598251c5cada8449bc61c0cb3a61742f70198ada02982f651195ce0afa01e0e9a1120d1d7b638597b90bdc0662b682f64fa882a524a1121c583a50bdc8be03282f601980a62b488ba0e98346373870223491a677048bb02980662b683d28448b2222e832e55f8ed63af8b961a948bb584982a0af91da5cf480b0328b791f7d5fe0c397291c0cdce234832d0d1c346584432f385960d0bdc3360ce95cd019c61a01988ba52240670198dda0bd834e1d886e60cb8ba224a432f01982f61d88dda0d386e62e08ba261c42f702982f6226832e2708a262358936780432f01982f62ec89290bdc066029960a61d8b8261c8c325de87560bd83a60c397350bdd8765dea26e3b58fba3b98d6e1d58b8261c82be0cd8af24b092ba2b486aa1e0973632499ae0cb985a29b8a723728dc60bd982224b8a2e1f789d62028b3e55d8d4a3dca0b231787ea34b88b61969fba059870130cc0662ecc75e21c4ba355d87b63538a9925ad8f225a4a575cf87c66184067019861b2959559019c61a21d8065186c06622e80662e880a61868a260ce8d4a24c83a624e8ee229e873b0a3867364d80d1186c0662e880a618689c2226873a2ec461b21ca1ce1c28a523888671019cba25ec8c3261da2d65de873e24c948a0e980a605795763538d4a4b192be24f8c5631ba12a8728a526c79822035806604599363748d1e1869a4d315c0d206386f61749c2673587ae7294c335828c325de9876373832e324973530dca862aa8df530cd48a4b192be029987655f8ed63af8b960348d4a55d883e2f0cc6e0454bb324d84bd2e8c92a2e7cb8261c4b970ce9a412e0ce1661d4b432d0960d20ac82a52347171c58de12ded2a67704b4338596112cece166184b3360a82165cf4b271d987b50d9c3662c5e1a20864aef60982165ce4ab7385955d295ce2255849fb0ce90ad270ce225df49bb0f687bd24ace2e3889879235ce225cf48bb38894911b1c7361b1487738897b906bc1ae69c485721d8855227c8fa032489b388961121dce2a6214873352a1860d2485738e97fd20cc15a0d9434b35f8d4a8b440a702998423889849029c8565f6984a2b680a60e9a11220c40a721d95ee21c946e029981255082165c640a721c946e21d95ee21582be6128ada4a5929229199de82e9626550983623f833606996463238d821c59a863a28e165e88a720d29846211a1220cb80a634c976a2da9b227fa487761288766118a4a82d8e265f64877385984921cd3765f68857389984920cce16611421725281a208587ff81991c51b4c6d21ff9e8a1469c511ffc5121459ce11b4dd167a7850e7ea414305086d11fecd4237c47f3376a1221e9ca8e1ba44cf49d87a613784cd1e9c7a67a140130048026064457f7c4857e75247ef7009b420bc9ca11f9cdda1ba47b37d39caa13a9edd1e9d2761349e5d133df061339f511e8c7ce1f488ea032479b09587bd1e2c0d23e7878a1e684d21419e511e6de6613b9e3d1e2cf9e593851263043930e480d11ddcdda315476b5a1a26e514474384a8db9074c2be2418fe21ed81de074427b2b28c7d01cc0722e882791c4cade3748d3a37d403f007803e0ac98ed1abd7361d698751a1c68663e95aa1d196190e1c3861ab87125cd98765ec9842582985a32787c62bb8dce0ce8ad206b887e235471325d89062b38fe2077975258095f2574961a2ba887e0ce8dce3ec46af54686ae55646ff51d984655295f624186e36eb97511b5c6f633b46af55494aa55a834255f8dce3b595462ba99c10e1d42a522948251c944a4f693ee52689762b38aea06b887e0ce8dce679838519cd82a584984a24a84bd142d5ae1429cee1359f15142c5021349c990e4c39214286ae13586711abc50a7c38502724450b141850a1369c7d15bc56e7ab46a742d80d11a1d8fa574467f24b87da22c44b701d867e83e413f12d876a04f8399197cade26e465b30ea00500cce2e587401b00c801a064464338894f5183ce1a53d45db1f6892a59b44bf0af8a261af44ab14f992d0e7cb5a83340af0ec82ce02b839d103e02624143af1d783c61ee435700485ea10988c9040c102422423b2f4863908cc4be21684ba0d58ab5089c5160eb41773448a5605d87361d395c505dd74e56e411718387e901fd35619699fd012ca12089864208e8a12090823212a801e012817662399ba22899c68de807e000846e104811666086d6674417725f904e05d404b08e8a12190897e413804a05dd97a1388516176a37a671404b08e824208c84aa024804a079840e39d81766558362668440f103823a090823212a804a25f81e681e8e62623865e1fb8b46178a0f5197c97e413887211b9982197997912ac97e62887f1103c1e608c823a25f904e000824210384a9197c0a20379fd22088b7a1fb44ab045988e65e99c6013816e39f8e56270440f045897e1039a1601f801e012882211b841205b8e7639b8e62822998212a98b202880dd12acc3616284a9190c23a) (ReplayFast.packedGroup 6 0xdb97c21bc80e686181e615683e20a3a0c50dbd2e24b78d4a29687823c7877a36ca19a37c8d4e84a8a8e30f433f0718e263528a5a1e092de5d192e217081be4f18db235e8d767f780d217b86fa056818e72941c70718e260cf41c707186963898e3a0db46970718e2635285b238e961a1e286de1be97863c896c116cce3a5d141c707185b2389833e2b38a2238e97865f0a1ce2668a5260b87da61445cb3bc9fe916cce2638e949a73d97c1071cdda0d38f3a0718e261058e3a5e1433f38e9499071ce261858d4a38e97464b8949a1c781c61a2985284b833e3df982e16c8a520349bfa7f744b331c8be112acada3529d2a880a1fe35e84aa1bc8df61c1924a4918fa912ae20235da18e74a8eb234487821dc8d4a12c80d255d84aa7d244b3352a1868639d2a3aca1fe58a88fe2b3815a12c833a27e8eba3b08ec60778fea3a4821a0318d1a0a38696570a03a17289c65dd89525db9a5a5d946972b39b5a30995ea4ff95f912cc8ba5768ed60cd8ebe1a543672b685d635283661bc851e37d8df237484b10d9ceb23528ada29285d60d9957637d8c7237484b21f8878e48992222f847e30cea20a62094791e3cec284b81c6450913e2f844b331b9d2a1e394510d9dd2a3ac8d4a58a88fe1758ace034815a12c943a5d58292288899a0d987d603180d6422976512cc0d20569d2a3528ada2928ace12c914244f945227e8ec63f08db21fa8d7a3078c263ea946637b947a317867d12cc292071a10212c478f31c9d2a352962a23f8a4a49292465e99fea84a8e4e36a8c125e7436f22694990a2ce9a1e383362b3836e3b0a12e28890661e5a1b9039c0e68808f1e5f093c64b792e25e186f206f961a6d6828e20240e78808d7635e8f1e2969d2a0a292de4b897860399fde7fb98520cd80d243b8ed51dad37e4dc9cf64bf45fb58a88fe2b68ace2638976318895e2568d12234833a17e8af21f8947a50e8aae521876a21f8ed63e68fba370a1ae22a45fb4fd95fa17e95c1234d4523a695d922ed5da7fb9755039d3c64b792e20399619185cdda185489b58687e25f048770be82060da4833761863512cc51e20c80d10b9d3727fb932d0b6c2e60b68e4212c41c728881c50cfc2c21a2833d210c15e8609ff520aca1a696480b2798a0e64047ff4db870e4de47df17085d64d947c71a2a1926f2478b1ca9acd1c5c29259b4703753a11a7b6438f243838d153c54e1e246c73399f511abe35e043425f0a383620978d19186dec23369ec517ec2c21a2833e77b95c90dcc33a1bc83710d2c7aa3de8ebe0d2451f1be80d1102c40a82e434b62080a50d1c3460d28e2661e434b38c834701997fa38597fd085c21623b40af6389e0a1f1406702b80664dd861902bc06602b851e566889a2c0959a029834a24a89c287f8a5a8668d4a55da1ca03e82c62a1a1863178a060e9815e24e838e235834619681a223a8dae41440fb0f180f90d2c2d21d7834a24a451f01980ae566937658285fa0e9851e02946a72e8a2dd17ec0660f193762e780fb296a1ca03e9abd147d7361ab830d10cc4224c7a2f2153432f0ec9c5502bc06602b937621d97b102bc0660cb83b2029833a10c83a624f93761478dce3858e2261c92be4b19c5602b977a1c2814e35b8c921718e1242c906255da21287f451f24f815e61d92d24b3892a02b9b8a075814e0a380c61718b1619e443324c832f0cb806610c93761a9443301984324dd85f910cc0a614783a60cb806638884324dd97351a9ce225ec45fb2269609147c0660f1832e1478f1e65f451f4dd8e2238598710cbd7ba0cb83a6029961210c973d0cbc0660f19376029973e61d893624a8f1e42d977e5ae81af05986f6319849e16e851e3c98f2a3d88fc629986c5019c1ae55881ae019916645a9dc22ad421706681de47141af085806686c80660298ada06b93ea524832e0e9942615dc75a0c3438f0578ad221f9ade15d432f8448e1652341af019821602981ae0e9832e5848e1674a960d0cbc93e057838e5cf9d2a17e41af2b683d22c89bc68449baa23f86a622e870206b91be17e8fde3b987c60cb46a77bc8c8e32497290e3c1a21ff99090d1d72a1f7874e5dc42f71d3830d06bd6125cf8a5678281ad085c06608583c26e8834601982160f09ba22b6a0ba22e9baa23fa0b627a80a60bd83a6057838e17e9952034818e04f849e70645fb38597390e3c8ba20a83a6035815e2b4973e171821a3a38ebe27e995203442f702983c26e88a0a1c0887e2ba8cae0ce9baa2b482f60e38dce32391be673999d0e3c87e2ba88fe5cf8c9646f9c366738fd23f6825a3fe8fba17e8a650bdc3c205986a5085c0662b682f60e3944657397aa1c599de0e9979a08596e90e3c2f60198ada029838e4fa947e6f183a610c94250e3c2f60198ada02987160e988d220299de0e391a646a9dc10e3d62a23f8b32373874a55f8eda3b78ee63e08e9242e884249f838e770484328b80d68c18cf633589ce21048d32b687026778b420e980a6))) (q (q (ReplayFast.packedGroup 6 0x719858a71f476b27e80be1da4a377eb85a2759451775a9bf21459d39255c516735488322089561459fb61689d69251c9467b14a2f7a284e67c2476b1da9dc527eca2e27e9eca1609f1128bdefe7e3858a7ae49fb16785927ab49577a485a274e4947719851678e488373a85a26fc455715589451f1dfa27a1851673745971eb87c50fdc3f67b29eae1659d410fdc8820fd858a75b48837c485a275246af7c184e67a1460f7e985a275845a778e84e67ab409723989561838ada37e8dd237c9f5a26f86ae2f189d6169803a45788820259ca51abc8e61838ada37e8dda1ab48830088882061460f55d89567d688e627e860e3368ce67d59f522f796ce3c68a2d27ec8e6255810e7d689fa3c64a2f1199de127ecbde275ccda7d5472b1ca9ca5273c1fa75349572558561272d4f653f8e2a53a49c745f8e2a45543130c6831228449c32b889c238d8e2a55b49c35598e1e55a49bf0fe8402043495755d8df22398bde7fe89be32b895615b49bf2398bde3c6810e0e4842206347fb1008c521fe460f53e860e53f48a322881851abc10e31486ad26acbde3c6499b38594fd228c076121456f33a8cfe7e8456333a8cf67ea42d72bf82d5157c7c6034420b0829d4a1579d41082c56215b41ff0829bb607f9b55025c8a62289f4e0259f51265c14e0e58565154c04e03741f700298e507bc1f66d181ee6d543931548391080c9e223e41f707d82026fc498f0809bc1257cd4284a8dba2788bfd24acda27dc457f6c69af6264996d159c57e159856275b420b08281f6758490f08887bd239c8e67d68cbe7d748e733a8cd67ed423312b8dda08c48d716088d3195843d22ecc5222e461f350861d22ec52687748ab1519dad227e0f2413489b096884f150818d025c84e025488f253893622342670998971223c9424e3484b2399aa120cc8323238c9253c4843592981e24b983920ec92e4e8478f20e8c921e3483b61a8c965d1483353f8c96555482755387da54e480b57e96121f695e91ffd31a1f8c16255347df02997e25f482ee5fb47c72e39e250b9de260b99db51eadcc279b85167dc478f323972d1e2de9273a84e27c4477b06890c91dccc9232396fd14cc70a36185311dade2a1629dd919cc42219c47336838c291cadb9e07a9d4d1c7e312738433f056833d1c3c42212246fb2658fd646f46f32128c29029ce32029468f1a3943519cc23a64d43ef0fb8f1501fcd5e01f45d71e8888d089c1120894243090a22d172c05636f45c32b389c9022c08a646451f09080f113ee04a20943673519df10b6e04a6c9415704d8155039c45237c40a703980a60d1a1520b695be0d9968a23f8ad60298d5e6a993560a387d61729bd23a384fa677851e19c85c113ece2613e434b389949d0b6e15217595be0d98d720b680a60d283be4de87fe4be93a61bc868a2b487de1ea8f7a3afa1c2841434b56f80a60d286731bc8e265f145d70b680a63899789172ce2661545c3057836628d8ad62c488fe19c451f389986d13ec0a660c949e175893e13e42db02980e60d18e260d98a363a9897e2b68af602985c21bc851e3579aa620f82ae4d592e65f186060b6a219170c5c20d2ce2685483660299aa60a3961e6158ad2527834a5d245c338980a617285c261545cb02986f210597c5170cad20298e260d9974a854949e28d8ada35784166a993565f1828e1f5a1063b18e923f085c22c49b8223f83be4f288428c19a0606680d661ba00a60c42db4ce8dda0b685c919ccd5e68d44b317880d110dc7ce1f4889d102d5be0d1436702983650d2c72a41940a710d89aa10d8eb210d834a039840a1be8ada2929d2a02986f2147923648e957635284b1029dffe0e98e265df8a5e029440b10d8ada0d280e61e0840a02986fa0cd8e261cc977e524982a7fb868a28b8ed626f8ebe0a39a9e35286711bece2658446df31ba12917ece26586434b03985fa10d89aa3ac9d2a86383a6389977e52497ba175870e0d2443738984351a5da9a20e434b0ce86f21a283490dbc3a20db45fb3898c6210dc0e638e8d0e61d436f376834e3ce830f2bf8ade0d3897e3e3a3660248d4628f8616886933a8289a9684a9bd62dd428b23b80c9039ce260db85fa039828a10d961e4f2974a1ca830e615428b38985fa039961e0a2949d17ec5fa0db80e61e08ada86386de38997c652793ca5d286f20a48a220aa88421a581aa677986d1b7ce260db80e6863949e1f184165e245fb0db8a0a83585f91a5c0e62b387825f1949e0aa920260c45fb0db80e61e0a18e389949e0aa986e0bb983116ccaea893455b2a3a13512ac83218e43730cd833a575436f03983671e098010a9c2a610b86350a2c2920a2433f05993a10b9c51670940e7039833e0d98e268808d7635e8eb274a9ffe2b3836e44182e64df91023b59fde3af80d224683710dbc5d612a43676e887820f58d4a3ac9d2a38985f90cfc0e63899d2a3ac8c6286383661da41c738985b1039ce3a0718ace0cf8e2635287825d1961a) (ReplayFast.packedGroup 6 0x789408b0228106094855d041c2e6022c08a018809604481062b08ae9044c25a2ba4107018846a02285ee11784ca2ba8cda7a29bba75980560bf809e3be8e661ab9e21025caee022c46e018c0620228095037c1ee1ca408b037808a018856211f810e1ef812a091a1e5037c0de02280621e6806215b408b0228062025c4fe37c8bc60e489be23985623148bde34f819d022c06226f980202288e6158847e3058c1e0438c520678b6e1fe408b018810615b822a022806202580a65b6820a2ce41076008062158a2be15b40df01898ba06340ab2739f51022c486018c08a186808a0188aea09a8b3d01ddf068c99cdd018c08a037806217780d201d8aee15aa2ba009801602a84760418cda7399d6a6ef81ea195859a06c41077599ce26ee81ea195859a7e187ae78840ab2bb86d23368f1a7398b2224aa24901dc12a81083ca01d848d018c0de0228aea2bb96ce2bb85ee14884ca22e8aea02a80627ea9ce67a38bd62ada3763bf8f767dc8da21398c0d018caee17b852213288ba2ba8cda7599ce27a281124ee80623be8e7a39982266ee8242041816d090c8a609988527e542271399b2d02acaee2e486021fe8bce0899faa7399d6a7a38ab602aa2c28dd42273369d667389e8a02aa2c24ee41076c09b067599ce228d822678881ea7e783e60f89bba04182ce0c6896e2378a122fb8f19037c08a09080dd06cc6a27e240df037855611d808a06c85de0348a662bf8cda7399d6a6ef81ea19541b3037855611d808a2bf81b27399d6a0fa9bbd06cc55611d8cda06c9d6673883eb07a8b79037c08a09080dd0f2c53a82142432ba82422bb40df02280de75a82e60f2853a06343cb7c39faa2f5a06e3c58f761618ab62ba89722088c0e3638601037c0de0b9c5de06340df037853a17b41b33369bb9037c08a3368a2e7c29d662ca9e89022c47a02280de17880d2251825277140df02281b203782e60908b410b9c08a7b18cbe7b241b3022847a17782e5037c4820229b86750809e7b1847a06c86c6034852603742e7034818e25141b31209b86750809e11e9e3a0159ec616983ca3be8e662d086ae771408b11e808a15589aa0fa84826ef9f7211e808a1559ce60b980d217785e206c859678980be2b59f8a272879605796f9165c3ea1209bbe0229ce60b980d217785e211e855606c9e2602f8ad619541b30289d6a07a85962f79aa222f9e2607a81120f983e20ba837a06c86c1165dd6a7ed85a219542e711e808a0fa82e615589aa2b8826a78942e7132847a02285560fa9ce61209bbe165856a1b1872605686420b980be2b547271958ad61a8c7ae78946573e99361165c47a155851607a85963e8935d165c9aa220408b12083ea6ef80a211e9e8e0159f7216580d217785e21499f0e1959d6a1a89fa202282423219fb63ba8bda16287251a8de2602f9f8a1e585824d6894e5c046572ca9e8d165c3ea760843f0949e250fac48211e843e03485de1788cbe0fa855623480a203785962129e92034884a7dd85e217782fe3bd8f5a78a80be0f99f8e0ba98021e5865636386a1212cbde212459711e855626a8ae1037c55632f88d603783e60f882ea0de85967a49d3a7118bde6a8811207a86c222f81b306c8e8239745970ba80560bf8efa3998595037c9d676d82fe3be8e6601584e603748d733981fa7a18b7e2cc82ea0f948d326a9bc10faccbe339843e03485e2177848211e85260fa8a5e02888d60909e927dd82fe78a8eea02fa0aa27e88d27e348d70288ce611e9f067da9e860bf8eea82a8b3202f88d67e04a5f6ed82426f043eb33983ea0288a6e0228a5e2e09e8274e9e460168b2e39786ad2e0c0a201582fe3be8e661ab4b7f0158cca0bf4a5f7769d2e2979db52ded35a029930529bdf067589e86297cb2e3ba82fd0fadb7e6d59b926ed8b2e0228eea0fa9bb1275dc2607a9d2d07ec1fa73781ea75841fb08181fa6fc46af0f982ea165c0e2139c82225c443f11e843e1558cbe26a8c4d10fc4ca6d984ca10f88ba84e8ae110fc47a1208cbe2758ce613986ae09686c61e085961638a5e3ab843d275ca6e22e9bc11b1c4ca17b456f15b86c67d6420b0829de1158c5622759f59154c0a2154464319094fd2d0dec63399ebd23bc85a32b8f1a15a88ed2cfde223369e252ced70a38897012ccde1e3399e25157c5e6157443f028865610f8f0e3d6869d2c8cd7a2f78a968e0810a1234b176e49bbe13c9b452bfcafe1864aef2bb8b15293ca4e6b44b177ea8cbe7eb4aff58e8cda7c3858675a4aef3318cda7ed44e77bd9f721399e6d23bcbf223b42d70b5a07d252c94a31e4aeb8c58ce633c9fa92b8cae27e98cbe7e84ae33348ce67ed49171eb891507cdbb66d181f26d54ad77ed9ec61679f89183c60e7af4a677ea9f0a13c9ce1163c58e29942277ea9e8a0899ce12adcb7e2e29e8d28bca2e7ea458f1639d421609d49163c59a1639ead29bdb7e6ef84e66e44a677569eba1619efd1abc6ae7e84a5f7bf9e7e1399f89295dcea)) (q (ReplayFast.packedGroup 6 0x18c7b605587be0188299036c08a04199863e1849601580da19682fd036c08a04199860138456125805635383fe196810e311a05606780da187410f0a6822a0f24107113804d037c4c60a6408b013808a11a808a013814211c821d025c47287f408b0418056025884e01580960138c6a0158f4602280e214d40970229802025810601585de0508242022810605b40970228106037816d022c10e0418056022809615085ed025c20204380960894203043808a025810601383fe015907a1f28bba08d408b0438106080808a04642030438096041804e0ff8056080828a17b420304381060378119043c232041804e113810e0b98495043c0563538f46041804e0ff8bea11b8c261ed87be25c810e0c6826e30e82010c6c14e19680e10a2cc7231b907a6c787ca1d04233015804e041a1fe35383fe2fa846e1198c261ed829a3118eb625c810e08c8289025c04e11c846e0418c260468972025426f10d804e0158ba62fa81060ff820231b818d08dc3661104107041826e013846e094825a08d426f04185ea050843617880d2013846e117805609b82db1e28cc607e426f19383fe311a23260041430138bf62cd8055041c05601388920e781063d180e20c6809d041c05601388920e78142041864e12e4107015804e224839e050809e0388c7231198020fa82da0ffa12a350a232041a18687584722a3826e0ea83dd0fac3fe3118c723ad82322faa1fd050c05601388920e781420b6cbea0874143015804e224839e050853603887b63ad82da31183fe2f286390b6e3560384143015804e224839e0508b563118c6e0fa8299050c056353804e22487be1ed839e113829a31d8eb60ff8d4e84a83ba08c8b5a2fa8bfa11581160b68dba1df8dea09889da27788f6050423384a8d4208c439f0ff8c3a2fd817e0e78b7512ed8020fa829a35398a90fac3fe10d80e62ef84661188b763ea8272310889e0fa444f119a1fd0facf9230195790a2c0e6350811506cc1b245b42377878cf2788420b223883a31e41e312284862f799d5013c04e015865a87f81e1080cb7684a8d3287583d9078c0560788202013865a5b38225080c1e2015820214da3560824203080848a078d802015804e30e85de07842270898cfe33c9f5508ccfaa3479fe9089df5233d9f9d088d80e21041bb7199ce26d181ba7364203015865a01341e31938ca506cc0a6497410f1f387d20a240733118231013c072087804e17a81b1013c04e015a37a10d80723118402043853601380568de852a01c8222089860d06cc04e015a37a10d80723118402600810f353810d046db3a4e08e264f140270098119043c95e1fa407301380568d5807102accd673a407304380aa01c81b20fa83c9048c75e12e40ab04380562e9804e3118402600812214a81b23098c160f2896208d80a906cc10e0158122013852a22183c9048c0562e998aa013410f01c8485036cb6e0674073015804e311852a39c404f043a1fe01c847e043a1fe01c842201340ab10d8faa350a12a37d8db22a18201013c1b2079807211e810e02a878236380d211381e20489eb67d79b9e7299f3e0138f420288f0e3c48f5a39980da0bc9da21899f3a194869d113c0aa01c847a0c6c7be09583c906cc10e309807211e82fd044cd7606740ab043a1fe04380aa0448c260bf831a08f81b2027431b02a83c90bfc31a25c82fd10fc0a63898e3a55a426711ea1fd043c266087810e11f807107dc1f66a4421f0879f5e3319f55087ccd633d9fad048ccd67c484d673a410f10f8266600821e04387be08f812110fc26601c816e087843e0438cd62639ce9043c266043853510fc05602183f7151a0ed0fac2621ef42df7029cda2649ced078c10e29584d6078426709982dd0f8e03652542df0fd8535090c22202241ff14f85ed048c31a0b7407304881fe0a680728ec87bd087c20a14d41e37ab85727c441b3078810d048c07207f829a044821e121407307f829a048848612287b6090814e269a35a221831a01c416f06c816d0f2c2fe0c6ccd233f9f5d0bfdf520b7ccd67e9412307f829a0488111090c20a27e810e07889962698485048c12222841ff07f85ea02a41ff02a824217780d21e281fe0998cc6334918625c8c2607e41ff034878a01583f614d8d4e03481fe3349185099c76a14d42430b980a901cdebe7a19fa675880727e4422733c8cd27eb422325a81fe2a18aaa11340e734c80e507fcc76310896907ede8a73884e27c241f379f9efe1389cd507bca6270941c738b9b1506cce2238b93c905bc2de4f04113082809d043deb67b6858a7d740ab02a876a02741073509bd902ac3f6027c1c62ce406308880a9015c062015809e1198561027c09e01580626cd810d038c5661c040ab02e8396649409f01588e5025c1fe02a9b9d015c0620159b36025408b07e81f1015c062015845e1554057022843e022806206384ca14e9e8e11b846a1779faa6ef85ca0158efa3998aee2ba8ac275a84e602780e20ba83e6) (ReplayFast.packedGroup 6 0xf81e600a8b021df8d4a1ee83da875815235da3321fa90021ed41532968d4a87fa1ca18f87b635d93f9040c03e019802a2c081be0a4832e388894e054966e0b6810106fcf1e38893f5044c2923b58eda3afa12e21d403f00f8b02044816d04fc6061d7909a12a845e1ed411300f813e0198a1638881120eb836e2c0853600a8e2e00c9e0224d9855044c02a00c833638b949e5d282928b3836e869a272615403f00a813e04481be0cda19a460a1fe1c18d4a15695760198a16388803e4dc93aa31d82c624d8c3e1c286bd06fce224cb411303e813e01981be8b38336388803e044825e0b18e222858d4a87f95761568c361c1865a31d8c3e1c286be23f891e24d894260fa256606425f285943a0a4a27e5db41bf01980fa00a8e224fd829287f95fa1768c2657a414f10183fa12a413f04f819a0538066285802a2c08e2257692460cda1fe55d8d4a00f8c360399e0e06f825e03e9451097c02a57681525d59e025bd41bf23f891e25097ae895979d054cd4a00a95da8518872294870a5e7894212f413f0ce8b020b6811303480662c08e2238b811200f816e179a02e0718292615a272054403f388803e296a02e441910206f403f3888b0200f82fe4bf403f00f8e220198a1617987b61c2813e294825e0a4975212f82be0748ed63b688fe348a02684b8db217082fa28187d603185fd097d14206fe1fe55da1ca1c186dd04fc5e61ed870a38880662b1813e0a4975212fa272250981904fc5e61ed870a3888a160e7946687f94c63b48c022ab8695044c06600a961e4cb91b6040a02e57e93f624d8715040d1ba87f870655d959231b880a84a8a9500ac02a04f810100ac02a0448e2204f80a649b830d00ace2204f80a65ff81be04f8e22029894e2b18a162c1902a3a5802a0b38b025c285c6013825e20397e506fc02a388813e029927249b81be4e24113388811204f80a65e542432d78b6632987a1044c13e029811209081120cbcd4a075426f6ae804d044c13e2c0804e6ae813e00a8b02600a1fe55da2021c18c6e35e8111075c406871413f00a959a0ec82ce2c0826e079832e177813e034804e05686f606681d611d84b6705432f00a83b21ef426f0cb8b0205b802a566832e0ec90b62c0826e066432f0cb802a56683b229681d61efa1ca3528d7611d992d0cbc32e00a436f3888e2e5e2426f0b680d1066ce22066414f388937d033c5de2c9402b00a80ce2c080a62b1980209b811a55d83a2317a0ca057893a4068ebe3ee88b622c8a761f5836a8d98855033c0ce00a81032c09801033c386033802a55d8c7204088560db9b7a053410302983a235282920e2893659b87d604043a338897e5033c02a2c0980200a80a60338d4a0db88561fa8c2609b82920e2ce225f985da5f5438700a80a609b40cf00a80a603383861bd80a638897950e1cb02013402b2c080290d5caca470421f240821d069c90a069434f28699f9015c692015434b07989490c8c22a0fd431b1a183850c3c3a20c3419b38b97c5020c42e1928082152414f35287122b78a3e3a9992e0fe8be100ac32224c804e38b8e22053834a06682fe00a821b1d8a31900acac6253a23e40a8e96407a12e4068ebe1718a260c6978a5f182c210885de0ea802a23280c608683620be431b2b1894e88f9022418902a3a5901a3ee8ebe171a1fe55d8c023178d02325831a29d833a0d788b65e9431b55da1fe1968d4a30d842217783560c6867a63c983d0bfc16e441910255d8d4e31b83c9066c14e3888e2e0138a262b180d216e86f60d3894e0bfa23e066902a3a585b603583ea56f8762472806627a8a0e0a4a1ca0e243eb5f1a2865e7434f05b937e352957686187620d38dda4728c3e8ac434b3888e2e01384168b587665f186f68c696c5053ce22289814e14d936a352a18625387b60d28a7a16b82fe5bd819a47243cb4ea836684a8066872829229485da4e6438b20398550c8c9322b181c63888d4a87f957644f914250c838a4bf8c3630087061968c5e25383660198a1653190224188d02325948651e98f2057819a0c843ab10886aa0ce8d160a3867a615439f24d94790e2d43217192fd0d5c28e0a4864a35480650d2e31a590431b0669b6266142ff2b1815a25383210b9c7621ed42db1bd804d0a2ce22579426f3889461090ce2e49942375d680a654140f703d8355022c71a022423317e95dd089c906019421317188cd069c5d205881a621f82121c88e8a29a9ad5087c7da28688061be42030d2945d055d56e3899529050c5765c1410f38594b1041d7d638597d1036cd823838389025c1aa5c1408b1d2874656740631dc9049015cd6a198404f0159802013806211ba1fd015c0960228056018a37a013846e17a85de0348c6a06382d9025c04e1178063013808a02580da118806260040db0259802041804e02280ba04399260368b26661410f0259802022890e041c096600808a0138056036829a81580ba85588c9036c056013846631a821d025c04e02580d9)))) (q (q (q (ReplayFast.packedGroup 6 0x75954631c8c6e52a80664f69172546870a33ea12a3b5a1ca8098a5254c93fe0a39935043c14e037917245b810e070c25e053c0060f490b5037c0061798b020538e2e80b90b61ed83ba1c280de00f8d5e05e81d60dc81c600ca20e28984be0af8a3a3b58eda23f828e0ab82a23afa12e8ea82fa05280c609c8102070891e6c340df00185e61ed870a42d83ba80b8b0205380de05e806600983aa0af8e2254883ae3c240df00190b60eea02e38b814e037417b35781d62b795768d98a3e31c87ca2f8414f05395be00f414f388917e45e8e2e55b810f35295761858bc1037d3de52b951e53e954a0b19031033e0263af836a22585c1020c3368b9975100dc5f218286ca05e99bd001c5de00d800665483b255d8c7235281d61ed82e60e588920d98081015c34a0824037001803674a8eb210d40370018d4a07580ee05483da654402710b94b1007c036113400700780260338006009825e00a987e14d8c9201597be3738472138873e35b99520ec83860378e123f98225037d87e1388d6e5ef873e3738c9238490aa3af8495009c00605b825e00c853665483da854803e12d987d001c006007cada4dd8056177a31a108995204383c20078c6e03b877e20f8025001c25e0378386001803200a805603384222ea82c21a4829e2b78d5e12a40df00180320ec9951001c0062b693760de805603b85de8c684221df810e20f801e31b80277fa84561228486306802686a80dd04fdf3e3689f55043c05637e8dd640b4007015837a6548e2e20b816e14d81a26b28ed63b7a0263a485de0f6a1520198a1e0978ace05380ee015816e01387b61df883e0438b6a7fa8006115870d001c2d22b38bea2f98682086800637d8d2218b899e0d89a0e62e834a08340070018aa204f421b2f98bea0018a8204fc31262e410f1eda152019825e2b3805637c8d22356899e0a3810e1c386660a98431043c2d21cc8b563618bea624902d03fcada6eaa0ba2594057086810e56f8066015809a04f93762b6a1262118d2231780fe52b93f257d815e24f8a22061c29287b9cf103fc09a56f8056043813e2b6884631ba12634f8d224dd80ee019818654294fa10885de34887b61c286fe24f80fe03184f9061c9b212e413f097853600c84b6105410f56f8066015839e05b937686ca1264be932a34885de074405704f95be0268066061a1b28498d2208e805604382263fc8e028088e16570405726c82be0faa0161a4899a25e874e3b685de015423b0e783060b386e2089418765495be38b806604f82ea026825e0f68baa08e87621a49bca348832504fd95204f83c2566838504fc4e602682f64dd8186268813e38584690bdc09a09782f600c44e705b93760cb44e30db978112ed49e50b94764fc85764be4307385932d015ca32401a12e3d38da60c18056300a2a912dce2212d42f738b8e160bd44b7385857661344373528ada10884a90bdd78661482f65d142cf0b3843512ae14a64b42273488d5e08944975ef833a64d828e19e984d11cd31600a93c111ad47a0bd9431113d31a00f93c503fc0fe25e429f019a1ea020423b0b989b9020c422177864a0a1a32208e9a8e020994a4c7407b192863a08e866e19a866601e829d110cc166ca44071f387ca21842cf10193221d482cd10dd3724cb874e4da4287192828618e442f38894a9105d8564f2978a0bd9749101c7560b343ff31b9fea84a9bd500cc03281443f7066882e5ef43eb385950d061e09a4f740373889311007c036007818664743e30f294e21d1950d0f2c3ca1cd875254843cb539873e53f43af388893655343ab4f68e224f8439f4c6838b38593150e1c1c60f8432f38592fd0c9e1226448df10bfc81620689650b3d3521d693250b1c936552425f097956e3889565097ce2e385956904fce164fd40ef03b8891040c89208f8241026c75e8659182838809a1ed8aa62ac852a01c403f00a8102097803200f80662858ac62c0894e531901640681de809813e0db897a14d425f040819a040803e01982c62c085366b281de405825d0b1c02a0408031097c94e53140333888031054e1d67f68df1044e1d61fa870684a4103019803e040825e0a3880e0448a5a05483362858616352a1fe8668f1e075a18643382ce1c2894e40d89fe05682c6034920e7f742cf1a9a199097c2fe044c03e0548066097880e2c0802a00f81e60f681020198d4a87f95761ef81be30d855a1c1865a1ee8a9a1c287e66cc81122f4946a63698f1054c02a00f82ce01981520bfca5a352a1fe192a18611f83250b3c03e079806600a8b020f681be054c28e2038e2257e41130cd8a160af8112883410300a8102352a1fe3c7a202054877e35d8ece1ed41030198a16040833600f82ce3b882fd044c11212f42ff2c0802a00f81e60f68066352a1fe55d81be1ee8c36196870a1df9b328738f3e2788bd263688fa25384be51a42cf00a828e09781533c7877e054425f0a3803e079802a2c083da06fcd4a87f864a11e87bd040c102) (ReplayFast.packedGroup 6 0x13484ee6ab43ab6a484da6c243975f480a654d40c36d584ee6d4404703080450bac29202042d30ba82d2207437b23d88f2278a2ad089cbde089437718c847e1fb43734e0802a4c3436f24d893e4e042af0ab9ac254943670bd80050a8cc2634d843a1fa40d30a880d1060c4ca060435b1328775008c022034426f132826d054c152034400700180d10d2c4ca23b40731328071048c4ca048432b132a1090c9c4ca0dd430b13283090c4c4ca3644307132a349004c4ca0044303132864d09fc4ca09f42fb1328e71065c4ca06542f7132a0750bac4ca21642e713285cd0b8c4ca12b42df13284510b6c4ca2d442d713285690b4c4ca8ae42cb132a0f50b1c4ca3c042c331b80d10afc54603442b714f80d10abc4ca1bb419313281910a9cc7203442a33748de600841cf0838db1062e3463559355040c62a1898101008cc7200841830628182073812a1b9429f00180d224687e21134287138836e2ea42730989c9e1349c75098c50213a9ed1095c25608ec23a14084d26cf4257098850213a8255098c7ee1349c7a0bc9bfd095ded60bc9d95090dcb213a9ee508edb4213a9b8d043c00603e80d1040c50a04098ae0b784d676689927c04103040810e0b2422731481ad008c0220ff41530088151044c022044421b00882d5083c02284a41170088115082c02277041ef0088be1078c0220d941d70088791073c02239041c70088c21070c0223ea41bf008a03106bc0222dd40470088045067c5ea063c3d21ef416b0f1940d042c0060349e1a03ec25e0b683f503bc00603484ea1439e4e6808071031c0c61f140e77e7851a74240c703185121469c4d037c5121469c41022c08a69e95e5032de561439c95031de9a1439d0d010d3ae010891e24993a1010d3ae4e7894e60e402710083fa6478169007c50e793401b008801e0018d4a87f957607580e62e9836600f8066009992e11f8116309847a3119a1601080c6006837631240c70378e220eb828e209966d010c02287f801e3528006039802664b95762e981d60d9803e2c0847e309806686180fa34680560a3966e3888825009d57687f8ba60018d4a861855a0348c763118c3e009804229680fa06396221eb84820ca40430088d4a009864a55da1fe2e9800631d8c461fc86121568c3e07583660349a8e58887ae01e40270088d4a55da1fe2e9800631d8c461fc855a30f804237681d60d9806600f8c5e861847e22786263468026388954d009c47e1c28abe28589362c1901640681de3ee802611e8a7687d80dd009cb020eaa20e009404300187625b7403b0088df23538ada2928be1008c912445802100bcada6774023008802e38592a100bc03a4a740232d38b5e00e8b722db8b66067802207380a645840230328ada67780222d980422d3802e00180d26f1937631d8c6604282b22ac884603b83c26f38b920908d0644788fe44281ae448403b244803a032895a58a403b07081be00e91de449403b07080c600e81c6073c35a45541c70a387ca029829226d9259031d0c202990e100ec1c206f80ca2be802226087ce00b803a031810a2948c2610188fe2548a020b88a262c1901e84b82fa0ad82c22848d7e45380a6482403b0708b662db8b722d78b4e00e80a641c819e07081be03287ca008804242588120ac924e2309b5d00ec1c206f80ca1f28022010803a00b915607183e60f590962928812475914a456914e035868a0b0830245741c706f80ca1f28022010803a00b81c642588120ac914a4578ae645641c7070915638e8a01070c0ee76c891106fc5be03b83b60ec8a0200a89c5066c7ca8d1836505ed7de0299545007c01e2c0817a00f8f1e097417b854801d053c00606340f7115992103ac0ea6f9851a74f40eb144850e6fd40df2c0804e00180d2197803e019814e0ea401f02680060348b0201380de03a9b7a8b588728738d4a55da1fe019870a2788a5230d84ae1968abe00983aa0af801e03da08e11f8466648862611e87be053825623a980e88f89fe40583423f394e654498e2545414f14281021fb810f1349bfe2649c85040c50213a9d962649edd03dc00603482861929a8e0a687ae2989c15007cb0255da1fe1968d4a30d800603483da00787be06f90028c8a31e6dc86260738a6225a894e70a40eb0378b0209740df02680060348b0200f82da6de819901eca6270581ed00dc3e20f29501001c00617980361eda02e352817a108867201e80f500dc10e05380de00d800680b949617987b61c290b60ee96165d48ed6809822637c984e2b48c6e4b5974202b9866108878664d82860a38082052854a1b3a03e1318eb600584860788262175403700185e61ed870a42d83ba80b810e05380de070a2ce00c8386040882e0cd975203a8ed60d18f66357a0f207587863708035070c00617987b61c290b60eea02e043814e00c8386070840a03ac1d23669d8d00dc42203a8035070c00617990b61ed83ba1df410f05380de00185e604381c2352957624c817a80b87b6)) (q (ReplayFast.packedGroup 6 0x42812611f84663099c7272e9b427188cd21628f420289cae3c48e86082897225881e608f88be6fb811e06d405b00783fa03f80060c081c20bd804201e801203287ae2278122013810a11999ca208847e08e840a0499c7272e87b2718858a3d0805a3c1850a4028d9a2e68bae34a9c02342862609c405b049847e102863202a862a016412300187ae102a0ea18c862a048847e11999ca20880aa01681273358126725405b1ec9c027279b42718805a0a080a24f5412733584d273a40ab11f86320dd825602a4123001810b04b8121032c01e0fe80fe001830207082f6010807a00480ca0f483c20f3a0ea2278d221ed872e117847a019862a04286da19d812605f8cc673e417f16482ce424803650c89b256c41270cb9cea74086b20ca40cb00180fe00782f60108012032812e049845e042817e7409c6e160853505fccc673e859214d412f04b84d27388cce73a412f7258cce7234127001801203280fe0bd812372c8cc672e40cb007847a1ed401f03f804201e80120018c5e04987ae0bd80ca04b8e0e17a8302331801e11b817e672812214d85921679c5d048c3c200b9672048417f0498006010801203f82f60328cc60078cd246182da17a8c26082897104bc1f272084de712412700480420a640ff2e98bbe0108012001801e331817e032404303f81261ed807a04b8c36311818e03f81260ee83c200480060be84221fa81928de83023c6804225a907d064d56e00a987d063c07a03f83ba31180120018192892a3568508ba62ed818d064c1262e840ff03f80062b682de04bcc460fd8005048d86e55b93ca615838e5874113001803e0cf40ff01e81220f68c46100801200183028d5a1422e98bb603f81923c6812e044a24904bc00604ba34103fcc46001a1422ed8ba68d58302004a37a03f8d4e063a24a3c6896a0109d123319d09063c3e2108850e0cc8d9a3689ea1048cc46048818d064c22e001418f8508005048cc462ed8bbe2d285ea1ed812218e86ce64b412f3318415049c0061d882e101ec00601e8c468508bb68d580061ee863a1b382e1032c0ca1e2410b7258cc6723407b1ef800601e8bbe0bd801211e85ea26b9c36331903901ec0060048079032c0ca13a84de716401b00084ea63140130018012760824609287bd004c0060048bbe0c082f60018306070801a76085ea0638086064812604b83125b6816a052a2ca1ef827e0ee88f2070a0f2019870a042803e097410b070a0f20428d2218a81be0c6410b37d8aba09783860ba8031006c00676085ea0638086064812e0c496da05a8306078801a87f8d4a1ef804e22780660c98c2609f88f21e382227f384322649fc1004c006760819e0048d4e01382f63d185ea10140130019d82004819e10e8252042443b0019d82004819e855810d004c00610e8012232443b00185ea760440700187be09f84ce3348cfe101443376984d2767440749e84de79a418337681810fade9673f850e7e243e77dc84f2730432b42490826be945107ed9b26558992676404323f8042800805506ac0727ea404727d89ee2628045037dd0e13a9f2901cc072723851a7cb407313b84ea745402f06b8072001802e036c0de1ea402f06a85ae363800631783024dd819e0ca8c0267282fa291802e311a0b6036401f07e801e13a84390cac32a01c80060f99e4271e850e7bd43e700180720ca83e6331817e0cb43e707e84ea731432f7dd84ea733432b0018ada06a99420b7e1220b841ab00181aa06bc0060679d8101cc00601c81ae0639d8106bc07200181ab00984fe0a683020b78c4606b8ba610140ef7489fb61439ea501cc19e16b8d8e001843231783024dd80ee0f0807230099ca0ca82fa291967231180db58988fe0769d820368e160f981aa0cb931906ac77a58181aa56c43e76fa9be61379bf10cbce160cb932e4ec93aa02b9369036cd8e036839f3858919036c832340905e0e7816254f954e03694a501cc00610c9d820f9994201c43e700183e636881f90f9c0060f983e910ec4de71443e7001850e13a905901cc00610c9d822b68af60f8842237d8aa200180720f940ff310843903bc00610c9d822b68302363a0ba6e080fe05f99ca27880ee23e888a10ecc360fdcbb685040ef2b680062bda37a36881fa03b9c5213783f505fc17e0bd44370f2800510cc00610c83cb2b683c910cc00610bdd8215544231089d1e3669cc5108cd96200441773a9c5a13d9cb9102dc7a72884d273044072ed822d04fc13e101850213a82423689ed504fc13e1c784d68c39f090d0d30a1028fa20d095a1102d2ee3e885f653b44071019ca21349c79101c3f636884d272c43ff76098e629392ed037c0de732850e79d43f73689c8d0facda271484de72343e700180ee14384ea3689e410f8d3be7db8d967de43d72469ce5007c01e72340eb03a85150f2c35a37e42bb4ff82ba19f419b066a365089c402089412304880050c8c0860c843c7062807d0edc1c237e43b32a287a50ebc0020eac3aa) (ReplayFast.packedGroup 6 0x565975227a9ffa14c9761022ce1636382aa38c810602397fe348827a3fb8fae0d389d23f08fe2077892e0d587da54b8ad26008ada05780d659888ae5188c5e29da15a21195e65e5808a0e0408f36383c6600407b3638e320418e1654b82aa2b498022b697f201e834635c968a259a0d20ef946257980ae5c2407b201887e28a892e1f6821e32f8d61016ce1636382aa319805a34898022b68e3254b816601e938a24f808e85695e606997f26778106598a1520d1408f3858d8e0aa8e32016807a4e2893e54b81663198d225188a3235781865ff407b3858e3254b81663198d2236398022b6a092041892e598806f3578345016cd8e6008ada83a8df23758dda01684c285087062ef9e62760889a0948b1d01ac0d64e2405b3858e32363980283a8dda5e58dd637ca1420aa870654b86f60599ce1014d38624997ed012dd6675080c256d9d5d011c3ea011851a1449c49011c95679f4043006938900dc03601084f21469ef5010dc7a13b83e500ddefa73284ea7dc402f20d90424118f8a399963e0588551009c6f2123401f0bf8bfd006c01604680160068e264378209006c0163898e164e14017004800e001957637c8d2235783a60e2816e2b6884638592fa1b59379003d37605b800b0049575000c97e00080662a0831600282b600383521b1400f11d83fa2a489ee27c89f6276845e10981fe012a356007400b60089f2276a1c9000c492003800a0048001002c2b62ef800a2a789ee09683220bda0fd000c002003849211782b62a989f227d805218a868210680167609e121db817666a401711d86226da80b1003c00212484761889b6a0ad8aa22a0800e005801a37d8a822768b1201383de0ab8d4a00a89c1006c01600384920ad826a1b1400f2a0800212482b62768b1a013967e006400311d86226da80020038016631995662399a266683620bc879e4f440170048491003c002124847618882b625f800a82383fa2a98aa2021845e065804604a86ea18a81f9000c4920ad8bbe0bd84920ad802600580860c2862212482b625f800a8238aa62a880021ba862a15f84ea63d800e62f402712484760ad83fa2a98aa227b89f211e845e2ff806a1b980be0078252760401f2a98a9e0518045003c992645400b1128646002862618c89ee276800e400802d003c00e007800200286322a88a828d58dfd003c00a02383fa27b89da00380360eb852e04a802608a824e011846621b403727b89da11e886e218824e760400f27b89da003847a00bc47621b400f002862618c83fa261800e6bd9b1a6a49ac61f08b9a342802e11f841207184666299b1230b9a2e0fb845900bc9ee276886e22a8861003c00a27b89da003886e2188c5a093852e707400f00286260fe8aa62a889ee27c89f6276847e429841211988668d5832200086ea1349a826ad9a2288e99321ae85a25b2400b2a98aa227b89f227d89da014862a002800e21ba02a191802e00d96da11e80021ba83ae6a29a821198c2600488da1ae8682513868e50f403700b86460028036637801e14680028d59aad00dc00e27689ee11e886d00bc64627d800e80a89da27b88660029a920ff826a668400f191805218a800a00384766a09a922f183fa2a989ee27c89f611f8462688868288e82f66ad8bfe01a81be00086ba16296c9003c00a19184766a49aae0eb851a5b698dd002c05218a85ae00b800a000803600383aa191400f0fe8d260fc82be134847e118996e6bd9b026b1993e68b806e1f08276047800e1114037002800216b801e191400b00b800a0148bc627b89f25b68036641806a0a5847e11882f62ff403726189ee27680362188226330990d00dc85e33898fd00bc00a16b802e5b681f68d59906141864500bc9f680a89da27b886621b800a16b83fa00b98e629386460eb8012104832203882e6508402f00084d2191402727b89da219847e218401f00798e613498dd007c4ea1359a91004c00601e804200780121eb805a00983d20f083ce0b6830200b8bbe0bd81c2117847a227a0ea1cb8d22019862a1b6867600d80a27c88cc67c640a34c284ea127834100bc00600b80c9009c0a2007800601682da00180260978e22066829d028c5ea004405b004801e001805a01386f617a800604495be4c2405b0078006059815a01e83d243980ca001807a0f4839e00740270cf95460589311004c0aa0048042007802687f805a001804e14084ea0908cc67bb405b007804201e801200183d20284027004804200780060a68bbe0c080aa01e829a119800611f8026070889e83c806603f8102016804e0f480cb082a249016c29a001850213a80ca09c9eee7aa8bda0164103040829903fc0060a6846611f8d8e81780fe0df804e14084ea0329eee7aa8d9a2f6850a016862a09840ff0018e1624687fd032c50213a9ed502ac012010829a2ef8365028c13e892405b001823a1e086521298f0e3d6869a1a782563668632142401f007805a0998006016801e03f82f60fe804201e8012))) (q (q (ReplayFast.packedGroup 6 0xbc00600d834a0de802d00dc0423398cf206a402f5a2904e21a80064e483ca0104017001805e1ed842a109847a11d845e00582e20f24017053800600b8012005802a01c96ce33c8041005c006005802a3398cda5b380e500bc14e017800600480367c7802a32b98d21fd802e005858e2c58c66012935e07a81b900bc0723368da200b84ea1ac9c6a6fd9b4e741859a20d96e100ac00600a801606a8cc674884ea7cd400f004805e01a81d60188dda8b195760978df2348805e56f95761ed870a00f83921268066001803214d82860cda2420748ede0e18f2e05a800e16a96d6614406b018805e376a2c611e847617a95be87f801237c8ff60198d2218c87ae0c78032097816e26c8385018c62a0048df1017c00a043404f00180fa00180122118df28b783b218a89161534017001804e067805e005931a76083d5017c04e067800676080061749f5a739805e01884766ef4063001815a01385d27d6819e08181ea7899fa275a83c21eb851e7e29fb638387fd017c55610d804d016cada0ed40533318cda03b404301d80de14684ee722402b3368cbe00a402f6e69c927cb9f267ac80232e1802100add1a13c9f31008c8362f5802e303401b10f8022388801a54b4023549801b0068d4a00e802a06c801a017815201780a600e802a06c801a01a82c20a9820e00890765f3402300e80a600a801a008823206c805e01697f6018806a013835e31780520578372052945a0a4804260181720bb93fe29c97ea3f884b20728f62428806e5e3a16e5c08236324875247d406f0b081b202998066bf811618e84a237499b617c849a08d873e1b2406b55d8019016ca3e8d98ade3e3805a02487f637c80d237d406300a803a01781b2006806229495760b082a60734063029802a00e945a0a4805200697ce43a82b9017c03a029802a06c802208c801a09b978e0c397f601481663198ad2010805e3b28fc619f88b65f38a760a880a60da9459017c03a00a80a600680523198042601906a1fa8c025c085ba3248d01010c02200e802a08c80a6014892e0db890a5f397ea30da11500ac022029802a0a24023029801a01080222158e2228f8d468d98ade49ba34607b4023010803a029801a5fd8ade29080a600e801a01097f606c945a0088c82006405b8d1a365008c05200895be66540232b48f8e0a38d4628f80820598df21c48021010c01a35280a6010803a016945a06c805200681520178236029980687fa186018828e24881662b383365a04063346847e192405b014804200e80a600689362858e225188d4a0179402780809d010c042014c03a02983a205e40430a483362bc803a029801a0108ed689c8ebe80980ce60181b20da93fe2418dce05997ce348978e2948df21858021010c2920cd8af2029801a5d4870a0108ebe80980ce474836a4ff890637086b63828166348979649b97d637d8df2294a1661078021010d7522888ace00e80a64069d7a601875a5c0403b0068d4a01083fa00e40430068ada292a1ce352a12612a401b016980201880a66028ada01e82020068c5e37c8dfa3488dda5e48052010806e01a97ed01bc0a6282895a578968a55f83461038ed5014c05a01e820201880a66008ada0068c5e37e8dda5e4833a37c8d225f89cf201b401b0168062029980a014807e006815e5f8407f016807a080980201880a62b6a092041806a5fb8a0a25695e25a28b120d189e20a497e224b93fe05c8fe221e821501ac8be016807a080806202998022b6a0925f887de0d18d720ef95e202b9705014c05a01e820260080620298ada60280520d18d725a2808e01a804282483be25697e204195e25fb8ad2322833689d406b018805a029806a01f97ed01ac07a018980201680a6602820201483465a288fe022806a5f8408f870980101fc07a018980201680a6602820201483460628ada677807d01acad2029887e22d8fb63f3809686d40532b680a60a48a220238396677a0925fb80525f8801a21f94a201a8d220cea0ea3769791023c29202982ba5f8408b01880a6016980a324970501ec05a01880a6602980286395e22b6a0d200681425f84063055805b3858e3254b8e16363980238c805a30297d60aa8ada67797f221fa0924e28d963688cf23318cda0e38ad205795e622da18e3ed8fbe5188fce84b8fea23189062748346870a2e1016ce1638c8d8e6008ada016a09254b82aa677938a5fc970a018821101ac29225d8ad219e9cf23ae8d2216c8dc283a405b3858d8e0aa8e3254b98022b6810624b807a02397fe65187da01aa0ea3769796022805a010a0d20ef895a51895e67f18d9a478405b3858e32363980254b82aa041808e5ff806a83a8dda5e5833a016873a20a408b2c7a16225694623cc938901ace32385808e5ff807a36382aa041892e6008ada34883560228b1e858895a01a9461022ce32385808e5ff8d8e04182aa348827a80990863f881de1f69802651807a24b952e2b6808a010a0d20ef895a51895e62c49fbe) (ReplayFast.packedGroup 4 0x8039001c01a000c012000800e00096da00280120134003004800617a8001004c19e00040071ed801e004854e04a805e1b380060b18635000c002001801210b802a008805e00480020019d8203680161d8959a011809a14d82860e187521a48191005c002001801200a9d82008801600b80e9005c01200a802201788462a180020018a8229f82ca0b58136005813a02e80b66598b462d58b620268d8a009402f05b8032068853500ac0120018ada37e835a004800206b8555008c0020018012760855600884423c680521b48c26015897203140232949b1e01580c5007c01213f4003053800e008842a00087ae117847a0fe8ada6e09baa82e89e627a80120168df22ac8846007862a15e80f60e6877d008c01200380060f28391005c1366aa4003000800e02180160fe8182001400300583fa001842606087b611e87ba0f0800600b81da004800200d81360b440031ee83ce0f0802e04c8426001842a07687b611e847663487f61cb82b2004845e00080160758af60fe8b0e03c88e200a82ca04d8b562d8821a3628d8e2bb802200f8cbe1469d1900fdbde7459f7e4bd9da9008ccda3319be27f29d220089ecd00bc0121ed847611e87ba005802e2c28845)) (ReplayFast.packedGroup 0 0x6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3021:=zl 58 0 [59,56,62,50,26] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3527:=zb 21 0 (by decide)
  have Z3533:=zb 21 4 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3645:=zb 34 2 (by decide)
  have Z3647:=zb 34 3 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3665:=zb 36 2 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  intro h16 h56 h64 h78 h84 h87 h90 h92 h94 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27293 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 44 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,31] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1784,(zp true [31,47,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨Z2628,(zp false [5,9,23] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u84 Z186 84),(R (zp true [7,62] [16] 1 0 (by decide)) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1109,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z2050,(zp false [5,51] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R u56 Z2863 56),(zp false [5,30,54] [] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z365,(R (R (zp true [22,62] [16] 1 0 (by decide)) u87 87) u127 127),Z365,Z365⟩,⟨(R Z1278 u26 26),(zp true [14,38,47] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z589,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z589,Z589⟩,⟨(R (R Z1541 u26 26) u62 62),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨Z2435,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨Z3498,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 51 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z958 u20 20),(zp true [11,28,35] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1862,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1862,Z1862⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1137,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),Z1137,Z1137⟩,⟨(R u56 Z2066 56),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u126 Z2983 126),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z389,(zp true [28,59] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R (zp true [21,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨bk107.2.1.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3318,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,21,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1586,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1586,Z1586⟩,⟨bk113.1.1.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3555,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 59 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z1034 84),(zp true [11,38,47] [] 0 0 (by decide)),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨bk45.1.2.1.1.1,(R (zp false [29] [40,46] 0 1 (by decide)) u94 94),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u56 Z2790 56),(zp false [5,20,30] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R Z294 u78 78),(zp true [14,21] [16] 1 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1159,(zp true [14,21,35] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R Z1410 u92 92),(zp true [21,31,47] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.2.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3382,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,31,47] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(zp true [26,47,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3620,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z139,Z139⟩,⟨Z1093,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨Z2006,(zp false [5,9] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2844 56),(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z330,(zp true [21,31] [16] 1 0 (by decide)),Z330,Z330⟩,⟨(R u56 Z1210 56),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3105,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),Z3105,Z3105⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [41,47] [32] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1473,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1473,Z1473⟩,⟨bk45.2.2.1.1.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3454,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3454,Z3454⟩⟩,⟨⟨Z813,(zp true [7,47,59] [] 0 0 (by decide)),Z813,Z813⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3675,(zp false [33,39,54] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z905 u20 20) u26 26),(zp true [11,21,41] [] 0 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2662,(zp false [5,9,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,21] [16] 1 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1113,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),Z1113,Z1113⟩,⟨Z2054,(zp false [5,54] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨bk49.2.2.2.2.2.2,(zp false [5,39,54] [] 0 0 (by decide)),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zp true [26,38] [32] 0 1 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1286 90),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2241 107),(zp false [17,54] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3237,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3237,Z3237⟩⟩,⟨⟨Z596,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1574,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1574,Z1574⟩,⟨(R Z2482 u128 128),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3505,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 53 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z970 84),(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1876,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u102 102) u127 127),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z256,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z256,Z256⟩,⟨(R Z1145 u94 94),(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2080,(zp false [6,54] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R u90 Z2988 90),(zp false [6,24,30] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z393,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z393,Z393⟩,⟨Z1362,(zp true [21,26,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3326,(zp false [17,20,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1590,(zp true [26,28,59] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3581,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 5 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R u84 Z1040 84) u92 92),(R (zp true [11,41,62] [] 0 0 (by decide)) u127 127),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1939 u102 102),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2796 56),(zp false [5,20,53] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,31] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1163,(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),Z1163,Z1163⟩,⟨Z2175,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2175,Z2175⟩,⟨Z3056,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z3056,Z3056⟩⟩,⟨⟨Z472,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z472,Z472⟩,⟨Z1423,(zp true [21,35,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3395,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩,⟨⟨Z752,(zp true [7,35,38] [] 0 0 (by decide)),Z752,Z752⟩,⟨Z1630,(zp true [28,31,59] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3637,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z156,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z156,Z156⟩,⟨Z1097,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨Z2021,(zp false [5,18] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z348,(zp true [21,41] [32] 0 1 (by decide)),Z348,Z348⟩,⟨(R u56 Z1217 56),(zp true [14,28,47] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1506,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1506,Z1506⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3460,(zp false [20,23,24] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z823,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z823,Z823⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 3 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u90 (R u84 Z920 84) 90),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1837,(zp true [35,41,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨(R u84 Z2670 84),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1122,(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u127 127),Z1122,Z1122⟩,⟨Z2058,(zp false [6,17] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨Z2946,(zp false [5,53,54] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z381,(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),Z381,Z381⟩,⟨Z1306,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨bk43.2.1.2.1.1,(zp false [18,23] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 (R u56 Z3272 56) 64),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R Z614 u92 92),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1578,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1578,Z1578⟩,⟨(R Z2486 u128 128),(zp false [30,54] [46] 0 1 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3521,(zp false [20,30,54] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u84 Z1018 84),(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1884,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z1884,Z1884⟩,⟨(R u56 Z2746 56),(zp false [5,18,23] [] 0 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z263,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z263,Z263⟩,⟨Z1151,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u78 78) u127 127),Z1151,Z1151⟩,⟨(R (R Z2096 u102 102) u120 120),(zp false [9,23] [40] 1 0 (by decide)),(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨Z2999,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨Z397,(zp true [31,47] [32] 0 1 (by decide)),Z397,Z397⟩,⟨Z1385,(zp true [21,28,31] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk45.1.2.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3353,(zp false [17,23,51] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z688,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z688,Z688⟩,⟨Z1601,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1601,Z1601⟩,⟨bk113.1.2.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3589,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1063,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1959,(zp false [3,23] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨(R (R Z2834 u120 120) u127 127),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z308,(zp true [14,38] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1167,(R (R (zp true [14,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z1167,Z1167⟩,⟨Z2179,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z2179,Z2179⟩,⟨(R u64 Z3070 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u90 Z495 90),(R (R (zp true [37,62] [32] 0 1 (by decide)) u102 102) u127 127),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1438 u20 20),(R (R (zp true [21,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk109.1.2.2.1.1,(zp false [23,33] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3413,(zp false [17,51,57] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z774,(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),Z774,Z774⟩,⟨(R u64 Z1640 64),(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3652,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zp true [7,31] [32] 0 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1101,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1101,Z1101⟩,⟨Z2029,(zp false [5,23] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2853 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [21,62] [32] 0 1 (by decide)) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u84 Z1239 84),(zp true [14,31,59] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1515 u94 94),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2382,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2382,Z2382⟩,⟨Z3465,(zp false [20,23,39] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R Z827 u78 78),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1754,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1754,Z1754⟩,⟨bk113.2.1.2.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 41 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 48 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z936,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z936,Z936⟩,⟨Z1850,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1850,Z1850⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1128,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1128,Z1128⟩,⟨Z2062,(zp false [6,23] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u126 Z2973 126),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z385,(zp true [28,38] [32] 0 1 (by decide)),Z385,Z385⟩,⟨(R u90 Z1353 90),(R (R (zp true [21,22,37] [] 0 0 (by decide)) u87 87) u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.2.2.1.1.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u64 (R u56 Z3282 56) 64),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨Z618,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z618,Z618⟩,⟨Z1582,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),Z1582,Z1582⟩,⟨bk49.1.1.2.1.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3545,(zp false [20,51,54] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 57 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1025 84),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1888,(zp true [41,47,59] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u126 Z2778 126),(zp false [5,20,23] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z272,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z272,Z272⟩,⟨Z1155,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1155,Z1155⟩,⟨(R (R Z2101 u102 102) u120 120),(zp false [9,53] [46] 0 1 (by decide)),(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,⟨Z3021,(zp false [6,30,54] [] 0 0 (by decide)),Z3021,Z3021⟩⟩,⟨⟨Z402,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z402,Z402⟩,⟨Z1404,(zp true [21,31,35] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3373,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1621 u127 127),(zp true [26,38,41] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3602,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 62 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1076,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u78 78) u127 127),Z1076,Z1076⟩,⟨Z1966,(zp false [3,54] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(zp false [5,23,51] [] 0 0 (by decide)),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z322,(zp true [14,59] [32] 0 1 (by decide)),Z322,Z322⟩,⟨Z1203,(R (R (zp true [14,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1203,Z1203⟩,⟨Z2204,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z2204,Z2204⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [38,59] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1468,(zp true [21,41,47] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.2.1.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3434,(zp false [18,20,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩,⟨⟨Z809,(R (zp true [7,38,62] [] 0 0 (by decide)) u127 127),Z809,Z809⟩,⟨(R (R Z1672 u92 92) u94 94),(zp true [28,41,47] [] 0 0 (by decide)),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3665,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z178,(zp true [7,41] [16] 1 0 (by decide)),Z178,Z178⟩,⟨Z1105,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1105,Z1105⟩,⟨Z2046,(zp false [5,30] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u64 (R u56 Z2857 56) 64),(zp false [5,30,33] [] 0 0 (by decide)),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z357,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z357,Z357⟩,⟨Z1254,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z579,(zp true [7,11,21] [] 0 0 (by decide)),Z579,Z579⟩,⟨Z1522,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1522,Z1522⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3491,(zp false [20,23,57] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,14,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R Z1779 u102 102),(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 44 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,35] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2640 56),(zp false [5,9,24] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨(R u84 Z187 84),(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1110,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨Z2051,(zp false [5,53] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2893,(zp false [5,33,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z366,(R (R (zp true [22,62] [32] 0 1 (by decide)) u87 87) u127 127),Z366,Z366⟩,⟨(R u90 Z1281 90),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3213 64),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R Z2457 u16 16),(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3500,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z959 u20 20),(zp true [11,28,41] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1863,(R (zp true [37,41,59] [] 0 0 (by decide)) u102 102),Z1863,Z1863⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z244,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1140,(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),Z1140,Z1140⟩,⟨Z2067,(zp false [6,30] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R u126 Z2984 126),(zp false [6,18,30] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z390,(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),Z390,Z390⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [21,26,31] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3320,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,21,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1587,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),Z1587,Z1587⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3557,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 59 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R u84 Z1036 84) u92 92),(R (zp true [11,38,62] [] 0 0 (by decide)) u127 127),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1913,(zp false [3,5] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨(R u56 Z2792 56),(zp false [5,20,33] [] 0 0 (by decide)),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [14,21] [32] 0 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1160,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1160,Z1160⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [35,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1411 u92 92),(zp true [21,31,59] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.2.2.1,(zp false [23,24] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3388,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,31,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1626,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1626,Z1626⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3632,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,(zp true [7,14] [32] 0 1 (by decide)),Z141,Z141⟩,⟨(R Z1094 u87 87),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2017,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z333,(zp true [21,31] [32] 0 0 (by decide)),Z333,Z333⟩,⟨(R u56 Z1211 56),(zp true [14,28,31] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1490,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1490,Z1490⟩,⟨bk45.2.1.2.2.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3455,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3455,Z3455⟩⟩,⟨⟨Z820,(R (zp true [7,47,62] [] 0 0 (by decide)) u127 127),Z820,Z820⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3677,(zp false [33,39,57] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 47 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z906 u20 20),(zp true [11,21,47] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u84 Z2663 84),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,21] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1114,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨(R u56 Z2055 56),(zp false [5,57] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zp true [26,41] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1287 90),(zp true [14,47,59] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 (R u56 Z3269 56) 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨Z602,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1575,(R (R (zp true [22,35,62] [] 0 0 (by decide)) u87 87) u127 127),Z1575,Z1575⟩,⟨Z2483,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2483,Z2483⟩,⟨Z3506,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 53 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z971 84),(zp true [11,31,41] [] 0 0 (by decide)),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1879,(R (R (zp true [37,59,62] [] 0 0 (by decide)) u102 102) u127 127),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z258,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z258,Z258⟩,⟨(R Z1146 u94 94),(R (R (zp true [13,38,62] [] 0 0 (by decide)) u78 78) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2082,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2082,Z2082⟩,⟨(R u126 Z2989 126),(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z394,(zp true [31,38] [32] 0 1 (by decide)),Z394,Z394⟩,⟨Z1365,(zp true [21,26,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3328,(zp false [17,20,54] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1591,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1591,Z1591⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3582,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R u84 Z1041 84) u92 92),(zp true [11,47,59] [] 0 0 (by decide)),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1950,(zp false [3,17] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨(R u56 Z2797 56),(zp false [5,20,54] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1164,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1164,Z1164⟩,⟨Z2176,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z2176,Z2176⟩,⟨(R u64 Z3063 64),(zp false [9,20,23] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z480 u26 26),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1432,(R (zp true [21,35,62] [] 0 0 (by decide)) u127 127),Z1432,Z1432⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3399,(zp false [17,30,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨Z758,(zp true [7,35,47] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R u64 Z1632 64),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3639,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z159,(zp true [7,26] [32] 0 1 (by decide)),Z159,Z159⟩,⟨Z1098,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1098,Z1098⟩,⟨Z2022,(zp false [5,20] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u64 (R u56 Z2849 56) 64),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [21,47] [16] 1 0 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u56 Z1221 56),(zp true [14,28,59] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u43 Z2225 43),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [47,59] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1507,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3462,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R Z824 u78 78),(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1731,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1731,Z1731⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 10 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u90 (R u84 Z923 84) 90),(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1840,(zp true [35,41,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨(R u84 Z2674 84),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1124,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨(R u56 Z2059 56),(zp false [6,18] [46] 0 1 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2949,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z2949,Z2949⟩⟩,⟨⟨Z382,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Z382,Z382⟩,⟨(R u90 Z1341 90),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,23] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 (R u56 Z3273 56) 64),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,14,26] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1579,(R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u87 87) u102 102) u127 127),Z1579,Z1579⟩,⟨bk49.1.1.1.1.2.2,(zp false [33,53] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3527,(zp false [20,33,53] [] 0 0 (by decide)),Z3527,Z3527⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 9 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u84 Z1019 84),(R (zp true [11,35,62] [] 0 0 (by decide)) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1885,(zp true [38,47,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2750 56),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z267,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z267,Z267⟩,⟨Z1152,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [9,23] [46] 0 1 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z398,(zp true [31,59] [16] 1 0 (by decide)),Z398,Z398⟩,⟨Z1397,(zp true [21,28,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk45.2.1.1.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3357,(zp false [17,23,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1604,(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),Z1604,Z1604⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3591,(zp false [23,51,57] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(m.conC 6 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1064,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z1064,Z1064⟩,⟨Z1962,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1962,Z1962⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z309,(zp true [14,41] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1168,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1168,Z1168⟩,⟨Z2201,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z2201,Z2201⟩,⟨Z3076,(zp false [9,23,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R u90 Z499 90),(zp true [38,41] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1439 u20 20) u26 26),(zp true [21,38,47] [] 0 0 (by decide)),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,39] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3418,(zp false [17,53,54] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z775,(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),Z775,Z775⟩,⟨(R u64 Z1643 64),(R (R (zp true [28,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.2.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3653,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z172,(R (zp true [7,37] [16] 1 0 (by decide)) u102 102),Z172,Z172⟩,⟨Z1102,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),Z1102,Z1102⟩,⟨Z2032,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R u64 (R u56 Z2854 56) 64),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z353,(R (zp true [22,26] [32] 0 0 (by decide)) u87 87),Z353,Z353⟩,⟨Z1241,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1241,Z1241⟩,⟨bk107.2.1.1.1.1,(zp false [17,20] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 Z3189 126),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [59,62] [16] 1 0 (by decide)) u127 127),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1516 u94 94),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3467,(zp false [20,23,51] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R Z829 u78 78),(zp true [11,14,21] [] 0 0 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1755,(R (R (zp true [31,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z1755,Z1755⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 41 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 48 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z953,(zp true [11,26,28] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1853,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1131,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R u56 Z2063 56),(zp false [6,23] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u90 Z2976 90),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z386,(zp true [28,41] [16] 1 0 (by decide)),Z386,Z386⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.2,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u64 Z3283 64),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,21,26] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1583,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1583,Z1583⟩,⟨bk49.1.1.2.2.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3546,(zp false [20,53,54] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 57 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z1027 84),(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1889,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z1889,Z1889⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [5,20,24] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z273,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z273,Z273⟩,⟨Z1156,(zp true [14,21,26] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1407 u92 92),(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk45.1.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3375,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,28,37] [] 0 0 (by decide)) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2521 113),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3613,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1089 u87 87),(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1967,(zp false [3,54] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [5,23,53] [] 0 0 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z323,(R (zp true [14,62] [16] 1 0 (by decide)) u127 127),Z323,Z323⟩,⟨Z1204,(zp true [14,26,28] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2205,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),Z2205,Z2205⟩,⟨(R Z3102 u92 92),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z512,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),Z512,Z512⟩,⟨Z1470,(zp true [21,41,59] [] 0 0 (by decide)),Z1470,Z1470⟩,⟨(R u109 Z2328 109),(zp false [23,54] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3439,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z810,(zp true [7,41,47] [] 0 0 (by decide)),Z810,Z810⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(zp true [28,41,59] [] 0 0 (by decide)),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3671,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(zp true [7,41] [32] 0 1 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1106,(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),Z1106,Z1106⟩,⟨Z2047,(zp false [5,33] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2858 56) 64),(zp false [5,30,39] [] 0 0 (by decide)),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z359,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),Z359,Z359⟩,⟨Z1273,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1273,Z1273⟩,⟨bk107.1.2.2.1.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1527,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u127 127),Z1527,Z1527⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3493,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,14,62] [] 0 0 (by decide)) u127 127),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1780 u102 102),(zp true [31,41,47] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 44 3 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z883,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z883,Z883⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨(R u56 Z2645 56),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z189,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z189,Z189⟩,⟨Z1111,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨(R u56 Z2052 56),(zp false [5,53] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk49.2.2.2.1.1,(zp false [5,39,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z372,(zp true [26,31] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R u90 Z1283 90),(zp true [14,41,47] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3215 64),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1572,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u127 127),Z1572,Z1572⟩,⟨Z2476,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2476,Z2476⟩,⟨Z3501,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,(zb 51 5 (by decide)),Z35,Z35⟩,⟨(R Z960 u20 20),(zp true [11,28,47] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1869,(R (R (zp true [37,41,62] [] 0 0 (by decide)) u102 102) u127 127),Z1869,Z1869⟩,⟨bk113.2.2.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z247,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨(R Z1142 u94 94),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2068 56),(zp false [6,53] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z391,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z391,Z391⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(zp true [21,26,35] [] 0 0 (by decide)),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3322,(zp false [17,20,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,21,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1588,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),Z1588,Z1588⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3572,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 59 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R u84 Z1037 84) u92 92),(zp true [11,41,47] [] 0 0 (by decide)),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,6] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2793 56),(zp false [5,20,39] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1161,(zp true [14,21,47] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R Z3047 u127 127),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z455,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),Z455,Z455⟩,⟨Z1419,(R (zp true [21,31,62] [] 0 0 (by decide)) u127 127),Z1419,Z1419⟩,⟨bk109.2.1.1.1.1,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3392,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1627,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z1627,Z1627⟩,⟨bk49.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3633,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z146,(zp true [7,21] [16] 1 0 (by decide)),Z146,Z146⟩,⟨Z1095,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),Z1095,Z1095⟩,⟨Z2018,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2018,Z2018⟩,⟨(R u56 Z2846 56),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z335,(zp true [21,31] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1215,(zp true [14,28,35] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.2.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [41,59] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1492,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1492,Z1492⟩,⟨bk45.2.1.2.2.1,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3456,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z821,(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),Z821,Z821⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3679,(zp false [33,53,54] [] 0 0 (by decide)),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 47 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R (R Z907 u20 20) u26 26),(zp true [11,21,59] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [35,37,62] [] 0 0 (by decide)) u102 102) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u84 Z2664 84),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1115,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1115,Z1115⟩,⟨Z2056,(zp false [5,57] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z379 u16 16),(zp true [26,47] [32] 0 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1290 90),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3270 64),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z609,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u78 78) u127 127),Z609,Z609⟩,⟨Z1576,(R (R (zp true [22,37,41] [] 0 0 (by decide)) u87 87) u102 102),Z1576,Z1576⟩,⟨(R Z2484 u128 128),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3517,(zp false [20,30,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z988 u87 87),(zp true [11,31,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1880,(zp true [38,41,47] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z261,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z261,Z261⟩,⟨(R Z1147 u94 94),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2084,(zp false [9,17] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z395,(zp true [31,41] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1367,(zp true [21,26,59] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨bk107.2.2.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3339,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1592,(zp true [26,31,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3585,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,(m.conC 1 (by decide)),Z88,Z88⟩,⟨Z1042,(R (zp true [11,47,62] [] 0 0 (by decide)) u127 127),Z1042,Z1042⟩,⟨Z1955,(zp false [3,20] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨Z2802,(zp false [5,20,57] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨Z300,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z300,Z300⟩,⟨Z1165,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z2177,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2177,Z2177⟩,⟨(R u64 Z3065 64),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z484 u26 26),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk109.2.1.1.1.2,(zp false [23,30] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3403,(zp false [17,39,53] [] 0 0 (by decide)),Z3403,Z3403⟩⟩,⟨⟨Z772,(R (zp true [7,35,62] [] 0 0 (by decide)) u127 127),Z772,Z772⟩,⟨Z1636,(zp true [28,35,41] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3645,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zp true [7,28] [32] 0 1 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1099,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1099,Z1099⟩,⟨Z2026,(zp false [5,20] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨(R u64 (R u56 Z2851 56) 64),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [21,47] [32] 0 1 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1222 u20 20),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1513 u94 94),(R (R (zp true [22,26,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3463,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z825 u78 78),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1742,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1742,Z1742⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 5 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u90 (R u84 Z924 84) 90),(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1841,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1841,Z1841⟩,⟨(R Z2675 u120 120),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1125,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1125,Z1125⟩,⟨Z2060,(zp false [6,20] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z383,(zp true [28,31] [32] 0 1 (by decide)),Z383,Z383⟩,⟨(R u90 Z1342 90),(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3274 64),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z616 u92 92),(zp true [7,14,59] [] 0 0 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1580,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk49.1.1.1.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3533,(zp false [20,39,53] [] 0 0 (by decide)),Z3533,Z3533⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1021 84),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1886,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1886,Z1886⟩,⟨(R Z2759 u62 62),(zp false [5,18,53] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z268,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z268,Z268⟩,⟨Z1153,(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u127 127),Z1153,Z1153⟩,⟨(R (R Z2099 u102 102) u120 120),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z399,(zp true [31,59] [32] 0 1 (by decide)),Z399,Z399⟩,⟨Z1398,(zp true [21,28,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3359,(zp false [17,23,54] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1610,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1610,Z1610⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3598,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1065,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1964,(zp false [3,39] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [5,23,33] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z310,(zp true [14,41] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1172,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1172,Z1172⟩,⟨Z2202,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z2202,Z2202⟩,⟨(R Z3099 u128 128),(zp false [9,51,53] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [38,41] [32] 0 1 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1466,(zp true [21,38,59] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3432,(zp false [18,20,23] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z776,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u102 102) u127 127),Z776,Z776⟩,⟨(R Z1646 u16 16),(zp true [28,38,41] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3654,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1103,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1103,Z1103⟩,⟨Z2043,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z354,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z354,Z354⟩,⟨(R u84 Z1244 84),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z3201 126),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z565,(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),Z565,Z565⟩,⟨(R Z1517 u94 94),(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3488,(zp false [20,23,53] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,14,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1756,(zp true [31,38,47] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.2.1.2.1.1,(zp false [5,6,20] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 41 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z954,(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),Z954,Z954⟩,⟨Z1858,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1858,Z1858⟩,⟨bk113.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,59] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1133,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u78 78) u127 127),Z1133,Z1133⟩,⟨Z2064,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2064,Z2064⟩,⟨(R u126 Z2978 126),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z387,(zp true [28,41] [32] 0 1 (by decide)),Z387,Z387⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 (R u56 Z3284 56) 64),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,21,31] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1584,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1584,Z1584⟩,⟨bk49.1.2.1.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩,⟨Z3547,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1028 84),(R (R (zp true [11,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1890,Z1890⟩,⟨Z2787,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z276,(R (R (zp true [13,62] [16] 1 0 (by decide)) u78 78) u127 127),Z276,Z276⟩,⟨Z1157,(zp true [14,21,28] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨(R Z1408 u92 92),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2312 45),(zp false [20,54] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3378,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3378,Z3378⟩⟩,⟨⟨Z724,(zp true [7,28,59] [] 0 0 (by decide)),Z724,Z724⟩,⟨(R (R Z1623 u87 87) u127 127),(zp true [26,41,47] [] 0 0 (by decide)),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨Z2522,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,⟨Z3615,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1090 u87 87),(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1969,(zp false [5,6] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨(R u56 Z2841 56),(zp false [5,23,54] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z326,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z326,Z326⟩,⟨(R u56 Z1205 56),(zp true [14,26,31] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2206,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z2206,Z2206⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [41,47] [16] 0 0 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1471,(R (zp true [21,41,62] [] 0 0 (by decide)) u127 127),Z1471,Z1471⟩,⟨Z2329,(zp false [23,54] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨Z3451,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3451,Z3451⟩⟩,⟨⟨Z811,(zp true [7,41,59] [] 0 0 (by decide)),Z811,Z811⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3672,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(zp true [7,47] [32] 0 1 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1107,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1107,Z1107⟩,⟨Z2048,(zp false [5,33] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u56 Z2859 56),(zp false [5,30,51] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z360,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z360,Z360⟩,⟨(R Z1275 u26 26),(R (R (zp true [14,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,11,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1533,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1533,Z1533⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3495,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1781,(zp true [31,41,59] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 42 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 44 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z904 u20 20) u26 26),(zp true [11,21,38] [] 0 0 (by decide)),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1807,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1807,Z1807⟩,⟨(R Z2652 u20 20),(zp false [5,9,39] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z194,(zp true [11,14] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1112,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u78 78) u127 127),Z1112,Z1112⟩,⟨Z2053,(zp false [5,54] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨bk49.2.2.2.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk49.2.2.2.2.2.1,bk49.2.2.2.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1284 90),(zp true [14,41,59] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z592,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z592,Z592⟩,⟨Z1573,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨Z2479,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2479,Z2479⟩,⟨Z3503,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 53 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z962,(zp true [11,28,59] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1875,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1875,Z1875⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z249,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z249,Z249⟩,⟨(R Z1143 u94 94),(R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u78 78) u102 102) u127 127),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u56 Z2069 56),(zp false [6,54] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u90 Z2987 90),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z392,(zp true [31,35] [32] 0 1 (by decide)),Z392,Z392⟩,⟨Z1360,(R (zp true [21,26,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3325,(zp false [17,20,51] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1589,(zp true [26,28,31] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3575,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 8 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R u84 Z1039 84) u92 92),(zp true [11,41,59] [] 0 0 (by decide)),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2795 56),(zp false [5,20,51] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [14,28] [32] 0 1 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1162,(zp true [14,21,59] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2155,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2155,Z2155⟩,⟨Z3052,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z459,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z459,Z459⟩,⟨Z1420,(zp true [21,35,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.1.2.2.1.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3393,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z750,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z750,Z750⟩,⟨(R u64 Z1629 64),(zp true [28,31,47] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3635,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z150,(zp true [7,21] [32] 0 1 (by decide)),Z150,Z150⟩,⟨Z1096,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1096,Z1096⟩,⟨Z2020,(zp false [5,17] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2847 56),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z347 u87 87),(zp true [21,41] [16] 1 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u56 Z1216 56),(zp true [14,28,41] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [15,54] [40] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [41,62] [16] 1 0 (by decide)) u127 127),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1503,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1503,Z1503⟩,⟨bk45.2.1.2.1.2.2,(zp false [24,54] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3458,(zp false [18,53,54] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨Z822,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z822,Z822⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,35,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2575,(zp false [3,39,51] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3680,(zp false [39,54,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 47 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z908 u26 26),(R (zp true [11,21,62] [] 0 0 (by decide)) u127 127),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨bk107.1.1.2.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u84 Z2669 84),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1119,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1119,Z1119⟩,⟨(R u56 Z2057 56),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2942,(zp false [5,51,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z380,(zp true [26,59] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1293,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1293,Z1293⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3271 64),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [7,14,21] [] 0 0 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1577,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102),Z1577,Z1577⟩,⟨(R Z2485 u128 128),(zp false [30,53] [46] 0 1 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3519,(zp false [20,30,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 55 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u84 Z1016 84),(zp true [11,31,59] [] 0 0 (by decide)),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1882,(zp true [38,41,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2734,(zp false [5,18,20] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z262,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),Z262,Z262⟩,⟨Z1149,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2093,(zp false [9,20] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨Z396,(zp true [31,47] [16] 1 0 (by decide)),Z396,Z396⟩,⟨Z1383,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1383,Z1383⟩,⟨bk45.1.2.2.2.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3351,(zp false [17,23,39] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨Z679,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u87 87) u102 102),Z679,Z679⟩,⟨Z1599,(zp true [26,31,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3586,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3586,Z3586⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 7 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1044,(R (zp true [11,59,62] [] 0 0 (by decide)) u127 127),Z1044,Z1044⟩,⟨Z1956,(zp false [3,23] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2807,(zp false [5,23,24] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z306,(zp true [14,38] [32] 0 0 (by decide)),Z306,Z306⟩,⟨Z1166,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨Z2178,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2178,Z2178⟩,⟨Z3067,(zp false [9,20,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3412,(zp false [17,51,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨Z773,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z773,Z773⟩,⟨(R u64 Z1638 64),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3647,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zp true [7,31] [16] 1 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1100,(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u127 127),Z1100,Z1100⟩,⟨Z2028,(zp false [5,23] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2852 56),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z351 u87 87),(R (zp true [21,62] [16] 1 0 (by decide)) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u84 Z1238 84),(zp true [14,31,47] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1514 u94 94),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3464,(zp false [20,23,33] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R Z826 u78 78),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1743,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1743,Z1743⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 38 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 48 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u90 Z926 90),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1847,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1847,Z1847⟩,⟨Z2681,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [11,38] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1127,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u127 127),Z1127,Z1127⟩,⟨(R u56 Z2061 56),(zp false [6,20] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2972 u26 26) u62 62),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z384,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z384,Z384⟩,⟨(R u90 Z1343 90),(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 (R u56 Z3281 56) 64),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R Z617 u92 92),(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1581,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1581,Z1581⟩,⟨bk49.1.1.2.1.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3540,(zp false [20,51,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 57 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1022 84),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1887,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),Z1887,Z1887⟩,⟨(R u126 Z2769 126),(zp false [5,18,54] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z270,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z270,Z270⟩,⟨Z1154,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u127 127),Z1154,Z1154⟩,⟨(R Z2100 u120 120),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z400,(R (zp true [31,62] [16] 1 0 (by decide)) u127 127),Z400,Z400⟩,⟨Z1399,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1399,Z1399⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3372,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,26,59] [] 0 0 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1619 u87 87),(R (R (zp true [26,37,62] [] 0 0 (by decide)) u102 102) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3601,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 62 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1067,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1965,(zp false [3,53] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(zp false [5,23,39] [] 0 0 (by decide)),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z320,(zp true [14,47] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1201,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨Z2203,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z2203,Z2203⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u90 Z505 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1467,(R (zp true [21,38,62] [] 0 0 (by decide)) u127 127),Z1467,Z1467⟩,⟨bk109.1.2.1.1.2,(zp false [23,53] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3433,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z808,(zp true [7,38,47] [] 0 0 (by decide)),Z808,Z808⟩,⟨Z1659,(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),Z1659,Z1659⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3656,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zp true [7,38] [32] 0 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1104,(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),Z1104,Z1104⟩,⟨Z2044,(zp false [5,30] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2856 56),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z356,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z356,Z356⟩,⟨(R (R Z1251 u87 87) u120 120),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z573,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z573,Z573⟩,⟨Z1521,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3489,(zp false [20,23,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1778 u102 102),(zp true [31,38,59] [] 0 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 41 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 51 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z957 u20 20),(zp true [11,28,31] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1859,(R (R (zp true [37,38,62] [] 0 0 (by decide)) u102 102) u127 127),Z1859,Z1859⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [11,62] [16] 1 0 (by decide)) u127 127),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1134,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),Z1134,Z1134⟩,⟨(R u56 Z2065 56),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 (R u90 Z2979 90) 126),(zp false [6,17,53] [] 0 0 (by decide)),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z388,(zp true [28,47] [32] 0 1 (by decide)),Z388,Z388⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3317,(zp false [17,20,23] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1585,(R (R (zp true [22,41,62] [] 0 0 (by decide)) u87 87) u127 127),Z1585,Z1585⟩,⟨(R u49 Z2505 49),(zp false [3,5,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3553,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 58 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1031 84),(zp true [11,38,41] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk45.1.1.2.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u56 Z2789 56),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z285,(R (R (zp true [13,62] [32] 0 1 (by decide)) u78 78) u127 127),Z285,Z285⟩,⟨Z1158,(zp true [14,21,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z429,(zp true [35,41] [16] 1 0 (by decide)),Z429,Z429⟩,⟨(R Z1409 u92 92),(zp true [21,31,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3380,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,28,62] [] 0 0 (by decide)) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3616,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1091 u87 87),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1996,(zp false [5,9] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [5,23,57] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z328,(zp true [21,31] [16] 0 0 (by decide)),Z328,Z328⟩,⟨Z1209,(zp true [14,26,38] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨(R (R Z3104 u92 92) u128 128),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [41,47] [16] 1 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1472,(zp true [21,47,59] [] 0 0 (by decide)),Z1472,Z1472⟩,⟨bk45.2.2.1.1.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3452,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3452,Z3452⟩⟩,⟨⟨Z812,(R (zp true [7,41,62] [] 0 0 (by decide)) u127 127),Z812,Z812⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(zp true [28,47,59] [] 0 0 (by decide)),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3674,(zp false [33,39,51] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z185,(zp true [7,59] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1108,(R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87) u127 127),Z1108,Z1108⟩,⟨Z2049,(zp false [5,51] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [5,30,53] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z363,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z363,Z363⟩,⟨(R Z1276 u26 26),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,11,62] [] 0 0 (by decide)) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1540 u26 26),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3496,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1782 u102 102),(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2626,(zp false [5,9,20] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 42 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
