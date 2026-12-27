import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s30729 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107213658619944) (lf 57349) (lf 57349)) (node (lf 61026049810471) (lf 819741997224280094) (lf 61026049810471) (lf 61026049810471)) (node (lf 132505178546321) (lf 1071979316391034894) (lf 132505178546321) (lf 132505178546321)) (node (lf 7852679219) (lf 7674638258362913259556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1417361) (lf 1008922875703066708) (lf 1417361) (lf 1417361)) (node (lf 105015642841239) (lf 7379562412976084877352) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007709) (lf 17181696184) (lf 1007709) (lf 1007709)) (node (lf 17248952513) (lf 936845484885508144) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159239) (lf 7084369458605781860368) (lf 12282159239) (lf 12282159239)) (node (lf 1597507) (lf 8265096202707324796972) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455)) (lf 3195205)) (node (node (lf 57727112241161) (lf 9150359763266782461976) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181279307) (lf 7600959383852160712768) (lf 7181279307) (lf 7181279307)) (node (lf 13429734148749316948012) (lf 130853695766576) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 107214597963822) (lf 4630814725) (lf 4630814725)) (node (lf 35737416605737) (lf 864777994974527518) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486623812) (lf 15839420524) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 991351) (lf 8707745998485074772004) (lf 991351) (lf 991351))) (node (node (lf 113810124955787) (lf 684626313297985552) (lf 113810124955787) (lf 113810124955787)) (node (lf 136902151184553) (lf 1116985074618302504) (lf 136902151184553) (lf 136902151184553)) (node (lf 1826975) (lf 140753462091886) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 134152767569980) (lf 3293449) (lf 3293449))) (node (node (lf 2080595979) (lf 7822320286348798918672) (lf 2080595979) (lf 2080595979)) (node (lf 125358554259650) (lf 954868679756480558) (lf 125358554259650) (lf 125358554259650)) (node (lf 66528037642343) (lf 134149948997646) (lf 66528037642343) (lf 66528037642343)) (lf 3440975)) (node (node (lf 128105521160357) (lf 7379562404179991855128) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028197556239) (lf 9150539929242110165056) (lf 61028197556239) (lf 61028197556239)) (node (lf 110620845065368920025317422) (lf 15973417070) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 774698303698001936))) (node (node (node (lf 13745036271623) (lf 900825489529700416) (lf 13745036271623) (lf 13745036271623)) (node (lf 132503030833297) (lf 8855364983772758523934) (lf 132503030833297) (lf 132503030833297)) (node (lf 1728711) (lf 1099000915631702052) (lf 1728711) (lf 1728711)) (node (lf 1693419988130267224) (lf 882796790993616934) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10035389090457605750792) (lf 8855148803294062952464) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1564735) (lf 1080958476085477420) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 6272631650169745866760) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1071971067906097212) (lf 3522847) (lf 3522847))) (node (node (lf 1368227) (lf 8855446040869469945872) (lf 1368227) (lf 1368227)) (node (lf 57729796874309) (lf 1008922871206674478) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 96768029491236) (lf 132506789388489) (lf 132506789388489)) (lf 3408225)) (node (node (lf 1053936882281627786) (lf 1116976278525280280) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 8855446071655795523656) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 114362363281476) (lf 62129722695761) (lf 62129722695761)) (lf 774702703288090648))) (node (node (node (lf 110512261177481) (lf 1080973874818842696) (lf 110512261177481) (lf 110512261177481)) (node (lf 7852236851) (lf 8855211866882985787432) (lf 7852236851) (lf 7852236851)) (node (lf 8120967257) (lf 122607895969840) (lf 8120967257) (lf 8120967257)) (node (lf 9445854496202495295672) (lf 8707800044979138199594) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1745043) (lf 7379472327789397770256) (lf 1745043) (lf 1745043)) (node (lf 1581121) (lf 9150449846254446313516) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 7674638242969750470664) (lf 7852597349) (lf 7852597349)) (node (lf 3178801) (lf 8781713142954398154832) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120682653817520134) (lf 7084306412609045069848) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107132035269) (lf 8265042165009354391606) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 134151559610406) (lf 7449976939) (lf 7449976939)) (lf 3342701)) (node (node (lf 130303739125925) (lf 756691603917439006) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192781) (lf 9150593980134220103758) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 17181868148) (lf 132507191877809) (lf 132507191877809)) (lf 878301993499017246)))) (node (node (node (node (lf 1138823) (lf 878307491996762156) (lf 1138823) (lf 1138823)) (node (lf 61027123585039) (lf 954849988058660894) (lf 61027123585039) (lf 61027123585039)) (node (lf 1080978823360086160) (lf 14161362986) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1108019665060905138) (lf 828760198977306660) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 25840603766799) (lf 1117009268907638868) (lf 25840603766799) (lf 25840603766799)) (node (lf 9076653869361651925158) (lf 8855301938875533361192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 129757338239036) (lf 679963) (lf 679963)) (node (lf 141303956119745) (lf 8560226095687728234544) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 153937533673494) (lf 8264961079325340647440) (lf 153937533673494) (lf 153937533673494)) (node (lf 1630403) (lf 9150593961442522431532) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 8707908112678497615880) (lf 7449927719) (lf 7449927719)) (lf 3342663)) (node (node (lf 57727649128457) (lf 83567984361496) (lf 57727649128457) (lf 57727649128457)) (node (lf 15772246155) (lf 9150485886046581620800) (lf 15772246155) (lf 15772246155)) (node (lf 16175177957) (lf 11945869362) (lf 16175177957) (lf 16175177957)) (lf 3416479))) (node (node (node (lf 4764852231) (lf 13086851118) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 9150449838557864919070) (lf 62126769446957) (lf 62126769446957)) (node (lf 729159) (lf 2097235) (lf 729159) (lf 729159)) (node (lf 16712130803) (lf 1153035864822644772) (lf 16712130803) (lf 16712130803))) (node (node (lf 927820697673220230) (lf 8855121781696298680336) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1116998273120780456) (lf 8265096200508301541416) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 193520556802136) (lf 91268592222216) (lf 193520556802136) (lf 193520556802136)) (node (lf 3457297) (lf 1044949475108126800) (lf 3457297) (lf 3457297))) (node (node (lf 1288063580369010702) (lf 927820693310636048) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 98531217785703672605851654) (lf 109956263641134) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129453998121) (lf 765690006005432334) (lf 62129453998121) (lf 62129453998121)) (lf 3244369)) (node (node (lf 128105521160329) (lf 8265006119719660945432) (lf 128105521160329) (lf 128105521160329)) (node (lf 12322920481182758551566) (lf 927851479636213832) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 131957436268774) (lf 13153894460) (lf 131957436268774) (lf 131957436268774)) (lf 864780748316999696))) (node (node (node (lf 40133852274697) (lf 1008911880586788928) (lf 40133852274697) (lf 40133852274697)) (node (lf 132504104607889) (lf 9150539910550412492830) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023647) (lf 122607895887910) (lf 2023647) (lf 2023647)) (node (lf 136905775456441) (lf 792726996932493354) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14026940559) (lf 6715371526736136437776) (lf 14026940559) (lf 14026940559)) (node (lf 35738356146207) (lf 819749695282135084) (lf 35738356146207) (lf 35738356146207)) (node (lf 1876131) (lf 8560027915313891016712) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 140753058463804) (lf 3326245) (lf 3326245))) (node (node (lf 88255274378863047984037892) (lf 6346391613663047041048) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 1117015860944044078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108474212521) (lf 104464611000356) (lf 128108474212521) (lf 128108474212521)) (lf 3514795)) (node (node (lf 59926672416811) (lf 9150512885654113337368) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412365) (lf 1008919572671742028) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992464) (lf 129756331606096) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 864780748853870616))) (node (node (node (lf 900812294115631238) (lf 116559171977292) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11437512784544503578646) (lf 900812289283047464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 950373882396278832) (lf 8120901657) (lf 8120901657)) (node (lf 2097388) (lf 9003074050948594499626) (lf 2097388) (lf 2097388))) (node (node (lf 2080579607) (lf 8264916043329066860560) (lf 2080579607) (lf 2080579607)) (node (lf 1441187619047702576) (lf 8265042159511796252716) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315693605) (lf 882806691161735176) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 1153052362060709992) (lf 3506487) (lf 3506487))) (node (node (lf 127005875298439) (lf 8264898033328603856920) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668971721) (lf 1008906378532192310) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 11408998442) (lf 16040960235) (lf 16040960235)) (lf 3375473)) (node (node (lf 15906218149) (lf 8855193846986918133790) (lf 15906218149) (lf 15906218149)) (node (lf 53331750363153) (lf 9150666041026793046100) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347153) (lf 7674593222366639472676) (lf 141303419347153) (lf 141303419347153)) (lf 927848736225869854)))) (node (node (node (node (lf 1204363) (lf 954857689941966892) (lf 1204363) (lf 1204363)) (node (lf 26941189365777) (lf 7379517371482252951582) (lf 26941189365777) (lf 26941189365777)) (node (lf 1745107) (lf 1728696) (lf 1745107) (lf 1745107)) (node (lf 136905641320661) (lf 1098979475154960420) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 43432789794823) (lf 1117024659922944112) (lf 43432789794823) (lf 43432789794823)) (node (lf 9076653868811560468630) (lf 7822320299542938452008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 1071972722542493758) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 8781695110963702595632) (lf 3187075) (lf 3187075))) (node (node (lf 12416393367) (lf 864770298393133072) (lf 12416393367) (lf 12416393367)) (node (lf 55530505183301) (lf 100060658843694) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638257831) (lf 93468018163726) (lf 15638257831) (lf 15638257831)) (lf 3457353)) (node (node (lf 97318121824393) (lf 1080947480969199640) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052440094493458500) (lf 1080969471202000960) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1080994218402152620) (lf 134152364916786) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3441023))) (node (node (node (lf 13355786375) (lf 136352529055790) (lf 13355786375) (lf 13355786375)) (node (lf 62125695639569) (lf 8265042151815214858270) (lf 62125695639569) (lf 62125695639569)) (node (lf 581655) (lf 950356289404665892) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 9003074047650059616292) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 711647909048991760) (lf 1187857) (lf 1187857)) (node (lf 1116998273120665752) (lf 9150593959243499175976) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1153045214564909264) (lf 9127297032) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3424537) (lf 1071986466035187820) (lf 3424537) (lf 3424537))) (node (node (lf 122058542669974) (lf 1116971880478769168) (lf 122058542669974) (lf 122058542669974)) (node (lf 15503843527) (lf 1080973869248479278) (lf 15503843527) (lf 15503843527)) (node (lf 108807456308923179341512744) (lf 882783596854083598) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473749)) (node (node (lf 8560118005452542083208) (lf 7600959361861928157208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858300559) (lf 1117002666804346952) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407344877774) (lf 15972810812) (lf 131407344877774) (lf 131407344877774)) (lf 954870333050617872))) (node (node (node (lf 84122371432583) (lf 1116999922857476160) (lf 84122371432583) (lf 84122371432583)) (node (lf 1080969475564863632) (lf 774711497971826728) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023575) (lf 122607895920682) (lf 2023575) (lf 2023575)) (node (lf 136905641238713) (lf 936842186350624810) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14026940553) (lf 7600815242275805528080) (lf 14026940553) (lf 14026940553)) (node (lf 4228309039) (lf 8855256905078282829868) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 8560036922513145774088) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 8707800059272789360708) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284316102818) (lf 711652309108768792) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485861384) (lf 7600923349557583544374) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835670185) (lf 134151425392676) (lf 136904835670185) (lf 136904835670185)) (lf 3178857)) (node (node (lf 33538393350181) (lf 8855446045267516456984) (lf 33538393350181) (lf 33538393350181)) (node (lf 62127843434569) (lf 1080980466318344268) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 129757942218856) (lf 132507192107241) (lf 132507192107241)) (lf 1008913529116033048))) (node (node (node (lf 1400971) (lf 131954482479180) (lf 1400971) (lf 1400971)) (node (lf 101717107957911) (lf 1008898681950552104) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 122607492366386) (lf 15101272265) (lf 15101272265)) (node (lf 210014909153342) (lf 855785096081817648) (lf 210014909153342) (lf 210014909153342))) (node (node (lf 10268893331) (lf 864770297587679248) (lf 10268893331) (lf 10268893331)) (node (lf 141300197744825) (lf 954857684640301100) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 882780298319200264) (lf 15638241477) (lf 15638241477)) (lf 3350935)) (node (node (lf 8486322021408760414342) (lf 6715389545532692463640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443769540) (lf 8265069186607118663734) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 97868346441776) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 61026184060971) (lf 7084324430306089467934) (lf 61026184060971) (lf 61026184060971)) (node (lf 123709085573321) (lf 116007604027400) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419314353) (lf 7674611236765148987428) (lf 141303419314353) (lf 141303419314353)) (lf 1080971123556745246)))) (node (node (node (node (lf 1597587) (lf 1080958479508570156) (lf 1597587) (lf 1597587)) (node (lf 62125695688745) (lf 8264961087021922041886) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 14161526846) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 1071946878650122276) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 113809185431691) (lf 684626311284719632) (lf 113809185431691) (lf 113809185431691)) (node (lf 101717107875993) (lf 927833887450169384) (lf 101717107875993) (lf 101717107875993)) (node (lf 6510321741) (lf 1071979320820219984) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 1153051258790969392) (lf 3350935) (lf 3350935))) (node (node (lf 14564139161) (lf 8855301925681393827856) (lf 14564139161) (lf 14564139161)) (node (lf 125908377215173) (lf 1116992771199516718) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 9529950222) (lf 16577781927) (lf 16577781927)) (lf 3457357)) (node (node (lf 101716705222821) (lf 819738700165857304) (lf 101716705222821) (lf 101716705222821)) (node (lf 12249124504285802504260) (lf 8855365002464456196160) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856700463) (lf 13154844740) (lf 62129856700463) (lf 62129856700463)) (lf 107213658325027))) (node (node (node (lf 11208417415) (lf 927848737836482614) (lf 11208417415) (lf 11208417415)) (node (lf 106114751766697) (lf 1008893184392658974) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827033) (lf 116009483075620) (lf 1827033) (lf 1827033)) (node (lf 1693419988264583272) (lf 7674638259462424887334) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 44533509398537) (lf 711647911062257680) (lf 44533509398537) (lf 44533509398537)) (node (lf 1556650) (lf 94563100639276) (lf 1556650) (lf 1556650)) (node (lf 1153045214564909264) (lf 129751499767816) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3359007) (lf 1071964470836232252) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 9150512881256066826256) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 131948912148526) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915977) (lf 1153025967741452302) (lf 136904835915977) (lf 136904835915977)) (lf 3473751)) (node (node (lf 90068884478223274941366282) (lf 9150485864056349065240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 9150512912042392404040) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946225) (lf 127556100358206) (lf 62129856946225) (lf 62129856946225)) (lf 1116999919636250640))) (node (node (node (lf 110511187370119) (lf 954873083104755784) (lf 110511187370119) (lf 110511187370119)) (node (lf 12282388627) (lf 774711499985092648) (lf 12282388627) (lf 12282388627)) (node (lf 5973385289) (lf 1062972119015325738) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360888) (lf 7674728333653995716650) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237139) (lf 9150341744470226436112) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 7600923344060025405484) (lf 12953575583) (lf 12953575583)) (node (lf 1990851) (lf 8560054936911655288840) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 8707908152260916215888) (lf 3244331) (lf 3244331))) (node (node (lf 30239724216359) (lf 8855148807692109463576) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 9150449851752004452406) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 12349390886) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457387)) (node (node (lf 11068532865974057410596) (lf 756691601904173086) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 62127843434513) (lf 1117024657037197388) (lf 62127843434513) (lf 62127843434513)) (node (lf 141303419363561) (lf 130857722298476) (lf 141303419363561) (lf 141303419363561)) (lf 774708756708950046))) (node (node (node (lf 13624500363) (lf 1080977171206242382) (lf 13624500363) (lf 13624500363)) (node (lf 135802505339063) (lf 819747496258879528) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564270233) (lf 127558315606120) (lf 14564270233) (lf 14564270233)) (node (lf 17249018097) (lf 1071957878195994672) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671546515) (lf 954842291477266448) (lf 10671546515) (lf 10671546515)) (node (lf 1153027620231119024) (lf 7822347323339725979692) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676901) (lf 1071931485487333384) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 22542605918217) (lf 7600833261072361553944) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769480) (lf 8855446061760190873654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129722712141) (lf 107763951239216) (lf 62129722712141) (lf 62129722712141)) (lf 3408249)) (node (node (lf 34637904994319) (lf 7822194193255813709854) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573265) (lf 1004399483456716814) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107210014896) (lf 828759099465662500) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 107213658374184))))) (node (node (node (node (node (lf 90117) (lf 1008898686447255592) (lf 90117) (lf 90117)) (node (lf 61026049810447) (lf 900806791724908574) (lf 61026049810447) (lf 61026049810447)) (node (lf 132506252353681) (lf 140752454795278) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 8560081973902582349860) (lf 16577896691) (lf 16577896691))) (node (node (lf 11543904394) (lf 1008922877850550356) (lf 11543904394) (lf 11543904394)) (node (lf 135802505322675) (lf 864783492532666408) (lf 135802505322675) (lf 135802505322675)) (node (lf 761883) (lf 116012436029500) (lf 761883) (lf 761883)) (node (lf 17248821441) (lf 1044931877553012784) (lf 17248821441) (lf 17248821441))) (node (node (lf 1253401) (lf 7379517363785671557136) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 8855392013067104190508) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 8707800026287440527368) (lf 7449944167) (lf 7449944167)) (lf 3227973)) (node (node (lf 26940786647049) (lf 819738698689396760) (lf 26940786647049) (lf 26940786647049)) (node (lf 5167996939) (lf 7822320312737077985344) (lf 5167996939) (lf 5167996939)) (node (lf 16175177963) (lf 134152230699056) (lf 16175177963) (lf 16175177963)) (lf 3539321))) (node (node (node (lf 1105927) (lf 107215269134382) (lf 1105927) (lf 1105927)) (node (lf 26941055115281) (lf 7822284265248361283614) (lf 26941055115281) (lf 26941055115281)) (node (lf 16443449557) (lf 15839518828) (lf 16443449557) (lf 16443449557)) (node (lf 8121147447) (lf 8560226089090658467876) (lf 8121147447) (lf 8121147447))) (node (node (lf 113810124955783) (lf 7600743184681767469072) (lf 113810124955783) (lf 113810124955783)) (node (lf 136902151184537) (lf 8265069178910537269288) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 78074452492296) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 17181376572) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 8265042144118633463824) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 1008911876090232878) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642341) (lf 17181032462) (lf 66528037642341) (lf 66528037642341)) (lf 3457359)) (node (node (lf 128104447385737) (lf 864774696439644184) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197523471) (lf 8855446067257749012544) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090831) (lf 16376070260) (lf 132507192090831) (lf 132507192090831)) (lf 774708755769425936))) (node (node (node (lf 13745036271621) (lf 105564055633984) (lf 13745036271621) (lf 13745036271621)) (node (lf 106114751733905) (lf 9150512888952648220702) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023635) (lf 140751649669156) (lf 2023635) (lf 2023635)) (node (lf 141303956300021) (lf 936839987327369254) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1225023082331250696) (lf 9150296708473952649232) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 35738356211759) (lf 1116987273641312300) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925349) (lf 6493992579054663139336) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 140751447654460) (lf 3178789) (lf 3178789))) (node (node (lf 1400995) (lf 9150593946049359642640) (lf 1400995) (lf 1400995)) (node (lf 44535120437257) (lf 1080980466318344238) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 97867541135396) (lf 132506789388457) (lf 132506789388457)) (lf 3440993)) (node (node (lf 1417261) (lf 7822347312344609701912) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 9150593976835685220424) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 127556503011396) (lf 62129722695729) (lf 62129722695729)) (lf 878296495538143256))) (node (node (node (lf 110512261243017) (lf 1117002669690388552) (lf 110512261243017) (lf 110512261243017)) (node (lf 7852154917) (lf 9150359772062875484200) (lf 7852154917) (lf 7852154917)) (node (lf 6510288921) (lf 116010288382000) (lf 6510288921) (lf 6510288921)) (node (lf 17248985325) (lf 1153035865225297962) (lf 17248985325) (lf 17248985325))) (node (node (lf 1745049) (lf 774698305845559312) (lf 1745049) (lf 1745049)) (node (lf 35738356260913) (lf 900814488574951468) (lf 35738356260913) (lf 35738356260913)) (node (lf 7047258181) (lf 8560081958509419560968) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 1153052360450097232) (lf 3211569) (lf 3211569))) (node (node (lf 88859811120685952352403462) (lf 7379454317788934766616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 8855337975369133785142) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 17181229094) (lf 7315742763) (lf 7315742763)) (lf 3162479)) (node (node (lf 15906218155) (lf 7600815249972386922526) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395921) (lf 9150666037728258162766) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 6494001601647080685604) (lf 141303419347177) (lf 141303419347177)) (lf 878307491057238046)))) (node (node (node (node (lf 1204359) (lf 900814494413422636) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122137102) (lf 1008893184392413214) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080987069898670224) (lf 14966669354) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 101166076100644) (lf 2007157) (lf 2007157))) (node (node (lf 43432789811215) (lf 1080987066810892384) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651925142) (lf 9150449844055423057960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 134155384815676) (lf 1007691) (lf 1007691)) (node (lf 141303419248833) (lf 8707800048277673082928) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1261056275853262856) (lf 8855256889685120040976) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1663171) (lf 9150666019036560490540) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 1153052355618258952) (lf 16040927463) (lf 16040927463)) (lf 3375433)) (node (node (lf 97318121824421) (lf 927825091356901400) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053955576127045770) (lf 927847081589702720) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057823917) (lf 114361155321906) (lf 132507057823917) (lf 132507057823917)) (lf 3359103))) (node (node (node (lf 9597689991) (lf 113262784528430) (lf 9597689991) (lf 9597689991)) (node (lf 62125695672337) (lf 900806791993557022) (lf 62125695672337) (lf 62125695672337)) (node (lf 974937) (lf 2097363) (lf 974937) (lf 974937)) (node (lf 16712130791) (lf 8707908128071660404772) (lf 16712130791) (lf 16712130791))) (node (node (lf 927828394321764490) (lf 9150269686876188377104) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1116998273120780440) (lf 8855392010868080934952) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 193520556802128) (lf 96766150443016) (lf 193520556802128) (lf 193520556802128)) (node (lf 3522833) (lf 1062963873617641552) (lf 3522833) (lf 3522833))) (node (node (lf 1288063580368977934) (lf 954842291477512208) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 13893181639) (lf 927851479636181038) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 828759097989267470) (lf 66527500509225) (lf 66527500509225)) (lf 3375445)) (node (node (lf 6789194545579406164104) (lf 8855301930079440338968) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322920481182758518798) (lf 954873077803089992) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1080995317913796814) (lf 13959299132) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 878307490117713936))) (node (node (node (lf 40134926016521) (lf 1080969474624847936) (lf 40134926016521) (lf 40134926016521)) (node (lf 864788446778294416) (lf 8855446048566051340318) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (node (lf 141303956283625) (lf 9002803834970951778346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 97316511015049) (lf 7084306408210998558736) (lf 97316511015049) (lf 97316511015049)) (node (lf 4362592303) (lf 7600878308063751618604) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 8707601867903835865096) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 1071986461069115452) (lf 3162407) (lf 3162407))) (node (node (lf 125905692598437) (lf 711652307095502872) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135164195684672269221896) (lf 1117024657037197358) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803273) (lf 114360215797796) (lf 136905372803273) (lf 136905372803273)) (lf 3539297)) (node (node (lf 33538124898341) (lf 8265096191712208519192) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434573) (lf 1080977167783411788) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 130855843250256) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 878307490654584856))) (node (node (node (lf 900812294652559497) (lf 116561319460940) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11437512784544503480342) (lf 92364077383720) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272277) (lf 1004417077924724784) (lf 15101272277) (lf 15101272277)) (node (lf 1999084) (lf 1153051258388316202) (lf 1999084) (lf 1999084))) (node (node (lf 3691192343) (lf 8855211853688846254096) (lf 3691192343) (lf 3691192343)) (node (lf 175926223028272) (lf 8855337969871575646252) (lf 175926223028272) (lf 175926223028272)) (node (lf 6778560549) (lf 936849886690279432) (lf 6778560549) (lf 6778560549)) (node (lf 3195197) (lf 1153052362329145452) (lf 3195197) (lf 3195197))) (node (node (lf 819747502366670982) (lf 8855193843688383250456) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 119311039013001) (lf 1080963973643862070) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 114360618450986) (lf 15906726091) (lf 15906726091)) (lf 3408241)) (node (node (lf 1062946280693907620) (lf 9150341752166807830558) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843385361) (lf 9150666047623862812768) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419347121) (lf 8560036937906308562980) (lf 141303419347121) (lf 141303419347121)) (lf 954870333990141982)))) (node (node (node (node (lf 1335435) (lf 954870334929666092) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 819741998700740638) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 1827000) (lf 1728707) (lf 1728707)) (node (lf 16443662549) (lf 140749837729828) (lf 16443662549) (lf 16443662549))) (node (node (lf 43433863667727) (lf 1117024662070427760) (lf 43433863667727) (lf 43433863667727)) (node (lf 106115288719529) (lf 8265042157312772997160) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 1071979319612260414) (lf 1728715) (lf 1728715)) (node (lf 3252619) (lf 1153049059767681072) (lf 3252619) (lf 3252619))) (node (node (lf 101715094462601) (lf 7600923328666862616592) (lf 101715094462601) (lf 101715094462601)) (node (lf 97926681079912863791333380) (lf 954863182198259758) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 96766553096206) (lf 16577847527) (lf 16577847527)) (lf 3375437)) (node (node (lf 128104984289447) (lf 1116976278525034520) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124497688531386436) (lf 1116998268757835840) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 17181327410) (lf 1957999) (lf 1957999)) (lf 3473791))) (node (node (node (lf 10134610055) (lf 864791194952532022) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446929) (lf 8855337962174994251806) (lf 62126769446929) (lf 62126769446929)) (node (lf 974871) (lf 1004400584444756004) (lf 974871) (lf 974871)) (node (lf 1117028513516142774) (lf 1153051257985663012) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 26939175854089) (lf 6715326490739862650896) (lf 26939175854089) (lf 26939175854089)) (node (lf 12819259563) (lf 819749693805674540) (lf 12819259563) (lf 12819259563)) (node (lf 123709958062288) (lf 107761266884616) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473689) (lf 140750239547452) (lf 3473689) (lf 3473689))) (node (node (lf 122058542669966) (lf 7822347307946563190800) (lf 122058542669966) (lf 122058542669966)) (node (lf 13893165191) (lf 1117002666804314158) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803303) (lf 936826793187835918) (lf 136905372803303) (lf 136905372803303)) (lf 3539285)) (node (node (lf 8560118009301034123400) (lf 7822320290746845429784) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858267791) (lf 7822347338732888768584) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 16375513148) (lf 1974385) (lf 1974385)) (lf 1080953530431176720))) (node (node (node (lf 92918464454791) (lf 109964249628744) (lf 92918464454791) (lf 92918464454791)) (node (lf 1080969475564830864) (lf 6715389554328785485864) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798002143725928598) (lf 122606955495466) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141303956185273) (lf 1044928579018129450) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 7822176171160722800656) (lf 14027202705) (lf 14027202705)) (node (lf 4228309023) (lf 9150404810258172526636) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 765686707470549000) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 1153035866970128452) (lf 3326247) (lf 3326247))) (node (node (lf 125355601207458) (lf 7600770210677578252312) (lf 125355601207458) (lf 125355601207458)) (node (lf 114912455614661) (lf 7822284278442500816950) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 17181212708) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211625)) (node (node (lf 59926672416805) (lf 9150593950447406153752) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 1117009263874179148) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363565) (lf 130857453863016) (lf 141303419363565) (lf 141303419363565)) (lf 1080953530968047640))) (node (node (node (lf 1663115) (lf 136352529055820) (lf 1663115) (lf 1663115)) (node (lf 135802102669491) (lf 1080956277062221864) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 1099000916571226162) (lf 16711950553) (lf 16711950553)) (node (lf 210014909087806) (lf 936849889374634032) (lf 210014909087806) (lf 210014909087806))) (node (node (lf 10671562903) (lf 900799095143514128) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744817) (lf 1008900880974053420) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 936823494652952584) (lf 15638241445) (lf 15638241445)) (lf 3375425)) (node (node (lf 1035927981061849222) (lf 7084324427007554584600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7969930299079227113608) (lf 8855364996966898057270) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 12349472816) (lf 15772246187) (lf 15772246187)) (lf 3506545)) (node (node (lf 34637904994343) (lf 7379472335485979164702) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 122604673794056) (lf 132505178595529) (lf 132505178595529)) (node (lf 132506789224625) (lf 8560054952304818077732) (lf 132506789224625) (lf 132506789224625)) (lf 1116999920575774750)))) (node (node (node (node (lf 873787397950750854) (lf 1080971124496269356) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 35737416622097) (lf 8855256897381701435422) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974726248130400632900) (lf 14966833214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 140748494700580) (lf 16443547861) (lf 16443547861))) (node (node (lf 87420906365063) (lf 6715299469142098378768) (lf 87420906365063) (lf 87420906365063)) (node (lf 136901614297257) (lf 954855485617045544) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820749) (lf 1062977069569114216) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 1153052358302613552) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007049) (lf 9150449830861283524624) (lf 119309428007049) (lf 119309428007049)) (node (lf 116561655931074) (lf 900825483422728238) (lf 116561655931074) (lf 116561655931074)) (node (lf 15503777959) (lf 107761669537806) (lf 15503777959) (lf 15503777959)) (lf 3490125)) (node (node (lf 97318121808009) (lf 8264961083723387158552) (lf 97318121808009) (lf 97318121808009)) (node (lf 1695823) (lf 9150512907644345892928) (lf 1695823) (lf 1695823)) (node (lf 7449960527) (lf 13960151120) (lf 7449960527) (lf 7449960527)) (lf 13086605347))) (node (node (node (lf 13356032135) (lf 1080963977066709046) (lf 13356032135) (lf 13356032135)) (node (lf 132503030833321) (lf 1080950779504328734) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777863) (lf 122606552842276) (lf 1777863) (lf 1777863)) (node (lf 1693419988264583256) (lf 8560081975002093977638) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1225023080250851336) (lf 7600770206279531741200) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1458346) (lf 927836086473179180) (lf 1458346) (lf 1458346)) (node (lf 876647) (lf 134149546344456) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 140750642249788) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 8265096187314162008080) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 136347495530542) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915945) (lf 1153035863346249742) (lf 136904835915945) (lf 136904835915945)) (lf 3539287)) (node (node (lf 10994736874783047434250) (lf 954846689524023320) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 8265096218100487585864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856913489) (lf 130854635290686) (lf 62129856913489) (lf 62129856913489)) (lf 878288798956634136))) (node (node (node (lf 110512261111943) (lf 1008916278633300040) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308953267) (lf 7600833269868454576168) (lf 16308953267) (lf 16308953267)) (node (lf 8120901717) (lf 140752455024682) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812229816) (lf 8560172049193664806954) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1466515) (lf 774698303832293392) (lf 1466515) (lf 1466515)) (node (lf 106115691372703) (lf 7822284272944942678060) (lf 106115691372703) (lf 106115691372703)) (node (lf 8929278100447367282850) (lf 8707628889501600137224) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 8781695128555888640080) (lf 3326251) (lf 3326251))) (node (node (lf 30239724199943) (lf 9150296712871999160344) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455614601) (lf 900819986133090358) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579047833768) (lf 11140562982) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178861)) (node (node (lf 97318390292645) (lf 6715371534432717832222) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 8265096221399022469198) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192074417) (lf 134156257230956) (lf 132507192074417) (lf 132507192074417)) (lf 878296495940796446))) (node (node (node (lf 1187979) (lf 1080977173353726030) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 7822239234749645635624) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 129757338861676) (lf 16711884953) (lf 16711884953)) (node (lf 17249018081) (lf 1098979475960266800) (lf 17249018081) (lf 17249018081))) (node (node (lf 12282159251) (lf 1008885487811018768) (lf 12282159251) (lf 12282159251)) (node (lf 140750441922744) (lf 8265069181109560524844) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 140746615652360) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 57727112241189) (lf 7822194189957278826520) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443753096) (lf 9150593966940080570422) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 114361021104176) (lf 62129722466349) (lf 62129722466349)) (lf 3424633)) (node (node (lf 61027123601455) (lf 8264916051025648255006) (lf 61027123601455) (lf 61027123601455)) (node (lf 132505178595473) (lf 122607895691278) (lf 132505178595473) (lf 132505178595473)) (node (lf 8892402629997261095088) (lf 792723698397610020) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 819747502097350696))))) (node (node (node (node (node (lf 90119) (lf 878301994438541356) (lf 90119) (lf 90119)) (node (lf 61027123585063) (lf 86866519244830) (lf 61027123585063) (lf 61027123585063)) (node (lf 1080987069898670280) (lf 14161313828) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16443662515) (lf 9002803831672416895012) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1080980469741125716) (lf 1171471) (lf 1171471)) (node (lf 135801968418983) (lf 7822284270745919422504) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 122609505796156) (lf 680011) (lf 680011)) (node (lf 141303956250849) (lf 140749300006960) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 153933305790472) (lf 819734302119346192) (lf 153933305790472) (lf 153933305790472)) (node (lf 581699) (lf 9150539918246993887276) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 9002947931467330224136) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 57727649128485) (lf 864774695634190360) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 8265042170506912530496) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 17181311024) (lf 132507057873069) (lf 132507057873069)) (lf 3187075))) (node (node (node (lf 2617319431) (lf 109962102112302) (lf 2617319431) (lf 2617319431)) (node (lf 62125695672361) (lf 8265006123018195828766) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443416773) (lf 15973736558) (lf 16443416773) (lf 16443416773)) (node (lf 974963) (lf 8707800041680603316260) (lf 974963) (lf 974963))) (node (node (lf 711647915559436422) (lf 7822104113566684741648) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136901614182553) (lf 8855364989270316662824) (lf 136901614182553) (lf 136901614182553)) (node (lf 1585320401323098192) (lf 639585917903945736) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375377) (lf 1044939579503476798) (lf 3375377) (lf 3375377))) (node (node (lf 1288046537603203086) (lf 8855337954478412857360) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 6912860231) (lf 1080969471201902638) (lf 6912860231) (lf 6912860231)) (node (lf 66528037642313) (lf 738668408241160206) (lf 66528037642313) (lf 66528037642313)) (lf 3490127)) (node (node (lf 101716705222793) (lf 7600923333064909127704) (lf 101716705222793) (lf 101716705222793)) (node (lf 12322920481182758551622) (lf 9150593972437638709312) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192058063) (lf 2097336) (lf 132507192058063) (lf 132507192058063)) (lf 774698305241579536))) (node (node (node (lf 40133852209157) (lf 927848738507571264) (lf 40133852209157) (lf 40133852209157)) (node (lf 132504104607913) (lf 8265096195010743402526) (lf 132504104607913) (lf 132504104607913)) (node (lf 1728663) (lf 140752454975524) (lf 1728663) (lf 1728663)) (node (lf 141303956300009) (lf 1044926379994873894) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 9731956873) (lf 6346436645261274316816) (lf 9731956873) (lf 9731956873)) (node (lf 35738356211743) (lf 7084369473998944649260) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990885) (lf 738665109706276872) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 1062977062656868412) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 9150666003643397701648) (lf 1466531) (lf 1466531)) (node (lf 57729259970569) (lf 1117009263874179118) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835899593) (lf 12349374500) (lf 136904835899593) (lf 136904835899593)) (lf 3473761)) (node (node (lf 26941055131685) (lf 8265069170114444247064) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 9150666034429723279432) (lf 1712209) (lf 1712209)) (node (lf 62129722499121) (lf 17181474884) (lf 62129722499121) (lf 62129722499121)) (lf 89620398587928))) (node (node (node (lf 756688309946753158) (lf 1117002671837872200) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7852236837) (lf 819747494782418984) (lf 7852236837) (lf 7852236837)) (node (lf 8120901705) (lf 950363986791481392) (lf 8120901705) (lf 8120901705)) (node (lf 17181868268) (lf 8707908131370195288106) (lf 17181868268) (lf 17181868268))) (node (node (lf 14228324498) (lf 7600833256674315042832) (lf 14228324498) (lf 14228324498)) (node (lf 1441187619047702576) (lf 7600959372857044434988) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 1153018270757289992) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 8781713156148537688168) (lf 3359031) (lf 3359031))) (node (node (lf 100616656707719) (lf 756688305382555672) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107668906181) (lf 9150485880549023481910) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449960491) (lf 96768432144426) (lf 7449960491) (lf 7449960491)) (lf 3285391)) (node (node (lf 11879686309) (lf 7822176178857304195102) (lf 11879686309) (lf 11879686309)) (node (lf 62127843418129) (lf 8855446078252865290324) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057856721) (lf 828753601907441700) (lf 132507057856721) (lf 132507057856721)) (lf 900827138461597726)))) (node (node (node (node (lf 1335431) (lf 900827139401121836) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 1080950779504082974) (lf 1450033) (lf 1450033)) (node (lf 1080987069898621072) (lf 14161412144) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8121131093) (lf 936849888569327652) (lf 8121131093) (lf 8121131093))) (node (node (lf 43433863553039) (lf 1080987068958376032) (lf 43433863553039) (lf 43433863553039)) (node (lf 9076626847213796245654) (lf 900812289551695912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 17181597756) (lf 614427) (lf 614427)) (node (lf 1157561459784024256) (lf 8781587024572645507120) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1261056275853262856) (lf 9150404794865009737744) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1613893) (lf 864791188308672558) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 90169483231246) (lf 16577798375) (lf 16577798375)) (lf 3408201)) (node (node (lf 101716168335525) (lf 954846689523777560) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 954868679756578880) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175177901) (lf 127555295051826) (lf 16175177901) (lf 16175177901)) (lf 3383707))) (node (node (node (lf 10134560903) (lf 123158389325870) (lf 10134560903) (lf 10134560903)) (node (lf 35737416572945) (lf 7600959365160463040542) (lf 35737416572945) (lf 35737416572945)) (node (lf 729111) (lf 2097375) (lf 729111) (lf 729111)) (node (lf 16712130743) (lf 8781695104366632828964) (lf 16712130743) (lf 16712130743))) (node (node (lf 927828394321764486) (lf 6198817656675055681552) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1116994424628641944) (lf 9150539916047970631720) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 193520556769360) (lf 97865662087176) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375385) (lf 1062977067757174888) (lf 3375385) (lf 3375385))) (node (node (lf 10551816850382935736334) (lf 1008885487811264528) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15503794375) (lf 954873077803057198) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820872) (lf 792711603769704462) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3391829)) (node (node (lf 8560118009301034123428) (lf 9150449835259330035736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322920480632667160590) (lf 1008916274136842312) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131957436268750) (lf 15570108476) (lf 131957436268750) (lf 131957436268750)) (lf 107212048007184))) (node (node (node (lf 40134926082057) (lf 1080971125838446656) (lf 40134926082057) (lf 40134926082057)) (node (lf 1080969475564863656) (lf 9150593953745941037086) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023623) (lf 1004417077253636134) (lf 2023623) (lf 2023623)) (node (lf 141303956283609) (lf 1153018273038991402) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 114908697059465) (lf 7379454313390888255504) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 7822239236948668891180) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 6494001586253917896712) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 140753326932028) (lf 3211559) (lf 3211559))) (node (node (lf 94569275629730) (lf 7084261376612771282968) (lf 94569275629730) (lf 94569275629730)) (node (lf 99135754527523827993837576) (lf 7379562420672666271798) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136905372803241) (lf 127554355527716) (lf 136905372803241) (lf 136905372803241)) (lf 3195235)) (node (node (lf 59926403964965) (lf 8855392002071987912728) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523155985) (lf 1117005965339246668) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488242360368) (lf 134154378182736) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 927848735823216664))) (node (node (node (lf 2885804043) (lf 123156241842252) (lf 2885804043) (lf 2885804043)) (node (lf 105015777091763) (lf 927833887449923624) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564368585) (lf 1062965522348212272) (lf 14564368585) (lf 14564368585)) (node (lf 17181868268) (lf 7010564485504485965872) (lf 17181868268) (lf 17181868268))) (node (node (lf 3691241495) (lf 9150359758868735950864) (lf 3691241495) (lf 3691241495)) (node (lf 175926223011888) (lf 9150485875051465343020) (lf 175926223011888) (lf 175926223011888)) (node (lf 15906709733) (lf 1044936277747367944) (lf 15906709733) (lf 15906709733)) (lf 3277117)) (node (node (lf 1035927981128999074) (lf 9150341748868272947224) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035209) (lf 1116992771199696950) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 129753781469226) (lf 15906726059) (lf 15906726059)) (lf 3441009)) (node (node (lf 26941189349415) (lf 774706000413687838) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 14161084424) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507057660081) (lf 765702100633337892) (lf 132507057660081) (lf 132507057660081)) (lf 1008913529518686238)))) (node (node (node (node (lf 1597579) (lf 1008900885470511148) (lf 1597579) (lf 1597579)) (node (lf 35737416622121) (lf 7600878300367170224158) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 1728572) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 936838887815741476) (lf 16712114405) (lf 16712114405))) (node (node (lf 81604190059559036492267526) (lf 5829855753602429288464) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 106115288719513) (lf 8855337967672552390696) (lf 106115288719513) (lf 106115288719513)) (node (lf 14899888330) (lf 140751649882174) (lf 14899888330) (lf 14899888330)) (node (lf 3293443) (lf 8781713125362212110384) (lf 3293443) (lf 3293443))) (node (node (lf 12416393353) (lf 7822284257551779889168) (lf 12416393353) (lf 12416393353)) (node (lf 97926681115941660810297348) (lf 1008906378532012078) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 97866064740366) (lf 16040911047) (lf 16040911047)) (lf 3391821)) (node (node (lf 101716168335497) (lf 7084369463003828371480) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124504285802504266) (lf 7822347334334842257472) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584211023) (lf 1507388) (lf 7584211023) (lf 7584211023)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 900827140072210486) (lf 11208351879) (lf 11208351879)) (node (lf 91882494649641645491191848) (lf 9150485867354883948574) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12618104419557378146326) (lf 116010826104868) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898505) (lf 7084261372214724771856) (lf 44531361898505) (lf 44531361898505)) (node (lf 12752142506) (lf 864785690750468140) (lf 12752142506) (lf 12752142506)) (node (lf 140752589668568) (lf 114358336749576) (lf 140752589668568) (lf 140752589668568)) (node (lf 3490073) (lf 936856480001851452) (lf 3490073) (lf 3490073))) (node (node (lf 999903581552427150) (lf 8265069165716397735952) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 15503777927) (lf 116553870311470) (lf 15503777927) (lf 15503777927)) (node (lf 132506789404873) (lf 1062927584633257998) (lf 132506789404873) (lf 132506789404873)) (lf 3359063)) (node (node (lf 8560118009301034107016) (lf 8265042148516679974936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 131405666967695) (lf 8265069196502723313736) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946281) (lf 2097212) (lf 62129856946281) (lf 62129856946281)) (lf 1080971122617221136))) (node (node (node (lf 110510650499207) (lf 927851485340483656) (lf 110510650499207) (lf 110510650499207)) (node (lf 8855301943827363070096) (lf 7084324435803647606824) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777753) (lf 1004417077522071594) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 1071950177185005610) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 936845489248256136) (lf 8264898028930557345808) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 4228243487) (lf 7379562415175108132908) (lf 4228243487) (lf 4228243487)) (node (lf 1925315) (lf 7231889363602151653384) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 8707908145663846449220) (lf 3162411) (lf 3162411))) (node (node (lf 125355869642914) (lf 7822131139562495524888) (lf 125355869642914) (lf 125355869642914)) (node (lf 128106595147973) (lf 8265006136212335362102) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 96768163708966) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309929)) (node (node (lf 59927477755949) (lf 9150666008041444212760) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192783) (lf 1080987063388209228) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107217) (lf 134155988795496) (lf 132507192107217) (lf 132507192107217)) (lf 1080971123154092056))) (node (node (node (lf 11476787339) (lf 954876383787122766) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091751) (lf 1116985074618056744) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272217) (lf 116011228921918) (lf 15101272217) (lf 15101272217)) (node (lf 210014640652350) (lf 1044936280431722544) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10268893319) (lf 79169937850384) (lf 10268893319) (lf 10268893319)) (node (lf 141300197695665) (lf 1080958476085723180) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443613413) (lf 1044909887320457224) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 1384489) (lf 7379472332187444281368) (lf 1384489) (lf 1384489)) (node (lf 8560226109437932765320) (lf 8265096208204882935862) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071986469458493610) (lf 11811651632) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3252619)) (node (node (lf 26941189316623) (lf 774706002426953758) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858284177) (lf 14966439950) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419117745) (lf 9002776810074652622884) (lf 141303419117745) (lf 141303419117745)) (lf 774711505823563816)))) (node (node (node (node (lf 2483101701) (lf 1116987276527599660) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 9150404802561591132190) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544200349672429731908) (lf 14161674320) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1117027414004498644) (lf 7674728330355460833316) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 113809185431687) (lf 7084234350616960499728) (lf 113809185431687) (lf 113809185431687)) (node (lf 136901614297241) (lf 1008898681950797864) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 1071984268823871592) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 101167015624754) (lf 3514795) (lf 3514795))) (node (node (lf 972878684850667656) (lf 900799095412162576) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 125357748953282) (lf 105558217064494) (lf 125357748953282) (lf 125357748953282)) (node (lf 9076870068535266164902) (lf 114358739402766) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359055)) (node (node (lf 128104984289445) (lf 8855256894083166552088) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535523106831) (lf 8265096213702441074752) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 15570763880) (lf 7449927759) (lf 7449927759)) (lf 734170311808974864))) (node (node (node (lf 7305658333200028598407) (lf 1080971125167358006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 106114751766673) (lf 1116979577060163614) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023641) (lf 1004417077119418404) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164312) (lf 1044936279760633894) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10035389090457605750792) (lf 7822131135164449013776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362575917) (lf 954857684640055340) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 17180983304) (lf 843843) (lf 843843)) (node (lf 3473695) (lf 1044949469739221052) (lf 3473695) (lf 3473695))) (node (node (lf 352291) (lf 8855391997673941401616) (lf 352291) (lf 352291)) (node (lf 57729796874311) (lf 954876376337989678) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608430249) (lf 91270471270436) (lf 128108608430249) (lf 128108608430249)) (lf 3318163)) (node (node (lf 11611234443) (lf 1008889885857775640) (lf 11611234443) (lf 11611234443)) (node (lf 8191291231262545068174) (lf 8855392028460266979400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 134153170223166) (lf 62129856913457) (lf 62129856913457)) (lf 774702701744513048))) (node (node (node (lf 92919001391241) (lf 1008916280780783688) (lf 92919001391241) (lf 92919001391241)) (node (lf 1089971177395601554) (lf 7822194198753371848744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385241) (lf 950357389721616432) (lf 5973385241) (lf 5973385241)) (node (lf 9187586568371679461560) (lf 8707746001783609655338) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013723795) (lf 6715389541134645952528) (lf 12013723795) (lf 12013723795)) (node (lf 12819292319) (lf 8265006130714777223212) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 828759097586614280) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 9003056057440805912656) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 6346436649659320827928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128106595147913) (lf 7600959378354602573878) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 114360350015526) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195245)) (node (node (lf 11879686315) (lf 7084306415907579953182) (lf 11879686315) (lf 11879686315)) (node (lf 62127843418185) (lf 8855392031758801862734) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363537) (lf 17181802604) (lf 141303419363537) (lf 141303419363537)) (lf 107212987285534))) (node (node (node (lf 11611021451) (lf 1117005965339246627) (lf 11611021451) (lf 11611021451)) (node (lf 135802102669479) (lf 8264961092519480180776) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 130856850489454) (lf 761939) (lf 761939)) (node (lf 17249018049) (lf 855780690384879664) (lf 17249018049) (lf 17249018049))) (node (node (lf 10671546503) (lf 1080943082922688528) (lf 10671546503) (lf 10671546503)) (node (lf 140750441922736) (lf 8855364991469339918380) (lf 140750441922736) (lf 140750441922736)) (node (lf 16443547813) (lf 8707745983091911983112) (lf 16443547813) (lf 16443547813)) (lf 3522881)) (node (node (lf 26940786663433) (lf 8264916047727113371672) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 9150666024534118629430) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 127555160834096) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3449251)) (node (node (lf 61026184060943) (lf 8855211861385427648542) (lf 61026184060943) (lf 61026184060943)) (node (lf 132506252353737) (lf 1004407180038225934) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464106941382832) (lf 7010555471708161441828) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 900827139132686376))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864785697394393132) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049777679) (lf 927828389891784734) (lf 61026049777679) (lf 61026049777679)) (node (lf 1008921229322158224) (lf 14966620196) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880243) (lf 1153018272636338212) (lf 16577880243) (lf 16577880243))) (node (node (lf 43431850270727) (lf 1080980471888609364) (lf 43431850270727) (lf 43431850270727)) (node (lf 7010591510958326464662) (lf 8265006128515753967656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007699) (lf 129756532932668) (lf 1007699) (lf 1007699)) (node (lf 141303956250817) (lf 8707746005082144538672) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1261056275853262856) (lf 7822239221555506102288) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1614019) (lf 8855446056262632734764) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1153035862943596552) (lf 7047274535) (lf 7047274535)) (lf 3293511)) (node (node (lf 57727112224777) (lf 900803493190025240) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893197963) (lf 8855337980866691924032) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 12349489202) (lf 15906726061) (lf 15906726061)) (lf 3219847))) (node (node (node (lf 2617368583) (lf 109964249595950) (lf 2617368583) (lf 2617368583)) (node (lf 35737416605713) (lf 8855301933377975222302) (lf 35737416605713) (lf 35737416605713)) (node (lf 1098997070630109380) (lf 16376389748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974903) (lf 9002947946860493013028) (lf 974903) (lf 974903))) (node (node (lf 7600770206283894702214) (lf 8264825971336519286800) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 864792845495894168) (lf 9150512894450206359592) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401323098192) (lf 90169080578056) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3440913) (lf 140750643200068) (lf 3440913) (lf 3440913))) (node (node (lf 1288063580369010710) (lf 9150485859658302554128) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 5302181895) (lf 1116998268757737518) (lf 5302181895) (lf 5302181895)) (node (lf 66528037642281) (lf 8560027918612425900046) (lf 66528037642281) (lf 66528037642281)) (lf 3539279)) (node (node (lf 128105521225897) (lf 7822284261949826400280) (lf 128105521225897) (lf 128105521225897)) (node (lf 12322785372643846045710) (lf 9150666030031676768320) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1080995317913796814) (lf 12751192124) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107212047761424))) (node (node (node (lf 22541666230281) (lf 954868685058244672) (lf 22541666230281) (lf 22541666230281)) (node (lf 132503030800529) (lf 8855392005370522796062) (lf 132503030800529) (lf 132503030800529)) (node (lf 1827015) (lf 1004399485067329574) (lf 1827015) (lf 1827015)) (node (lf 141303956299961) (lf 140748628918310) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 11879456911) (lf 756683905322778640) (lf 11879456911) (lf 11879456911)) (node (lf 4362592311) (lf 7379517379178834346028) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 7231862342004387381256) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 1071984262045827132) (lf 3260709) (lf 3260709))) (node (node (lf 3020234789) (lf 6198817661073102192664) (lf 3020234789) (lf 3020234789)) (node (lf 57729796874249) (lf 1080987063388209198) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835899561) (lf 11006345252) (lf 136904835899561) (lf 136904835899561)) (lf 3490145)) (node (node (lf 33538393350187) (lf 8855364980474223640600) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535523156041) (lf 954876376337989708) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454063665) (lf 127557308317776) (lf 62129454063665) (lf 62129454063665)) (lf 107212584632344))) (node (node (node (lf 900803498022609030) (lf 113262784528460) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1499191) (lf 864783491727212584) (lf 1499191) (lf 1499191)) (node (lf 5973286937) (lf 1004407182319927344) (lf 5973286937) (lf 5973286937)) (node (lf 2097396) (lf 8781713122063677227050) (lf 2097396) (lf 2097396))) (node (node (lf 1237015) (lf 7822194185559232315408) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 7822320301741961707564) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315693637) (lf 101164197052424) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1153051262549065832) (lf 3424567) (lf 3424567))) (node (node (lf 127005875314855) (lf 7600815246673852039192) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595131529) (lf 954863182198439990) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 12349423658) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342703)) (node (node (lf 15906250925) (lf 8264898036627138740254) (lf 15906250925) (lf 15906250925)) (node (lf 62128917192777) (lf 9150593983432754987092) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057856689) (lf 747687702123823140) (lf 132507057856689) (lf 132507057856689)) (lf 107212987531294)))) (node (node (node (node (lf 1597575) (lf 107213927055404) (lf 1597575) (lf 1597575)) (node (lf 35737416622125) (lf 1116979577059917854) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 14966718512) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 1044936279626416164) (lf 16712114419) (lf 16712114419))) (node (node (lf 43432789794827) (lf 1117015865977405536) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653869361651826838) (lf 7600959370658021179432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 17181696060) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 8707908134668730171440) (lf 3162371) (lf 3162371))) (node (node (lf 153937533673480) (lf 7379562399781945344016) (lf 153937533673480) (lf 153937533673480)) (node (lf 46734412161093) (lf 900819985864507438) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 91268994875406) (lf 15638257863) (lf 15638257863)) (lf 3424585)) (node (node (lf 101716705222823) (lf 1008889885857529880) (lf 101716705222823) (lf 101716705222823)) (node (lf 100344827939109294114947140) (lf 1008911876090331200) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906676909) (lf 129754318340146) (lf 15906676909) (lf 15906676909)) (lf 3408255))) (node (node (node (lf 11208302727) (lf 131954482479150) (lf 11208302727) (lf 11208302727)) (node (lf 62126769446953) (lf 7822320294045380313118) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 950352990869733412) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 8781713118765142343716) (lf 16577880247) (lf 16577880247))) (node (node (lf 927828394254614662) (lf 6346391609265000529936) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 9150449853405433495704) (lf 8855446054063609479208) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 141302345441489) (lf 12349145096) (lf 141302345441489) (lf 141302345441489)) (node (lf 3408153) (lf 140753059119208) (lf 3408153) (lf 3408153))) (node (node (lf 122056462221454) (lf 1080943082922934288) (lf 122056462221454) (lf 122056462221454)) (node (lf 13490512007) (lf 1008916274136809518) (lf 13490512007) (lf 13490512007)) (node (lf 108807751488355205487820840) (lf 1153018271159943182) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424597)) (node (node (lf 8560081976655523119240) (lf 900803493458673688) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967755) (lf 1080973869248512072) (lf 131405666967755) (lf 131405666967755)) (node (lf 131957436235982) (lf 15838576700) (lf 131957436235982) (lf 131957436235982)) (lf 954852740864573456))) (node (node (node (lf 79791760605864921497911300) (lf 1116998271643877440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1080961228892078224) (lf 9150666011339979096094) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1630359) (lf 1071979318001647654) (lf 1630359) (lf 1630359)) (node (lf 141303956283577) (lf 882798990016872490) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 11879456905) (lf 756683907336044560) (lf 11879456905) (lf 11879456905)) (node (lf 34638307647519) (lf 8264961094718503436332) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 747672308961034248) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 140753461166140) (lf 3227943) (lf 3227943))) (node (node (lf 1026915284316102818) (lf 7379409281792660979736) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 99135754527527676485877768) (lf 864791189114060854) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789159081) (lf 129753378816036) (lf 132506789159081) (lf 132506789159081)) (lf 3309923)) (node (node (lf 59927477723179) (lf 9150539907251877609496) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412361) (lf 1008922871206674508) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312604388730732592) (lf 17181573200) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 1008895936929988632))) (node (node (node (lf 1171595) (lf 123158389325900) (lf 1171595) (lf 1171595)) (node (lf 101717107957927) (lf 954855485616799784) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 1071979318672736304) (lf 16711885013) (lf 16711885013)) (node (lf 210014909153390) (lf 101166881407024) (lf 210014909153390) (lf 210014909153390))) (node (node (lf 3691175943) (lf 819734300642885648) (lf 3691175943) (lf 3691175943)) (node (lf 106115691389105) (lf 927836086473424940) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 140749837500424) (lf 16443580645) (lf 16443580645)) (lf 3326269)) (node (node (lf 1035920284480454790) (lf 774702701878804504) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107668906121) (lf 7822347328837284118582) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 17181261866) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 26941189349391) (lf 6715389548831227346974) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901283135817486237712) (lf 122607895642120) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419314385) (lf 7231889378995314442276) (lf 141303419314385) (lf 141303419314385)) (lf 1080953531370700830)))) (node (node (node (node (lf 1335443) (lf 1008913530458210348) (lf 1335443) (lf 1335443)) (node (lf 26941189333009) (lf 7822239229252087496734) (lf 26941189333009) (lf 26941189333009)) (node (lf 1728659) (lf 1826876) (lf 1728659) (lf 1728659)) (node (lf 16712114389) (lf 1044925280483246116) (lf 16712114389) (lf 16712114389))) (node (node (lf 87420906365067) (lf 6346364587667236257808) (lf 87420906365067) (lf 87420906365067)) (node (lf 136902151184567) (lf 9150485872852442087464) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1071972723750453328) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 9003074054247129382960) (lf 3326211) (lf 3326211))) (node (node (lf 14563877001) (lf 8265006115321614434320) (lf 14563877001) (lf 14563877001)) (node (lf 97926681115943859833552900) (lf 1080963973643681838) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 12349194254) (lf 16040911015) (lf 16040911015)) (lf 3440973)) (node (node (lf 128105521160359) (lf 7379517368183718068248) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285601153092) (lf 8265069192104676802624) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584210991) (lf 12752191550) (lf 7584210991) (lf 7584210991)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 100066497495094) (lf 13355835527) (lf 13355835527)) (node (lf 91882494649641645491159056) (lf 954849988058906654) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1777875) (lf 122607895871524) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 792724797909237798) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 44533509398543) (lf 7379409277394614468624) (lf 44533509398543) (lf 44533509398543)) (node (lf 1556658) (lf 900814488306303020) (lf 1556658) (lf 1556658)) (node (lf 140752589668560) (lf 127552476479496) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522841) (lf 1044942872669356092) (lf 3522841) (lf 3522841))) (node (node (lf 999903581552427150) (lf 8855364976076177129488) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1646665) (lf 123151745384494) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 140747018305550) (lf 132506789404841) (lf 132506789404841)) (lf 3424599)) (node (node (lf 10994736874783114616866) (lf 8855337958876459368472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 113813078204559) (lf 8855365006862502707272) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946257) (lf 114361960628286) (lf 62129856946257) (lf 62129856946257)) (lf 1116982327450206224))) (node (node (node (lf 92919001325703) (lf 927851487487967304) (lf 92919001325703) (lf 92919001325703)) (node (lf 1466419) (lf 7379472340983537303592) (lf 1466419) (lf 1466419)) (node (lf 6510288981) (lf 1062965521945559082) (lf 6510288981) (lf 6510288981)) (node (lf 9445854497302812360920) (lf 140748897353770) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 8855193839290336739344) (lf 1204243) (lf 1204243)) (node (lf 12953575607) (lf 864785691555921964) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 7674611221371986198536) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 1153049061109858372) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 8264852997332330070040) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 8855301946572114755638) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 97867675353126) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342697)) (node (node (lf 59927477723173) (lf 6346436652957855711262) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412305) (lf 1117015860944044108) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192107185) (lf 17181769832) (lf 132507192107185) (lf 132507192107185)) (lf 1116999920173121560))) (node (node (node (lf 13624270987) (lf 1008919579315667022) (lf 13624270987) (lf 13624270987)) (node (lf 105015777091735) (lf 7084369471799921393704) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 122608298688574) (lf 16711885001) (lf 16711885001)) (node (lf 1720442135784570942) (lf 1062950678941237296) (lf 1720442135784570942) (lf 1720442135784570942))) (node (node (lf 12282175639) (lf 927820693310390288) (lf 12282175639) (lf 12282175639)) (node (lf 106115624272048) (lf 1116987273641558060) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 1062924286098374664) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 26940786663461) (lf 774702703892070424) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262138234951729288) (lf 8855392018564662329398) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1941613) (lf 104465416306736) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 61026184060967) (lf 7600833264370896437278) (lf 61026184060967) (lf 61026184060967)) (node (lf 132506252353743) (lf 1004393985898496014) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107210014928) (lf 1153014974101405732) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 878296496611885096)))) (node (node (node (node (lf 4630585349) (lf 1116999921515298860) (lf 4630585349) (lf 4630585349)) (node (lf 62125695688721) (lf 7379562407478526738462) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308438262711230546) (lf 14966980688) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 8560172045895129923620) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 7379382255796850196496) (lf 113810124972175) (lf 113810124972175)) (node (lf 106115288604825) (lf 1080956277062467624) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827023) (lf 1071986467847127148) (lf 1827023) (lf 1827023)) (node (lf 3547567) (lf 1098979476094484530) (lf 3547567) (lf 3547567))) (node (node (lf 2080595987) (lf 7600959357463881646096) (lf 2080595987) (lf 2080595987)) (node (lf 1026937276696404162) (lf 927847081589604398) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1908841) (lf 130851414065166) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 101716168319113) (lf 9150404799263056248856) (lf 101716168319113) (lf 101716168319113)) (node (lf 61028331806735) (lf 8855392024062220468288) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449731119) (lf 15839199340) (lf 7449731119) (lf 7449731119)) (lf 878285499884830736))) (node (node (node (lf 1122313) (lf 1116999922186387510) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 8265069173412979130398) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777815) (lf 1062965521542905892) (lf 1777815) (lf 1777815)) (node (lf 1693419988264484952) (lf 140749837746214) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1225023082331250702) (lf 8264852992934283558928) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 173727132655660) (lf 1008900880973807660) (lf 173727132655660) (lf 173727132655660)) (node (lf 106994141370981130044981282) (lf 6125057697579801018376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1062963868517138492) (lf 3490079) (lf 3490079))) (node (node (lf 1351843) (lf 9150539902853831098384) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 1117005965339246638) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803301) (lf 93469494558756) (lf 136905372803301) (lf 136905372803301)) (lf 3375457)) (node (node (lf 15772000427) (lf 1080947480969445400) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297806) (lf 9150539933640156676168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856716849) (lf 17181425726) (lf 62129856716849) (lf 62129856716849)) (lf 774708756306296856))) (node (node (node (lf 110511187435657) (lf 1080973872671359048) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094058533) (lf 8264916056523206393896) (lf 4094058533) (lf 4094058533)) (node (lf 6510288969) (lf 116010826203184) (lf 6510288969) (lf 6510288969)) (node (lf 9445854497302006923448) (lf 8560226092389193351210) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1253523) (lf 7084324422609508073488) (lf 1253523) (lf 1253523)) (node (lf 105565935550622) (lf 8855301941074556616748) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315726437) (lf 792708305234821128) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1153049061915164752) (lf 3457327) (lf 3457327))) (node (node (lf 88859811084653856798556166) (lf 756688303369289752) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119311039013061) (lf 7822320307239519846454) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925227) (lf 127554489745446) (lf 1925227) (lf 1925227)) (lf 3244397)) (node (node (lf 11611234469) (lf 7379454321087469649950) (lf 11611234469) (lf 11611234469)) (node (lf 44535388905489) (lf 8855446074954330406990) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363505) (lf 17181818990) (lf 141303419363505) (lf 141303419363505)) (lf 819744752982736926))) (node (node (node (lf 1417355) (lf 1117005970372755534) (lf 1417355) (lf 1417355)) (node (lf 105015642841255) (lf 9150404808059149271080) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 17181597880) (lf 761931) (lf 761931)) (node (lf 17248952545) (lf 882802288551755824) (lf 17248952545) (lf 17248952545))) (node (node (lf 12282224791) (lf 1116971880478523408) (lf 12282224791) (lf 12282224791)) (node (lf 140750441873584) (lf 9150512896649229615148) (lf 140750441873584) (lf 140750441873584)) (node (lf 15369543845) (lf 8781532959386884407304) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 57727649128487) (lf 8855211858086892765208) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302231115) (lf 900825483691229248) (lf 5302231115) (lf 5302231115)) (node (lf 110016382146554406048989228) (lf 129754184122416) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473785)) (node (node (lf 25841409253391) (lf 9150359766565317345310) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085524113) (lf 1004417075643023374) (lf 123709085524113) (lf 123709085524113)) (node (lf 9445818463007429755056) (lf 7231916400593078714404) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 92369916100648))))))
set_option maxRecDepth 524288 in
private def p30729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bcc00d504389322962820c23305d540fe028903d80f63f7a6dfcfdd0cf236fa81dc49d08e612d281cc3fb078140de316865aa06b01240835033861e3702818c5830cc940b6250902ca05f117c1f484a6a05b0b64098502b8f1a1e2c7f8500b8de61bec3c687490d721d1c80581269b7f29846df8a5514a2093410e8d72a0533f94074874b024e1b0637f86c09b7f36fc33e8fdc8dcf1df43735027821240963a190138efa1ac27edc62b0c52136a7dccfb9024d3f5e21a86ad0f1a1cd26dfca551b7e275c7ee8fd7059a404c4ae80e908c6408c17586791fb5408e37986fb0f1a1d2435c8747024e408624184a8a0270b3414e8a530c4e03b480982e701c6297424b8eff1f961cfc80ec26120071e3437282689fbb3f746f087f51b6a09940a68d529b7f36fc801867b14bd3f861638fe11fe13ed67da878aa00736fc2508a552006407409880ff054d407616082dd14a2294c80982eb043a4072801ca551b7e12843fa87f701e60a740988a530582025c462900320271bcc37d878d0e921e2c3a38ff10902404a80ec67914c136fe52a901d1b7d407e35681089b7f12846df8130a03b407416e82a6a03b29543fa87f714a2025c462824b0436361204bc4a101e604bc04d80971fbd36fe6df80ff058e294a80dc2c105ba0bac5298a510c4e03ac33a81f704d5404680881269ff70ed42d546bf8d7e3fec17450139dfe12a452e84632025406637d8fbf0251405e2088426a02b1d243a3501381c62572808cf1b0211403e07e900d865e114a805c42d0951402610e82ea9fcf0474037802b1fbd0b6e25082db1fcd401e254873f200b1e3435c878b1f85026e07e809a9fdf025c0974fdd8c2e29747ee860b1f7a3fba801c2eb0cf208cc5304fc788ba103c7e350019dfe3ffe1738ffd8e8e3fee3a486fa9ff3103c22e80e902121ab4357878d0f121ae439681270906107a7fbc4770a96197a344c49d08e61a227fac73f1fe71e343c54ff18c4e0b1c3384fef9f96297a7f6c73f1dfd3fae31382d30ce13fa616e8fe781fe04c27edcfdb14c13f9623184a89fc719c47f0c78b0f1a1bcc1734fdf81be006a7eec4971fad3f6e10e8a509fb3127425a4fd794be3ef624e8fbc9fab0cac1bc4fd388ba3f2620784971f913f46796841e8d131a2425a4fcf86a23f36396870d8f121c32397c77d0e5d3f2e20784571f93107c7968efe9f8f107c0848fc58e5a1e243574fc39e46049a7dec4731f793f06307861509b53efe3a486be9f7b19ec25a4fbb8e8e1d243c04fb985ce3ede35c8fb58f1a1bca7d9c0f302610e261c484949eb712747ad4149804205227d8c4690219146e0388f5c8a33146c28c84529f5f15c42d44f858282146c7c24fad8f023eae3a486b49f5313b42aa409580da02527d3c4ef0aa93e9627685909f0314447c04fa388ee114a7d0c50d0c0e0a0c32286329f3f1594101806d03711d9628881931ef11bb63b286ec9f3b01b40ff81b89f3718b47ccc4770aa219727cbc07503813e5636a86c29f270514302825c9f231b2c3614f8f865a0de27c6c18f02e10bbe17782528afb16d42be4f8b865e006a7c4c145001609722bec5610af93e1e23684529f0b00ec0b84f838c0a3bba32cc659087a19827c0c03502e51dd60d9875f89e6055236cc78d0eed1a4e36c86931eb11a3e34780068dc31dd43af42378dc208da7bfc10d0d3f1a7c35b4153827e13cc0a94f7d89f23dee09f815286430c1c1904f79806a05ba7bbc13f029d1d8625f86cd0f0e1d3234cc6990ec11b2e3c286ca8d9f04fc27f81528d231b2c348875b0af91a4e34986ce9eeb158c0db4f738ad61252370c6cb0f0a1b827b5c4db003605a426d801b0c62040414746d78d9a1e1c36b4151831604fc0a884c109863daa7b8c56d0381055609f81549edf0c1c27f831c9edb04fc279814e8dab1e1436a4f6b82de00240e04f69887e0a3a7b3c00b065e039423c83789ecb1dd43814f6383323d8609f814c9ebf04fc27f81509ebb15c40e04f5b88d612ca7acc13d004e07fc0af4f578d4a02b63c686b8815702ac00480ac9eab181430e4f5384da0aaa7a8c0250a0e057a7a7ca630a522bb27a6c07909293d2e310863f13d70bac3bd877d0ded1a764f589df146a149c519469b8efe1e0434d869d0e221ad47a4c34f0862042a7a3c7710e213d1624e847107fe12ca04dc09b025d27ae7a289eb0a4a27a27a2c5290a56293a2aec5ef0ab71574260855a9e8717d41294f418466086c4c84f3f843e084456f4f3d82fe05dc6644f3b893a11cc34284b48b5f127c2d7437b86f6171c2e28eac86f739d42e08e7686eb0dec21d83749e730c1c21284fb06413cde09f84ff02a93cc60448f309e6b15bc24a4f33870a1252798c94b011a254a797c47902393cb63a08f2b8f121cb2794c37f07213c9e1c383c29e4b1e541d287258d3a1c92791c4330ce13c8624e83f10b5f0cac1e045ad8b5e132c2d64f1f88d203a478ec12b021a3c6e35c878d0d593c6614e8f1788f6047278ac6711e271afc3a487949e2307042b984949e1f140c2b285a09e1b13bc2a94f0b89961304784c0810b213c1e2c3858f09b53c16075810a9e0711a431d4f01858a3bf277fc457092e12a277ec0ed024d3bee1f68ef988c612b277bc49907c63bd623184a49de701cc24a4ef189ae130c0aa4eef81b60972776c1390291) (ReplayFast.packedGroup 6 0x1dec074878d0efa27c43c587430952120433882c102610d3623690d915b5053e4b98add069a0534570880721b22b6c35a814f0e8d436e23187488e8f188423187470e9312a424c8ad68e8f1d1c3a187490efa1e04358863f020a061c6a250d995c218843968adca03313342aa46b58822186c80c434d829a25cc5708add15aa14ac35a834d15b5435e07090d48d6b2b545708973029a1ad477f50d580f6006a869c49f0656114a385c32306fe16541a7870b07493fbe2508fee86bb0d7422950d194ba2ad2865c49d0b2a2b641f884b2a15303ac56247038afe1b8637087028e371d2438d470d86463ca41a5870d0e291c467e683488d6b1d1c3a187490efa1e0435890a8884f41d4320434d8822013423490cb086610bc08686b30d6a1dc43a487110f020d34320830d0c16109a867d0750c7942a6234804d0a5642a2866c37506e613bc2878554a19711a4295863f0f021d2435a8104a19311a4026852b218f04347d6863ea18b03a4093471d9f6a0baa36cc6d90e391c3e3be870ea187409408250bd8b1242f2860c467021942fe02688e0a15342a408650bd8b06136a85dc3c715e542e624e867f096941b6836863e9f0b1e343c586709c7331a471c8f8508a52946316847b1af630345288f18a00f401c216842b118942de316829d0cbd414e24e9052a16b166455a50b38c4618fa385d0950e151076207841ca163128423a84b4a15f109c18c8590a15b18347e350ab80963392854c4330c7d429e293852b15d54296191834ea147173c3bd877d0ed942861f08ad694bf0b3431080e908d2297c35c4695800e1cf434a4f5d82863d7284fc0e9021142760bb8d72a137083420085faa133011c0864efd85a63bf2821c63f0b2a410c3bf46ff8ab6375a355c6ff0d55425e0a6806b211a3392353c10520261a9a84ac78d0e39424e117822d11d542460a6806b19ba4236023804b12e93dc6310908c821f050c7b84105821e10b408246b78d6e0ea437f8726a11f19fc80d4a5d85a22972846c5970b9a19d47f98768a117294c37950898212421e80986f6a10b10b4215826aa1071d2c840c6fd05d94186116821511b5410e2e6876f8ee21dba80cc319084d3f4610a8dbf85960baa531c6f305d5298616589ec94bf1e3437987770d5a0bac31f8189021929760ac826a94b71e4c36fc7710dbd296610d808914af406417449d788d2275a52ad0750c7504de25080ff026d29461ad84528e5b118483046b98d721e2c0938289891e19c20a6c72d029a297c16b828893af04244aecfad0c750a2624e904d0d0610dc17e84b71de6034c0414287850e114414448c59e2a049a396ca5f118a11ac52e847114ae42044eb8a5112ba03a452a8dbf14c611a408486ad0f1a1ae43968483059a049a396cdbf14c611a408486af0f121cb4207841d061e2962528ca5f08ea231652f849d096612d484089d714aa296c33f88c514a2298252fca5f2102275c7e8895d01d236fc531846102121ac43be8743208612a2840c14d1fd312847f4507f824e41f67db82ea94b7127452a84b5096619fc53082cd14b5294612a8233118a275c52880890b2e344c6c083b50155296e6df8a630c420f147a283f914ae296452d83231e4b0dfc2ca8f250ce941ee7da82e8a0f3017c7975077893a1a2c82950759e561de2839c05100354196340824905fd3f9e207830f0835294e3c686e48feb12840798475026204bc25a82f11fcd05360a68dbf0fea297c24e904d0d0611d41568da48feb36fc531846114a61fd44eb80ed05a63f444ae9051821241943564fd19b7e298c23080e314ba1fde20784971dfe18347e847f59b7e298c230814d14a61fd43fb84a120e6257407581090d5a1ac43c6877d0dca1d0c8288eff05822974098813301c203f4037801aa0e70534838c0f3205941be31d906d8ce241ae7f987768e6b1e3439a8434a0d313d42c850679ffa0baa832c78d0d721e2c77e8feb891e3faa831c60b0c75406e24e83fd08e212c20a6cdbf029a0abc6d2901b0cfe36fc5318a6120c63d1452b855b0a4a367280dca5f14a6295480d89d71b7e298c0a6895d08d20b140768f83a03e1e3408486b90d623bf43be84830e8612a20a6cdbf14c61fd40718a5d029a0aa46a2860d1b2a097c6d18f831b0d415e12f8d44a09f125c3068fcaa03736fc82b82af1b4a406c827867f20c7231452a8a6104aa41661198d72a037297c6df8a5520ae0abc4ae8a531b7e298c23480eb0c460b1c6cb901f0f1a1b943c58671090212a43a5901b0dfb1bfc37e50578942415c23a90590969418677f87470e921e0482fc60d0c75415e52f87f70fea36fc04b88c5094203cc0988a5314c6295431190570f1a1e2c6df8a6308c20b04338848109521d1c3a48a510df6417610d82eaa0af1cfc77f9056a0b71e4c391c7710e45416607984a1025e413c82a505781c6297282ac06f0105413e2508dbf14c6294c3118f4514ae119482a8f5b0966297421f8475081e04bc4ae809f01d6296c19184350e6a1e343bb863f0a4a413a82acdbf14c611941e2840307f2298452d8a590a4a0c8c1bf863f0eee1e3438e83a50b322942829c403096d41466df8a630c4640b416c80e7056e095c134504f8cfe2982826c6830969412e2328fdd8a4a18fa6dfcfdd0cfa36fa824c2d705ed129622f83e70949411e0248cb4a08b)) (q (ReplayFast.packedGroup 6 0x53c03090f30a9e0f2456c897308c60dd418690e508da2b6c56b8499216943d6305866a9e5b3cb420d50f395ba03348508ade9e373c6c09250b5883a3cac3a084a89f97125c85b4f3f8136032403d8f3e8f1710747958741094d1c4624d830f0e221072066c9730f1603341ff8ad508ce2b5c2018adf07f22b647e586e58dca04227e5c32306fe1ab484a90b507491c961d285c90e4a1dca066c9730dca25cc0668add08c6409c7e54f3f825e1ae607c801a819b2b7457089730f163be43a1901308c61ae401f80cd21e2041a35cc97308c63cfc35c4f9b887e04ba79fcf3f12e6118c0a78497094e1d04795841f083a182c1868f9b15aa0c3c56b4f9b88ee15447cd83769e7f25cc0a7829b158a03ac79f50f181ce03a409789f0a1df0d146cc50db89f61d1a372c0eb01d21b945625093a0ea106a819c67f096d1e2e3c58f5b15b63d1456a8ad7063640ca7f7c47309651e2e56e878b212627c486d8adb100e20246cd809b01c2006c15580ff1fdd424e4b9846301d2424c08450ed89ca3bb286dcadd0f162b8424b897308c642de25387411e563e7a3c5c78b15b93f367e6834aa123145c0b9478b92e6118c6cd86950d732b6c848878a8d2b25cc2318497094e409435c44bf8d2a12fa857c4f10e8d42a67e28106a12f4244086509392e62b842349091a0264132830cfbb095941363a184aca07302b4807c73f09593f2e23484ac9f670dfc1d24f9f8c1a107a7cec51f0c813e6e226865c9f2f42541d246b9829e25cc14d86b89f1b165c16886749f033f1420e4f798b2a0e927bac617202d3cfe4b98ad709323bd43a1901308c63cfa7a8c4f1063d3cfe08489729e7b18b432e4f3386560dc2788c1011c7300c422940fb81f6006a635cc6b1c71294607b8a5094bb1044857469b88ce1a6a3c4c1431e211e1e3138a5c8f0b125c7e5477d893e3cca3bdc45d1e091dc611090928ecf127c81c4763844241820a4c4eb029115f626f857c8ebb04ec7ce475982fa3cf23abc21b1e7d1d3e0c08f50827b04f47ba415d827605720afc13b02bd058e09d8162837304f40dc41b7827a06da0ddc13d03750c4e1818312862b0c0c18a431786060c5a210c40f0841107e207841e8837103c20d47378f0e1cda380c7870e011bae3c386ea8d8b1e1c362474d8f0e1d722b3c7710acd1c663b887188dbb1dc436e46a98ee21aa2383c77d0e0d1c563be877a8de31e2438a46978de21a5a39ec6f10ecd1cee37887568e0b1bc438243298e7a0ca2351c73d0d451a8639e86a08d1f1e1434747398f0a1d8a2b3c7590acd12fe3a784be8e6f1d3425f44358e7210d2384c73b08691c1e39b843486531c1c19446978e120ca2003c697000d058609d816081bb181406e827104b93d563118f029e4f11ec85b4f1989423eca777c49d209938360a08f809bd304f47cf4cdd82863e5a3c6c29b1f351db60a08f788a37050c28d409b8942026a3b2c4fd1ea91d2624f8f26863f0c1c18f4609882a18220b8c14102e105ce0a08172896f127425b44b3893a12ca0b7c14102dd05b60a0816c82d705040b5438b86160e2a18dc30706351d1e183831c877b127c1de44b9893a12e20e0c14303810efe24f83be8777127c1dd43c1893e0f021e1c49f078509760a2825c8e17051477746b181ee3c6209ac4a1026904be250812e82671284099413785ba04da330c1410ec905460ed8150896b017c81e847b01ea0cbc797865306f10d3623d851f0302061c0c4837506f23d7c227832f065a38347008de91e323e320a7c14f12e605341a684b111be011c847806b0cfe32f2258c49d080619fc25b434d9f7a2b8424e8973029a2b7c293834d096a237c12a80470462425c6728e9308e20db425844b595c2053456f8527093a202425a8f4508d62b542ad8adb15ae0c3c18d8ed6869b3ef4570814d15be149c4b9834d11be095402382310cc201ac2ad8ce28cc311a424e8471095e1dec3be876d09660f1486585cc895f188431f434d829a3d1456a8fbd0ab62b8456f8527069a12bc6e383dd15ad0d360a68adf12e6127425983c51e8a0fe456b8ad515b2119c02685290e15053e3a4814f12e60d344b9814d11be011c56e86b10e8e33bc03584770a96197c330862d158a03ac807861715b51d1e56e86790d6325cc0a688df008e118c56f82551df608c41f6874318c242447398cdd18be1df423b835b0d62043407380eb08a618b45624131894204c235cd0a902110d3656e834d15b6118c86d874b0d3e1e2a1a6cadd029a3bfc39f878d0d7227c41a68fe915891ae656e8eff0e7e1e3407486b90e8e2b1235cc62705a61ae2875c4a1013601ec062801b01f204ba3a4cadd0e92053a3c5c8071012038408480e701d227c4250809b0f1543a609290e7891a0e9a872c32b07ea0de2871c00b01c9438607590df88c604348128ef4a01f118c7bf8efe8e9325cc0a6900f15aa013423181050d621df43a187489eff3dfc3a550dd88ee19e42a58656a1b3118c305861715b643462078497083d403e23b897308c605344038809054e18b43a38adb0822038456b849909521d0c3be86b10212041407380e9008e27c446f84a1201e1e2e7f7801a8e8f118c77f87430efa1ac408480e90dcb3fa44f8434d8dca03ac31390d0829f0ac456e814f087210fc1a68973029a2b54570852b08c6188431f90c90eee) (ReplayFast.packedGroup 6 0x3b481182e6a2fb018c14c80f71e5d45ee1908370a2af0a5c3169156a2f33e1439f5177808e041285fc14d008e42fa81bc4770a960dc2382c297206d001e3828006a2eb165c33a5173843e165c2e6517180ea006a8b7c05b00350be616b82f8a2db0b5455e516b85aa25ba8b4c2d51565459e01f916582ae06ca8b1c071038145863ab8efea2bf294c356515d805e01928adc293048a0be28acc3390c79455e3438ff6a2ab0b548a35153892e129a8a8cf130ce9453e10f80890181453628f85cca2970c3c75a5149809214947d642cf859e451e044812aa28b125415c91438ae601e40e051098c42442277ec0e902123f1c3568483015a3bf28a0c6e90dce3efc89fc7911fd544f6310863a8a9314f42a484daa143022c85083a895c3154432f4adb8e0a1b221a6c4f70e8d033606680e306992ad629284650c420dfc1918595074a44e4390434d95b60d347de8ae10c42116c55a513b8b32172a670c08b19c144463908791222144e638a863ea26f1c1c3c85135858204c21a6c0cd01c60d32899c78122634054254512f8b121d1a895c44d06f1448e07b811ca1e309946a250b786560eea7e5c48b07292b7680a84aa95af0c8c7d94ad588f61534152865e869b0d3456a8add15b62b5c7cec49708ae0f6c187878a9dbb027400d4e27806a05ca56fc52b2165237e12d86088a8f151c26d48078c16199a1c4c4ff06410d361a68add15b6125c22b80cd0712017c46f880715c2183420f8f2b0e822b7a403c0cd022a201a404c0f3025d201e40388090a9619e432c8ff70c1e185431584db0b0619a256fcad707c6129a56ccdc71aba05ec6a5438995b6125c22b80cd07122b641e28adf08f20a9433c8ff71a0b114408e4ad9819a0e242a78adb15ae11e425a837915c20cac56c83c90d6d31ae391874493e303cc08e438995b6125c22b814d1ec227c41e2838915bf42dc5704389878a033423c849708ae201c404854b07120ddc186878a871311342208447065e0cb486e8fdf07123f024f8c0cd08f22b6c24b8457096a2b84306841f1e561de47ce89f094a30f247d949f195ae033423c837906ea0cac79c8ad90792341471381871db912d62a5837906ea113479c90dc884f109c20f434d95be2b7456d84b511be0fb47e58add15be12d446f80cd069a018c02c814d04aa08c452889f101e604bc4038809019a2b160378fde94a32b7c25a88df07da03346358c0f14a22b121a6cadd15be12d446f83ed019a201c40486b1158a31ac4f880f3025e3cbc1528f61069a102c700c0a101463f7a635cadf07da125c22b84a70eaf442c39f434d95be237c0668f2f054a053411882550d6211e440387571c020d340bc8e890c9231aa86cc0f51fbd428624681249f9b0cac20544b595be428425a8fcb95c21ade22b8fca896b033402f86b1158a2b7c850849708ae201c40484a70e7e1d047f98f2b083e182c35b8ad90cce0fd425a49738ad2164235bc0cd0b2a189c33a82c105a63c644f844af805e06b2083c30d0c16405a066c0cd11be25cc25781070d6e3ef4847867f15c22b547ec84b7009211ac1e28adb15ae126c3068fcc8dcb404c08246b795ba1b9406686b711bd1b964b98add095e12b43a190130dc9432e33c8f498c2e199a35bc3e315ad12be4b9846308d22b747de8ae0820f2b7c0838f491eb611ac4b98fbd15c22b5c31090f1019a237c35b8ad5009212ba35bc0cd11be25cc1f890cb15b20dfc35b89f121b2042435690951fe60ea487bd12b0ce94366073843102620e94160904d8e461e4c33a46b781d2022c35b81089e932b6c7a481069f9f0c3c24d8fcf08393d267de8ae10c422ad656b869589360d2e306814f94aa107a083cadd020e2b7c0a784110d1a30b488f414f819a237c4b990f10c2e053c56a8049209a1c3c809834a829f25cc0a7878d15ae2b1424c80eb204e129a083cadb224625cc06688df020e11dc56a804915ba2b7c8788497094e1d2c355874320262ad2083cadd019a237c4b98adf21e2125c253874320261c3c3a08f2b225e2b5402490f715c2436434a81071e9203ac28f8f3d158944be56f8add21e2125c25387411e5644bc891c97315be43c48918adca25f03344b990f1029e43642a886950cba44b62218449221944ae04282c1026543c61e280cd11be0fb41f58add224e2b5234dc3a520b619ba257c5250d3612ba874d01321d12ad60838ab521e144a6051812e9f9b0fdc56b8ad9061e0c8c7e6841aa16b0fcc85a512788e212ca854d0a9083d44960b386310a39448e88e8ae0a2431c8c35e500d8066403288fc6690cce125427a856b0b2144762318fcaa2373cac306841aa233042488bc4330c7544567e28104a22742547f99111874a443e245866ea21b3bcc041510b815a3fcc7f5cfeb1df9442630689d6a20f11ac25c510589b6440e1c285a307751d363a68752a20318843374f1581120b5478a812a9f5b3c147d690b2a1ff01d47ae50e98d761c8487450fd9e0a3eb47aa434b88de185c80b8107061a10c41a550fb810643e60048066a1ef118c2928f48a1e7188433850e59e6a0ee41c550b586560ef2670c323074d14be29787370ea52ad604280c1043e2ad23abc8df156a09443ab8ce0819b03341e290b515ae3d1425b8ad50cfe0f7456f40fb820203ea342c4730d0a12e285ac0cd15ba2b5c1ed8ad5078a))) (q (q (ReplayFast.packedGroup 6 0x31466288abb01122392628c0932501312624f849d094227ec57d8093157d2fee7138c7d03ee07c40fe8c4918a248cc5fd4e279c4e2fec0f781f518a2490c6244e279c4e31240f690ff18a14a0604588daa07340e409550298902123c8145007891a401a93fc49d094227b455f8ac323162aca93ec4ef0c96156293dc4f70641315648b8b8f07be2e1261ecc3d18aa072c6424c5b98b6072c6475279893e127420552778b3e2bfa600c0930b3e30028c7cc590571308e60b8c2303ae301a644c14502860aea62cc071231d314e62c8c53039a322262cc1cb03ae316293acc0f182e0744603474f82761d3a8aec0cf22b949a62509269056d49ce1758fb50ce949c681182eaa4df0aec0388c8aa4db130c7bb4c0b980e303c0e28c0aa107420c77f526b980e308c0e98c0ea4d309d416f52678a2205b2932c2df056d498e288827502d931e67c8815c97df30dc5f7818718f149862658590a4bf144492ec5e31f51496e1b68068a4b3022c5fa525781d2431a918c5610afd2c3616682d3161931be9188c3718c205d40bb8183189231bc5f7523d805e05ba649c02f02d531be0178c678a2205ba5fec49f17f90816102923c97fb165c2ca8a6c954b127c539859f1549081624f84a103f7023404489e283f307e45fe81fb04092ff65fe8c6683f3300464981f918dd491626c801a9897117c5c14bf989420b7a0b4c169051908260129244840b08241028bf92466311a5fec1fd03ee2ff49198c4aa4ab064401792538a2e05ba928c02502c1491e24f84a1248d493e05880aaa47f127c25080b1017248fa926c5bd2497140c2985249804e081c9225247818a02aa922c50902bd490e24f923b8ae248ea920c5dd0b5948fe0558bfea2a7115c8a9523d893e12844ec808b14d948ee28b85b0a47314c439d86d2a46f16cc2d652358a2e1db27cacf95037148ce24f84a100ea00d4057523198f231840c28c36a45f11d47ec522d88f6197a7fdc01d1dd9078634081e08bab15a428b85d51ff548ae2cf8672a4530c8c1e783a6a44f21ac434801aa44348845d783cf1795488e1f09222a44b0f2c1e88baca4470f541f38ba8a4430f241ed8bb69eeb11bc7ba521f88be12b2889c45f06460f3c2cf84ad22261cfa90ec7930f2a1c8c80a83a50852129a90dc595239a189c826436789e20d9c3a34eab9d5639cc2e18ea883c315b427c81e10b21429e29385251525374e6ec8d810b86374a337c6210cdd378e3b78744999b092417e4cc389ee13ec3364cbf998606140bf8189197d330e661818702f63332661cde319853d3e0a690a71e9e2c2a718c46107c246422e8c5d11f513816355874a855b46741564df59bea38c40e48e04a433362431f4de38302378a90bc19b1ec1485611281471a81484e27c81549c4f145c713521188d63f62907c50d0c6545663109158a41b48341f183ed137d483645483e11141482e23084a8a4130ea423f84a6a307153c8c152078932129a902c49907c2129a3aac0a30142006a194c08501ce04ba18ac3050a0a0ca43aa8530800f001c18a518b81da188c23082d323161d5e3ab84a8a407404c8ff506188c20f9c8308fdca34b46943a0520188da460a8a4c469229147fe2348108a3fb122c1d251fb8e2a412a8fccf070cd147de200854f06f119be31d906b0cdd03f622780fd077a47d61c3801aa3e7026c86b51f18ad60e2a8f7c46d06f147b628f863ea3d7132c2a94435874e1c8c21a51e980de02a28f3cf37035d43ae04f90eb01a9479603080d4a3c71cec36451e1887e113c1bb51df89ca3bb47c8815ea3bb134c30e51bf80c246fa8edc621233d476681384a8a3af2b6c18946a181f240b2027c531009e1a843aa51d58792474e1bf83a8a3a3163433451cf8b2a19d280ed01d0d591ae607e86b8a39b0f741bf8f7986463de28e5c3f9096d472622d84651365471e23883ff0971433e22d90cf083d47163058fc6a3870c3c6e24a5594aa106a8e0c0b31a410cee306833aa37f153c2008374a37b02040aa51bb899a18728dcc4fd02a946de2698590a35f14947b847338022039231ec461235d0cee207833b0e561ccc79587350d3e1de4085833f0c7946d62c681eaa02303a480851598c4e267a210c67520d618fa19dc40f08420cec08586ad0d3e1cd43c1915886770cec1a287350eee18f28d9c481095146c633a8ff5094d46be22d8469139546b624d841ea3570da41ac84528a1f143c2868452a3530f747e749cf939e118c5f351a789fa187283ad075083d4696378839498e7072c0e88e4c987730ec63951798b1a020a638c62722f2129a61dcc3b04c231c28d0c4f92341468e24d8fc6a34307a40aa519f892e053a6d9d0271ded3646075810898e736cc6398d90a33b0a7c150918da31a466e06d80e4a31b0adc178918ca333369c1788db4a32f116c34a51958936053a8c9c30f0839464631d8d899f76129a6a8c6070e15350e302870a991719a48c782ba98e7097c6a84c7184ca350a61dcc3b1b1131061fb84b69877098c6a34c339866322c61d826318e130ce6208c7304ca30ca620c26104be31028c7c1e3021d463607280db231a19a40f182baa31b039406d8011231a0aec0e084d30ada1874332518d8986070415d518b890612044625189837e136a8c3c4711fb146161a28dc4a3070cac1f98378a3030fb4255517f858a) (ReplayFast.packedGroup 6 0x2e8c230849909521d0479591ac9f9b0ddc7e68374a5db042c5d18461144e4bb44d5531185aa2c92987c3e30d6d3cce1958f328d2b188c230869517794c36311863a9e5b0f6c1878f2d094d2a5646b804915290786017817282170784085530b8cd64c268ee81c0a60f18848cb530587b624920f0c1e10c6a4bca981c67126031e4497bc71525694bce14a80e305ae412415c82b700e2077412d8c59038219ac261861c83c307845258a1b0c461cb40718a4683c307845bc862301c6465c5f241e18932118425487411e56078286fc6230e590786230918b01c63e7c5bb410b83c2292c24c895908d2042c25487430e2a404c86f52e9865e4af286fc4690c4236ec50d82d70572413c31d8a470c161ad4335856d03c616426ddc0eb23fd07860f092e903c24bda52ec05506f1078608581e105ae0adc12d825905724bcc8568be508221ad42368a5d04e209cc8698bdf168e16b416a859f1b7529764468143168e0b5463b84950ae601e47b541e18216274424c862108c212a439f80ad1fe607844c8469d8cd611b452e41e185aa19c433a848f0b26167c09489c7010a02242d783f51151042e86f8959149628cc234849907b6129c3a087430de21c5480981e1143603ac7aa8f050c1619ac2bb810b068a0e620f0d0df12b211a4525849914660f6c25387430e2a404c3108469146618d416b82b90c7618fc305851f0d3a199c335829303c2041401f8049036a090c46052ffa05219c297cc4991fc9437e86f92f897f72fec63052fd8e163e4c26284d325f7164433552f9a5d24bde23492f316f24bd61699050a5e711a497652e993a2462c4ce50df8c6a0b5c15c82b700e2096407290df01024ba2978c29304864122974d2e9178226dc977c46325db126484f92eba04a3f92974c41102864ba41ed83c717be127c3c452e988ca104497480e9213e404c34f87430f06487c44690d70c42432431f8aaf0a3e0a4c121805302ca06ca974c46513a24b8c24c921f0c421d043a186f10e2a0e5431d92e78aee43d286fc0710106077c0ee82f7052609bc2ad806b0eb225ac46b8a95155e03a41f480490932437a972d2c113993f9e3068fe6a5c70df41bf8495093e271a970c48f02514b7696f82cd25b94b7e10e822912dd4b763108f7112de15ec3b585cea5b708a417551398a4a44e2849c60d212542b6951843321594b6610e86210b2e0b2c93952d78b32474a96ac47107e23f5283ec089059241f409552d3859a4b142168f4aa5a31dc4113814ca147428c31f52cf845e08a40a6508b85d6422c13452c781d24b1c92bc0ad1fe6495a966c2bd044e0bb2965c2cd1f72123c7f1505181d641423b5c7690ed63fcc37886711f9712047e550ad893642b2964c0e100354b1e234901ea58b188416682eb20fe1bcc2478f84a2df152423883f1065645bc1bc5257859a3ea6879848f21893a5e0568ff30252123c8794e8788d218fa64fc46924ad1c6e1f2857b0732173c38d8772993731b464d85bd193d39fe184841308a539a62bd85ca9c973ea427692609beb37d472581d3038a39a2725ce97039a392a6ffce7f1bfe075c74352c381ea00f28f0c4c909a20c842aa91e09daf0c3c2958ed6a583188452a52bf828a050414650698cce020406f8f930cd20aec2b69068a5270cbc01e528b80be4a4c94552bd86f20dcc95dc4f106414ae60158068a56f038c44088831fbd4ad622d905e926b0f941f083cb12694ace85c840909653e5e2ca90430b9a10a47cb8768a087188482146398c7210ac32052b187ba14947e752af8c424ab62ca92ab8cea416c8e950938936116c292830f21261902954c0f700ba4a9e14c811c8fc31f7c3f0801a94ab119424d830f0c1a29528eec4c323b94a9623883f109654a8e2348694a54316541e585caa3cb10048f247618c021d840af47359fe61cd491fc48721e53e6e1fc8f9b0965489624d9192a37b149c29289629d57153c03091bf035e13fc8de437b86f63aaa8edc46123b546a622c91a8a1fb11a487e4fdd88be3f727d6c4691f593f3e22c8fce8e2311643884a59859229625fec0b3247d2a965fe8aa4961b0b545865221a44648828e4c3d524493e363138f8c939f18f44e742cf81da0b3a782c46921651a5e2348f04860b0c1434b515d832245722e8c50b0ba1052623491c8827304e40a4478b88ae125c3c5529f88ea3bba35ac46d0d694a762ca91fd0ce547d61e083bf066647d294dc4a507ce1d143b785ce9f0f10447c35299892a439603b90e4a4530dfc91452979b2e0b8c6b952958d064842784c3070612133c263846d1e1137ae26c84c701c641946f5866b0cd219f430e5293899e131c2ac8cbf0aa94a462379016a51f11ac80b528d860e0c2426784c708e20ffc784c37106e601842aa4edb893e4a0a718ced91d1216e476d43c38b520f0a6f5c4d5098e3c22671c5950b3e20ba668c4991c61084e1098f70997f10048a54759997e338c3ac8deb03063342945c307061211e41bb52898866049a11ec23d05fd4a1e12282fea50b0f1481b8857a50a0f241ed8856a50b219c1e78852a5070c2c2098494a50312641e4837f234a454a8a5c3070612017c23c83729c770f1c8a54ce3997e338c70181791c7540de1838309206d490e0ce8f6ca46711ec20983090c5a03dc2294f3381320e1c1de4e2787e63cca2a3c53b0a8d)) (q (ReplayFast.packedGroup 6 0x10dc24e823d223d4c068ce823905fd446e54a8635231a16cc77784710d0610dc24e863518ee446c2ad8dd70a4a149c8568a90a23716cc88d4ed7924246bc47c4c7f9fe619d254ac49d0c6a31fc54a8eef0d0610dc238831f260227344db911b1dad4c063419364952b31fc24e8eef0d0610dc238831f266a4d2c035936526024c8454a8cbca60324f4492930111ad4d9625b85ed0cd14d2e34180d3096d4cd6122911b8472447a38fd11b0e3d3b5e4b5855b1dad4c860238cbca6030c3c0268d00a52b01ac65e4c7f98ea31da18fccc3063d31de34182fe8a3712bc28d8c758c6a4632426c4c30996155228dc51b095e272c170884d0c7a18844c7859705aa19d43c8871520bd146e28d84af05c221342d98c7718ea0bcc6408c7f1cd319a40f3911e98eb0ae403881dd18e931de31082d51cd131d663a8c7726c5463e16b934b01c9146e257851b13960b8442686212092266c4c793011f1941468a082d304d139c631d8777015a3fcc14490c49cd34a8c5a0451b8a3612bc170884d20920bdc160863d1cd2414499a8d729cd30b04828890898fb0db42ad4c7b8c4245d228dc081095e0b8442680e50e66105c06d82bb18b2146c3c48c6118f616e463e4d2b8c42053a257d295095d2fee18392830872405a257c2e1109a16cc738860b095e199c17a82f31cd24ce2257ce710c162fec2574c498c6218bc7834bfb8cce19ac178918e895f39c430582e1109a104417b82c117f6412407086210cd6316469591a1057611a4624814504ba01fc26c92c9264218fc28f8527095e414453e44af895e016c0da4bfb85c221342d98bfaa6c71e2415c4e71a52a39c29afc52526ad4d3e8dc8f6f251d3c560748f149cf705ac0b680390a3139c6170884d0b6603847388e7b26654ce699c82b8a667485497e8f9324d7199c33582f103c60ae273dce71052639ec170884d24d6229c4b49333131e0f9429382d51ee139ee73880e105c221342d98081242a4bf412d8e7b269e0bd462c8668a42b0aec15b8c5905e219a273dc0811ce20b8442682931ec249ac4be921512d139c607082e1109a16cc7348e7126720aec15c82d705e63e4c3334e7185c221342d98e6901c21044738862126be0adc7c98e7b267e4cca9afc62105824cfc695c8a72666263c1f28c61011239cc24a8d2b07624d7a93fcff31f1939c6170884d05ae49ac999898f05aa39c2935c621267d39a6208808100f62fec73482f31902447a734c4110572304c3c44bfb80f6020407084110c6a412497e82bb03821e2462c8ef124d62fec93f476b8ed639a2624c5b301063b74886806f093e302c624840b126a2ffa9b0c32f1f0d46de26291b69c670744719535fa55e27129aec05302ca06aa708c25f1c214d6e2369016a6b3051413f90d700a606aa1ccc14504b23daa1c9c39308fe0e62786c1b5035614447865357843e3dc29aac52715214d4e835904aa6a30d848575321a6421e029a7c2b905764d3616b870aa697036c15b53498112087c05f5347876212529a2c62101d243229a1c23f05fd4d06197805b06ed4cfe07489d6a67b1274779849501060fe41c5533b81160e9a758c02b00c93ab622d8469139939de73b8ead0b7a3ac20f0c1ad03c206d299cc1dd1db94cbe1ee932ea66f13ec190428185060a042295335843e2c52999c8a7043e263a998c43909294cbe1f28922a65b116c2328bbaa6573e4c994cedd057548761bf83c90b3e487433a515b865e0de2426d15b23162132987c3c9240d409607692f9204a47fa426d15b02164c3c340884d0cd2188c1339197139603847c9931998b20aea096c0ad02594c3e8ad846925e9459e28f9166a2b7042c8ad84990c42118425487430e2a4c6276ec0710105026604c8edca5f706f415c515b82164bec4cd82d7265218d4340884d261e456c30d8669082225a47bd858d12fa051c622931ea5f7042c31080e925f6275a994c2d726454c9e1e291f4a64b13f47bd53238d023332990cfab213d4c7e7799178a27f1aec89f4df79cae39340e88df6a63b092417b44af895e06d2446c4610932223298cd06310994c3e16b8681109a19a415b858904b6187297dc60b1099451e3a187151ed3118489e4eaba1ae05947554d89887a3da2257c4af00cd2d8e1f183c9126521e62bb8fca90c3022410880be909b1a04333469581d2451a085c10b0d2a41c44258ba3109a038c04b8b9f261e246234ac10b0d2a2e8c24c89ab0c6a4c4c305868d0ccd217e1e48b988fab182c89e46958faa21e4250928326321a543058461262a13243e9931b25f51a5634a93190c4611845b1863b0f02405490383db07c6217c43091f312492d8e2308499139a2ef47aa83db1b111a5616d84191f3a1a545b1488d8c1a3cb23eac7d510f3223444593148fab21e4305931908c21f5498e846d0d6a405c18392fba62a135c3d9808125f54c7635080e48fab4c6c3e987d526294c6e0758db2a6330b6c98bc83b107a4c5616c8f09a62e04c2443c3c90b3e3b8a43cc461093218d48ed93150c4618ec3c09015240e0f141f183c92632026c03d88871e12435c26884d710f2027c2d485ae910f22144438bdd0d72027c0975319894224f43d987b5082240b477986b8a62f04cc03786b8a62b0b6c4ce931388c212a43a1871520264462976c83b107a006a085d2ed01c6042c5cf860d0216) (q (ReplayFast.packedGroup 6 0x1884166841b113e423c45483cb255a024c44c441b859a1884451841b1152165482691cc8837228c1e3846506fe19fc79088a509360c3c333860b083619a439885770e320e3a790c67f242137fe7a285531bfe3c844d88621059a165433a87970dfa020496d89749e43154c6ff852507ba020496e4dff89623d144db89c706fe0f1c1918dff212a0e9c04989909bff12c47a289b708ca1cac6ff89cd09363f9a6ffc7770c4212c47a289b708ca10447ad863b0c164a3c3a384c301024cf2388c6211fe63a5c7908674872f154c1cb871111524b6444c4711872e154c847867f07ee227c88388a5061e0c7c64f8ebb057a225a1cbc0810aa60e5c7a29245029237fc29283dd0e2225ec310857b0452428a6ffc5531e8a491498389b2872f0fe4259843b086e3d149228149096226dc4e6849b061e1884166808112fe0c6c971841d0e561cc47f987190cea0e5c2c98577078219ac06391b91322083c6ff472582e60e1c2a9889d1e8a12c44d089ab0a4a0f7439289a5248a0fe47a889a68e4b12c44d58f4513420c8c1bf83dd0a4a165439280810af603329bfc47107e212e29bec3e526f7022c956537983d64dde2bb8394a6eb3c4c8795373859a086c04482eb1d2e1bca9b8c12b22424c4236cc46519c21b6431d536d8a4e18e29abc9eb0c754d2e2b9838aa6670f34794532f843602fa7a8c30f1ea14c461e683a699c30f7c1bf8ce0a37b0b544c246dd8dba1be2138c27108a53e2e1848f8aa03f495c80f42ed84520af41764553a58e154a8b7c2c9041e0baa64fc67f23a11ad619f87068c831a9406045538d6a4c442a984711e8a03a432083e50c4245bc997832b07e24ccc38b933f0c1619ac2bb933522f6147c64f803f06e60c341c9516f87ca4d2a35ac5530822127431a92830d6a322424a91bd05820ae415b80790ae60e2c586825b04b20e648b782b0a697022c9a553118aa6423c98891bca3274d5c5904711893614948c987111e5610bc3bc904aa69f022410f895d8d4a02fa109c2d50425154e31a895d0aa64dc49a790ad26d62e0a9a7c90f212624522a9c49d010203342bd855301ca4bce20b80db1cef3d3415d4553810216cc24e84111eb61254069933d0986132c2b585730ade154c15d82b91ea639da4aec0e908d24d3c9b690ad26e24bcc5c1867f00921884333810d0c1625729b8c621267e182c9b7d28f069a19aa9b6c9190c4219fc333860b13ad4d3e24e92830c6a12c4040862125462e7c2088f5b269e125499e80d101a6130c26584d30ae60aec2a982b90e1609fc7a993590eb22a229b5c5250092188464f536985aa23c29b3c77720954d9631092caa69716548e987270e461b043c98125091e44028bdc3f1065611c48bd533589ee13b41b8533388d21c54809863f021a147c01f92d4a65f42b45ca4641a15a2452083c7150e1e19040838348a6431bdc1754e7188d218841668e70a61701fc07d4f21810a164c7904f519b823d446e353018de20e3a979d0ad173d49161fc8f5aa42f071470d4f4d9e9a1e2288dd11b043a08a455f511b968e083c58350038eee095c801509ba242474a04ec09d0035296603d80fa94af0af46ca49cb85920b1458a438782e6446c4d4838713a24b644c74387a236263c0b989a90c42485c3e88a57256a16344e5838712f9295e3e886210cd6182c31d8639085a119428f907d258a26d484d88a68fa30b3431087770f0602b47f986fd0cea43cc17581fd25c10e1e16686210f9e1f4415e820f1fc6123c52b8a59010a024c45389c507f61d9c1df8333070e4b2290bc2cd0c42465421692cb20fa0af4453808112f9446e963911aa0fb086c83e51e18c36163c335511ba23646f60748469203e3ea60568ff31f51465631085930cea1e4438a863b0c16199c2e9866aa23705cc88d518d8c361624335511b85aa2c8a853c46921113c361fa85ae9cff0f2c04992d6813b03ec0b28053013a0ccc01e4e0d8e461cc211ec0fb26c105ce11e929f02e537ae28c817090bb133c26c86331cfd1c6e18583871fbd14f60d58e0d03690f0e267830909aa0c2c1e14173847a05cc29e80df0cce3e4c9374173847a1a040b9829501be4cca264c4c909a215520b9c681047a037c0b982f30a7a0ae415b81dd25f914f631a92f3047905ce11e80df05c21a04085817310ba41243108deb0a7a016438d807f00e23aa697e82ba8a7b18d4853855b0a7937ae6f58051207e004c38d485d82e608f407186810c6a21747978445089603d48f092831de63f7a42ed04902e608f406f80e305c21a040858635214e156c29e808100f64bf415d8c59261514f6206932f1d5105ce824823d01be0b84340810b02e600fc03180570a7a0aec0a292fd0e1601fc922453d81be050c038801b256e4ac442e4173a09208f434086350a7a19ac8d081b50356144427681730aa603d4797471b8e364adc54ac45b232914f606f86811f260aec3b581b503563c3429e8f2f01ea05ca3b5c1df23711c6e30692b6829f116c0a744af80de12ba37fc48b0721146e0f29216895f00ac052423d895e146c54a911b0d063bbc23885b30c6a08f438d91bd0dfd1c6e34184b7078a3bbc238919d260231dc17d820d05821c6c4c389750b2e18842bd876a8e3714948c6932109360c3c38d8f7112dd4c867b8898ca31b3dc444c423d8c6a46343418eef0b66) (ReplayFast.packedGroup 6 0x5cc4d747278e4e49b475552b38a9e1a32936c72708d205cc040909f15e62cdc80986f722dd49962df8d9aa3cb184c46f4eab82e626f260dc17d04111c9e3938ea9059a048c040807b1912306c16f8eab22ff118437986fb1eaf3fcc80a8f569d570b348bf82eb05ce083415e896f0f8618847e8872d029a3aac4bd4c1b983630649b151bda31625c28bfc2eb25be26448b7897e99c330ac88f46e988c20b148bf8ce104c21ba28d5c24723c94656293822f0b99464e0a281430569464616490088e4f1c9c96389b48e4f3aa40408975135e0af431082cd09323f8c173848f2015049639386c1024945ee0b98b90a25f051c6a2511785aa2c6a851c3f5134a39fc4c25081a6ba05940aa8543036529767c58a5ca09b0cbc05750218056006a7d0c221045e2bd256fc46515bd080e967897e8377080c0dd4f57a36643ca7a0c07103be49b40e04f019eae030276bc20f1ae91dc63b892d1259e235a35fcef30715049e35f812695af0f1c56b4ead9e82226410e88a89d531184166862101d2495c8148dff8e7e408446246398a5618e25eecbdd175e14ac54f4bdd8a4e1494546423d847a4b22374c62301da09a437490151f7e2f72670d30d0eee1e04056901517bb40847804bbd88c246425b7d0810f05234e21691168a93361465e81831aa50e5e11988ee820f14942328715020e10bc8254387845a0baa0b9c38701c605cc2a49307070e0e5c23a84b3078a42e45cf88d307fe0fe45c18ab51729234e2a4930702e60e1c1cb862108ea42e45cf84b3078a2454469937d172a0fc45c185252325234e16a8b208a930e1c0b98123209a234c2a48b3d8102037c97e92648a934c1c46983870a92038c8268b3d16de03b43108bbd0c1619ac8d08c3b04ae41425b7cb5f1bfe241a59ec93d26e62d0a2a4c38701c605cc4698635070e0e5c23a84b3260e12749418c89209a3d1406f8bdd00fe3f7c02c80f5023a0aa41e292a50c422cf45b7922f177a182c335927b2342161c0f1934118760ae47d091ab082a15225eecedd1d512ef69838bbd25b223e25dec2c5046633825b7cb6f120e0b349bd4b3d8c422ddc49e8bdd059a03b489f905108364d9438a842904c218ea469c387072e11d407b849d11a60a6408e8057250632247ef8c111de5234e1c3839708ea2cf4071904d260e12cc1e2922f02e618d42ae8bbd1f2e234c23a84b301024b3c701c0d31af9234e7cb82531c06234c166822f1dad380e1198d7c977b18d49178475096615745558bbd0a563ab449e808116063d840698221028e380a7cbc52526a92cf61c3904d260e0e5c23a84b3078a3d14952917d01c62cf446989331f2e24f259ed04d072e0e1c95280e3260e0b343109373167a4df45a14f9786fe08bc2938f96a0d34ddc3354d2b8c1a116c695504d870e0e5c7f3c67f245d3c861bf93108dff1cac3988ff30e321bfc3384ead845a14ac9694ce18c424b14216935693d703b496249c384662d1a20dc08b06fe4dc21cbc41b072e0e1c071930726e62d02441c1df1db9220610d822d14e11f460e1910c8eeb0884172472586560fd495e441b872e0e1c20d862101c624ec95a87d111f51c4612b926488370e1c0b9863501c6106c23c805f0c421c4434680df232e220404090690cce19a403d933722fa392c7c583768e23017c23c8cbf0802465c95e8881065e40f220dc38701c6188420d91971775106e1c3817301c60b34310932d0c6a295420d868d17ca412c1ee87770ef23fcc37890f30902122c36cd3770cd1106e4418881059a188436c8b7501da020481f807b1602106c95b82bd048e1c4431d863f0c16147c333866b0bd2468406a871f806a06ba388c6210eee1e0c5298ff30dfa09ac33a82e503ee2d0236cc8831102020481f807b256e106c123829902ca1dd49ae441b96020af45548f61028e14ac1108dfb1c3617c470b439782e60e1c071930717390e1e0b9838708360e5a25cc08919c1106e38f841b0aa612e436c8725211e1884166871104664df417589c325ee1bda388c621138e1c444e64725936226cc31082cd0e23022c95a8e970eed1b667f384b90cfe199c310860b14aa1b644e144b99e4212e44f587250a3e1884166871125a61ddc1198ead0c7d27ae4d989b70c420b3495a823313d512e6847867f07ee05244d984b90c420b348ca92b508760f043bb80851d2d3c861ef8f211fcf37fc9724f21866e19fc1fb8c9f063e3b0c76982bd061e25ea670c08b13151c7e2a9841b0e3e33847908621059a4dcc7f3937d13153f9e9b9908f13213c864d88f21059a022c74b8c9f0de64b344ba471f8aa6106c670871f1e420b3438886f31e820baa790c9b70466188416682eb258a1bdc216871520c64dba670c41b0aa633842a9841b1e42119419b86211fce182c36c863b0f061bf464f92cd12f13f9e33f928f225e1992790c71f19c333846ffc2330a4a4b4a670d37313211c7e33f83f7220d106e2a986210836269404583cd1bfe269c790849b08b60c3c38f8ce09bff154c20d89a5079a022c3108dff1e43268484789ab237a4ab26ffc46b083602c419b92b28e4b0cac1f8847122f60dc427d93350cd5106e2a9841b254a268220dc553083626ac29283e50c42412c3bf876f22e6261220dd08f0cfe0fdc4d0910707be269c187831f1da50e5e0b983870e4a154c1cb8dff1146))))) (q (q (q (ReplayFast.packedGroup 6 0xcc42294339836e338442f8339169e437c5c6433990be338425186b5066e118402981b707b6126444684a716a61cfc3a180ed0c46294c38a863f177a2b7c542805d05a609a439a826106720cfc18d8cf090bf33840db8e9708c2126425186b507b6129c3a18715036e014c670888d0c6a1884040885f150a4aa4755843708721a3488f485f8a5618fa35ac1b70d6a06dc6828ce110be3a5e8278b8c90bf126431a812300a6338442f8e970d1a06dc31090c707c2201c5de4e9788f2017c2008e972356153c8c1806f1ece02ba74bc4790552047422792bc90bf338423081b710be1fdc5c6485f80a6338402f885f0802014c02f84790c6a45f494581b7257a0cbc3109197108e40f26fac4992439341602981b716fe18840719197170533860718052934f118424b860d20ea4db242fc1b7218e118424c83e1094e1cfc84a86b700a611e40db872524ad1f2e1f0885e8f9310f468244ff8a4e42ca19dc3dd239a16541bf83230e421a6c243870680a73ec402985b3036e18d419d89a30c4205cc1f084a308c2481c346873f0e86199c84a87150c163ce431b851f0a4a428c4d0433b836e03a423484ff1e8a154c5bf862120961ddc84a87c906762e323e4cf4516fe12742088f5b248a12541e28b8b06fa3de227fc5b319c1014e7d881b7024645ec86386b5048e3a5c4d18053134246fc8d58f53266e49ec4d380810c1a033419084c309fe33746fa40538c4206dc3e487cb08c2091c31a888d07b6269c90387430e2a02048c690d702aa014c7c982ab23da06d27c9c05302ca47b40d74f5380c201ec8d5846d23ee460c8264e97836e1ad42309131036e091c31a841101024634070807b191203340aa92752506125486b80531d2e03541fd838b0b0615cc33582bb05723d4c9ac8f929d2f014c0408247006a3d3474b901f1ea60ae28bdc1b722f5495e5ca8e7f1641428e03090a306e9431e0858b909f633ec40db85b324ae128c7a2817316fe2f744d18a8308ca01340748621218d495e31a82b10b664b8a8bdc4a3096245ea898d09f20261d0c8988eff171946f6305933e9f6306dc7d884b11e8a26ac5449345170d3ec631a82b1036e365435a84611f62268c310849909521d0c38a80810c763d848784fb1836e1ad42308c111826020480882c122892cf60e68d688d6b05cc5c7434b9aa605dc6b141b7836e1ad41a5863502463ec40b98081167a1a345799133857a36d259ec47525522cf27d8c1b70d6a0d2c31a84a30d1a369414c8fb08e4f05cc5ea46b586961c9c23280810d6a44cc29282cd25a61d6c114916f82e625da89bc68d1b6944ce4df897f059a05cc15e917f05cd44c697c8172a227188492b9366a1df036c97e5081a04645ba836c60d1ff1410e1f384aca03f06cc0d5854302a912262409302869706dc2448727203e3aac31084b1010205cc1a58af309022da415e8fe0a03f12240db8eab1f613d5e3bb8f570f013ec604080e30c420b348c5917f05ce1cb415e8acc9d570a6407b92a9087a4afc21c805d048e020494180df00f6420400d4559a1de3672244c4b10e4e119480f904313963aac31080e924ae15643bb86ad0912123c7438fb121e60cfc89b5043a03e3aa4166917f05ce0af404091bc8d6b03a435a501f836e12c4393901f258e3aaa80fc2cd22fe0b9c3108ea9010201ec644872d057a25ec4b787c301c2444c04e8978a023404484f848325d53a5e0408e76955f1cf436941b78e4e3a5c55781b7203e0cdc7018475096618d42ad808102e6034c0a68a9f17ba08a46be501f8946338631a808119c13a5e39381b7155e0b342588e0322fe1884232901f05d6487c106873f0e863a5c38a80850c76182c96e86670cd617a406a501f88ca0cdc3ad834706824b74071831b19653e86191921f0e7e42545284e0382e62a72557c727066e18d4557855b0a5606dc6eb868d08ea12cc251808102e63e847014aaf955e1c9a1a5c4b108ca05cc071834b179d2abe258852b155e02040b98af304424b4a557c2cd0a5611943ad4a57a2621bea3adc6210b0218fc24091328b03188483641b7836e1d6c2c084a302e625922c0c6350e4e0cdc0db84b10ab616023adc0e90e4e1ad6232901e8b0314ac1588d9c8ab303a4232862124ae0b3446287770d5a4314243863f1f621ad435d41b78e4e0cdc31a81b70d1a156c6eb85250a562abc754896a836f1c9c31a92c70562295c7558da50b660cdc31a852b1b3a17bc2f885d90bc6366c6b98da11b3e0f3c1ed8215044215842c0875b0daa1ce40db85a11ace0b342808d970ab249f415984f31875295e0408a5702991c9e39392d108ea410c9548123167b12c459e5043a5a21c9c23a84b307f20f147a284b1094602040b980e315c62eac5d78a8d17ba2ea4110845b20854b8e3468da49e1b021478652df81da0b1409552d18e4e18d404080e301be01ec64492dd25a205cc95b8af308f23e2c15e92bd0802034c5ea868d04523a12968c72725ba322403d80df01c6020431a92d108f23e2c95e840119c31a346168ce0a5a31c9c96892dd991240fe08a903f18264a0a968c72701c6118496e8eff25a212a296ec4610c6a1cfc3a1874b0e2a1bf431082cd1d2e18ec17580850c160834333866b01aa17a434652db859a0b9a968c49917554b366f185cca56f05cc5d647278e4e4b1c7a284a324db) (ReplayFast.packedGroup 6 0x3652349c6930eb91db6288876ca6b30e341a18312a6ab070c2c8534584de05b21f7c5b7073e0fba47bc0b7073e23da991c12f05bd48c62db92308237046c1b7806a8cab19541b4855a8da71b4c36d81b982be00140dc53078d0219a4333932305ae4bf66a19318a06b119c81a52af805647a2620c67f1881445688a9224a55b0b3490e821b14c541463139050a4e70f2c956521999f60d1475d48fd91fa08b41188b2491fb23f411788f0a293002c00880a89dd716f42e18eea9e4b0f2c792511387964aba832c13f02820a7c0d54fbb88c24862702ce05017d3d469398d4480270054009800921ad18de2308525094a3eec31b4ea189be141c1a385c10a612aee271874f06261c04366442d9a8e07146b44397872e2c5a1a7c42d08620d3a374cabb0dd22af255dcabb019a18840db8ab720963a843c08ab31f5636ea0dbc0cd0b663d1495281b69d43444c97e4e9f819a16cc31a814d049a4b3c2938f511afa4a942ad4abb8c421cb455f46e9820e1ba455f41079eb648442d98683019a041c55b83ff07e206de46d8251260d041e9088683019a3d6c1e2846b0822127431084650a4a3a7c4b781070f222aec4f681b7059a236c1198f4a957703cc89a812f092a19d41d8859515753a7e7ad83c508d61884889810713da1e447f48ab3058e19d42ca8abb07f2452446d4e119d3e3844750423f85460bfc11f90650cd14d060799334a45b307460f8494a25b1284941506585460bfc83285e7225a48b299ec46109594cee84a8ff307514cd682a812ea65f0564105453f8c5618a426d8fc10a7d4a767ae800902dd196e23d865a9c1f009c0fa815e9bf337e4707817f1bc949ce6b981851b391dce313826a88ff12641f184aa874b1da43b99095202a12ac256847f08520e92887c2cb22e94026170805287570b0c80443a987560ea4217910e9f37027c7cd5079852a41e282dc67520b60eb2755c59f0596086c939412587ae3aac39f929d024919de0958129086210cc246848f075a416c33b532d806600dc229811921c611bc1554add95ba3e32981c2a1250d48b6151922c9ea34c0c560470d88d22ae47a888db2172423c33f846b156e310455e830f1576126c024870c9ea34cb483b80cc956b2b0455c8f45156e0f742928ab512de4cbc55d83f91ea14cbe23283dd0c420c8c19d8f2501ce03a4160813113d92ad67a28ab708ea2ad425983f915754cb61708fbd09622b0c02989ed0c422ae45608f45156e0f742928f5108ca0fe455d832306763c9407391349ea32adc55c8f5b1ea22af2983c23326072aec2d685951b011ba63748ab323b64bf67f489ec99bb15b466e46e98dd24c0c06646e98c461ba44f684a125fa25bc075904f157a10447a682b905760b0412b826923b21b9c240879121e54bf6230930725fa1de2983cf7901c62af2981d1db13da4bde25082d9205a11148a251dba3b625bc3108dff267e0b04972c60b0572316433551dba3b64bdc4b792e50e824bf679580e31ece2af297bcea901994b9623084a909322ae2970c11d05ee00bc0c8816ea3b7038c55e860d01c62af494f91db157d3c8e1668ff3015a3c8a7fbc6791fed3a5e0958129085a3a5a755d095015a3aaa670c6bd19c24b7639184290755049625584ad08fe0492890c3d7218e1cfc89042ad855a0aaa96bc3cb25ad434622b90d091bf18bc46f52d388c24cb2912c45924494ae606292b8a3b3118c8ec4ab587962ad288cc469223103f607c80fca33f116c8cf44b588ee12d277ec45d1df942a622e90a88e1b0f1c38652d18c52434a382c46f0e09487616a921c8e0b19f430b8704a57f0b342ca9274918b03b4462521d815a4afc90e512181160f5c94484ad090611fc214812922424cea092c42d02494afe04492e0a53b120c2554125811604941d451f7a21647da802c2cd20093c8e094812b091e3c8a945c3e9243d4a261eb84ab218e1cfa93ec45f08ae2eca93ac0ad1fe619cc33a848f2511408e16686f30df6408c7f9901523663c8a92bc529253548767f980ad05aa3c8c8aa52098c56197a8fbc73f095547b68138efaa39b14e432f51aba372484c335439984b60e628c6c8d900922a5a8c1c417082a09728bdc675085e4a728a3c60b0f0944c63569013015a1d0c898513985aa165c81486730f2a3efe80a8fbf22633f9424190c49f07118c07482d31f05231631388c4a223152c1ba4add95ba1e52873c04d21c1196616a922a8a7f14fc32c50c7a12a02b4045812b025210c487350b381d204aa7d4c21b12153d9e2308f669eaf11847ab4dffa05203a423086211f5237fa753cea7068a3aba851c08f0b3a12fa850c089265d3cce1fa8f32a12f118484f5075858a0baa093c0e9024d41be1f69348a09b089c05f504587da12b280fc4610c420b347d8d147095212048374c7f98fe1cfa7cfcf9f121e0fb45c345c98a4a172226cc4c709b218727cfc3e907ce24627c9c4150c393de6306930c9ecf125c7cf47f788c21fdc5bb4f5387d2012484b4eab8116428421883aa9d2f120c2534ce18d7a02b4391873f24111ad619887668c7314d41ba43398c1a454c7dd863880a7014c0db83390d6a11946708b8f08ea12c42598b91078a0fe43108b8b0646165489c91108d6b0ce40db86b51e8a05cc5bf4d05888a03d48224ce1867205ca56fc2191ee1217e2cf8b24867f)) (q (ReplayFast.packedGroup 6 0x128c1cb844908864c5c31a868d200e39a4495500788c20e5c30f933d0e861c548318666925724ac7e4cb7307922daa495c3c5107620f45b583e321d6242a1cbd317072e3f2449582ab25c53f264958b79072e4ad45be4ac5a2fe0baa1cbcfc914364c5c5ab883b107a401c9158ac5012e0e5a915d31724564a06126808104a548ae079847b262e20ec41e82a5023a025c06f805704a201fc9764ac5a00e11ec7e48a1b01e604bc250883b107a3034229803701e62b140975007a00e2ddc98b8b5712562de477f874b0dfa4cac98b8b5705ce0bac15e8ad101020e5a803c99d08223dd430b830d12562de42318fc91436128424a837d0cd615dc27b856b16d6164424c80810952242c3a083e326011fde20c87f69f932dac98b8b5712562de4915899d01c62ddc22b8fc90c1619ac2bb80df1dfe1cfc7918085059a3bfc39f92750b261d043788497107620f49409007264e2dca803c3951f96401a915d31716ae0b344958b7920db118c808492ba62e2d5c915899d0f1e286c495867b258e2df2495c78f14364c5c5ab82cd245626747de921116fa41b45bb478f9f7a2df424e9317107620f43108f0905822c5c3c790f31cb212042cf8fa316e62ddc2088f5b1de64d1c35c93228f1f3ef45be8621245626743c787910de21c54781892b0c162ddc947866b1eb60c342bb83c507262daa915cfbd16fa4d9450d8f19058203cc09780e3162e037c0378b7725da24ac6958fcf0eee12045b98ff324554d967de8b7d09464d92962c0e925894cae1658b168adf15bc1c55321a0264c8298bd31714364cac5bc868926db2df49b2c17316d54cae25182e116d6042c99550d388ee434a9aec31b1b814cae8058b7ca6330a8c97dc47b00f64b4695e80511fbd4af686c811ca56b038c3fb52a988ee0de27acc3b50b591d760a28141050d06e62848565040206e225dc6cb0daa3d6425d875c88370b34074841a9cb3188433a4cd79cb20d1466b52518c423eea70ec3451c391086165859f0c4210828c8cd651aea072c6a049218b2e24848c8523f8b1a19e43345129a3061252812c217265d3f3e07a91289f53430c2544fa38c1a053a7c8d2d9036d3d2e1c785b506913a7e48d8ba7043e2c9a74ec21d046623fa704cb4b043625121cbcfa9072d34165c88a27119705cc5d34771922208c45c842238ee203341118a890456232a111c223044a2462560c8b502e6244203bc07701512afe07a8e388d7f1afc24a4ab58c1a0e9a49fc0f11a090ebe79a83af071524ae31092b48e1b17d412846e98b2e167c57e41b7957e041e0db81071e762b0a083c1b7020e1c344b741b79572041c4b78ac11f7a2b0c55a88db07ca06dc9089187157a2adc29280491f9d06de083896f0d061ba2083c1071f7a2b0a083c1b7020e236a0dbcfe71569041e7f3892b15662b0494f80cd058e041c0db8ab6820f08cc0838abd08b624ee2928f4a92572b0423a8fbd15863bbc74f917d156e03dc23a8299023a00fc7f38ac1020e2af49588ab8922b11d495449078aae15543168fa291f3031c09748bd84ca3822452c2611c21098e70582631d3921e697d801a8f6300749288f911dd91ebe0fb85a08c6f188431b43a7874e199c63d866909ea18743029318874f0e9c48a887918f624fc47c8907114a0e9c48a87b10f5e1a0c49d892b204a4c5445e48f991f20e9c8c78914927b0a5482448f9874e245443cd071117a31ec49f86830d0224ec49e846111f221e43ca9015240a24aa43cc2d510f142d61f084aa98f70e9c48a8c7b114a0a8c85a91af85ae19f417d50b5874e402c48a4c7b874e245463d900b8cfa19a4333860f0e164c6263dc3a7122a4d948058743202603a463d893b08c60422805c92b18f64be449d4c7b874e1a2448a4879874e2454340867d127a31ec49f43a7a6ba0e9c43c4fff94ae0ba2499c4631ffe12a21d3c3a7117a128c49581731f7a24fa490d2750de50e9e1d3900b12410e9e7de893f074e24f47f48907254a24ac49982c722260214811c12f01f203cc072500b9f7a24fc7f48907074e24f4311904b0eee3fcc311936c874f3ef449f908f124211947f489070c4642e4620892b087e11d449983c7026204bc452832306fe0b0404280eb074e1c8439187070f2648fa7d8c21d235d3e6601d816e99a30a947cc4b6388ea12ca473d33b0e7d21e643c892b127612645b188a518e222f4668893d1e4a0b9c15e88e70b1a19ac334860b0cf224fc31084611f613c96379902320163fcc144c42b05113346495849907c212ac39f92750b2e23e2638c2dd1e312d8e49d846310f23fa480888bc90f324ec4958499120e189c668893d10f2229423180eb09521cfc3a58a531fe61bf4135867505d607dc47c487992561ec43d78879078a2d8c1ed892108f20cac06f92bd00b2006c38d806f216921e6483892b01be21e449f86790cd2199c2c6932a90f3189c24c8461177a31c4253860b0e8219ac378887899a3241c668893f127624ac313936f08aa10a4231845f1e4a22944908933093e1ec43d7937101be460c3858d0525a14dc615d807126e219ac0f18082a6e31ec43d782bb00e2322c32793671fbd4dbe49583e10c4e1264253873f1fe64db688788f899a324ec49585b30c4e0b8431a868d100e33429b3c0f500b23cba9b2c2db11794d8e12c80e4a6bb0b2c47c5297a52e) (ReplayFast.packedGroup 6 0x86c3b9897f04a2165c74d85ad0f1e4dfc4ba478f87d61cda3b9d22f0c42423c4ba8c4112f225dc0468ac48c831dcc7f484a3036e021c7de878f0f4223b410d8641078a0fac25b867f16151e867de8fe90f1e27fc25181b7059612c44908b0a8f1f021c25181b705960b847f4878f00a612c44fe85970ec11e3e7f484a3036e4b643c787a1258e22ba3d0d2ad043627f433f8d848f1f188417084a3036e083412892c5188222bc75589f68c8327fc4768089243a01243204773819a1a0c0819211231d1536316854d0536197a3b0c62126a6396239bc2cb1f610a2e317825b05151b9e14a91228da3189c7e446a39c1a3fb2300c4750d163f622e6c6ad206915e607691410ee5148623184ad08631d0c1d4d0131b210c96163910b14c509a61ec826884ab3fcc84a859507b245ea043c087064a3d1412a908f086222bc638852284ab4a9484784a304aa2bd42908173271509561d48f45211e127417082330a4645f412a8c0d221909a616682688a4743bc994452196c60f1425189fd15ea2bf478c8c7110121e3c1608085036e189c37492aa8863128c7a28fbd0853238c0b988ec87534a7c0664325810e202c4068325125627ca192cfbd15da128c57142698b2a0ea40458676812b09446c24087a70603340438975064a2bb41348087094602545759383019a12c4470821b036d0c9604380951e762baa134d2c513e63fa45638133858e416c1754095810e4e0c06684a31f7a3e445764087a7064e2404a8471019a3d149528979112e08cc25983c50f7a1f044bb84a31f7a26040b986210b2a252419387910f261c5437387230ede474c7d985cd25424654042808d010e10c421483250a4615e4097813301fe0b044b8930d0ee61d841344095a71211c49c184a31e8a461c95284b31f7a033404a8f9115fd025606683c5012a08cc2d981b7248209449c08d80864f443c0db409591c6239447681730c42165445780951fe643dc99d40958c420dfc3bb87130ed23a1c781860b012a120483440958c16148c29080cd0b2a4654457862106fe1e943d091010d361e443c98431064e1b9c39191d3010a04bc09980ff0582237413582690c0202542b3c5770cd502562ca837f2542087470786cd0da21cdc35180950acd4e269c1908f27114e2e7de8b0aa7133d1423884b3078a4a942518afd11d603340db82510dd2023410d8f62a7074e0c9c3c4711ddd4e1625189770d1205cc4c05383901620349c1931513e54e0e251868915da2b8e0b98ae2a7030e6c374441b8646106a874c08b07a60c8c07490e920694df6476821f16154dee4fe89ff0a4a27ca9bbc141027e06b29b9c36d08194dc631585330cbd1e1e0758786a0af361c82b8d949c7b0b5c17d4e359c7a061471a50c1809a430269ecd3d030a357a9b7c1831a794db620b841101c94d9619684f1822a3ce41bb431d88de3dd430b865709e2437418e535d9a82097c6b8532b88c64c9e0759098a177012488a43cfa64e0f3c85d532795d20f24571532395ea0fdc5774d3f86461c2259ec5690bae16420ffcb3d03fe15dc95a41ff83fe34fc0e781c31e6e36a26f5c45304fa37aa98bc5030a621d4436582010e9d2aee0c08abaa47317d46a94f639a2636047ac8d7a83ff34fc0e481cf167a15dc0e192b51aea3d8c0ba819b033a062c6588dad1ab62aec0ff8d1900de031c0414abb8a0e0d1400f84e715761d3c2bd92389ec715dc59e9311256934fe59e81c31a7e359c6b481d51ec63592988c1c31ec14c060e18f3682c30094283818102c14bb6016811300c94b8e0698250a56b34fc6a781cf1a8d4a2624e868ca45748ac59ec1d7167948ae6b681cb1b5d3e962f38fa4a323069408a82b0a1d7113432b50a7a14e10b68759191038e10b2901cc0d038a30128a7c33700cd43ae8538d651a7e07446b450a7a342418e83190a71ada071c6d750a783aa07246b450639aca35fc0e78d74a04f117407590271dfd0d3e1a79034a0b703ac853500781364352734c0eb240538361669274993b038c18d43a98d821e5c35e8723011616541d44ae188ee18b414d8ae095b72b6c09c4b7d859a49d45314b79885604325bbc68123a12dce35c845296d74874352914e96af11ec5ab48e791ce454a5abc2a502392c5e10d82e8958b167c191837f20b5286e3739084933b086c562490b86fe242a495cb6308ea025c85c80f3025e3804204490b9c1a4c4241ec5b90b86327241dc621221d1fde84381048e93154495440c1845a030230fc337061e0f7c9ae4557811204a616a81288a8b143c2ab43c19ee619a21cbc3970c3e4c5c5ab883b107a24ac50d82cd162e1fdc5be8b6b16ee3bfc39f8ff325fe26742a283c11215151622484430102447c32392fa87834c5c5ab82cd162e0e5c30f87f716fa2dac5bb8eff0e7e3fcc97f899d24ea164c7918085092e18a431584a3089a110c21e883b107a02c49448b730efa0f043a48fc109b61034335854509ee3f7c02c837696d7038c836899c8fef4c5c5ab8b170fee3aa45bb80e313392c5e5bc8fbd26d924ae495878f16f124ae4958b7d1cd20e5c315931716ae187c2248443107620f45b5849909561cfc3a08ff30de2401c58b82cb0ce2122c24a83851f8241a2803cb6b262e2d5c1cb861f16e62c5c7e4c2cb1be939a61cb84511cd2242c097809f1f9139a61f18b6a9257))) (q (q (ReplayFast.packedGroup 6 0xdc43b7914c8f5b128c205800f002a029c224859907ae2ffc941452f8cfa128c205800f002a029c224859907ae14bc045881d0fe114be1eb8d3a871f14bc27184df071d1e9e23b83768b570b0c17545998b3216ac3da46d18126167c16a8ce10ced16ae33c801522f219a22ccc4490f5a0f2425183071eea31ec40e85990cfa1eaa2ccc3c922a61cfc84a859514a210bc7e487a6898f022c4374129812604a2201c6270fc61fc440682c70b2a31fc8a94125898e21cc09284490da2223c24e84750f7221941e384030fe603cc7f4885c8807049422488310fae135400a84cf001e048c0578d1d0806224c2d585988f7332fc94646d18892049426388310fae21cc1838015001e1ef436880af01c6222468d9153061e1cfc43290950f711b4683888511fd21b4441f47d7810a024c40487f2898f112426381248f731fcc0928449002a003c41880af012639fc68e84011125131e405888f10e6131c0408155103e0f2424c87d708c60dfc98787410de20e542bb8c232505049640581248183011c0604125824a44b43f941258892223c3dc81250b3e20c243bc741261d21d61e487e690df02343ee45998b32347a433c17310dd21161ea91530e861c3c3a086f1092e117c191837f061e3d2c7d048399cae3a140e48ecc9057115c796481d8892135426785b30b2a169c2058ee29037384445e826290331a1c981480d860e3dd43f5445988b21c1a3f4c401206d1f368c28dd68893202c2244773861e3402224c7730f9a1124422887708c644b43f482cd20211dce3b9880b10ed1dce3b9887f01c6413c43a47738ee644b43f4477381c621d440691530e7e02b47f98449108a3fac351883924661dcc43d859710551dce14e86791901112640c87cd20e21fa494f88770ee621fc8c58839052a03dc16b84cf250610e422492e1051d20663b9887f0c420c1c00c8103250644b421c80e50fd246f480b480b893a4a0a3b9c67d0ee620e414b8e3c8347068c0a947738ee61a2443b47738ee6202c3e68875092e115c3ab90710fd12036942887b07c2219a405d02710e91f0691592b48f7b0f148a588568f4b18b434647a3833e4c923d0c45b1ef11e3e3c7895f009229a23c7c0470096261a3bfd01524151dce1838f748d2f33140be8de6886b0adc0e0833b89a6097218ec3d50b2a239a156c2d11be9041e33c831c812b026c250928319124bcc86a408786760ab404a84b1010e3ef431381071616206440d809b15ea295486b8b02820f3ef431380871f3612c425181070d06033434b82c708691a5e8258777064f3fcc19341079f7a021c7cd84b11fb212dc21f87730d2e041a3b9d13508691a5e1e28737205a03322e6c7930e462b5a21acb0b15fe486c57b424d9dde10fc8164095849a0cec15680951f7a1274043843508ea03cc42e8697010e0cdc2e6881d1255173634180cd010e0cdc33f85cd103224aa2e6c5cd010d1a5e19b87a3125510d67de8683019a021c33f849d086a225c4c0897f0b9b1e3c0834435819a10d447688eb058e1d842cb88da886b0cdc02490fb17da443204ac33b055a02540668eef087e4cd204ad0b11f7a025444b88ed1fb203ac3118469087e04bc04284351fb210dc24e911e886b48441d3840f096e0f140438c4111ca238c191837f086902568588fbd0946021c0db82c30436148c4c087730129148e0758522812b128c0db821b05c20252156c33b049a17340668fbd15a6021c15688dd09623e6c5688acb07a21cdc55942ad9f7a2b4c04382ad0cfe2b443c78ab2855b48bc15645cd849a1a0c94f8fbd0559148e024846726420432214c233058e0954531433b849a021c7de8429096217344ff89ef13fa119431189f50a46021c91784b712920fe4075833b13ed148e3418523019917362e68fbd010e0cdc57b8697019a1a0c9088b05061e0c6c6e246979f7a2b4c2588b0b058a248408342ada4220ab22e6c4b1010e128c23280530d064a7c8e592110b9a03b4311869712fe25e419d89768d2f188c8648da5233a0532291c62320961ddc7f9910f13d910a61268523085117360b98ac88a4711d485c852288530934214894909463ef48b78980885310a404383371f7a119c02485cd13fe27bc07586971f5a188c34f937b0cfe31046148d3f13ed1736214877f0b9a31040558c511a45173621480871f7a17323bfcfbd010e19fc2e644299f7a128c21488ae8b9b17341cb936b15a51736074910b0b990ab61568da48dd303a483e464186460f442ca91fd22010d3e024852507d6412c3bf87811e8e3eac1a7424d8c820932210cf130aad093625181b708421ba42588f451f7a2604585929f122a48bc5b18597019a09342ae8f4f07f208742d68e908dd310843d0867f245e1ba23d0c421094606dc374929f16c63ef412883c5010e207c40e88ed16164df419b85970f4224ac4ff47a181123d8a374cfbd1301108621080cd253e0b6c9c289488843128c0db87a10cfe1e9421092d912fd108617082510c42128c0db8b63078a021c39b833708ca23ac10d842107364c8c0718a551605108631a86e90b5a2bf473c842105323d3a3d2c2cb05c218d47a2808700a611943d2891516c605347a783c507f22b7c2108afc8f4b25fc4a487371f360f444bc47a1894606dc91787a10962021c25b897f078a1cda3d0d22f094606dc16582e1112e) (ReplayFast.packedGroup 6 0x782242c4850d35229603c849491274c5416c919280ef00dc2208495076e01da18bcadb062d1ad625091288617169435a40fd813e0c2c1fd8c8901f9223e2318fa881fb027c07e812e911314ac3118fba90ff180c319487b80be11e481e80e325d121ce2c48f751fb643741a647eba42646e4336423783ea08dc3f5404f804a141c027443b887610f428e430b861621ca184cdf70612485c742430998e6071c703404586120c2c1dd804490ef10ec87548758c26199a1e7c3cf15f62bbc1ed8ae490e70c24439804486970d2c6c2487387f60ef229fc47b26e23f0429f865a90e307fc43988711afd21ce0ff8d6c90e307146a7486f9e6e46e480b45338a663f02433c83f05ed21966d382651b79214e288923d10a5217602489de90af0fb47028efa90a703dc3588f2f0ab521460858a9e908b3fd47c6483f906a0bcc415483d9b2a361c82b8261264a368a41ac1dd057120c66ca90f11b4520be41788d707c2233a417c3ed07c62a7a360c6c10f2e3e32416c25f1b2520ae0f3866890533cac43b466f890219ba413c73f08fd208e10d82c3211520862db85bf1afd207e3a3928e903b01d4054481b903602dc05c8ca2903732ac05a8d12901b0b2c1668a029017130493046098c1e1822400c0c723d11ff6237845284ef09dc22947f9939e18f422b845d13a51a4e28386928fe7059c147468f81ee41e225ecb030b2a2be209dc83d1935009e013813b0d961a3c25e8e0e876b0ed492047f1888a10dc08e47ed8342054a3f5c5071c1d1fa6272817b0a0e14c23f3c33700d51f960fb8c1a8fc7045407247e184ea324a277c415082213bc328861c8fbb111421b80cf02391f5e2f4840c8827104c20b806f20411f1e3e38c3f039e30ba3e3c1d70396315a3dec43726610fbe05a838d07dd1eee28492490b432abc2d045a98982130c2d447b987d20fb45d747b5882212523d8c7b107ca0f8449147b1923a0fb45d643b7893e11041db84948ce70bac7da867284c71ec41318e108f63229440d46d789de18720aec5090f6104f60ae86d702791ca631682de87df1b441a18f650e520fba3d6c68d0c9619aa3d5c7ab0436270a3d5c8fb043a25023cfc2cd12411e6e1fb868487870d146814015802a003c05283c28f33021409a474d9db601122bec4df0a0615f43a685308ebb0b34792475b83fa23da39ad1db036d1c86230875a8dc7119c7a944bf804212fa368c4e726b113ae24c882a862f13ac18b44af818a12ba08dc1a90235065e0cb926287870f0c022464189264392312c1e5248501e603c934a8b4f1d747b5459d88c636ca2cdc4632635166631087348aff03b4828452f88be410a26cc463213d135631791e4862f008418b44cf8d4a1aa405687451d2d131e80a9180897f13ac8eb8138800b0f7c1f5857e800700140018c791dd9112693d91ef0699100e2748eec8747100c1d18df8880738d46f243a382ee05ec73a43a199de05e4709438f879224da1a4c4e91ff50c466e983110b7216f46e843119afe16d46be42358dc608d2183cd5b1aea07dc6d840af9bbe373c2db8ddc814f131480c4045815e048c2248015001e0c1c1888045069203349418081014e49643d543498d0230b49414045860e02bc0228349038600540414349a60e014a188c80b015e011443382e1060e02bc09180450c6a112400a800f2506014c053917924b219ac26c8ea901c61e7a183c4d5099e169c224928319c63092057d12d015d0c0639087910c8104962cf82cb0ce902be224804510161fb4057862101c621d43f584970c1a2ef2057c80b089201143f688750f761fb4310933d0e861c54781860b17f644743f54045824a3ef4022912d0fda112426a8015099e003c941882d015e16c46004045a25a0112048c3c9093210ac21784a718d63eca022c125008a02441808829089221c41ea86d08603049402284490792024418086d1105d0c06224809106020f2424c84ab0e7e4afc1e4849909561cfc84a8e7f10450c0626a84cf0b4e11242ca867d1bbd024622484d5099e1fc404885a70b2a19f4650928281230064007801501221f843f384490792100a048c7f108921f9c04787e30792165440691530e7e4254528842f1f921f72047c297235d0116183812508921fa442b8599098e112409283070fd2215c2cc852f008a049418387e910ae023c4298835093247da047c4490fd2215c368921f0e7e442c41040458fd216cc18087ad08c603a43da808f02ea1b442ce859b059a40a42568fbf22621cfc3a087430f2a3c8c80286f10e1e4bfc04883a30742120c08f8625104e1e6c414810d071e01141a483112145023e074846306021b442ce859b059a40a42568fbf22621cfc3a087430f2a3c8c80286f10e1e4bfc048808f07460e84241811f0c4a1ee440087fd0f320e3c0868045097e0c441a447b9821a013441347b58da2208a3d6c7ad0da21f1a3d6d233053a304a297c7e90f5a117c34382490a5e1264987873f212a48a404987b505fe0a8c3e347b58d0e333498182d70ff2439c41045998b321ed47d0852e8f6b1fa43d6c6d1104d16663f487e71f421f92183c125225a0c1a297c6d11051131e2cf87dc860f0c1c0078015014e166422484c70cf2300c9414307889216641eb84a3060e0c24205852f0f5a022c3f387f10fc62034119884522a61f943a2859508ee)) (q (ReplayFast.packedGroup 6 0xb54094859f22a116467b9859097a346646ca48c585a6231258fd21d1649217e42f85970b2a2c7a42fc85f17312f3e7f98f8d11e1086610c932e978f167c1e6808d25551fce31887f2975705940d744ff8c4245d483584fe82b7083c11388c681df056c07744878b2a121a077c0ef04d5168e52085a314192e365208eab141929ce10d8a7296df188c9ab49d9859627625b3cb6f0c75085610a88fc922b284448a89de966b087488782cb20f529468c482b88afb16d42be457985a615e23d7ca511d3d0fbe28487ae875f124c1d74045808a47d200fc01f07dd18a60c08ea08c1318a430446d1803e1b42320c4910c812c5e23c93648c3f106430f43a587aa0e92586c181262d13c608c84f0927f0b2c4ce444b889624fa585c49f268d08fe33c823e8aa7040c2a94aff8c6a0b841558d94925708cc49547bb8c621eea57ecf8b06f11eee226862f220917361cf82070f75168e2cf85cd024915d62d181bf0ae90cfe24f8631067d2bee1d984528957167c255487383fa1cfa332c6170cf240c4439866495e30b2c45841fd83fa3c8a577c0e91f711c76163871c95cb01ac67d4ae3a12a3c82475c4a111d5270e2cf89c291d718b447544ab879212ac8ea4adf9f1a3ed41d54adb9fc60b9c219842b211102462cf80911f9112ae63584aa95af011c3fb8fd095a30b2c47f4169837e06f426d801b0c6205a2565c20f1ffd2b1e30584ea958b0b2c1668a0a94af0b2c52b4a9f85960b1c58a4a9b85962c5a32bc43f08a2195a475c8eb026d07f60fe8e0c94af0b841638b0d140124867c68fb51241014607a8051023906b622985191f31059e0b381ac86a314a41a84a519d3a382251bca370436089c5614a3791fe083c47645438476150a4f5c4f706e9273e6aa8d7d030232aa4e1c08d204926ee0a981ea92774c940f5492b84362832490c21d05860ba247dcf9d1405162e6c890870755150e2c585430bfd23e664f808691ef086c1d4c46905860bac1d486f68a470b1c29146a78d4e02ea210c2d5084123ae03b84528aeb0e142ba472588f2017c39248e581ea047246dc5c31b8d0ab631382ac8f0f4c9c8af8786917b46749434421884245d2435c3eb26bd0c0623083008cb70a74316865a90d30f5c31382c704aa473c2ca873f0f264b748224707858605641c386f30df6294c80a9085095113ce27984fd0cb914562b885150b611a8662c83088d370fb456e448787aa4cea1e8c2c708c60b9c1a78fe0849b118c7f8871d01d61e443ca9013202a043405c84ac826704cc5e783d117a609345c688eb11f2121c51b83a713761a6c4ce8b34849b093451b86a120e20392126c3d117a604cc5e7824d0e0e462c5b382d7267224f2383c24d07a22f4c38382d725e20a54347931d0ab62cd416a8bdd1d491c1e1e89307010243bc8d5807b057648549848262849b04cc5e783d117a626ec1268dfe87a30f445c688eb146e3fa45b3862711f20e9c47b848713762cd415e8eab15e22f1c03f8fcf01be489a243c133179e23e41d388eb146e3fa45b382c708c636448098b350dee41721e8c86b10d20f4498a8a3687a30f4415184858cfa38f480543d1890a0e9c0998bcf090e2f444dd83d11df5121e24283a702662f3c343881915362cd416a8089090e08fc4dd448788c603a40238f1c890b21ac2428893146d12160998bcf090a26ec7c1918f16cd12164358869263110a616a859724e90f4639f921d16690d3e2408a568603411417ccffd2081093616a8b34826704cc51b88db171a09343448bd2849b04cc51b88db171a09345e8908f17561a0c21489bb0c424c1c1d3804901d2432454d919d048a199c17c860b21fa2d9a126c133146e236c5c68683085226ec074824d074e472c34491c7178e3f645e98bab0b2a0f4419184550c420c043838487090909360998a37085226ec1268bab00920fac5b58b34849b04cc51b88db270e2e32099c8e5085226ec0998bd10962423c1d38bab049a2e3445e8b67058e23ec29141338c4204cc49083a68267188421489bb069e2eac2388eef171a22f4119813316cd10a694f8b8d11d622f451b8b6721620b1c33d867f17a62f4449583a7046610a49528bab08ca24ea214cbd1074e10a45e3492ba53e2e3445e8b6711d628dc858867b17a619fc5e8862712433e6c7a28bc7175647ec18048f991ee02044e148f791f20e9c4908bcf1f7a36d45e9867f11ed23e64758a3710d621a4040809701ca03e45788b3511f23b5a490c92116ce0b1c495892116ce3f84240920b23022f4c5e886791b692486475892092571d2c37e8b17166923ae49588ea93870af4578492b93862f4c4958b6711b62f3c166886b10d219e491f86670cd22bc42c185331e4e26ec59a80e908c642024e1c8db179e0b342308f5722fe4024175913d074e089c3058af1126f1634335492b91d6236c5e7918b17a6189c07692cb057a48fc57848eb97a21e7c59a48db9f7a2f4c1708053074e22f45b389eb0466089c5e88c9f15e122f646d89bb11ca23ac1d384b117a222f4490cfe9146d22f645e92c491f7086c59a48eb91ca23ac47bcbd125b22cd2475c621166a31047558bc691b70b847f48a3708ea42e47de84b317a22f4c1e288db074e09a45e392a517561cdc59a48e59f7a2f4a46dcfbd00a62f4a45ec21d16691c7638e8ff08d370b0478c41e1899a) (q (ReplayFast.packedGroup 6 0x23ee50288fb14111ec63d88bc107be2f527a9c10b17a939e606e821f107e39e2792c2d1178d1dce03587729e370f848a94ee389320f848d84e8787da3b8a433c0dd10cd313e06e883f05fd2c665b688271631296e2e08e82943714ec90448e580b6456a02bc05711c9270e62788b105a23cda315cfc5206913fe3158477239905660ac8f8d05a213fc50d879084330b442cb82188a8b296c4e1435d86ba1512627c2d31e6d31360748f1b09b1311e3018452985318845dec3e309322ef2612c499092e04ca5fbc10b14752dde0b9892e8eb7042c49746eb9852286236bcc25117d1b3686f83a68b5b1a2c90843bda02a4cf206ec08101b9029e05386d685fb3a1c7928ca703123532178c63713bd07e61de83bf06623eba06ed26b03f20ae40ee80dc83f30b5c1788163a5fa19a206ec2fd0e9a322493582b71e12037430282b9037e2ddc0e182e10d06036c3858267052a463c139826f10f24db430d84230046136c280833f066a02ac2d6840b08a607e43ad81630d9a1bac15f8c168eb731346238c4f0eb62fda7a7c49d254a22927a5c16d02d613347c44c2f985e279a79dd2eb09b1209e90e88269e6f23bc16a88b29e5f042c4df4f2d82fe32a2792ce87030a060c65b4f2181d636ec80e89d6905b36d46a9870b105921e68c988789e3b118c0748f7f1fc9389e28f84791c4d3b6e1188eda9ddb0a9429f469b96361a6c5a6435180960d42771c597236112d620084b4843308647c64edb843e299a1aec64506b93b5e25283e70a524b32750c68126853a362da8e8c9bef0f9c2928fba886b10d415c4d03879a3a82370c5bb0dc10d6e0ca835a8fd305ec3f44c81848e32020e2c1c51a050936163824c98e731cc6fb47b181621ec2766c417092932fe26f8cbe82b708840ad43a58b2a0e921d7c491075d03160628eb0848b053412280cc82d3050c0b448eb81fe23aa255c4990955013e0c0804e90f7452c43d453f8cf214fa429c85324cd1dd615e877493870b444e14077888e01da0aec17902b913fe16884fe8433296c10c42e9859a0ba23aec2cd0eb93b161eb8b8a85d30ba43aec6f30eba02b47f9848309023f0a625c457189504d60a19171026928de0e18a369d7f0fa41f18b7e83ff07fc6ee4eb7888a0e9a752c4c123753a8604590c70d4a413274fc22d21551116233849b061e3e0484f408381d63f1a033c083221a01bc222812e801f3a7c00780669d3f019c87c800d005635b2337c4690c423e8c306866e9d3b11d44f84e97898647aa743ccab1afa061c6a04ac19582246a55acab51235116620784589cab39544ea4e7f8b3e271a73ad10b0de5396631392ca84ef09e413b4e5592b205cc4df4e3d89364cca577caef15b7123c56d4e3981ee4a9a60dcc1b129938d683a8fb725bd2a6e90e86f3153538467088047009626e2708c927009a22aa601cc031129383e8c6896c9bd70f8c4664cf19ee6136a13eccf11bd509ee13d827c9c130e3c4a04e05879a0f8c5cb4df9818a4aba6fbd22117822f541e38bde9bd73af467983451d6931ce9118c7299c70ec403c48fd83da1d3a34bc8fd0d2e38da633c3e3150500e601c926691af338c6fd8cdf030e3a0a189c31311ae337a01cc51118ce00ec01c4de78a2e4a726f2c1c3038134d669a81c91a51235e46b8e809a37346c6ba46298692478c3144dd3866e10326e8c02d1c7123f634b88fd1bf500e601c89069b7b390c72882011d811ec61f587b09b6738640e68e54987f233c546804912c91e3e3c78c3f113133c66d98eb7068e33c26d9c341068633d26d3c3df07c62a4a6c9cd931d8933de260861c998b331467b81cd19a529ce5398ebe9b27385c0e68e528cbf18b413a865e8ffb10443fe4a739ca2073470a48fd82f2337a46bc0b51a59142e2858fae842f235c10a88fd042e246246bc8d714e62a225b9c4a116e535b635c812e86270c4c67980b71949346e68d8d189a7f03ec1464d3b80d201ac23d8abe9a6715842e64d1f817236aa0dcc6d50371346e0598cb086b700bc068835a99c7338c66281891c2d338e0c2818319e91a5e34b818302ee333a380c39b0a130cdc20445038a06142472245a1866e1d1a189c0b9016634ca052c0b10149082628485a10411046e08d83128ae315c432446e1868e2c32324c1dd22c50c4e1b68ce318fa01ac3248abe82bf48c401086e1062500063a887530d961c040af80010625207601a881c846f171c11b4d03830a07b43f4c4e50a0e1fa43a887530d961b140af80011dd90dae2f2937284fb09f4229435ba5da01a41ad836b1bd5338e068925a99c30e3425f4ca399461ee61f187b8999b0c3c55c438f871e24ba557c1ed0a0e14c439d86d28fcb1f9455783ee997f16d492544bb89761b0c09c4ca399460f849824ca3925e0f9c48e421585c20852650d117143d31ae635894e993f0cdc2034c9b88ba427a640c061237e153c8f34c7f966e05cc5a449cb93960b4c5aa4c7b8386020a63cd2191d9131ce8e48bb507ba2f22637c3dd125931ae93689b890bb21744a7804b128d315e4a883df129d30fe479804d118d2176023885c985f380c5584c2996d205cc5bd4c2582e624b2465c8cb1721306e4d181731359300e45581731141300622e91ac8ee31dc45414bff937a255c0b989d297f707fc6d7459189ee1642128c1c304a12fb663781ac97a7) (ReplayFast.packedGroup 6 0x6de85f8cbc8363055c0838087092e23b44c083e900923bd43a1901303623c744ff41b185b61dec5694157a60e0412083c105260e041c043849702ae40bc39f921d11de0cdc20c8687063633346e2415782ae08fc4764157810e22344714107820e41c498388ae820f055c083823f13fd041e0ab8087092e115c1f484a7020e27bc2c08742820f055c04383e905c20a5416b893d05f60914343833913fd04160438f9d15e9021e04381b1020a27ec08380cd04722c244098105820a025447441b1820a23a440a8817012e27ec06f810511d2205440b807b15e641cc0b98b0926321ac4096c2df08690416082897d036241c44fd82a1159e0c9c16081b70112189c83889fb01da038c04e8239161218343d0814f0eee120c0964327a0e227ec071809d01da08e45848627056e1e841699002854306c405882d71dba0ae20d8c1b7036227ec95680cc836304144be815781624d02082c0b1020604140668327020e204458441058206222497b89fb01d219dc56782d3221615fc2bc8bd10d5a055c130903525ea04148bb8efd15d2115401f814d013a0a842a8886f03610c9e08180cd020e27ec7f48acf01d6205440b8af3064e2c1c3328679013a199c24d91c4864f0b1c313823305d60c9c3794889820602c45848889019a041c408c81113f5222658488171126204e4fd817315e520467f48acf11d2205c44980cd11ee06da083c97d020e4b1c584410790262044083481385c2048c56787118e2215fa408c97d059a326c7fc90130c161bdc33382eb0cf2446a083c107013919de8c78107820e1c1406641078c5a205c0838b070f3e06da32cc67d1e9114be32c8f130ced0f3e1eb84632676403a04fcf8b1f0d027604e80871601027604e89f91fd22b341e780cd10262044313852f12f6202404f83a7157a3aac7008af88a5f02744fc84a1020602549b6910c879f027497b89f8813f02744fc88131022025a04ec09f019a027411c8b04813f027c566809d160a1d7416991ab0afe0b9c12b825f1876354c3278d44813f0274582809f079e25ec295c2cd20d90f3e11c80cc813f0274582809f011e033204fc09d160a1d74166809f0cf22c0c1e784bda59e0baa1e7cb03157a10a439f852f22fa2b9a04fc75d013a2c1431686691e4e15dc28f809f15aa2b8455e8b0315ce0874612929a813f05347e88abc813b02741d3918b159a45b46ff917f12f6027c0668387029a45f4573928b0e7e487455e409f813a0e9c8b6912115f2127c8c58acd05ae3064886409da2da014c04e809f159902766ff897b0c421184251868f013a30941e784bc813b0a5404e409f813e27e46128133102620447c182d30c4e25ec2958af9079212f42309319160912f68d89307097914ae6128133013a1c94151829f15ce2c140a683db1111027e099807b1026204416d8d6d157a2b3404f82ad15f1027640888130a562b9c04b809d13f114ae9b38f331fbd0276099852b160a05cc1ed809c8a57204c40892fa813b117c40988110a560534121805d01be309404c84a701aa1d0c03d83fb0e2a02745818acd0c463f72295c52b184a4942422c20d108a16fa16cc2d913da23be39a8ac2918b20e40e381d51cd500ee01d827a917f050c8c44867857209b415d45bb8b763a2474785b71d2116ee43385c10b763a52433ce8d1d1516fe71885bf0b8a3b92422c5bd0b8e3b8241fc4cb067e0e2a415d27715851ee63dc81d103ae35fa3dccd4103aa353a34ec56d0d391ec68a388308dff35cc0c48cae802b020400a46eb837a0aea360cf2f13a9160638a87a084330f9c10c40198032036c69f44858dfe4892167c7b11946248c6378940841739fc4c840dd908a411205ec4811189005606e8485017a037400a82cf04161b7c52642cf802a037475082cf04160b847a942cf8f7202f416780150dbe20fc03f80dd1416087c2cb8c6118be39e451c849507ca0ebc73942198c4211847dd84810b01005636f82cf017a037475080150d82283c52786eb0e7e3fcc7c6821914391bae1f68efb22a6256c0718a488d83086425180dd1d420b845fb86c10c42219c16086eb1df61cfc3a18ff3202645d46dd8a008dd71884230894b12a2126474346c18c42118403f80dd10ce0b040718c2519123a1c7ef936711f50b3e05e86c10dbe0b3a360c6c10dbf1d3444946c1817a230c2308621017a22c406e8ea11182165c10c88b913863b8a167c7b9117d02f605e8239811e402a05ec0bd0433037416b8835209102f606e80bd041731dc341882a817b0b3c11c86c116f60b4c06e8ea117d6048c5eb8b4907ca022410f85971f1a08643c9883f185e1aa436f876f017a082c8b39172859f08e43608b190d8208e488586a50e7e11fc06e8ea1167641bc5ec423981ba3a8416784a318ee1a0c8c381730472156c5ee8eae859f048c16786eb01ba3a8416783970d820fb423084ad0e7e1d047f98f2b0852242447789829213188497f82c110cd23be0718f6716250b3e06e8ea105c20b3c8c58f52859f1b048c58173059e2cda360c6c10f731a0c62746c181ba3a84170875b0d82250c4868f83115623fc7c68795202a038c4988f1b074d1b0609186d70246462c310890911de11842cb8f370cea1e5480a920512090b3e36082ce8eb71d6c4a247b18f721ec2210cf15091e1082780cf0121653d8e23a80571fbd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa41ce833d06090a16043809523161884047809d12e225fc830897505ae0ae434e866a840718840438461011e02740718095267e44f41938f56835b02545e882d50e6905363ae92da812b0254047809d035a025400988af010e053410189f2829b02544fa8095050a27fc0438013115e3bdc3a18715202645dc0a6859b13de0be43c64285811e02740438463012a004c4578411050a4cf43a087430de21c5489e860b26b627d4186829313ee127c886429389324cca142c095002622bc04383e313e9080e02490c3251506b607189488203185c7ba866b0f1a0d32009c08f013a038c04a80870026039c0808463040604248098743035a12a2101cc89011e027407180130202021c7c1820309322b244078a588407023c04e80e30026040479d80868203113c04a808f013a021c4a487c30f7e435c080802d12e2462c4c0897709321d5c8fb845f078a0f844ba897f03df152c95441e18eba0b9a009c28500260784047809d01c6021c17d81ef040625c48c5857f1302095c237886f1876193c308882c84071f0c047809d010e0a4c4c08297053603343ae82eb0cca080a149c08700a61c84149814d260e149c4bf41ef811e02740f080e305f61f0c86b8009050a004c16c8411182636946ca8d171b2e0ce44b883511302014c179896f0f1235cc0f78d6686a33694609808f013a038c208846f0c5a21bc7889361106232bc4ba84250c96156219cc08f013a038c043918b0afe260412f846f10de351217dc28500260bea142c013011e02740718095010e2524231828509521d0c38a90132356042407589ef05f220c461d826d10ca352217cc095011e02743058617223227fa142c095010e06b624c89f48027025400981ad14c203320d6c087012a023c04e80e30026252423187db0582078416c90d713ea12642548743202606b46c889ee835b021c04a89f50932023c04e841125e20534447803f009a27cc2369293056e0a140d6826f1825004e16082cd05a60b54066808f013a104400982b911de2acc3c48297182507860a2814303c20b0415a42d985f20b048c98085011e027407080e3012a021c19382d9010e0b347c182d5019a23bc5598297018e4122193c09522d6252217cc085011e027407080e3010e078417c87c312de02644bc84ab12ed0be617c82fba0da021a17cc08f013a03840428095010e0b663ed89ed013227dc25589f483c3023c04e80e3012a021c3df906d0fb1025604a82d9019a0784047809d010e093c071889712de24fc4c042d983c2023c04e80e30f86224a0f0c6df019a0b64310863502061284047809d0822021c8a28f4d05820b7415d917f1eae1c8417582ab1e06147c10687630c160534335870b2426078216cc2d90942023c04e841111da021c57b859b15a60b748a242d9811e0274127c6171eea12842088f490cd619e42c8408f810e023c20c87850c1619ac8d080e50363036c61d408f85b2021c24b82f9235634ac4ff808f053a1ec2047c2f905b2023c0668087092e34ac4ff824f05f622bc77f82450e8227f479581b085f7037c096c07b02590be604a934085b30b640438457092e023c06684a90e86404c3ab875d059a0be430582fb09b225c4333867923560e5c3d882a509790bee17c860b05b2021c20c91ab0f6230ec14e936285f31e1404342d9810e115c24b84a90e823cac0ab808708ae125c25487430e2a0a8416c808708ae125c25487432026326c4c042d9811e03340438457092e12a439f8f23010a1a8c2c984a30cd6199c06f8c890d1a17a4022808f019a021c22b849709521cfc79186a318a2402441542a18c42417a127c2cd058e27ba122c457092e0be425441b1810e19e433381578c164342083d013193504163518f230b263c32047c1b1020e04140438457092e023c47084a90e7e487455b408f83620414047824512e9023e0d88157020a4c1c575824f15da023c358424f82ae021c4d392f10299023e08281b1260e2bac0ab808700ba05344d3808f15d906c60ab81b1052a45f47b087b1010d06c60d88156848b041c043823f892e3cea0dbc74320261362083c15705b6021c22b8497036e22bc08389fd07da129c3a08f2b05b608fc11c89fe820f055c16d810513e6455c08389fe847f3d9c04341b782ae0b6c08289f30d1e06c620c918e82af055c0438457092e1d5c36f81b10e861c540ab82390f4227fa0d8ceff010d055e0438eff02ae237439f81b712e241c40d841b7900a021c11c889315a627bc8b48dfe83632acc90e89ee82af055c564808708ae48141f0873f1fe608e435b81b682af4c1c1cb410582ae021c24b8105094a1d143b787411e561cfc7f983e708ae08e420f860b0cd615dc97282d91f1a165c2e48ad282af055c08285b3083206c4127823e836306c416b8087092e0414252873f0832467417d84290cfa23ba0d8c2d7010e125c08284a505b6055c3a2876f07ce16cc19b8419115e06c40a6919d05f627b48b9867d26f506c64578087092e12943a1870f07ce115c1a8830f13e9055e0ab8087092e0414252873f1fe610640d88239036e08fe49e918e836f2b4c7c68ac28363021c24b820d0486053476b92570b2e15dc561867d0cda2b1c55c4157810e125c08286211bed041608281078c421cb40434105866e0414083815703621a1c40c814d00d606dc44b908d1979) (ReplayFast.packedGroup 6 0x93c52581270ec62742127cb4717460b2c3bd824e824f2e8c16481268ef72e8c15e81c322362d1c3b189d1024e3fa4525412795b6049a3b1cba318e21a0c525875f95362502127cba303860af41cb824f13a22e8c09187090942222c04b8c8d2219093e5d181c3020615cc1278be48e6b13fc29c8b168ae7274407582e10832128439a80e501b63b3434682bb0ae6450c62c8649010219ac3d5864f1ae51cd6333860b13a2468c5ea416394961b7c5d1870918e2058c333407f8cfa0e74096807f01c61a0c3aa407f8d060a743d8873500fe46aa39ac29d19120a8c23d82cd0eba015c39a4755874e2d0c3a6c82702651cd610b82ea825b19ec33e839d1746038c5cf812d12323bfc58f873e825b19f41ce812301be1a0c040812c8d07322481f86b0873b122433e87090d062e8c1ce8c891012021406f80e3012e16345cf891917320f5c42f88e68d0719ec244c39d18e21c241ce9071174e0e5c3118f190582038c2448b9e873b1c24513839d0d06292a1cec709144e128c33e839c8e5b322415147098e5a1c2450682cb0fde1cd433d80e3053a292c523874d089623023a6c92b20ce3bfa39ac709141a0b2c527862101c6291c244c4891a551cb638482e10e430b7c38ec2b9056e3164387cd430cd51c2617084a110121ae46388c8901be01dc037858d003637e4377868d08f627c432786470cd64cb462c918305751bbe4048c8900de037c00d80350b1a37e407180f309422d8c23a867b1d3a0aa4377849508a6338c6a882ba8ddf460c15d8c590cd61dac8ee84ef0c9206ba35ccc89012d1976282865c8d3b480c604468f9c22383a343c0151ec106e636581b88cef1ee46d78d4703a635d2332c74d1ec519663a690068c6f1d348f945c98e9a4c2a2d3c74d23f116463a688be8b1b1d343aa45818e9a21e22bfc74d1dd904d63a681348af31d345b945598e9a35b22a5c74d14a1151e3a687ba8a7f1d3433241698e9a05a2299c74d0a65149e3a6853e8a0b1d347ed44f38e9a42f226dc74d257902663a6809889971d3435c444b8e9a4bea21cc74d089508f63a6823c87331d341cc44378e9a31221f3c74d1e110e8e3a690d887431d3496440fb8e9a03ea17fc74d0a8d0bc63a690d685a71d3479f42a38e9a3f7a14fc74d1f810a4e3a685a684331d3478342038e9a136a00dc74d003505b683b8165893a00547778683086e447a064c0c9025d01760b2874d02da0a7c121930700ba1fc4832801500f64af421c90ef1ced05960b6829f0486017400a820320ca0594109c74d207905b63a68c8900f605b423d82a325a105b600a8f61253e038c109816d155a2ac43d882950525084e10c80e302da4a7c109868f14f6413c53e4213a53e0b4c071930702da005400982f115562aa45488f9714de0f9c10942f1a53e05b498382e110a24a7c0b680e325a60b4c1788a9314d2125c2cb82d50c4246c41f08a8c85e34a7c0b6863505a6048c617860d092e18da169c2191912038c983816d05a6025c4f289e913ce276c24b860d0d1e0bc204bc74d012d0b4e3a682191912038c983816d1e8a1fd448a89e513d2424c4f04219a53e1d34169816d1912086404b89e685a705b410c929f1c050866983816d0946086417088508433188c396874d02da3224071809705fe27945488f9705a6086217fcc8904ce01ec149828485ef20f46a1883082db005417f816d054611ec0ba87c907424c1c33e82f6874313cc7bb41c1838238ac0e58e648383075c0e78df282db05d400a8f6102da0e8400a8013028e070417a8d52838305b417f801503821f745f782f322890e8698381750ab605b464480d310f50bfe067816c85ef05d41d0885303833abc709818719dd05b600a816d05ee05d417f8071260e0a8c42681c085ff05d400a8f6105ee045417e416d85ee0a549838175002a3d840f582ff101605b217fc01502ea0bdc7b09307054607ac725817505ee00547b081150eb10bde0ba80151ec20bdc9838175002a0bfc0f580710382130c26585050aaa0e8c16b816c8a0b1d340a192fa85ff4c1c17f866305ee005413191b726991356522817317cd12f65408a8521262a0a255c74d08221354678428d8a320a32252c47b0cb911f63a686b90261117e4068ca087430e8471f444f802a004c21acdb51aa6072c6b74039832600e21cecbf7149d0d461ce8351086a0f341eb8bd4886b38241cec935073a0f541ec892c873b24d4494838f87da2f221a8cbdf071e0f8c5e543398b1a004a193d1b500250c163de84b283d707ac438801285f701fc00942f98102004a16cc6271e490a2637b90130de63fcc05690c50512427a14bc4630b560d3c38e4293a60e00548779214850b1d3423c805f2579080e0d9875f035506b616590f2819b075c703409d918a20e472681cf1d3102566c3808f9b2a09846d14087861a1072014c0b3017240e2009c0130052023c32c809c8027025404380cd059a41b406681ad0026225c04a82cd010e1d74047809d0052432c820897e835b023c071809c80530254047809d01c600a44c080e9002623b4043859d15ed00a6047809d01c602540098087005203347548897255a1cd2014c1ad05c2023c04e80e3012a021c101860b04ca00a414286810fd6354a014c62108c203a484b91d920261a7c15f848308fa1d0c3c187090dde313499e863f0a0a)) (q (ReplayFast.packedGroup 6 0x26dc1d08a551399042e085811d9fd2128417c936d0e5e1c9c15d410b820a26ac4c88ead020a26ac45482cb05d61bec80a847f137d041636f89590472042a04fc09f0832463c04f8419020a4d8c15d410593560474085809f0832078c334867b020a049a08ec09f08320af4082811d0191042e08589ab02c6128c360410b93aa0b8408580531151042e091810b1ca9047654d8990813f004c4e6811d0026027c7f4808112b104767f48163002626ac0648959255a264204fc013013e04744ac409f882202c404f846f11d5027e00984a305b60b7415b8259057204dc03a80ff09421f4c4ea868d08c2199c334860b0c3612ac89e86310f02027c80a928b136d0476009810b9322209c4df41058102004c08289cd1dfe1cfc90e8990820b020408286e9047e2d0a082c081002604148c78b9e820b03a424b91090f0a3c743058049008e463c08e8ba68103020408581050a5608fc5cf411d970e1e3454441058216020400989ab115227344df8eff0e7e1a8c7ce89b7020a082a085c0810026042c4d588a90eba014c4ea810112d63f444c8410b810214ac9778b908103005400982d7056e0ae48c787050ebe01c417084a301024bc436080e902164bbc5ec410b802a0b84644810b10a2051c3108d45180e4324139823d175d0206251875a8027004c00a81630102038c838875f023a0e5c14a82d7057201c400a8831025b47746f2411d823a293c86f8a46823b462c8b08be8810308e4009407f81e61eca009c08100fe1cd403f8081025a004a040c07f09463ef4465816480ff1c24644807f1f7a020424e82c505f60474384807f093a3ef404082c504ce038c40782b705724a5c12d8c5903be0a6408a826f0cd6085c6558d550c3a350426e85a902ba360208ec2a301ee11d424e82ef0eaa04743328abf050620f23aac27910ce114c19988a485df304414c82ef042e3032384c77f0e12048c39042c5857a30543e8407f991201fa0f0c2190cd501fe0f0807f057a0be203fc77f0d1a049c03f839703c2038c38482bd184a1d5433588130ae613fc2828cd105891d5630587850ea9204e3bf87090d1a049c409807f0cd63df417b4813824e038c612807f072e11ec3278653022a19ac93d8fcd058b328c8fb41e18efe1a34384812700fe0e5c16281e090230144109477fa45e004c09387350cce19a440984611022182c80f913d14761e0424c877e9027199c8a380e317d11cd65c8810b174d004e09380e30cce19a439a8b9f00264bf239ad1330cce183c3348127191208647858735194610346e747358cce183c3348c890e6a0862408cfe925f9004e333860b0d0631c448c8a27164a0b545c88089109613ac1f18b87099e2184009438b8cf63d22009c38b0025070e0e192e280cf070c033480f906a004a405d1e1002517262e480128b23164400945818b02004a00ac015002520160e190548feb070c6f347eb838632022bac5750025152e2a580128fbb24dc009416982d2004a087c1c3021d1f6e4dd80128fb324ec00945438a86004a3e4c1c310dd088e0e182228f87070c66e47bf83863e923ddc1c312e51ee60e18b3c8f67070c99a47b1a6f2004a3d5d23f00251e260e192428e1b070c386477b8386450a3b1c1c322891d7e0e191aa8e5f070c877472783863d3238bc1c31db910de21b80128dd7070c7b646d9a3a2004a32dc1c321fd169e0e18f5c8b47070c8dc458f838643ea2c3c1c3223d16160e18f5e8433086400945738b0e004a2abc1c31de107a60f4801282ab070c0aa41df83be004a0f2c1e50025079e0f3801283c7078c00941db83b6004a0eec1dd002506fe0df80128497070c12545238b0a004a120c241002508ee11d801289ff163c009414b8296004a244c1c30f1101f603e8012837b06f400943c7a6ea155a0b2c165144d0e2e14e865b09fe183c2d3437d8b4e004a19dc37d0db10b0e30b8f751986207a064c1271f7a032204cc0990089032606489450c42049c5bb88c102ca22a44a28fe90f6612749b684951de6156449792a3074e3d6c07083b119c60e2c19d82ba82cb122485840c9824e058c040c0c9174e020400982c3149e0b345ec8f45178a0af40b28be901c62bbc4ea416589360c3c22289d516c60f141fc816517c50b0e5ec8f45178a22440408f9b0c6e004c1698be317d20c6c15e8e3a8193014c064839d0586020403d849d19124db432c878901b60aea161c0531e8a28cc5138a3b0c420b0c52392450b450b0e3108a3b1e8a2954519424f878e0c3c24d81659e521c5c39792248193014c7a292110192059418d8a33238628ea064cfd9096e10fc0644165a422291c44282d3096d058e0b28127824e2f54170810b04722faa093c16314962e8c0938013168e4ab4040894082c7058c7f4839682c72e8c0b189d1024e004c04089410f562d1c250888b0c4e03ac2b98be5082247843da88f70a46208c7558beb1782095c5ef847706561bac1c285050af1058e127812302c5093e161824f072e2e8c1928a4a8587049c00980810f562e8a127ca4b1746093c3418941255a2d1a127c72717d5049e5d182bd1746093c525812717d640245d1875f168d093e7f48ba3168e0e5c161812717d6070c88d82bd05ca1bdc38a87a117ca038c155868d1d45049e5d182bd049e049c525839701da39645d1412797460af45a381c32236) (ReplayFast.packedGroup 6 0x165c5be88948f37005444e889911561f2c04f8fe910763fcc3cd8c028f9722ac3108015113a226416580ab114e11847ab86050c751f2600a889d11321e743e3809f06720b2c44d87ab115611847ab90f5261916ae165917f0b551f1e7f4889b24fe1e6a3cec8a70156032424e879d1fd23ef444d88ab22b222647c687910f261c54391904b113e4a9445188a100ce4b5c17d87b3810a15623cdc73f0a7622823c6c02b003519f612186688c3b413c1d344fd882a104427e861d0c9e19a2319c2fb0035113e6218c4509290bd661b8c350929098e06d826285e70dd493d8449065e0bc2143ccc903963362124d1a10859090e62c81f918b2468422741b3888a06ca0fcc05d214e00520b6c2830c65017633e878d02da090c02e8249050e0bcc17a8015019e034c063879b0ef615c43248c5903f22134335871d231e3ce43de87b5219a2fbc6398aa519311e6e17982b886a30d443ad478d85e60ae438b80148dcf308460281d718291a1e151847b00ad19c66848cf5039e3362143c6870316066c17982f5002a168c33882871b12036c3739301202e0392338c78d05e6005433882b48f1b00542ab86488eff20bc0938a9d07ca23523adcd6b1b56072c6a541638946058a3aace2303ae3b62398cd4b1b92075c6d5472f86da31f43228d3a8e3329cc38c81cf03ae37c238cce6103963892382ccc1039e332a360c35124591aee7338ecb039638ba0e0c1c11b251ace3458da50b5a180463a4685919e05cc456467f8ada106a184c01118f5027604e83088ce30554262870a879f167c1e743c785aa0f1a04ed1a1013903b614e80ec878f487439f920b090612041e3465d858e0bac37986fb1fe640548d98ff08c0b182c3ee45a59b6a37740eb8d528a4f01c46f240ed88f619e4293937109a603b22bacc2d0fa10e1e166910b0de60e1a2a5c0790571071e34e91a1038d14ee24c90b48a5f1fdc175413581fe0b7409b82b9056e00ac12c81348a4703a416682eb20fe1bcc37b848f1fe6404c5bc8670897b322432e44ab8cf6199a249c493107d00660088018846f05fc11b41678a76059a252c45d1b21116600a8bf8888b0504252442b8a4615d220dcde50029103e1398d50828b0514302820287ef05d45f6411b81a2046a191c17f155d0b0e8c9854a84b71cc438c830f1c7907ee049859f0a5d041e2d284aa81db13cc33440aba06602ac33f86d9044e19a42f68d84815719fc05580ed2036414c2dd84a303f622dc48e8173124e11cc12d82c312060e9c083913e83f719fc82981fb24220e9a0fdc67f20a602ac07681fb06464b1c2228930864719fc0fd80ab01da414c2dd88b9215a230a0fdc67f015603b4233901b20a616ec3cd847304b60b0c1d3840f03f622ec45983230c4e03ac7eb8d9083f7119c97a8445120903b680d90530b7648bc2518c03113e22543cd847304b60b0c451889b074e0c8c31380ed08b244fa055c67f2036414c2dd922f094602ac0fd8c03113e2284161831f074e0c3c75d839f857a1b620fdc1fb059a02ac33f922f09460e7c4b2817312da1e6c4b38d030db10e7e11681fb059a02ac33f901b20a616ec91784a3073e012c635879b0d0a26c41e290c714c50e7e33f922f2036414c94a41fb815619fc917901b20a601ac2dd8895128e315c4a7885d1d3e341c2f083f71a16254c2cf894a815719fc82985bb245e406c05581fb10ba4a520fdd22f2036414c03585bb05c222dc456804d19de0ac445c90cb222a0e9a055cc41015619fc80d9053094607ec1cf88cd119e05cc46c90cb1d6d0e7e166839f05120baa1cfc67f20a6406c1668a5f083642cc074820d044210ac233804d21821ab43598e0d1e8e164c1cf90a50a3e0ce42fc442b8f56249a20dc0e90d76404c86089272196326c1d341fb859a3104055808b216602b43798387059a3104055808b21661aec809867f2036414c2dd922f094607ec87490cb19362a420fdc08b059a12f478f8a9708362a820adc49d0fa102ae33f922f2036414c03585bb05c2128c055872f0eaa1b0412586d8815719fc917901b20a616ec05587050f5502ae33f90530b76406c3d580ab05c2056c125842b1a5e23440fd8a6c885703a4166822105d641fc37986f7091e3fcc8098671218210ac84c891e8e0b22ec15e87048eab278c553817315311cbe49c88bb14be2342384c2cd15e11c1642e8ae48d8308b40238ce48d4f487459945bf80921a9a2ddc67f1fb210fc097880511f115968478911121e19fc62092111226093c1d341c7981215940e381cf18d9159663181c9190d153679884b9129514de1a0834719aa072c66344dd8f8e302464381cd1871135640d8d7b1a3a02cc65a44bd90ba30fc0b98e0e89570cc429b9124837732a46558177194d01b62b2806d037512960378035003511be31684a482cf0a6c0b342ef84fe3d2a16dc3a7121e0c3c48842d784de3d2a162c4bd15150a5609387cb1721096e33c854c847b1354099421788220e842ac80370af1082e17c88c682cb173c6f184ac82bb16ec42285c30b7d042e28287fc820b1474101409f821626fc0828959024e126404f839723161d5c8fb89d508aa115c90689cd05f2185c3e4872f1875042e2518fbd1caa041608289ab0216049c7f483971f7a27543e98991058e189c06480b1094226fc0338bc705f6271c2ac92a50146))) (q (q (ReplayFast.packedGroup 6 0x92a220c4411dd23b9c2dc8e9288833bac74c85b50b863a6a053c67b0536029a20dc43d2255106600a803c87f30bec1d040158486005433443cf9c3a32d21d9c15d0025058e345816283f3184c30d820280bb01742e28a5a80bb3af42e18e80802b07e4038805d002a19fc33b855708350c4624f8afa83db07b4687430982f61a4a162c56306450416220841502090a667028b8e811b02341e7429388c647b2145c29d08dd0856507860d141107660ec86dd05c906960d2824a817b47dc24180bc838f10447c9415b8b1a156209dc551256504b643f860319ed044616f8d43056d029e2398a1b0956183c1be40579912184430c810b066a080a01ec03d05f200f4071807b16c60fe47de849d01a6015c3af866b025a07aa02bd1f1092a31640e3403d807a056c24e86ba807b2d8c23a90b919120bec06f801b0612015c01e828b03c6219c053403d85263ef402b815b07920a2c17d84752172004c5b182a3061219ac01e80a7a45e1bbc16f403d96c60f24151830903d60acc08880e308ea127414c827904ea029c229803d1eb204ec10a42939f7a015c0ad83c901c60bec23a90b916c60444151830906210a2e14581e305710a2e38e829308ea42e4145815b0766015c06f80e30fc63c647de82990cd60adc05382d7059a1d644ec429396c611d485c8c8902b60ecc17d82a30612015c06f80e30fc6004c7de8293053219ac15b80a709e20b5c3ac82c48767322417d847521722d8c151830903d211d402b80e302223ef4188c66b093a469c27e8c4685170a2c78c91a106224c94335431180ae0a64390428b85f60a2c149cf190e410a2e6448f1902b6015c23a90b900263ef42518299051615941498a8b0ee205cc4ee429384661a1446c428b81ee2d8c23a849d18ca39f46fe825f1cda0a8c139830908a5056e9178b6302b63d0a01ecc8901be1f8c15183090079056e0ad805705320a2c39086ef245d0a2e5b18037076647a20adcc8908ea42e45b1828b02b60bec18482a282b711040ad428b80ae32240c781a525860a2c17d82a2851711d485c825080af322402b80df00360a2c23a90b91022094417d405788ea32241458811245e2d8c02b8f42851711d485c8fbd093a038c40884190d760bec33280a7245e10643318fbd01c6477423a881101be42e4009849d08721aec17d8665264a1f6417b8311107a0acc14585a905251aee38b81c70fa11596117823101d9106633591a110610f2609f814303d50c2600583331f16102216dd129057503b616d8917079208e423180ed074e0c248658919122214ec24c8743202636444808f3b1fd222d21e4c0ed0f390c2607683a701c60c22076c0ed07920c22076c2db122e3bfc3a08f2b0e7e1ea420c8c71116a3d9c48d80ed0f350b6e7de84a30aca0b6a0fdc2d503f50c2616d86bb122e246c11c891106121264480920b1cd21d0a2b2c565122d0b6e16d871108321e7607183a685b7244448c891b0f521e74251849d15820f9c16082db121e4a9448987c72226106404283a70ab2104477942db8f52244448d879d09462b041f382c11232188419b83dd0f920e9c16d8485893612123e4c3370f52246c3ce84a315821c8e24e84111eb60384204858d1de61562388c9110f8e246c48c891708c248143a08f2b0e210c2648d89110e463f9c638891708c20c24489930f0e823cac3e443098e4624447f389170932246c31080e306122ad41d38f9d0cd6433c4878f391c4d1c8e48d8fe90e451f2648d87230e23038c38847c789463fa47de8ac08f3b18d448c868d0472199c305879d1fd224047aa8bcf0eed1e7648b8239116a44e44784723847222d431a86bb122e4da46ff44198832246c4808627232e244220cc3c91f7a245c22b8497120210643ab88b488331ea440480df0b1a1c8a1e4c3c908311e6e48c842911e10f263a08f2b079110667de8917092e08e422e84a8879308e422e84190792245c86880e526da182c06d866b057646840f18c330fa10f2633d86670c1646b44884309922e11843d4857706722444184880509321e6c2e985e9008a0f223cdc3390e2e20141848589122e429c48887a90f7217b44788045110e244a391c8f11226240448b82ad12211c461d38f6712350f2648983c906fe469498743db9b4e1c141ed88d48e1b11e41bc84470fa11c165498deb15191aee2dd84a30d751b7e662870503ae072c66d46bb81562b02340ce150bea386a33ecdb30d75030e1f180c30d521d1423f45ab892e223a2bacebf18a90eee6338a86875b01743864215875a318a105c215043a08cc10543ad98ba097c61842e18e460eb211cc2e1113a08e4340867c847315d4170889d047222ac2308621013e0eec44a889905aa45d43ca9015240a22822bac2e1113a0eec453868918050b8617083bb112a1c442d588ab0dbe128c2c38575203e182c335877b8bd61d8e38b90a68aeb30ac2ba45878d1a30ac61685868dbf0eec60145ab8776225438882bd0b56229c24e80ab0cf632342c345ab85d208a46da8679013d0eee44c85ab05721b7c44e879d09421c44165820f0f8e1d8c3bd809f0882325463285df0bea0eec648859f114516ae36f889d0f3a1c4416082dd1136226410787c70b56027c45590cb074e309422b82bd1ffd1c4600a879b11361f2438888948f371e6c3d58015113a226404f8ead1fd2) (ReplayFast.packedGroup 6 0x5410980531456024450140f3812e218c0928a35035a03cc49380e3177e3bfc351873f0b263c8c04281fd0426167c59941fd87f61d9c1df83330e3503ce07986a70e7d06b651a89b9012e0e945d892f90e7e07f45994125812e04940d689b907a23fa45b241ad812e038c78c8bbf05824002092c12505962cca092c097057a0be44938b3304360bac37d901501e711fc5d84097802a2e1409280971fd22d8204bc097178618840798bbb232e2eb2079c015170a025c5e180f3136a216c31b892311ee2cba092c225146103ce00a8b85012e2f0c0718bbb25a62cbc1508d2b0eee12047f981ac812f00545c2885b044a28c4597825116c2189c12b89b5101203cc04b892301be11d42c68b5704262a4c2a2812484af00545c282251462040c12b8923050a047433c839e850b00545c28257124609445b08627165e0b2c59a8127050a1bcc172820f05f10a1600a8257124609445b08627170a2cbc1128a311fe6049407e821284af00541288b6101d62e143138b2f059602c410d882305d6095c37982bb1fe63e3409387170f55094600a8b85044a3fa45184225a56e2f0c112825101621eac09382cf165e10a49a74251857a2a6c597422592460be45d68173178608944da82cd057a2bba112c2f9059a216c225829d057a0b9c73a8b6084430054128421384262ed41108fbd1771088600a8213176a00f44d88225145a2e04110891f0dd22caa112c01504262ed401e89b11702088448f88550b760f9c5db82c120821bdc8098dbb1fd22d72110c01504262ed401e8fbd09622ea45dc8173023a28b2109c855042628b41128bb9044218dc8278bb2844300541108285176610441128bb9170211841098a2d094219745ae849500f20762110c015123e08845c04285844a413c5dc4225802a084c5168855170208945d98497050a26c440486b901e6247c06f84750d622d5c5958b5d0e0e2a3a142c015044a2ecc24b8213145a21545c0828505f20f9c16082bd12650a3e3a1901309490a161128bb31dfe1d0c8098213145a0a148138b5c850b247c09b82dd01fe18b40ec881d22ee0a3c14d8a8e844b00541098a2d10aa2e048658637176e247c2638b2a8443086c5954213802a2e04109852b1361084e5d482130442247a109c0e3184a49f43ab8b5d04261a0c5dc4221904e2caa109c01500a5076616e82b882e3087489d409b8bc6179404d4145828a0aea0a3c26f1f1205c204dcebb19f60d0c7614087802a0a641f18ec480a30b4c7f7404d802a026c01e804d0d7228643ef81d901c6285c24b845708f640fc109805114263e745088725028e0cbc1bb8a151052021a0ecc04d1426005404d804d00f60aa400a87df01c6285c01e8a19050a3e74508409b802a0a9c04d41478ca6113a04dc2f901364c44897404d802a08940268b551f7a1802026c0150136051c01e8fbd1e8a014c17c899f16ca08840268522828f08940a3900916f5051e00a82251396048c04d84b50b5a0e5c17c82bd028e2da42bd81d88b5b005433c839f05be3aca112c09b0b5a08941d284b5845e08843d58396874b0b3430842258b5a026c1128015169e4bbc4ca4225802a2d3c41980e3207e0be45a98f9d169a12d4392839716a208942bd83a5254116b600a85ad0c03014c5ac45ad81360b343ae877505f1026e3008a7d013616b44ed8a65072e29e429d84290e7d16b600a8a7701360e5c532821d0b5a23243fd82f92502025c1538602813700542d688c914ee1fec532861914fe014c4ed82f9013603f403d855905520af410788011cdd186600a860114fa432c53d849708ae299453b82cb0f560af456545ad802a29dc05885ad044e092c15e8d748b5b005453b85ad0f560e5c3008a7d098e2992308c75d05d5131e11982cb0b2e0bac33986fb0902131a2d6c0150c0229f453b8a7f08c216b41cb86110fba182c532913d05963d5a308c01514ee02c4113824b002a29dc1548603857a39ba2d6c0150c0229f453f8a770b5a0c02300c01514ee3ef453f80ab072e4b6453245ad859629922b6c015054d0bc623682f0886b17ac21a414d857a05322b5c87305d5159694c8558889f194433340cd8d42113c06685651c3503360668e32889f3a140668e98827704ec22784948ad33df4831456583a636ba066c1d50199155e75e8e5f0396388a298c5311cba072c710453183ae073c6f744d7893a1252227cc5b089d04ee09d8c0885ef0aa417b4237816e08da0b1c5b309ae058c34486b3230e18042d688bd063624c449383a70d1e1dca26bc0ab01d9106e70c8ec11d8e18a467c400189c60002202c33721b50d4637581de860b3dbc1c4841b1f0d0bce223849f190a1d24639424998161a743e842438ae60554121858304a215b4853857282ab15b42b9809901a6092209dcc430396323204cc56b060a15ac2b985690ada160c2618099216e05541a885830ae615ac04c84c302aa135c43d936d00f614c4121856d0f7a3dcc60580cf05e60dcc79c866702764a0204cd1a109ae160c2b4856b098615cc2b684051d9a1d6c6398099059d101624e849f080a31cc0aa8c3c8a63111c7668f8a8a4f38a476181cb1cc50f6e1ed8705119e0fa454e44fd9a6a34b2000c507000214c2278c1550986149c85342f185e203840048a5c83db344c0f68d1089570f941f1812688eb01bc3c6446f819e)) (q (ReplayFast.packedGroup 6 0x237c00a8c8905ee0aac2a7806310f61c32092c4f10ced017e02f800e823b005412581da81570dd400740978bf6198c2fe40939bae373c1a08dc480eb018c007406d83f6123c04981fb02522f4c24586bd085e0b82029cc790bd209f2028c015164d01368338ef8807b0b2434a400f80a201b40078097007a01340298015007a117c028803d023a02ac007809708c601d409281490536277c11780fd0b2e280a0a4c051007a0474055800f012e365415e8a0305f2131c45b411d80a2003c2958096815700f4028800f012e01b42958a3280eb00f4007809700da01d408e8f83015628ca08ec075007a014400780970a562842055c00f012e118c01e805101d63e0c32e829304520be445b407580a2003c026803d012e01b4029c09f129e1d741d282ed05f23ab201ec051001e013401e800f012e01b4028811d013e261c2638238807b3fa4028800f012e01b40818463023a00f41cb8b31124a086c32e403d99121284081936d1de61564042806d023a003c04b846300a23fa401e8b0f11e608cc32e403d80a2003c04b821d052e215c481400f80a23ef40a4800f007a3fa45b292d9161d00f602881491f7a014c00a8051007a02ac96381ad0291003e00a803d001e02ac0b8800f00a205247de8053946a1e7c599400f829201d400a803d191201b408e800f093a4db477985591f7a099c15580510292083c11c898700a624840ac866b057a258c8d081e70a79083e00a803d02e3099c0288aff00a20b1c3138f20829300547de8051007a01b4644809f178a4b1c3108a331fd20f9c1cb8aff05823c82055c4a31f7a31aa036c051015601b2095c3c50aee05c207ec2eb069e19ca079c1e71b09014e02882330c16014c03a809707da03f43c2812b1012038c042885901e62572095c9b90c2e26ca07ec05300ea025c028823301fa04dc042885681fb014c03a80971df61d0c80984630c161e146c88b650c2e2d7a03ac0511f7a3fa45b28adf1665014e644805101fa08cc05885b307ce0b04391801500a203f401e86210c1605249ab8051802a2104028809700a601d45c180e30c6e2684487846302562e1c82287430e2a083c3058617227a2e22107c01500a204ac04b8053108201d45c18637121e038c4d08463170e41143a2876f1f3e2c6c10f85970ace172a095c01500a2025c42080751706432c02980e31342128431b890f02563be43a187151712118c89e860b0cd6104498f412b802a3afa03ac051012e115c24b8eff0e823cac03a860b083d01d600a812b1712014404b8eff0e7e125c02988410cce19e45c380f3023a243c34d801502562e2433386791082014c02880971dfe1cfc5c380f3023a243c4d0866b0e86404c07f82dd026e076446f807522ee2a0414d87f3021e0862095c051209e025a029c01500a6243c50f8051012e2dfc4138b1a80a7005450f845f1636014404b8b7f0932014c5a687571f06312c07189a080a7014c00a812b0d062682095c01500a2025c5bf8499108244e40748fe520522e1c39f81fb015a49d4109812b0b260fec04283bf06160e1433c80bd853e199a029c01500a62e22045c08b22aa167c84d40519f7a00545bf8051143e00f44d08553171101467de80151712005401e89a110824db402885bb170e12747798b1b0ab2165c3378b8307423d6c051840880a3005401e89a11082014431b8b89170642b45bf404d812e013405e8c71024a038c3418a2f074e1d3459640bd809a01b40098c89012e02f440480e30d7202840428b5f074e21a410940bd80da0134009809701c628bc5af80bd07c204ca092c06d01fa049451a404d812e322403680131dfe1cfc0798457009a083a079c809014203ca107ceff0e7e203412288b7085223ca026c01319120be403d903f04a208a41d186b116ae197402640fd8c6a03f42d9820f04a300543468c2b185a19a433385870782038c27a8ea503c60512112cc890141083e00a820f0c6a025c07e85b30d1a0892079c08501e5089611292d911e6188477d87430e2a201c781422588c208e4822873f1fe620ec4c3420f802a18d407e82f90b660af489b41ada5b2280a07ec635002a03f434680fd012e1184333860b227a3d5c1658b30824b005434686670c16025c092901f1789049600a80970d1a199c0929009176214ec39f842916650496305901f074a08cc49340f3890e084a04ec2cb1dfe086c833406d81fa16cc64480f30a7e19e43d5831f0cd2199c2c18533053e140415e8c8f191a3aec764872709c614b472b809d0ea2175c36a8ecf00da34dc06387d081fb025c31a812501fa06b4107862108c2089409b81d904a21f74305913d0f023d5c80a82cb08fe2ca2128c461044e0af45b3860b0f8619aa112c225132e0534587422588c20b1c32e8f57044e181489e420f81c6413c49f8b2c835b06b411c8c7101c61b3448141ad91e6053616581ac814320247e780a10545049607e80f3012e04940a688b683fb168c33b414d901a2674501412581e6025c80f860b029a1f7207ec015012e03cc09280fd0c42014c515849903fa253c90587430e961c5437e8f030c161f7400a82bd08be0b9a0fec0e31a5628ba0d6c6211eae45fc1758f03041e1812092c09701e6084c0928fe9035a2ca45ad86b905f2083c1d489ae835b1184048930f161e20943a186370e2a1e845964125812e) (q (ReplayFast.packedGroup 6 0x36a47be8d471b5a13940c28d75029a0cdc17a82fb02721b2439d924d1b62174c60b8c1505b60d741d7849486bb36ac893877e85eb061438b82ce85d306146ba8073069a49ec1b18dab016e34640718eb085b7092417c82cf05b6316433b42dba6220be2167c56908590a36273838d0e061b42145ce4f003e34a213ecf7d0d2e235c92f865319ce382c0c18e6e849301ec17c8545182e30542f5848917f508e617c815526a9082e95c8479248e13b4105925d099210e4287420ba57211e4923835d191203c423a41858496079a0b1c67b0819026627b82f901324d520a6cd47030a36b204dcdab1b520d046d640538136014a09dccf91d720d14763412b999e39041a28e4482230dd413e800e81db01ec17c84a11912156432c80c7082e1c9c853407f83ca092c2c280d3019e0dd4007807f01da0d0c6e140ed83ca092c0698dc680ff079412580cf196d01de0fd871c80e701dc25181631f7a01fc06480ed0c4204ac007904b0eee3fcc0398f5b074e424c4828f8d11e901ce03b841901da04ac24e8073022219ac27f81e3103e466c15d411185f632246a182bb02221564671936d092904ae03b80ed0832127403982fb254a04ac3358d4305764db47a7412b83c647c416d40ed80ee3ef42518163019203b403f841904723fa431092c70e1222c441d85970f221e4c3b087150ede003c7818471254a182c25988bb025619aa03bc073191201dc33587dd0ae613fc0f181e703d20aec15c80db0c6604ec2e488df04da0a0c10180ed063a304c19a81670ffa039423d801305163c5c9b3828104160dac1678c68827701cc03b866b03c604ec0fd82b8827701cc64480770cd6078c15d80db0c660bec7f48559014647c435a407780e60bec644814d0576322c0df813b0c1e1854282864f0c9a0a7c60981690222156403b857926da104c3f841698b920a3420b8168827704ec088807f0276053403982b708b20bec15d860b191215643108249074e2a548cf892c84931044070858d114904ee03982fb029a322c305813a829b182c6a1814d04da092409d8da48493350c0a680ed04da322403985c901b618cc17d86170f56039423d80130d0e3c5c9b38253041600c420682cf182631a4140414d9a86182c03982b9101e078c334813b01da193c94b413b9fd201fc36b82a701da0ba411c93130932053447a407380e608843b140738e2e01cc12486630b460aec26e8d430fa2219c2488c5305e901ce12485a30cd245e462c807302750926333866b0ef619ac12193550e2e13e4110824887330d14007431d8cce1f7415342e981c61872172d1dd0d7d0a26952800e8453016c00741d98656003a09bd0d3001d03f6238800e80ff01fc0b185ad093a0f0407e8229026e24341928067118504de1cc81d9026e0f0403f81630b5a03f411482bd083208e417282891185076640280fd81fa230c0ec86271fd224320ecc0fd118601fc3db82fb0ab2021449883e70582058c2d692731272163495280e1001e0e9c18783dd090903f603f83c102c616b43cf88fe80ff01fc4618943078203f43ae82cd047223fc07183a70ad63bfa07ec94300fe230c977893080ff03f44a2807f0672250c17484a10cd6182c7e983a70822202c30981d9121a03fc16e8137058601dc318842308a507664a182e908c610c40ec84a885d308e449889430f6e0f040508939012223fa03fc3c1146e01fa0ecc499126101fe03f8239063a250c1e082e907a2230c48684a103b2420c1d384110e4d01fe18e894307820ba403f88c2863b0af41e040fd8b6603f411c879d12860f0407e82390f6e251418e89390142230c351859711fd0c7628088c31012038c042831d074d14062ca83c1059a49d439f853b12610e6656883c081fb0f044a1846311fe0b2c4a283c10a0223fc2cb80fc837b06fc0de83988b5b128c06441a5819e07aa00ac015034911be00a846e8aeb00542ba4587802a3b6a1ddc015077503b600a80ec82230054088457b802a341214ac0150529159e00a87348447005411141c3802a070a2a9c0151835151600a92808a7f0054394453d802a1eb2296c0150f4914ae00a92888a4700548c84501802a1eba27ac015265913c600a855289c7005493442a9802a0aa225ac015109512c600a8a86892f0054427448f802a2122125c0150495094e00a825289170054541445f802a2e2a227c0151441112e00a8b92887700545a74415802a2e42204c015171d0fee00a88428783005448d43bf802a2e6a1d4c01517290e8e00a89a4873f00545cb434f802a2d4a199c01517390c7e00a8ba08617005442342f7802a2772176c01515090b9e00a8a8a85c300544d142df802a26b2169c01513510ac600a8994855f00544b042ab802a0ac2153c0150d190a6e00a8b1c853300545334297802a2c82149c01516450a1600a8b2484af00544c24251802a28a2117c0151449087600a8a26843300545114213802a2532107c015055d07ee00a82de83df00545ac41db802a2e9a0d6c015174905c600a8b9e82b300545aa4149802a0aaa094c43b1f1d018e79c930102924c040318c07182e09946134063a60230ec06d812919123bcc3e8801b1f16100402a81ef00c504a6980834d0f821b9c611872680c74c044188c3b00c61c2c13681290293104493d86e682530ae43938c591845018e98084151062) (ReplayFast.packedGroup 6 0x153c84783c5010e018c15e8375002a3652123c2bd00390676195849f0496091c0cd819d060a10fc7ea42478496066c0ce837484830dd41cc422b87e2003a111c4670c561072108ca9d244a2aa2105c13306660d3c1d482ad052d075e6a08ca7016634320c7ccbb2382360a029c67900a619a2035c5a30b49014e0eb8c890b0614cc30a85050c1e13cc19c86790c2e468499b8c590d4201fc12587b90bda15fc29380531fee003c2c7806a80a701fc1258073031e00541ac805304130af42ba41d78cf2199a0e9cc59059d073623c800e839306543f041998f9a32f209dcd851b9e171c6eb41059b92372c2dc8d7a80ff04142fa85f10bbe17ac1208247018e0b6c03f819902861924261813a833304142f58241048e177c2f885f5018e0b6c03f85850f8101fe2378375001e066400f8f41028a01fa0ccc46f06ea003c0cc8f4100fe064e66b81cf032506661ba800f0eaa064c0eb83ce83270f0c768401f803e0d1c1a08cc703ae33f200fc18b03ae387c7168cc9003e349a0c5cd0906863b520a2c347068233f40e78cd482771d1c1788320820b04ec15c80ed03f619a42c485830bce175c3338c89048e04ec15d814505de0a0c28e8105088e0cc435f413b8cd20904094c07b021d04963d3800e816b0a9c30b866a80d73a9c67740538a7204a2027cd75196206246d6401d809e014c03586250222034c110805300d6013c312811101a60074125406b80a601ac2b880b50bb62fec27687ba816b014c035804f0222034c2f0822080d7014c02780b50222034c0358c59075a19a205ac053016a082c11040b580a6031c069806b024a05d40c98c591b5e02d41118cf90b6e33ca05ac06b00a6034c09286490abe31646d7819302ea031c0278db1016a3ad46988e410b6e1732092c2db1b6902d66d780c701a636ac00f8d1880d702d40358053024a0884027811109da01ac11c4125816a01ac0e18052816b351c0298daf0cfa073472b80b501a60eb205acdaf039a014c02786df1cae044472885f10516031c110406b809e014c2f685e7022100760ba818b0332067400e8ea2809f01ac031804f016a047619084fb0cd502d602780b521b619aa05ac411009e014c6da8f452602034c124807b03a6351c244922a80d7018c1108052809f13dc029804f03ee17b42f38448809f0d3427b8053065e0cb41aa832b06a607dc2f58801009e05bc69b8ec319f6091c05a807280a7049402984f703ee0d3493d846d082232248d086a10bc601ac2f4844911ca111c77983a080df0ddc0074053824a01bc029823909f2033662c842c80a701bc0928053001e100431c9111039246fc088925d019901be03780731962347c6ba406f80e60494104813b023a318c037420989da17940fbc24326a904762f4811c83a70bcc29541c9822246fc37541859d2e379209dc22b0422089c142811102762fc45f98cfb0bd236bc0e4872719a504ee0588111016636d42f48daf03a6201427e88831a4904ae20c809e823b01cc7428cfb0166201469b406fa4f21f42012c2330b0d0076037801d0bea100416d812b035d007603785e90bba17d408e86771a8e356c65883071b5a0074012411d80de04741fe812b801e3dbc6588dad068a36a208ec06f0bea01cc68d85e91b5e17742d98883100a04ac19b813b1ab60c1c6d6811d1b6106060e481808277337c6678cf519a6137c0e482c48257003c7b78407025604ec1cd85610a06061466f8cd303ee0fbc39e81c90da5061610487e50402392208ec56109be1a443a7406f823a01bc08882db035e3dbc3f582f88303137c191406f823a0444039831300de060409f8f6f07124804236914915f9060608e81af00d617ec0d7807300d60c4c6d788050c8206045f88bf3092906060c080b917fa320c24a41819d0638dc74086291bf504762ef85eb04fa0d641258daf06ba0cdc17a8359049636bc08e8d5b0302079420d4181830201fc70b801d0806077436181b91ca5060631482e8823b092c2d98e431d823af426f8cbf161a1d4c72886c5023a0d24340404f8302013c0078ec919f60d1c76141819d9233ec0c08e46809f0cdc08885b3030a02c412082470b0a3b2470d8cfb009e391a0c2c35904963b2467d8e471d8607940c28e1b0c5236ba1aec35902220c6c1b4910706b90da6088831b06b2327412585df03ba3d6c1ed8cf31b7a1e3a1aec3db1d850d66088806304750bd66678cf519f232fc3a881b903ba334a174c4df03ca077420d86e11bd9013e272801d009d09f612382da8447333c67c8cf31a663292105c5f11b6907c66a68db904be09b46c6416184ce35cc6bb826d04ea35c46aa825f04c235046c187ed03be46843d18d7d1aca35fc655856309be1a440b0414d996232b41308cba804b0094283817b23bd01ae16d81851efa01cc6ba8d4700d6346c13e8cb11a3e00742f4822303c635a40a68dad09ca43b436186c90d961ce439d88fd1ab617546d885bd03e249343808f0e829b0b6c0c28d7500e601ac6588d1f0bd2088c0f18d6904fa346c7be8d4726a236a409c86c3029a0da41ac820b0ba2497c6d881b91ab5082e60b8c150c8a3224806845302c70364319414d8bd2058c2ae406b85b606146ba8c17182a01cc03585e3029a346405b872f1b5505362f1820b1d6101ae0a682db05d2003c035809b08321f5a0a6c2db05d2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0b88029094210442358c8907ce0b047ad80e1003a0bec10b8559089a0ed42c68475088a18cc26582ef1f7a008c0ed82830c36184c79c866309ae01bc03c920f0a1e241c133827902ea367c6b38d591b42080409e4283a02e031c61d41db8506181c12e401d844e0af400e803f0a5d03be01481711fd203ba0b8c0ed005103be1cb84b50052048c313828f073a027c075817103b611a41f382c1050a1e1c6dd89d7082a1ab4357869f0c162f1c5298ff30b321bc43c1866b01de43cc782857709c20c5419e8fca82e30a3c1cb82f102e200a4091839d013e3ef4813812685e300a4091828f073a027c1cb838b024e166c20a428f882a0bc41cb828f1e9205c2147c28f0026027a147d03b024e0a3c23f42f1882a159c20c8fd92422027c07e90bb02e102c6058914e80d302c403442ef81621422174c0b1193d0b6e0588dd280cb02c403242c58162102a054c0b10151094e05887e681ab02c4129407381aa01ca0fbc1f700e50186030807280ab0154039405f80be01ca068c0d100e501f603e807280f701ec03940cb819601ca076c0ed00e501fe03f8072837b0acc0de408b879a022a152c2a50d0d019e0338daa855b005418e42a1828615620c0c5c30301061e0c3862882db181c0b64019802a203a00bc01700310a560c682d6814f0054053428b802a1b62143c015064d09fe00a82fa84fb00544054273802a0ce2138c01509fd01a619b806884970cdc18d4249866e156a007c379001d08e61b8800e84430dcc007421d87e6003a104c361001d07f61b1800e83ef0fd400741e186ca003a0e8c353001d073e2a7800e80c3018400741cb8a6a003a0e1c319001d07062a0800e834b14e4007419d86de003a0c5c36d001d04a61af800e80ab0154007405980b2003a08dc46d001d0436197800e82130cb4007410188ee003a064cc8907cd020e0d4811a8103322426d405b802a0df2014c05b0052004c0648109013d00a6009805b0052027c040873f0106128c395857b0cf60e2c33381710c16300420a4081813e03a405680808107049c97c841481034554142402980b6004c04f80e901060b349638101072e043433d812708c644c49388029010104361538b4b09464ab406441018026027c7c18325024e032410d867b1695020e333805b0026027c0418101016204267c18081072d00a6014810c8203020c0098073013e016c074860b002a3ce43c28dc50cd207a40798d53045a167418b40838026027c02d80c90106004c04f86e90c1604045a18617169504061668ff88107182c738405b80b6004c04f80830192040430586171fa6291a080c0150106004c04f80c908c608743f7866b0ae628ec24c84a90e7e1d0c3a58ff320261bf46c88109072e10cc46f8a0d02520b2c6fa8fd10cea29044f4859306620bfc8924083843a020c506892b0c160b2c17586670df619ec51d901508fe049a041c083072e004c04f821d002a283449582cb05d61bdc8098101148e3f4c8bb8127014e27a2080ca0d0026027c10e81010315020e009809f043a0b1c313819d0c16185c52384a501061ab42408f84833b199c33d8a3b024e12ac290405b843a004c04f8015149e11a4310819b033a049c0d282a10c7618fc523860b0a3e202c947866b103e016c96a8b8c834b08743c186fd141a24ac6df419d83360874527893f1419066e00a819385f201ca0c5cad713d106162a485ef05f9058e2a8800e82ab003c1ff8072814f32240534145802a23e2036c59f00d904a600a81e080bb01746d7410f8afa3682069c5fb0765033e1308d82819b033400a8c9d00b2037c6448632819b3ce402d866a813309cc138405b869a0d5c1b1927b018e0d9c79c883100b63224178405b9912005402d8437067202642e48f8680b7322400a833909fe15cc0a4856d00c2016c04c81630215031e00a81e900d5026624e8491093e1b02035cf390cd500563af8015019a19ac00a81fc80cf352c0e88d7a803f0ae415d827f0e15005600f80d300ce19ac2d180150e61007e38b801e80cf007c038810e803f0054035812900fe033c00f82430f7e08e404c84f90289007e09480cf00d6005438c801f018e019a0a2c01d0aae0dd40078cd703960f3a094c24b00d600540948719003e019c0cd80c784fa003c7b780c68253092c03580150252149c2f582208253090c3df8015033609f427c8cb5001e3dbc0fb85eb1dbe0d1476940c783260072035c06b0bda070a035c1c30bea01ac33640679cbe3b640e78ebc803f189438c4015802a003c00f807307be0fa40638575166e04a454d8067147104a600f8073002a0824063c01f078a40cc110401f803e04a43af801f002a003c06384ed09ee033c00e814502aa0d0c70f81cb1cb50556143801c828b14dc00e40c780fe08e400fc015001e007c0a28f6f0f12033c0634145801e069400e86df06860d1c0e090af0a61031e00e81450ce2062c1a181cf1cb5007e00f85a30cd5007e00a800f019e031c0388571003a19ac86d801f00fe19a43258184802b0f1400a807300fe033c0ce8155049106761e2801500e6033c13e801d018e01ec7a2807f033a16bc2d387c084fb1894980837484934d543df89ea833b067415e829507aa0f2c204419d857a0a5422f83e1073d019e2508066802b02c411083c5002a067438b84350f810056058824b0442) (ReplayFast.packedGroup 6 0x18c0a88c590e61018e2b88dcb03ba357462c8dc90e62189428d8dc7196a16d455d801300c6370204dcc5903ba15c43988dcb02a2081c6ae40658b8a236a030c01503c6039c03081010472076428a4061802a078c01d808302860004114807100ca0a8400d806701b60adc16082a700c216cc03b805f016e366c03080b71a9606540f88d5d03ea1fa202fc05f1a19020e6a38daf1b5633846d44067827617fc009406580e2050c114801b082e0184073924701520ee424a405f84be3452027c1cf0025000600a80010076064c02783e900be086c032405f94d6187c53780e304a6411c4af404f809e086c4408a6b1eb6187c537404f8962122c7ad861f05d90006000803b00ba066c02f81eb00ce013a03dca6b07c629c2033c21b14d629c41f18dab1a960b8c6db82b304be362a027c00100be0f2401d804f05f6066c02e84b109160eec23f8d4b1b921d2c27486ab0532019c05d80850112156417b4067807601741dd8dab1ff61b1c37682be80bf00ec0278001033601742bb81e300be004c119821f0962122c1dd853b0932352c6b587410de21ec41c9838107063e5409c405f809e078c0008286809f00040cd803b00ba019c11383ba80033df40008d9f000200ec027805f03261bac2c281d50135017e02f8d9a80cb122c30f82ed01c60abc129904680bf17141ef83e907a6004c54e8c411531013e000804f02a6367202ec0fd0965013e7be851f01ce013c02e819300f6169c167405d9efa147c073800100ba0b3c3fa81d50cb6089c6d58d5b046e346202ec1df1acd013e7be851f01ce000402e8d59246a145c09e400180024c447bd81df098a013a02ec5630301013e433870a80034c947be80011b5e376c1308d8e80034c94000804f1b9a09846c5404f83aa0bec0c9813f017202dc0a6804f1a2a0984690400182a600ec7be813f1b5a01746d586cf2622026c0888da903260bec0ef817b071a02dc0278d0f03da0002027c0c500560a8a01dc04f02ea033c16787db007603ec0ba8f7c80ab04144108d810b8a376201dc04f019e00ec0f581a302b900ee0a3804f02ea3df401d80550492194c0aa405582ea3df401d814700aa057402781550ca6017a01dc03b02e2356202fc0130462017c06881750ba20aac0be405582ea057402784ed028e033c1678c0f181a35cc0418d7b02fe06746c286530aaa143428780551ba2044c032405580be01540ce84d1034a143c03e820e82ff051c0098175019e0b3c1f5819282fb49946d0415d9956051c009823102f9051e0ba803b009e05740a9814682bb05d406782cf009e05742f187da82fb033c0ba82cf0325057601d834b0346013a067c03b009e05d40678351028f06ec07dc0fb02f205f46a040fb80764dbc6aa40cf819e013c0ba814702ba05c432980fa82e342746a2415d819e055601d834a828f033c01d834b009e00ec6ac865302ea03ee08a82aa819f013c0ba8350807705d40278153019e00ec6b9407d81ee03ec032807c8077033c6068c0f009e14440ba876d24ce48f40b780730076061432a413da47a01ce26a8072819f05d406781d30ced033e0678175009e1db42888193247a075c0c18cae819f05d40278511268a013c0cb82b6809f05d409e80cf009e0bf40a38d3d02e20554017814103d601c400d841709c6494c0ae417198b205c20bdc02f032605de08a806482e3013c17e80cf028e34f409e81c9009e033c0a38d3d02aa0ad20a3c17f02ee3532027c17b02e2051c09e804f03be072415a404f828e033c0278175264a05340c482171ba905ee0ba931082e304f4067814703b61e8c0b8817b0402085e1308d8c840305fc1308d56828f033c09e817505ae076c3d1814702e335840bf8dd4828f05d409e86cf019e3dec0b8814703b7076c0c48f2c828f1314260814683b7357c0be8cb682e3182c09e817502e105ee6ad817f1b5905c606d81150fc64a4415540cf827a35f406789cf1aaa05ec6a081751efa05ec6a087a30cd5033e6068c0f027a05d40aa80cf04ea0ad47a082fd005e494c62c815d86b6039a067c1551ae235d40ba8c9305fa4c940674155827a05d4137829519260bf209ecd731ea205d47be81751b3a05fc37f8d59005e04f492980d101cd04f60ba8d9d0dfe05fc6ac802f1822304c0328069039a04f40ba8d9d02fe356491e86fe827b146407b8c9281cf05742fd80128183118c1168ef9009a1d0c3a582c120261aac84c80c101ce1e62098c411023608740ec8453025e07042a3412f84720334007401d81fa0072095c0490455049e40480a11bf103be0298012813f08740ec8238812b08ec009402984fe0a8a003c3950722139c1818006803b0554259401380520e5c00e81270026027c077809502e100a67f4802881f30764007409588c6093421891b280f33f3c3964023801e4aec110401d825605c4014801d1fb212dc21f80fd078a04bc04285be803b04c40118029003a05c4081936d01ca438c399902301f2036c04a80790052032416e81488263008c014801d01de05c408184a126da039487187332046032407c82c11e7204c41728663076e2c2c22980fd009202c42978cb9196632d410d838d167104c6811807988e63fbc18880a8804700a400e843d08a212cc098802908a204bc08180e501b6008c04a864704f20522011c4430942190c58582e4803b)) (q (ReplayFast.packedGroup 6 0x4a041c5dd002501fe2d982a680d700d401740538396004a01ac07f006a0bec115849d00d647c43da927a806b02bc0718035015e01fc208819303a204a40298013058a0354012849f1ae632242b682ab0106026413b862d0b920a42029c0530135027e2508205249e2fd204dc0350556031c4188425015d00d6057807f0822064c10481d103fa04a406380e3017600d464481490b92026c11d8bab07f1026e64482c5093e0cfc229852d0c5e016a01ac0af191202ec063807f03fa074410481930136070c20880c5006a127c10e877d02163ce405a8656806b0b1411d81eb035e48ec01a864f013e02e2062c2fb018a0b14054823b0e3d03162088b0a817702bc03f8411032608240fe80c7036a08ec16280bb0efa02bc03f81c3041204a421284bc817701fc0fe80c7041206d411d82a71b4902e691c81d6815f047404dc07f0136127c27b819303fa031c19081e708223ce424a83b103ae027e68d8265031d026e0c982730589024e0fc866a810709ec73d407f80fe13dc2d0407f880a19aa015c02b015101f610e801280f73cd4289820280f317d400940739912016a038cceb19da33a41a080aa80d30ba42f7806e80cf004c25583ed10d9019600984ab07b20e3a031c4cd00160cd404c825c80c3016400d40458b66035201cc0f501e218ca01ac4410bf2004a019c013058a2f241ec802e800300bc000805507d20f7c1f5801300a609cc5eb84650c4219ac59b800d8c16086c16593568003017401c80010066011400680348067000401c805d007600bc00984ab07da21b420480330466067c6a084bf019a35e2022cc890002073c01c805d007600cc319819f008a0a1c13980610106036c9ae4045833e18cc03281b08067017401c8001006a0bec0398045039e00cc0ec80a8806702ac019844901ce42447f480a4808b017401c8001006a0bec017801309560fb41ec8409179208cc0ec8045015635f422485c11afd011601d81a11a8212fc6bc83a1257500d6002802f001604341148073006a00cc32981cf034214ac00983ed07b212ac042803b08122f24119858d181a350451c8b37097e0b2471a8d791aee2da40f082768067003c05581af02360e22000c03900ba0bec01d8005005e00040338045153a0f5c54c80690016018c03980330b1a194c4f0807b078e2a82031c05d00ce0eec01580590ab2259403189e080d307640344045805e00ec02e806700720f8c1e68aa303b20114034c06907f205dc0114069839a0404155404580ba00ec01783e3079a2a8c25580670776000401c82fb000a0114019802b00b215644b489e700c71ba403d40458016194c2ec8c2f0146011201cc03900ba00bc03181cf002612ac1f690590811019e40183e30ffd00e601c8063800235ca019c10d001635f4607802f00e602ac6558445006611246aa83051afe061c6a040398072002c11481b300e500e6031937700720fe41c4403980c607a401c837b002500e603193770c66105c0f480e703be0bec01c809f047215bc22384948073040408d8067011e00e2033c7650575018e9bb805d005e06d4114863300c635346a085c70026098c0328061050d01961fc933680c74ddc0da82290c66365412f803981b6361a002c02f000a361400a8001033602e465e80631bae04ec033801303c607a42a18d6f1aa600e40e28d63032a3692031cd85017232f40d48da480ab0f7c1f48408800b0194002807f0026018c0c94005802a079c6ee801500d236d401781e503ba354c6b78563000a32f414682651b8a3ce46f04005802a0bec03480130476001469184af018a01e46fc40059bba00540ee8d6f0ac607946a984e900d2004c01780711bbe17dc6f483670db6371434c800500a901c62ed92551bae0c246b14069805e16cc0328ddd0b82375c2a281a71b49019600a81e680c702bc2b881fe80ab13a41c6815e80731684049402f9b9e00bc01c803b00ca352c6d582651b9a366c3278522805f00e40ba802f00ca352c0688dab196a026c0bc8d5d1b3614443298fa700c500e60348d7b005e03446e0805500ca1d6c6a58d6b183a307c0388dcb0b5200e46ae84bb2532347201cc02f01a2307460f92550072026a038c0651a9603446e080550eb604e436186d5005e35ac0dc8de91aba3474330809b03220354065406980ca015410681eb1a9601c46d5402f80ca015414380bb1b9e034404d805500ca1d6c11d807f183a307c2ef8dcb01f60504017915d02d605bc03481cd00fa146207dcdc700ca352c0688dc1004201543ad8d6b1aba2b640dc86c321d903460328d4b1b56099479c8dcc80cb005403240bb8be2373a032c1e500c9026e6e38cb504823702032c0551ad635ec00080150296026c65a81e91b92158c6cd87ed031a371c0328d5d09be0c8c1a285a11b81026e6bd8001033e366a038c2650cc63732031c2651b99015604d8d7b002a078c6e481df1a9613a401d806300e2050c6d5805501a236dc17180ba81a300540ef8d4b1b56099412f8dcd1b16366c1368d428177064c160847d095e029465a80351ff6357436281f30469015604d8d7b002a078c6e485b300aa142c03240b78536087c0c9409b80e2307460f848903b9018e68e80b70136018a05bc071028630746d58c1f00e600540ef8d4b04ca097c6e68d8b1b36036c207801b0fc6108c6e8406383ba) (ReplayFast.packedGroup 6 0x1264305931280070314077801b001a04fc3058fd3027e0004062819b1912008400183c500aa021c08d81d9016a184c008812e8007003400d8463027e182c0008ef90e861c54001913d0895000e00d84990336003477c87432026008400080310006004c0f780eb2656438437182e7007e013c08d807d01f1004e0cd800d00363be43a180211912128407f801300921b92001c01b000600c600d800d1df21d0c38a84630139008600d813f0c1600040cd813318520c7a00dc01b007e00040628409027e182c00680210666126c6008f2b0ef2044c0d688d321510086010849f002a006c00080c5091e04fc01881ad07f200b406880568063005417d80210002031424786350222009e070815a804303140138001073e10240cd8fe90041009e00080c5073e066c204800d045e03a4045829280430a4c16c8158803703140778001018a04447f480c5000206b409f860b001a11a489e877714a6188400a8103033605640a480eb195e0a4c024804705a212c41358095009e4592008c0f500a6080a001c001001a066c028808d077d000606580010e1e003408180c501de00040a490571b0e023c3b582ba8003031407780cb002a066c13380010016004406b82ad04b20aec79c82b703ba077c0678fe9014a415c13a801b1b5e36a46ba8d471a32356c01084e70272086c00180270d85006e00080110016066c0628fe9014a096415b82c1002a0aec0ef81dd01c203bc02f81610166086c01d813d1415000600a8c890c66172417d80d5018a03bc156801b001a040c00082ab01963ce4072936d1b3e304c6cc883d0846186c3da81bd092602ec6b382b902da01e404d85631ba200bc14680708037000406280ef264a0ab2000c097002a00040a580c7012a322406280ef001a040c15681c700d209fc94b8c1301ca1dac00d8423057600c4140406981aa032c00a8175001a066c6578049009e02ac0418068812f000400a81df10cd000600a8c89012a18cc062819b012e2eac114800105d200546448633019619ac006810301e24db4871877d03f1000600a8095033603140004097802a0254065819b018a19a404c800080d3367c0878d9c80770034612888e801b00340cd8069012e07341f4803b018a00bc11282e880d3044c06282ad0076025c4048c8901be11d44f8827f054600dc05080e30196005408984a1018a066c75291dd1e7216c4057812d055213d406a809509de01a406940af807631c404bc113001a066c04b82e105be12641f18461094e1d0c38a809d8faa04fa04bc0cb001a066c04b8621127e19ac4c4860b1779025e0cd800d0226270423f874b0dfa264c0cd821b1b7d012e26986be801b031407780c500961f3c01d84a113a6025c07f809d0822003424a82dd08ca004c2a5409d818a012c3fc800d818a012c0064097818a012c4cd82d3058e032c00a89d3012e26f43e7819b055a263c305821b05b227140688b6f08ca18f403e81d90126014c0974097818a012c22a800d93a60b4c0cd8621055a00344c7404b807603140cd880901c6044c04b809d039a037c08c8117191216341238caf009602bc04a8aa9153a2a8c12d8210815f066c06282e90001027601d81130262027405741319012322406f858d018a2f845a4813118e22dea098c0c517ae0b640cd40af93e2202464480df0b1a025c07180c5033602bc71c813102662f6c5a082d916e904c64048c8901be163404280c50c1a04c45b486230f42053c3bb8481205504c6306845b018a066c8cb91ad085e188c3958ae316e102be63882a8813b32240934097818a06b407180c50666116c204849b091e2024042819b01be16343069197073e107c217890a807700ec09880af0226025c0cd80c501c60ab40a0860b08fe1d0c38a8f69149202745074141947a413c099409781c602bc09f875d0c16066c06280ef059a448480f92ad05d62cec59f8b45041a08b435184eb14ea164c027807d012d04c6098860b027f031407782ac826300ec0898131027a066c95680ae827b031463f4131815e0314526819b0c422b14505821b01c608f422d9356815f031405781110227031407740af818a044c05780ef00a102be089819b015e209c06280ef0895044e0cd80af022604a61e3829a8227038c094829708c2309425487411e5618d40628112825302bc413819a8227055c15640af818a02bc3a1871501de094423087d5055902be0cd847f089d00ee062819b00760b4c10982e1104e095a01dc0c502260314077819b00760f8c09d403b833600bc01d807d023a04ec098847f04361cfc4a590c7131500ee0cd80af00ee04ec01d894b127e256a01dc0c5033600bc1748015007604a406287c512be03c415680d103f23e744c640af8336083409d83e3005e04c403e801500f202bc0cd8095006a094c0cc413b92a226241e389c08263066c927854d1a2601e469141298592066c04484cf214101b6036805082230444117411d859a0b2c4a5411182221022089c0ef17fd04460b981ac8217043403740138262004a083c5b305b504162d982ee80d301a400940fb8b660b12019c5b30065019e2d9806680cb16cc03240f58382004a04bc097002503c6083801281ab0a2c00940d18856004a065c273002503160a2801281770a1c00940b98b6614f205ad103002502be2f98012813717c400940998bde))) (q (q (ReplayFast.packedGroup 6 0xc424d801503260c3c023825101d2088a023d2c1000500c6001831f09e20862017c003002a064c0168027003e040c06482c1005e0a240248031015e020c14b403180060a2412580150326014c13f8497063e1564051805100be0c3c0588cb51a020ed467f402f8006032416080150326014c013801f005e0c7c1df849b08ba0dfc05287130e560e5497391ac805f000c06482c1003e09fc310802f06160ea42ac8085010d00be8568002805b000c013801f005a06b48568332805b000c0818027003e1fe400d849900aa481c3a086f1067630b46158494804f007c0818027002f00540c98c8926da039406d80d90c120adc15d853f037e07740ef81e303f649bc335864d0c2a193c14f801702d2059c19f83f7013d009e7de827f002a040c2508fe9191215649b6802500961594585926f057607740f180ab01cd007e00180150336014c00f806b1ee9007e644841104fe007c013802584fe32242ac84a11fd2229402582ba803f00b40cd8015005e006c43a866903c6079c0f480f300ee219c00f81ab004900be13f8c89074209f42088015093a11ac7ad8495006a034c30980770b92124c0fc859105860aec1c280d1050100b664480cd1eea066c2088015020600bc24e846b1eb6484494783f91ba2186c3318613005a01ec01880d70efa024c318850f0292016a018c103031608a4155805a805f000c644802f019a3dd4029801b0222126477b8741185a1bc419d87b4805f09fc07084750ab1000e0cd8003002a0fec01780311f7a0f9c13f844b0582156414d80b7015e03f402e83c5006a08ac03380a91bf2147c08540318006013c170840908c600c421d80c5053500c67f4802f8006013c1708005005e102477c874b0d560232017c003009e0b840178133089e029c33d80890916011c01840a7800602e2018c003009e0b84018829a8113000c053843b100e3bf2018c0050062022416a8f00805f000c017838b0173112c02782e1089e188405d829a805f000c02782e1000a00542048ef9005e1d0c01a80d30e2a404c7ba860b2232112a027c04f01c604ca027c0030832102402791530e7e1d2c35580b9011b0a6c0018409089e013c04640b98006106420483fb0142202422f80850171008e0e6802280070054001819280f3147c03c40d3a02e4a3c000811a8067000401940d181ae043205ec2430179012e64480db0e161634025405b9b3a367c02d8da0817f02fc004c0090ccd02fe037807390ee04243078072812f0114739403381aa00d40ec81248023076406a400b800a09fc3d980be8007000c0088061000a0b1c026800b01a22622008c0110006034c59b4011800601847de82c70c4e0bac37986f71fe6404c04b8419167636ec4c440038006004406e803301d63fa44a840eb800a262406fd21d0d4a0232019c419191200cc51c92ad166d00ce20c80a1006503765b484191331004600180050946004441b899901ba284c05080d5005d0376166800a819703cc334400b81c6002a008c00300c2001400880e30266115c060829d228e0032060c4a3228e0ab2008c015000a262402f8fe912a204ec01786a3006a3dd4099400d8946199c335801b0aee11ec79e851f0195002e06381328007008400680dd0002035400a80351eea04cc0058011047e000a008cf75026604040ec801101be058c037803f026a0302008c047002203062d58a388023011c03080050182004459b40df953a278406482c1018d002e0058b1081bb3ef40064001820e000206bc1050001035607d8000816f02dc000403380660002022c0450001034e56f800081a3131c0004025804a0002067c53b0001032e0b28000818f091400040c581ba000205dc421000102e62438000816b10a400040b390760002057c86b000102b61348000815702e400040a584aa000204ec7370001026e96c800081332dac0004097a21e000204ac3ab0001023e56e8000811b4d24000408ba2260002043d2730001020e958800080ff3e34000407da436000203cd173000101c68d4800080d3460400040679ee20002032d23700010186119800080bf165c000405b8b6a000202bc3dd000101561f0800080a70f94000404f87da000201ec529000100ee29280008063087c000401b80fe0002009c5cf000100360008021000a00340098b6d1fd228f459d826916d604ac5e64013800208cc002801301920b0482086f70df2404c35491ff065202fa009c00104664b1401d8000801b00140068b690036118c25681b714250036000803108d20014009800d095a1d0c80984d900774b6450240138002004c96c8b368027004c0004031800a2f5c23184ad0e7e02b40188fe9147900c601e8b3a80430014017401b80022da45b6801386020b040644011859614ba005c001098e2da2002c0150009002630781a500b5001600083c5000a0fac02e8009020201fa004c00107ca0fb41f583c500ba01940ec8c890012002c4de827f025e4aec06f80610441002e00083e507da0fac1e2805d08120024099845d001628e47f48b370b162da2005c00107ca0fb41f583c500ba000c204400980020f141f683e51eb60194033840907f2038c004800b137a056c006ca3900071ba459b4001801a000c0cd801b0002031422780ef0252112a006c0c501de006c001800103360034128882700a1003609f800d0036) (ReplayFast.packedGroup 5 0x1bf4043401181da322402e805f007a01a2007c05d000a00040338079131500060048000801b07dc0294001802a064c00684190002014a006c01f0022043400680e30045003600a801f021a00440e6800f0a3e32240068419006a035407180a1148a0094526801d017e192c0a9865310610096030845b0c1a109a00fcc89005100466448127002a10646448011093e014c000805900a21254644871a8023106400680e3148a28fc06a80a700ea01740028115012d003602f819b00d21d2c355805d1912002c03b819b001a038c00f847b053a004200fc0c1015a2922006c0e314121e1450484570336017402a860b042a007c14e800c803f025402e80470e961bf402d4011802a017417d80b1007e0202004c19b00ba02bc004801f00fa014c0088b490336017400e804514e2028c58a80f70c5a0a7462f80248023005402983c503360044000921d013207343b4803f0095007e0cd8009131e001406f401d802a000403a804e80131064251812300f6015c07e801d0512493c03284b9003e19ec6448669001200c412180731a7202f4282802e80af3ef402b84a300fa10644c980df0335007e03e808d1391001e08e801e8007001c00140b18186000a026c04d003d02be1d2801e815b24fc00f40a7849e000a051c387003d024600f80910005027e063801e813b3004001409b978e000a04aca57003d024e54f801e811f02cc00f408d815a007a045c09d003d022604d801e810f025400f408389e2000a03ec173000501ee166801e80f3022c0014071810e000a037cf9d000501b683f801e80d70e5400140618936000a02fc49900050176030801e80af015c001405580aa000a02dc2eb003d014e010819a80a3105c319404f8002058c0194047819e000a01ec74b0d56002a01cc0fd001d00460008010806309c430a866a804b000409b80d4803f000c01880151912007c071827f0546064c01c8053008e017c0278333004a01dc08882a50d6212c401f8059007a01c2012c003002a064c0298c890142019406a8c970049013e00180311912007c071827f0546005401c819300a6011c413804f04320284638820a809f000c02991531f3a1d140e68059021a1dbc025c079001d011e0018293052e1e2c35b8f9d061a01440e68059021a3c5c05f86530249007e0018031003e095c169849900aa033c047873f056202d47f482128063000c00a801f0946064c20c82571f7a154c16f80c90c420b045e380af05120e8a017c51d0cbe07ea007c00f006a01ba016c03f009202fa013c00300fa03f200fc003005e009c016801f0062011c14490ad04a201b41df40478006007c013802d005e)) (q (ReplayFast.packedGroup 4 0x160528a428007002400080070582017400280e90106016c036800d0de61bd43fb8483091a047c0908577218e1bc479580490082010c334866b051219ec305887d013a000a006c00101d20174002805b00da1bd4241848d0de201aa003c01900ba35cc00a82b9000e078c3354007800e0054004800d056e036c15c81bf191203942c0841108d6018c0fc400f806a00b2006c49d0013000400a819b00ba003400886690156003c004805b0fee00fc00b40098012024a007c001033601740028009001e0132008c5770022000400a819b00ba0014006805b0df21fdc3b7803f0026147c00bc03300a50046004800f8582032404a400d800e00240a4801b1b4900267f4819b002a001c02e8021006a002400d8f75002d002600a80ca800f040c000c015032600240078001001a256c310801112a6252c003809a8023014c1e28009001e0004006895b1296022c04782890f2a0ef44ab400d9f7a0054004800f0002255c008895300a600d47ba8955000e01bc04f800c8023003c00080090122252a007c01101920b0413f8fbd1fd203b40008c890ab2021400e802b015200dc007851f003e035c01d84b3133e009c4e4401f802a00e2007c001001e456403889c8803b09fc644855900a6056c20b8b0a80233fa40008011131e00044cd807f0f2e) (q (ReplayFast.packedGroup 1 0xc64480070582017402d86f30fee012414480fd001a00147f7867b001d0036004800100ba001c160805b0fee012414486f300060b0404480a5140d) (ReplayFast.packedGroup 0 0x406482c101da0174644800b0d521be402d4001802a064c0048001002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30729 : (runProg 6 (evenMask 217) (s30729,get4 s30729 0) p30729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h63 h64 h78 h80 h87 h90 h93 h94 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s30729 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4284 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1161,(R Z5223 u87 87),Z1161,Z1161⟩,⟨Z2094,Z6160,Z2094,Z2094⟩,⟨(R u49 Z2902 49),Z7428,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4674,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1398,Z5373,Z1398,Z1398⟩,⟨(R u45 Z2300 45),(R (R Z6568 u28 28) u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3305 126),(R Z7654 u94 94),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4839,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1678,Z5494,Z1678,Z1678⟩,⟨Z2575,(R Z6868 u64 64),Z2575,Z2575⟩,Z3633⟩,⟨⟨Z999,Z4963,Z999,Z999⟩,⟨(R u45 Z1898 45),Z5754,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2758 u62 62),(R (R Z7340 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4376 u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1212,(R Z5269 u102 102),Z1212,Z1212⟩,⟨(R Z2179 u10 10),(R (R Z6278 u16 16) u80 80),(R Z2179 u10 10),(R Z2179 u10 10)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7470,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z341,(R Z4743 u102 102),Z341,Z341⟩,⟨Z1457,(R Z5394 u102 102),Z1457,Z1457⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6708 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R (R Z7739 u28 28) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u45 Z633 45),Z4870,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5545 u87 87),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2633,(R (R Z7066 u16 16) u80 80),Z2633,Z2633⟩,Z3683⟩,⟨⟨Z1030,Z5012,Z1030,Z1030⟩,⟨Z2012,Z5776,Z2012,Z2012⟩,⟨Z2810,(R (R (R Z7359 u16 16) u28 28) u80 80),Z2810,Z2810⟩,Z3989⟩⟩,⟨⟨⟨Z146,Z4554,Z146,Z146⟩,⟨Z1243,Z5294,Z1243,Z1243⟩,⟨(R u107 Z2232 107),Z6344,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7532 u94 94),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4780,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1572,(R Z5427 u87 87),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6780,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7784 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4894,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1849,(R Z5572 u87 87),Z1849,Z1849⟩,⟨Z2666,(R (R Z7295 u16 16) u80 80),Z2666,Z2666⟩,Z3759⟩,⟨⟨(R Z1091 u87 87),(R Z5033 u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2047,Z5807,Z2047,Z2047⟩,⟨Z2852,(R (R Z7377 u16 16) u80 80),Z2852,Z2852⟩,Z4063⟩⟩,⟨⟨⟨Z186,Z4608,Z186,Z186⟩,⟨(R u26 Z1314 26),Z5323,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2248 43),(R Z6456 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3104,Z7619,Z3104,Z3104⟩⟩,⟨⟨(R u78 (R u74 Z492 74) 78),Z4804,(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,⟨Z1625,Z5470,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6823,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3545,Z7837,Z3545,Z3545⟩⟩,⟨⟨Z960,Z4942,Z960,Z960⟩,⟨Z1875,Z5675,Z1875,Z1875⟩,⟨(R u49 Z2682 49),(R (R Z7318 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩,⟨⟨Z1128,(R Z5200 u102 102),Z1128,Z1128⟩,⟨Z2063,Z5844,Z2063,Z2063⟩,⟨Z2876,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2876,Z2876⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1168,(R Z5229 u87 87),Z1168,Z1168⟩,⟨(R Z2098 u102 102),(R (R Z6242 u16 16) u80 80),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2942 u125 125),(R Z7434 u28 28),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z308,Z4684,Z308,Z308⟩,⟨Z1408,Z5378,Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R Z6588 u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3309,Z7673,Z3309,Z3309⟩⟩,⟨⟨(R (R (R Z588 u10 10) u16 16) u28 28),Z4844,(R (R (R Z588 u10 10) u16 16) u28 28),(R (R (R Z588 u10 10) u16 16) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5500,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2588 49),Z6874,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3651⟩,⟨⟨Z1008,(R (R Z4971 u87 87) u102 102),Z1008,Z1008⟩,⟨(R u109 Z1936 109),Z5758,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u126 Z2771 126),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4392 u87 87) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,Z5274,Z1216,Z1216⟩,⟨(R u43 Z2212 43),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3028 107),(R Z7478 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z349 u87 87),Z4747,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1461 u90 90),Z5403,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z6765 u16 16) u80 80),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3395,(R Z7754 u28 28),Z3395,Z3395⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4876 u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1807,(R (R Z5551 u87 87) u102 102),Z1807,Z1807⟩,⟨Z2647,(R Z7098 u94 94),Z2647,Z2647⟩,Z3691⟩,⟨⟨Z1035,Z5016,Z1035,Z1035⟩,⟨(R Z2020 u47 47),(R Z5789 u102 102),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R (R Z7363 u16 16) u80 80) u94 94),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,Z4010⟩⟩,⟨⟨⟨Z159,Z4570,Z159,Z159⟩,⟨Z1247,Z5300,Z1247,Z1247⟩,⟨(R u107 Z2236 107),(R Z6364 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3087,(R Z7569 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u70 Z383 70),Z4787,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1580,(R Z5446 u102 102),Z1580,Z1580⟩,⟨(R u113 Z2510 113),Z6788,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,(R (R Z7790 u64 64) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z906,Z4922,Z906,Z906⟩,⟨Z1858,(R Z5578 u87 87),Z1858,Z1858⟩,⟨Z2670,(R (R Z7299 u16 16) u80 80),Z2670,Z2670⟩,Z3763⟩,⟨⟨Z1099,Z5039,Z1099,Z1099⟩,⟨Z2051,(R Z5818 u102 102),Z2051,Z2051⟩,⟨(R Z2861 u64 64),(R (R Z7384 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4082⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4626 u102 102),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1383 u28 28),(R Z5331 u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2252 43),Z6470,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z7628,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u43 Z519 43),Z4808,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5476,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R Z6841 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3578,(R Z7847 u64 64),Z3578,Z3578⟩⟩,⟨⟨Z982,Z4947,Z982,Z982⟩,⟨Z1880,(R Z5682 u102 102),Z1880,Z1880⟩,⟨(R u113 Z2708 113),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3826⟩,⟨⟨(R u70 Z1140 70),Z5204,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2067,Z5857,Z2067,Z2067⟩,⟨Z2880,Z7405,Z2880,Z2880⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4346,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1204,Z5249,Z1204,Z1204⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6254 u16 16) u28 28) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2975,(R Z7451 u28 28),Z2975,Z2975⟩⟩,⟨⟨Z318,Z4710,Z318,Z318⟩,⟨Z1412,Z5384,Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z6618,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7679,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z594 74),(R Z4860 u102 102),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1743,(R (R Z5524 u87 87) u102 102),Z1743,Z1743⟩,⟨(R u113 Z2605 113),(R (R Z7055 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3656⟩,⟨⟨Z1021,(R Z4975 u87 87),Z1021,Z1021⟩,⟨(R Z1965 u6 6),(R Z5764 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2783 u102 102),(R (R Z7351 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4412 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1220,Z5280,Z1220,Z1220⟩,⟨(R u43 Z2223 43),Z6302,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),Z7484,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z353,(R Z4770 u87 87),Z353,Z353⟩,⟨(R Z1465 u90 90),Z5409,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R Z2482 u110 110),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3434,(R Z7763 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4880 u102 102),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u107 Z1827 107),(R Z5555 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2651,(R Z7138 u94 94),Z2651,Z2651⟩,Z3712⟩,⟨⟨Z1039,Z5022,Z1039,Z1039⟩,⟨Z2026,(R Z5793 u102 102),Z2026,Z2026⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (R Z7367 u16 16) u80 80) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩,Z4028⟩⟩,⟨⟨⟨Z172,Z4580,Z172,Z172⟩,⟨(R Z1251 u87 87),(R Z5313 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2240 107),(R Z6412 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3093,(R Z7599 u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u70 Z392 70),Z4792,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u63 Z1590 63),Z5450,(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u113 Z2514 113),Z6801,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3505,Z7819,Z3505,Z3505⟩⟩,⟨⟨(R Z932 u66 66),(R Z4929 u102 102),(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1863,Z5665,Z1863,Z1863⟩,⟨Z2674,(R (R Z7305 u16 16) u80 80),Z2674,Z2674⟩,Z3793⟩,⟨⟨Z1106,Z5047,Z1106,Z1106⟩,⟨Z2055,(R Z5824 u102 102),Z2055,Z2055⟩,⟨Z2867,(R (R Z7388 u16 16) u80 80),Z2867,Z2867⟩,Z4104⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4636 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1389,(R Z5335 u87 87),Z1389,Z1389⟩,⟨(R u107 Z2273 107),(R Z6500 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u63 (R Z3234 u47 47) 63) u64 64),(R Z7644 u28 28),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4816 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1658,(R Z5482 u102 102),Z1658,Z1658⟩,⟨(R u113 Z2551 113),(R Z6849 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3613⟩,⟨⟨Z986,Z4954,Z986,Z986⟩,⟨Z1884,Z5688,Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3830⟩,⟨⟨Z1152,Z5212,Z1152,Z1152⟩,⟨Z2080,(R Z5994 u94 94),Z2080,Z2080⟩,⟨Z2884,Z7417,Z2884,Z2884⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4354,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1208,Z5253,Z1208,Z1208⟩,⟨Z2155,(R (R Z6262 u16 16) u80 80),Z2155,Z2155⟩,⟨Z2986,(R Z7458 u94 94),Z2986,Z2986⟩⟩,⟨⟨Z330,(R Z4737 u87 87),Z330,Z330⟩,⟨Z1447,(R Z5390 u102 102),Z1447,Z1447⟩,⟨(R u45 Z2331 45),Z6664,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R Z7684 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z607 74),Z4864,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨Z1771,(R Z5529 u87 87),Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R (R (R Z7059 u16 16) u80 80) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3675⟩,⟨⟨Z1026,(R Z4994 u102 102),Z1026,Z1026⟩,⟨(R Z1969 u6 6),Z5770,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2797,(R (R (R Z7355 u16 16) u28 28) u80 80),Z2797,Z2797⟩,Z3910⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4488,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1238,(R Z5287 u102 102),Z1238,Z1238⟩,⟨(R u107 Z2227 107),(R Z6314 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7506,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z372,(R Z4776 u102 102),Z372,Z372⟩,⟨(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R Z5423 u87 87) u102 102),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1516 u77 77) 93) u94 94) u125 125)⟩,⟨(R Z2486 u80 80),(R (R Z6775 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3460,(R Z7779 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4886,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1840,(R (R Z5562 u87 87) u102 102),Z1840,Z1840⟩,⟨Z2662,(R Z7151 u64 64),Z2662,Z2662⟩,Z3721⟩,⟨⟨Z1065,Z5026,Z1065,Z1065⟩,⟨Z2038,Z5799,Z2038,Z2038⟩,⟨Z2844,(R (R Z7372 u16 16) u80 80),Z2844,Z2844⟩,Z4040⟩⟩,⟨⟨⟨Z176,Z4598,Z176,Z176⟩,⟨(R u93 Z1292 93),(R Z5319 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2244 43),Z6436,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3100,Z7612,Z3100,Z3100⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4796,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u93 Z1601 93),Z5466,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u113 Z2518 113),Z6813,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,Z7833,Z3521,Z3521⟩⟩,⟨⟨Z941,Z4933,Z941,Z941⟩,⟨Z1869,Z5669,Z1869,Z1869⟩,⟨Z2678,(R (R (R Z7310 u16 16) u28 28) u80 80),Z2678,Z2678⟩,Z3806⟩,⟨⟨(R Z1121 u6 6),(R Z5194 u87 87),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z2059,(R Z5832 u102 102),Z2059,Z2059⟩,⟨Z2871,(R (R Z7392 u16 16) u80 80),Z2871,Z2871⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4658,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1393,(R Z5355 u102 102),Z1393,Z1393⟩,⟨(R u107 Z2277 107),(R Z6552 u28 28),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3301 126),(R Z7649 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4820 u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1673 u94 94),Z5488,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2555 113),(R Z6853 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3617⟩,⟨⟨Z992,Z4959,Z992,Z992⟩,⟨Z1888,Z5698,Z1888,Z1888⟩,⟨Z2737,(R (R Z7336 u16 16) u80 80),Z2737,Z2737⟩,Z3859⟩,⟨⟨Z1156,Z5216,Z1156,Z1156⟩,⟨Z2084,Z6124,Z2084,Z2084⟩,⟨Z2888,(R Z7424 u28 28),Z2888,Z2888⟩,(R Z4260 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4294,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1164,(R Z5226 u87 87),Z1164,Z1164⟩,⟨Z2095,(R Z6168 u64 64),Z2095,Z2095⟩,⟨(R u113 Z2921 113),Z7429,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),Z4676,(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,⟨Z1399,(R Z5374 u102 102),Z1399,Z1399⟩,⟨(R u45 Z2301 45),(R Z6578 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3306 126),(R Z7655 u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z565,Z4840,Z565,Z565⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5495,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2576 49),Z6870,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3635⟩,⟨⟨Z1001,(R Z4967 u87 87),Z1001,Z1001⟩,⟨(R u45 Z1899 45),Z5755,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u126 Z2762 126),(R (R Z7341 u16 16) u80 80),(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3864⟩⟩,⟨⟨⟨Z88,(R Z4384 u87 87),Z88,Z88⟩,⟨Z1213,Z5271,Z1213,Z1213⟩,⟨(R u74 Z2197 74),(R (R Z6280 u16 16) u80 80),(R u74 Z2197 74),(R u74 Z2197 74)⟩,⟨(R u43 Z3009 43),Z7474,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z344,Z4744,Z344,Z344⟩,⟨Z1458,Z5398,Z1458,Z1458⟩,⟨Z2435,(R (R Z6732 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3388,(R (R (R Z7740 u28 28) u64 64) u94 94),Z3388,Z3388⟩⟩,⟨⟨Z724,Z4871,Z724,Z724⟩,⟨(R u43 Z1789 43),(R Z5546 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2639,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2639,Z2639⟩,Z3684⟩,⟨⟨Z1031,(R Z5013 u102 102),Z1031,Z1031⟩,⟨Z2015,Z5779,Z2015,Z2015⟩,⟨Z2816,(R (R (R Z7360 u16 16) u28 28) u80 80),Z2816,Z2816⟩,Z3990⟩⟩,⟨⟨⟨Z152,(R Z4558 u102 102),Z152,Z152⟩,⟨Z1244,Z5295,Z1244,Z1244⟩,⟨(R u107 Z2233 107),(R Z6346 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3079,(R Z7533 u94 94),Z3079,Z3079⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4781,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1577,(R Z5428 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2507 113),Z6781,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R (R Z7786 u64 64) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4895,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1850,(R Z5573 u87 87),Z1850,Z1850⟩,⟨Z2667,(R (R Z7296 u16 16) u80 80),Z2667,Z2667⟩,Z3760⟩,⟨⟨Z1095,Z5036,Z1095,Z1095⟩,⟨Z2048,Z5808,Z2048,Z2048⟩,⟨Z2853,(R (R Z7378 u16 16) u80 80),Z2853,Z2853⟩,Z4064⟩⟩,⟨⟨⟨Z187,Z4610,Z187,Z187⟩,⟨(R u26 Z1316 26),Z5324,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2249 43),(R Z6458 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 Z3195 126),(R Z7622 u64 64),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z4805 u102 102),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,⟨Z1627,(R Z5473 u102 102),Z1627,Z1627⟩,⟨(R u49 Z2525 49),Z6824,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,(R Z7841 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z962,Z4943,Z962,Z962⟩,⟨Z1876,Z5676,Z1876,Z1876⟩,⟨(R u49 Z2688 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3818⟩,⟨⟨(R u70 Z1131 70),Z5201,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2064,Z5847,Z2064,Z2064⟩,⟨Z2877,Z7399,Z2877,Z2877⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1173,(R Z5230 u87 87),Z1173,Z1173⟩,⟨(R Z2099 u102 102),(R (R Z6244 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2946,(R (R Z7444 u28 28) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z309,Z4694,Z309,Z309⟩,⟨Z1409,Z5379,Z1409,Z1409⟩,⟨(R u45 Z2309 45),(R Z6596 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3310,Z7674,Z3310,Z3310⟩⟩,⟨⟨(R (R Z589 u10 10) u28 28),Z4845,(R (R Z589 u10 10) u28 28),(R (R Z589 u10 10) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5503,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6882 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3652⟩,⟨⟨Z1016,(R Z4972 u87 87),Z1016,Z1016⟩,⟨(R Z1939 u102 102),(R Z5761 u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2773,(R (R Z7347 u16 16) u80 80),Z2773,Z2773⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4396 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1217,(R Z5277 u102 102),Z1217,Z1217⟩,⟨(R u43 Z2213 43),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3033 107),Z7479,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z350 u87 87),Z4748,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1462 u90 90),Z5404,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z6767 u16 16) u80 80),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3399,(R Z7755 u28 28),Z3399,Z3399⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4877 u102 102),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u107 Z1815 107),(R Z5552 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z7108 u28 28),Z2648,Z2648⟩,Z3707⟩,⟨⟨Z1036,Z5017,Z1036,Z1036⟩,⟨(R Z2021 u47 47),(R Z5790 u102 102),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R Z2836 u87 87),(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z4012⟩⟩,⟨⟨⟨Z160,Z4574,Z160,Z160⟩,⟨(R Z1248 u87 87),Z5303,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3089,Z7576,Z3089,Z3089⟩⟩,⟨⟨Z385,Z4789,Z385,Z385⟩,⟨(R u63 Z1581 63),Z5447,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2511 113),Z6789,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,(R Z7791 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z922,(R Z4923 u87 87),Z922,Z922⟩,⟨Z1859,(R Z5581 u87 87),Z1859,Z1859⟩,⟨Z2671,(R (R Z7301 u16 16) u80 80),Z2671,Z2671⟩,Z3764⟩,⟨⟨Z1100,Z5042,Z1100,Z1100⟩,⟨Z2052,(R Z5819 u102 102),Z2052,Z2052⟩,⟨(R Z2864 u64 64),(R (R Z7385 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4084⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4628 u102 102),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1385 u28 28),(R (R Z5332 u87 87) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2269 107),Z6472,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R Z7629 u64 64),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u43 Z522 43),Z4809,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5477,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6842 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3599,(R Z7850 u64 64),Z3599,Z3599⟩⟩,⟨⟨(R Z983 u87 87),Z4948,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1881,(R Z5683 u102 102),Z1881,Z1881⟩,⟨(R u113 Z2713 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3827⟩,⟨⟨(R Z1143 u94 94),Z5205,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2068,Z5863,Z2068,Z2068⟩,⟨Z2881,Z7406,Z2881,Z2881⟩,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4348,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,(R Z5250 u102 102),Z1205,Z1205⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6256 u16 16) u28 28) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2978 126),(R (R Z7452 u28 28) u64 64),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z320,Z4712,Z320,Z320⟩,⟨Z1444,Z5385,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z6620,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3322,(R Z7681 u64 64),Z3322,Z3322⟩⟩,⟨⟨Z599,Z4861,Z599,Z599⟩,⟨Z1754,(R Z5526 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2612 113),(R (R Z7056 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3671⟩,⟨⟨Z1022,(R Z4976 u87 87),Z1022,Z1022⟩,⟨(R Z1966 u6 6),(R Z5765 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2787,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2787,Z2787⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4474,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1221,Z5281,Z1221,Z1221⟩,⟨(R u43 Z2224 43),Z6308,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3047 u127 127),(R Z7485 u64 64),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z359,Z4772,Z359,Z359⟩,⟨(R u93 Z1503 93),(R Z5419 u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6772 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3436,(R (R Z7775 u64 64) u94 94),Z3436,Z3436⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4883,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u107 Z1828 107),(R Z5556 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2659,(R Z7139 u94 94),Z2659,Z2659⟩,Z3715⟩,⟨⟨Z1040,Z5023,Z1040,Z1040⟩,⟨Z2029,Z5796,Z2029,Z2029⟩,⟨Z2840,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2840,Z2840⟩,Z4034⟩⟩,⟨⟨⟨Z173,(R Z4592 u102 102),Z173,Z173⟩,⟨(R Z1252 u87 87),Z5315,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2241 107),(R Z6416 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3096,(R Z7600 u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u70 Z395 70),Z4793,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u63 Z1591 63),Z5451,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u113 Z2515 113),(R Z6809 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3506,(R Z7822 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),Z4930,(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1864,Z5666,Z1864,Z1864⟩,⟨Z2675,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2675,Z2675⟩,Z3794⟩,⟨⟨Z1108,Z5048,Z1108,Z1108⟩,⟨Z2056,(R Z5825 u102 102),Z2056,Z2056⟩,⟨Z2868,(R (R Z7389 u16 16) u80 80),Z2868,Z2868⟩,Z4106⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4640 u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1390,(R Z5336 u87 87),Z1390,Z1390⟩,⟨(R u107 Z2274 107),Z6528,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R u63 (R Z3235 u47 47) 63) u64 64),(R Z7646 u28 28),(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4817 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1660,(R Z5483 u102 102),Z1660,Z1660⟩,⟨(R u113 Z2552 113),(R Z6850 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3614⟩,⟨⟨(R Z988 u87 87),Z4956,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1885,Z5689,Z1885,Z1885⟩,⟨(R u113 Z2726 113),(R (R (R Z7333 u16 16) u28 28) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3831⟩,⟨⟨Z1153,Z5213,Z1153,Z1153⟩,⟨Z2081,(R Z5996 u94 94),Z2081,Z2081⟩,⟨Z2885,Z7418,Z2885,Z2885⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4356,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1209,Z5254,Z1209,Z1209⟩,⟨Z2176,(R (R Z6264 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u126 Z2989 126),(R (R Z7460 u64 64) u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z331,Z4739,Z331,Z331⟩,⟨Z1448,(R Z5391 u102 102),Z1448,Z1448⟩,⟨(R u45 Z2334 45),Z6674,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,(R Z7686 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z611,Z4865,Z611,Z611⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5542 u87 87),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7061 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3677⟩,⟨⟨Z1027,Z4997,Z1027,Z1027⟩,⟨Z1996,Z5771,Z1996,Z1996⟩,⟨(R u63 Z2801 63),(R (R (R Z7356 u16 16) u28 28) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩,(R Z3918 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1240,(R Z5288 u102 102),Z1240,Z1240⟩,⟨(R u107 Z2228 107),(R Z6316 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7507,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4777,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R Z5424 u87 87),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1517 u77 77) 93) u94 94) u125 125)⟩,⟨(R u49 Z2495 49),(R (R Z6777 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R (R Z7781 u64 64) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4889,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,(R (R Z5563 u87 87) u102 102),Z1841,Z1841⟩,⟨Z2663,(R Z7162 u64 64),Z2663,Z2663⟩,Z3724⟩,⟨⟨(R Z1068 u29 29),(R Z5030 u102 102),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z2043,Z5802,Z2043,Z2043⟩,⟨Z2846,(R (R Z7374 u16 16) u80 80),Z2846,Z2846⟩,Z4056⟩⟩,⟨⟨⟨Z177,Z4602,Z177,Z177⟩,⟨(R u93 Z1293 93),Z5320,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2245 43),(R Z6448 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3101,Z7613,Z3101,Z3101⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4799 u87 87),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1604,Z5467,Z1604,Z1604⟩,⟨(R u113 Z2521 113),Z6814,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,Z7834,Z3525,Z3525⟩⟩,⟨⟨Z953,Z4934,Z953,Z953⟩,⟨Z1870,(R Z5672 u102 102),Z1870,Z1870⟩,⟨Z2679,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2679,Z2679⟩,Z3810⟩,⟨⟨Z1122,Z5196,Z1122,Z1122⟩,⟨Z2060,Z5838,Z2060,Z2060⟩,⟨Z2873,(R (R Z7393 u16 16) u80 80),Z2873,Z2873⟩,Z4196⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z4660,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1394,Z5357,Z1394,Z1394⟩,⟨(R u107 Z2278 107),(R Z6556 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3302 126),(R Z7650 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4821 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1674 u80 80) u94 94),Z5489,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2556 113),(R (R Z6855 u64 64) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨Z993,Z4960,Z993,Z993⟩,⟨Z1889,Z5699,Z1889,Z1889⟩,⟨Z2750,(R (R Z7337 u16 16) u80 80),Z2750,Z2750⟩,Z3860⟩,⟨⟨Z1157,Z5217,Z1157,Z1157⟩,⟨Z2085,(R Z6132 u28 28),Z2085,Z2085⟩,⟨Z2889,(R Z7425 u94 94),Z2889,Z2889⟩,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4324,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1166,(R (R Z5227 u87 87) u102 102),Z1166,Z1166⟩,⟨(R Z2096 u102 102),(R (R Z6234 u16 16) u80 80),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u113 Z2928 113),Z7432,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z300,Z4678,Z300,Z300⟩,⟨Z1401,Z5376,Z1401,Z1401⟩,⟨(R u45 Z2306 45),(R Z6580 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3307,(R (R Z7659 u64 64) u94 94),Z3307,Z3307⟩⟩,⟨⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R Z4841 u102 102),(R (R (R Z586 u10 10) u16 16) u28 28),(R (R (R Z586 u10 10) u16 16) u28 28)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5496,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2578 49),Z6872,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3641⟩,⟨⟨Z1002,(R Z4969 u87 87),Z1002,Z1002⟩,⟨(R u109 Z1930 109),Z5756,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2764,(R (R (R Z7342 u16 16) u64 64) u80 80),Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4386 u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1214,Z5272,Z1214,Z1214⟩,⟨(R u74 Z2201 74),(R (R Z6284 u16 16) u80 80),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7475,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z347 u87 87),Z4745,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1459,Z5399,Z1459,Z1459⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6739 u94 94),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3392,(R Z7743 u28 28),Z3392,Z3392⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4872,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u43 Z1801 43),(R Z5547 u87 87),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2645,(R Z7073 u94 94),Z2645,Z2645⟩,Z3686⟩,⟨⟨Z1032,Z5014,Z1032,Z1032⟩,⟨(R Z2017 u47 47),Z5780,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2819,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u80 80),Z2819,Z2819⟩,Z3991⟩⟩,⟨⟨⟨Z156,Z4564,Z156,Z156⟩,⟨Z1245,Z5298,Z1245,Z1245⟩,⟨(R u107 Z2234 107),(R Z6348 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3083,(R Z7534 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u70 Z380 70),Z4784,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1578,Z5444,Z1578,Z1578⟩,⟨(R u113 Z2508 113),(R Z6784 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R Z7787 u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4898,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1853,(R Z5574 u87 87),Z1853,Z1853⟩,⟨Z2668,(R (R (R Z7297 u16 16) u28 28) u80 80),Z2668,Z2668⟩,Z3761⟩,⟨⟨Z1096,Z5037,Z1096,Z1096⟩,⟨Z2049,Z5811,Z2049,Z2049⟩,⟨Z2856,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2856,Z2856⟩,(R Z4066 u87 87)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4612,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u26 Z1325 26),(R Z5328 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2250 43),Z6462,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R (R Z3205 u110 110) u125 125) 126),Z7623,(R u126 (R (R Z3205 u110 110) u125 125) 126),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),Z4806,(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,⟨(R (R Z1647 u28 28) u64 64),Z5474,(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u49 Z2526 49),(R Z6828 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,Z7843,Z3572,Z3572⟩⟩,⟨⟨Z970,(R Z4944 u102 102),Z970,Z970⟩,⟨Z1877,Z5677,Z1877,Z1877⟩,⟨(R u49 Z2694 49),(R (R Z7320 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3823⟩,⟨⟨(R u70 Z1133 70),Z5202,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2065,Z5853,Z2065,Z2065⟩,⟨Z2878,(R Z7401 u28 28),Z2878,Z2878⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4336,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1201,(R Z5231 u87 87),Z1201,Z1201⟩,⟨(R Z2101 u102 102),(R (R Z6246 u16 16) u80 80),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u26 Z2962 26),(R Z7447 u28 28),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z310,Z4696,Z310,Z310⟩,⟨Z1410,(R Z5382 u102 102),Z1410,Z1410⟩,⟨(R u45 Z2310 45),(R (R Z6598 u64 64) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3315 u127 127),Z7675,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4846,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1731,(R Z5522 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2603 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3653⟩,⟨⟨Z1017,(R Z4973 u87 87),Z1017,Z1017⟩,⟨Z1955,(R Z5762 u102 102),Z1955,Z1955⟩,⟨(R u126 Z2775 126),(R (R Z7348 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4404 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1218,Z5278,Z1218,Z1218⟩,⟨(R u43 Z2214 43),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3035 107),Z7480,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z351 u87 87),Z4768,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1463 u90 90),Z5405,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z6768 u16 16) u80 80),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3432,(R Z7759 u28 28),Z3432,Z3432⟩⟩,⟨⟨(R Z750 u47 47),(R Z4878 u102 102),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u107 Z1818 107),(R Z5553 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2649,(R Z7109 u94 94),Z2649,Z2649⟩,Z3708⟩,⟨⟨Z1037,Z5018,Z1037,Z1037⟩,⟨(R Z2022 u47 47),(R Z5791 u102 102),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R (R Z7365 u16 16) u80 80) u94 94),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩,(R Z4020 u102 102)⟩⟩,⟨⟨⟨Z161,Z4576,Z161,Z161⟩,⟨(R Z1249 u87 87),Z5304,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2238 107),Z6380,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3090,(R Z7577 u64 64),Z3090,Z3090⟩⟩,⟨⟨Z386,Z4790,Z386,Z386⟩,⟨(R u63 Z1582 63),Z5448,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2512 113),Z6794,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,(R (R Z7793 u64 64) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R (R Z930 u66 66) u90 90),Z4927,(R (R Z930 u66 66) u90 90),(R (R Z930 u66 66) u90 90)⟩,⟨Z1861,Z5663,Z1861,Z1861⟩,⟨Z2672,(R (R Z7302 u16 16) u80 80),Z2672,Z2672⟩,Z3767⟩,⟨⟨Z1102,Z5043,Z1102,Z1102⟩,⟨Z2053,(R Z5820 u102 102),Z2053,Z2053⟩,⟨(R Z2865 u64 64),(R (R Z7386 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4630 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1387,(R Z5333 u87 87),Z1387,Z1387⟩,⟨(R u107 Z2270 107),Z6478,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7635,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u43 Z531 43),Z4810,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5478,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2549 113),(R Z6843 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3602⟩,⟨⟨(R Z984 u87 87),Z4949,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1882,(R Z5684 u102 102),Z1882,Z1882⟩,⟨(R u113 Z2714 113),(R (R Z7328 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3828⟩,⟨⟨Z1149,(R Z5208 u87 87),Z1149,Z1149⟩,⟨Z2069,(R (R Z5966 u16 16) u80 80),Z2069,Z2069⟩,⟨Z2882,(R Z7414 u94 94),Z2882,Z2882⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4350,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1206,Z5251,Z1206,Z1206⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 Z2983 126),(R Z7455 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z321,Z4734,Z321,Z321⟩,⟨Z1445,Z5386,Z1445,Z1445⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z6626 u64 64),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,⟨Z3325,Z7682,Z3325,Z3325⟩⟩,⟨⟨(R u74 Z605 74),Z4862,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1755,(R Z5527 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2613 113),(R (R Z7057 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3672⟩,⟨⟨Z1023,Z4992,Z1023,Z1023⟩,⟨(R Z1967 u6 6),Z5768,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u63 Z2795 63),(R (R (R (R Z7353 u16 16) u28 28) u80 80) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4480,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1223,Z5282,Z1223,Z1223⟩,⟨(R (R u43 Z2225 43) u47 47),(R Z6310 u28 28),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3052,(R Z7502 u28 28),Z3052,Z3052⟩⟩,⟨⟨Z360,Z4774,Z360,Z360⟩,⟨(R (R (R u93 Z1514 93) u94 94) u125 125),(R Z5421 u87 87),(R (R (R u93 Z1514 93) u94 94) u125 125),(R (R (R u93 Z1514 93) u94 94) u125 125)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6773 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3437,(R Z7776 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R Z775 u80 80),Z4884,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1830 107),(R (R Z5560 u87 87) u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2660,(R Z7141 u94 94),Z2660,Z2660⟩,Z3716⟩,⟨⟨Z1041,Z5024,Z1041,Z1041⟩,⟨Z2032,Z5797,Z2032,Z2032⟩,⟨Z2841,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2841,Z2841⟩,Z4036⟩⟩,⟨⟨⟨Z174,Z4594,Z174,Z174⟩,⟨Z1253,Z5317,Z1253,Z1253⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,⟨Z3098,(R Z7602 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R Z404 u80 80),Z4794,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u63 Z1592 63),Z5464,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3517,Z7823,Z3517,Z3517⟩⟩,⟨⟨(R (R Z934 u66 66) u90 90),Z4931,(R (R Z934 u66 66) u90 90),(R (R Z934 u66 66) u90 90)⟩,⟨Z1866,Z5667,Z1866,Z1866⟩,⟨Z2676,(R (R Z7308 u16 16) u80 80),Z2676,Z2676⟩,Z3799⟩,⟨⟨Z1110,Z5051,Z1110,Z1110⟩,⟨Z2057,(R Z5828 u102 102),Z2057,Z2057⟩,⟨Z2869,(R (R Z7390 u16 16) u80 80),Z2869,Z2869⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1391,(R Z5337 u87 87),Z1391,Z1391⟩,⟨(R u107 Z2275 107),(R Z6538 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R Z7647 u28 28),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4818 u87 87) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1669,(R Z5484 u102 102),Z1669,Z1669⟩,⟨(R u113 Z2553 113),(R Z6851 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨Z989,Z4957,Z989,Z989⟩,⟨Z1886,Z5693,Z1886,Z1886⟩,⟨(R Z2731 u125 125),(R (R (R Z7334 u16 16) u80 80) u94 94),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3854⟩,⟨⟨Z1154,(R Z5214 u102 102),Z1154,Z1154⟩,⟨Z2082,(R (R Z6108 u16 16) u80 80),Z2082,Z2082⟩,⟨Z2886,Z7421,Z2886,Z2886⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4358,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,Z5255,Z1210,Z1210⟩,⟨(R Z2177 u10 10),(R (R Z6270 u16 16) u80 80),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R Z2996 u90 90),Z7468,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z333,Z4741,Z333,Z333⟩,⟨Z1449,(R Z5392 u102 102),Z1449,Z1449⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6678,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3337,(R (R Z7688 u28 28) u94 94),Z3337,Z3337⟩⟩,⟨⟨(R Z616 u80 80),(R Z4868 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R Z5543 u87 87) u102 102),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2626,(R (R Z7062 u16 16) u80 80),Z2626,Z2626⟩,Z3680⟩,⟨⟨Z1028,Z4998,Z1028,Z1028⟩,⟨Z2003,Z5774,Z2003,Z2003⟩,⟨(R u63 Z2804 63),(R (R (R Z7357 u16 16) u28 28) u80 80),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z3974⟩⟩,⟨⟨⟨Z139,Z4500,Z139,Z139⟩,⟨Z1241,(R Z5289 u102 102),Z1241,Z1241⟩,⟨(R u107 Z2229 107),Z6328,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3076 u28 28),(R Z7526 u28 28),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z376 u6 6),Z4778,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u26 Z1530 26),(R Z5425 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2497 49),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3464,(R Z7782 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4890,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1843,(R Z5566 u87 87),Z1843,Z1843⟩,⟨Z2664,(R (R Z7293 u16 16) u80 80),Z2664,Z2664⟩,Z3756⟩,⟨⟨(R u93 Z1076 93),(R Z5031 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,⟨Z2847,(R (R Z7375 u16 16) u80 80),Z2847,Z2847⟩,Z4061⟩⟩,⟨⟨⟨Z184,Z4604,Z184,Z184⟩,⟨(R Z1304 u90 90),Z5321,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2246 43),Z6450,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3102,Z7614,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z446 65),Z4801,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1610 93),Z5468,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨Z2522,(R Z6819 u28 28),Z2522,Z2522⟩,⟨Z3531,Z7835,Z3531,Z3531⟩⟩,⟨⟨Z957,Z4937,Z957,Z957⟩,⟨Z1873,Z5673,Z1873,Z1873⟩,⟨Z2680,(R (R Z7314 u16 16) u80 80),Z2680,Z2680⟩,Z3811⟩,⟨⟨(R u70 Z1124 70),Z5198,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2061,Z5839,Z2061,Z2061⟩,⟨Z2874,(R (R (R Z7394 u16 16) u64 64) u80 80),Z2874,Z2874⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4661,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1395,Z5358,Z1395,Z1395⟩,⟨(R u45 Z2298 45),(R Z6560 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z3303 126),(R Z7652 u94 94),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4822 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1675 u80 80) u94 94),Z5490,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2557 113),Z6865,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩,⟨⟨Z995,Z4961,Z995,Z995⟩,⟨Z1890,Z5702,Z1890,Z1890⟩,⟨(R Z2756 u62 62),(R (R Z7338 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3861⟩,⟨⟨Z1158,Z5218,Z1158,Z1158⟩,⟨Z2092,Z6140,Z2092,Z2092⟩,⟨Z2891,Z7426,Z2891,Z2891⟩,Z4280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4330,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R Z5228 u87 87),Z1167,Z1167⟩,⟨(R Z2097 u102 102),(R (R Z6236 u16 16) u80 80),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u113 Z2934 113),(R Z7433 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z307,Z4680,Z307,Z307⟩,⟨Z1407,Z5377,Z1407,Z1407⟩,⟨(R u45 Z2307 45),(R Z6586 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3308,Z7669,Z3308,Z3308⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z4843,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5499,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6873 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3649⟩,⟨⟨Z1005,(R Z4970 u87 87),Z1005,Z1005⟩,⟨(R u109 Z1931 109),Z5757,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2769 126),(R (R (R Z7343 u16 16) u28 28) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4388 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1215,Z5273,Z1215,Z1215⟩,⟨(R Z2202 u110 110),(R (R Z6288 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7477,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨Z348,Z4746,Z348,Z348⟩,⟨(R Z1460 u90 90),Z5400,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z6764 u16 16) u80 80),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3394,(R (R Z7753 u28 28) u64 64),Z3394,Z3394⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4873,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u43 Z1802 43),(R Z5548 u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2646,Z7077,Z2646,Z2646⟩,Z3688⟩,⟨⟨Z1033,Z5015,Z1033,Z1033⟩,⟨(R Z2018 u47 47),Z5783,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z2834 u127 127),(R (R (R Z7362 u16 16) u80 80) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩,(R Z3996 u87 87)⟩⟩,⟨⟨⟨Z158,Z4566,Z158,Z158⟩,⟨Z1246,Z5299,Z1246,Z1246⟩,⟨(R u107 Z2235 107),Z6356,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3085,(R (R Z7538 u64 64) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u70 Z382 70),(R Z4785 u87 87),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u63 Z1579 63),Z5445,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2509 113),Z6786,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3493,(R Z7788 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u26 Z894 26),Z4921,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1856,(R Z5577 u87 87),Z1856,Z1856⟩,⟨Z2669,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2669,Z2669⟩,Z3762⟩,⟨⟨Z1097,Z5038,Z1097,Z1097⟩,⟨Z2050,(R Z5817 u102 102),Z2050,Z2050⟩,⟨Z2859,(R (R Z7383 u16 16) u80 80),Z2859,Z2859⟩,(R Z4068 u87 87)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4624 u102 102),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1360,(R Z5330 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2251 43),Z6464,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z7627,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z512,Z4807,Z512,Z512⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5475,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z6839 u28 28) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z7845 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z971,Z4945,Z971,Z971⟩,⟨Z1879,(R Z5681 u102 102),Z1879,Z1879⟩,⟨Z2705,(R (R (R Z7322 u16 16) u28 28) u80 80),Z2705,Z2705⟩,Z3825⟩,⟨⟨(R u70 Z1137 70),Z5203,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2066,Z5854,Z2066,Z2066⟩,⟨Z2879,(R Z7402 u94 94),Z2879,Z2879⟩,(R Z4224 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4340 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1203,(R Z5232 u87 87),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6248 u16 16) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 Z2973 126),(R Z7448 u28 28),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z315,Z4700,Z315,Z315⟩,⟨Z1411,Z5383,Z1411,Z1411⟩,⟨(R u45 Z2311 45),(R (R Z6600 u64 64) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,Z7678,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z591 u10 10) u16 16) u28 28),Z4859,(R (R (R Z591 u10 10) u16 16) u28 28),(R (R (R Z591 u10 10) u16 16) u28 28)⟩,⟨Z1742,(R Z5523 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2604 113),(R (R Z7054 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3654⟩,⟨⟨Z1020,(R Z4974 u87 87),Z1020,Z1020⟩,⟨Z1964,(R Z5763 u102 102),Z1964,Z1964⟩,⟨(R u126 Z2778 126),(R (R Z7349 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4408 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1219,Z5279,Z1219,Z1219⟩,⟨(R u43 Z2222 43),Z6298,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),Z7483,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z352 u87 87),Z4769,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1464,Z5408,Z1464,Z1464⟩,⟨Z2478,(R (R (R Z6769 u16 16) u28 28) u80 80),Z2478,Z2478⟩,⟨Z3433,(R (R Z7762 u28 28) u64 64),Z3433,Z3433⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4879 u102 102),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u107 Z1819 107),(R Z5554 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2650,(R Z7117 u64 64),Z2650,Z2650⟩,Z3710⟩,⟨⟨Z1038,(R Z5021 u102 102),Z1038,Z1038⟩,⟨Z2025,(R Z5792 u102 102),Z2025,Z2025⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R (R Z7366 u16 16) u80 80) u94 94),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩,Z4026⟩⟩,⟨⟨⟨Z164,Z4578,Z164,Z164⟩,⟨(R Z1250 u87 87),Z5307,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2239 107),Z6392,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3091,(R Z7598 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u70 Z391 70),(R Z4791 u102 102),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1589,Z5449,Z1589,Z1589⟩,⟨(R u113 Z2513 113),(R Z6797 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R (R Z7795 u64 64) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z931 u90 90),Z4928,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1862,(R Z5664 u102 102),Z1862,Z1862⟩,⟨Z2673,(R (R Z7303 u16 16) u80 80),Z2673,Z2673⟩,Z3773⟩,⟨⟨Z1104,Z5044,Z1104,Z1104⟩,⟨Z2054,(R Z5823 u102 102),Z2054,Z2054⟩,⟨(R Z2866 u64 64),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z4102⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4632 u102 102),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1388,(R Z5334 u87 87),Z1388,Z1388⟩,⟨(R u107 Z2271 107),Z6484,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z7643 u28 28) u94 94),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4814 u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1656,(R Z5481 u102 102),Z1656,Z1656⟩,⟨(R u113 Z2550 113),(R (R Z6847 u28 28) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3604⟩,⟨⟨(R Z985 u87 87),(R Z4952 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1883,Z5687,Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3829⟩,⟨⟨Z1151,Z5210,Z1151,Z1151⟩,⟨Z2072,(R Z5992 u28 28),Z2072,Z2072⟩,⟨Z2883,Z7416,Z2883,Z2883⟩,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1207,Z5252,Z1207,Z1207⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u126 Z2984 126),(R Z7456 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z328,Z4736,Z328,Z328⟩,⟨Z1446,Z5387,Z1446,Z1446⟩,⟨(R u45 Z2330 45),Z6662,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z7683,Z3327,Z3327⟩⟩,⟨⟨(R u74 Z606 74),Z4863,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1756,(R Z5528 u87 87),Z1756,Z1756⟩,⟨(R u113 Z2614 113),(R (R (R Z7058 u16 16) u28 28) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3674⟩,⟨⟨Z1024,Z4993,Z1024,Z1024⟩,⟨(R Z1968 u6 6),Z5769,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u63 Z2796 63),(R (R (R Z7354 u16 16) u28 28) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4482 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1226,(R Z5286 u102 102),Z1226,Z1226⟩,⟨(R u107 Z2226 107),(R Z6312 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R Z7503 u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z363,Z4775,Z363,Z363⟩,⟨(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R Z5422 u87 87),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1515 u77 77) 93) u94 94) u125 125)⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6774 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3439,(R Z7777 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R Z776 u77 77),Z4885,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1837,(R (R Z5561 u87 87) u102 102),Z1837,Z1837⟩,⟨Z2661,(R (R Z7144 u64 64) u94 94),Z2661,Z2661⟩,Z3719⟩,⟨⟨(R Z1064 u29 29),Z5025,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z2035,Z5798,Z2035,Z2035⟩,⟨Z2843,(R (R Z7371 u16 16) u80 80),Z2843,Z2843⟩,Z4038⟩⟩,⟨⟨⟨Z175,Z4596,Z175,Z175⟩,⟨Z1254,Z5318,Z1254,Z1254⟩,⟨(R u43 Z2243 43),Z6434,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3099,(R (R Z7604 u64 64) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z406,Z4795,Z406,Z406⟩,⟨(R u93 Z1599 93),(R Z5465 u102 102),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u113 Z2517 113),Z6812,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3519,(R Z7826 u64 64),Z3519,Z3519⟩⟩,⟨⟨Z936,Z4932,Z936,Z936⟩,⟨Z1867,Z5668,Z1867,Z1867⟩,⟨Z2677,(R (R Z7309 u16 16) u80 80),Z2677,Z2677⟩,Z3800⟩,⟨⟨Z1113,Z5193,Z1113,Z1113⟩,⟨Z2058,(R Z5829 u102 102),Z2058,Z2058⟩,⟨Z2870,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2870,Z2870⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,Z5353,Z1392,Z1392⟩,⟨(R u107 Z2276 107),(R Z6540 u28 28),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),(R Z7648 u28 28),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4819 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1672 u80 80) u94 94),(R Z5485 u102 102),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2554 113),(R Z6852 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨Z990,(R Z4958 u102 102),Z990,Z990⟩,⟨Z1887,Z5694,Z1887,Z1887⟩,⟨Z2734,(R (R Z7335 u16 16) u80 80),Z2734,Z2734⟩,Z3858⟩,⟨⟨Z1155,Z5215,Z1155,Z1155⟩,⟨Z2083,Z6116,Z2083,Z2083⟩,⟨Z2887,(R Z7422 u64 64),Z2887,Z2887⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4360,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1211,Z5268,Z1211,Z1211⟩,⟨(R Z2178 u10 10),(R (R Z6272 u16 16) u80 80),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2999,Z7469,Z2999,Z2999⟩⟩,⟨⟨Z335,Z4742,Z335,Z335⟩,⟨Z1456,(R Z5393 u102 102),Z1456,Z1456⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6690,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3339,(R Z7695 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u45 Z631 45),Z4869,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1781 u66 66),(R Z5544 u87 87),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2628,(R (R Z7065 u16 16) u80 80),Z2628,Z2628⟩,Z3682⟩,⟨⟨Z1029,Z4999,Z1029,Z1029⟩,⟨Z2006,Z5775,Z2006,Z2006⟩,⟨(R u63 Z2807 63),(R (R (R Z7358 u16 16) u28 28) u80 80),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z3976⟩⟩,⟨⟨⟨Z141,Z4504,Z141,Z141⟩,⟨Z1242,Z5293,Z1242,Z1242⟩,⟨(R u107 Z2230 107),Z6334,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3077 u28 28) u64 64),(R (R Z7530 u28 28) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4779,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R (R (R Z1543 u14 14) u29 29) u62 62),(R Z5426 u87 87),(R (R (R Z1543 u14 14) u29 29) u62 62),(R (R (R Z1543 u14 14) u29 29) u62 62)⟩,⟨(R u49 Z2505 49),Z6779,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7783 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4891,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1847,(R Z5569 u87 87),Z1847,Z1847⟩,⟨Z2665,(R (R Z7294 u16 16) u80 80),Z2665,Z2665⟩,Z3758⟩,⟨⟨(R u93 Z1077 93),(R Z5032 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,Z5804,Z2046,Z2046⟩,⟨Z2850,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2850,Z2850⟩,Z4062⟩⟩,⟨⟨⟨Z185,Z4606,Z185,Z185⟩,⟨(R u26 Z1312 26),Z5322,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2247 43),(R Z6454 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3103,Z7618,Z3103,Z3103⟩⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z4803,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,⟨(R (R Z1623 u87 87) u127 127),Z5469,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2523 49),(R Z6820 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z7836 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z959,(R Z4938 u87 87),Z959,Z959⟩,⟨Z1874,Z5674,Z1874,Z1874⟩,⟨Z2681,(R (R Z7315 u16 16) u80 80),Z2681,Z2681⟩,Z3813⟩,⟨⟨(R u70 Z1127 70),Z5199,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2062,Z5843,Z2062,Z2062⟩,⟨Z2875,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2875,Z2875⟩,Z4206⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z4664,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1397,Z5360,Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R (R Z6566 u28 28) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3304 126),(R Z7653 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4823 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1677 u80 80) u94 94),Z5491,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2558 113),Z6866,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩,⟨⟨Z996,Z4962,Z996,Z996⟩,⟨(R u45 Z1892 45),(R Z5753 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2757,(R (R Z7339 u16 16) u80 80),Z2757,Z2757⟩,Z3862⟩,⟨⟨Z1160,Z5219,Z1160,Z1160⟩,⟨Z2093,Z6148,Z2093,Z2093⟩,⟨Z2892,Z7427,Z2892,Z2892⟩,(R Z4282 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30729 ok30729)
