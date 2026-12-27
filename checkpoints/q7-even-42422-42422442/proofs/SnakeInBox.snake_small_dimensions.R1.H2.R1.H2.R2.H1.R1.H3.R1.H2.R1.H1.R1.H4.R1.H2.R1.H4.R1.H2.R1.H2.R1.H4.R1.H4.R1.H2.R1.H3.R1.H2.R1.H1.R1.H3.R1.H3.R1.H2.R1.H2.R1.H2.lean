import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s26476 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749701120606252) (lf 57349) (lf 57349)) (node (lf 8412490009117514285188) (lf 9150341752166807830558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576082975) (lf 6567707499954620760076) (lf 34638576082975) (lf 34638576082975)) (node (lf 7449960491) (lf 801731996895559718) (lf 7449960491) (lf 7449960491))) (node (node (lf 92919001391241) (lf 7084234350616960499728) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053936882281627786) (lf 819749693805674540) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772278987) (lf 7674728317161321299980) (lf 15772278987) (lf 15772278987)) (node (lf 8121131113) (lf 8781713125362212110384) (lf 8121131113) (lf 8121131113))) (node (node (lf 114909770817679) (lf 83566776254488) (lf 114909770817679) (lf 114909770817679)) (node (lf 91277957943850287122137102) (lf 9150512902146787754038) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098995421161226388) (lf 8560081965106489327636) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162407)) (node (node (lf 972865490711134356) (lf 864777994168942620) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638307680295) (lf 129756532932664) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709555343520) (lf 1044938478381236284) (lf 123709555343520) (lf 123709555343520)) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 136350381572142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 7084369466302363254814) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 869299194305052832) (lf 6272631652368769122316) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040943823) (lf 7674638261661448142890) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 6198817656675055681552) (lf 11476787339) (lf 11476787339)) (node (lf 33538393350157) (lf 900814488306401324) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 8707601871202370748430) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443613373) (lf 8781532982476628590642) (lf 16443613373) (lf 16443613373))) (node (node (lf 10134659219) (lf 756688303369289752) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 1117009263874179130) (lf 4362477585) (lf 4362477585)) (node (lf 1630359) (lf 765702107344224292) (lf 1630359) (lf 1630359)) (lf 3408183)) (node (node (lf 1302559) (lf 94561892663324) (lf 1302559) (lf 1302559)) (node (lf 4362543159) (lf 738678308946083848) (lf 4362543159) (lf 4362543159)) (node (lf 1597603) (lf 6936723459416915230756) (lf 1597603) (lf 1597603)) (lf 89620398440472))) (node (node (node (lf 13221666949) (lf 123158389325882) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 9150485867354883948574) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 765688906225369100) (lf 1630279) (lf 1630279)) (node (lf 860241) (lf 7231970447087142141994) (lf 860241) (lf 860241))) (node (node (lf 43433863667727) (lf 7822194185559232315408) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511141) (lf 9150539918246993887276) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510223439) (lf 8560136005003482988558) (lf 6510223439) (lf 6510223439)) (node (lf 211114286383168) (lf 7674728343549600366652) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 83572884127876) (lf 864774695634190360) (lf 83572884127876) (lf 83572884127876)) (node (lf 1089971177395601554) (lf 9150539936938691559502) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16711885013) (lf 792727003643379754) (lf 16711885013) (lf 16711885013)) (lf 3342661)) (node (node (lf 855771350710796430) (lf 864791188308672540) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 66524816023577) (lf 747672308692598792) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443547845) (lf 8560081973902582349860) (lf 16443547845) (lf 16443547845)) (lf 10939219996))) (node (node (node (lf 40133852274697) (lf 954873083104755784) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289417) (lf 92362869424168) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485861384) (lf 801717703244398604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16712114389) (lf 855780690384846896) (lf 16712114389) (lf 16712114389))) (node (node (lf 44531361898509) (lf 1116971880478621712) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941189349391) (lf 1117005965339246638) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085524113) (lf 6567779561946705330196) (lf 123709085524113) (lf 123709085524113)) (lf 3424537)) (node (node (lf 12282159239) (lf 7600923333064909127704) (lf 12282159239) (lf 12282159239)) (node (lf 3825508373) (lf 950356289404665892) (lf 3825508373) (lf 3825508373)) (node (lf 1728715) (lf 846774597218435122) (lf 1728715) (lf 1728715)) (lf 3359063)) (node (node (lf 1008911880453030032) (lf 1116998268757737500) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 33539064438813) (lf 846751500763332616) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121032777) (lf 1098968476816965668) (lf 8121032777) (lf 8121032777)) (lf 927831144039825438)))) (node (node (node (node (lf 1204357) (lf 954870334929666092) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 7084324430306089467934) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575583) (lf 9002677717688710758412) (lf 12953575583) (lf 12953575583)) (node (lf 16040943819) (lf 936839987327336486) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379382255801213173892) (lf 9150269686876188377104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538393350187) (lf 927836086473179180) (lf 33538393350187) (lf 33538393350187)) (node (lf 14027415693) (lf 6567707501054132387854) (lf 14027415693) (lf 14027415693)) (node (lf 8120901689) (lf 1044932977064607794) (lf 8120901689) (lf 8120901689))) (node (node (lf 97317584773261) (lf 954846689523630104) (lf 97317584773261) (lf 97317584773261)) (node (lf 3288719405) (lf 900825483422728250) (lf 3288719405) (lf 3288719405)) (node (lf 974919) (lf 6936777493816350752788) (lf 974919) (lf 974919)) (lf 3424553)) (node (node (lf 1269787) (lf 1008893184392282140) (lf 1269787) (lf 1269787)) (node (lf 93696104730989123407855638) (lf 6051162634893771505672) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990885) (lf 1062953976402378814) (lf 1990885) (lf 1990885)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 878307492667850806) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 900806791725006878) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 6936714439023520940044) (lf 1614019) (lf 1614019)) (node (lf 909421) (lf 801734195918815274) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 7084261372214724771856) (lf 1155085) (lf 1155085)) (node (lf 59927477723173) (lf 7379562415175108132908) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644899552838074382) (lf 6936741461720796839950) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16376496316) (lf 1044938474622779448) (lf 16376496316) (lf 16376496316))) (node (node (lf 12013723795) (lf 9150341748868272947224) (lf 12013723795) (lf 12013723795)) (node (lf 106114751766673) (lf 8265042170506912530496) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 846766900637040676) (lf 6510288981) (lf 6510288981)) (lf 3391803)) (node (node (lf 10551960982613777367054) (lf 954857684640038940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953558569) (lf 846764700003172360) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047258149) (lf 6567806592340562624548) (lf 7047258149) (lf 7047258149)) (lf 107212584730648))) (node (node (node (lf 2617319431) (lf 900827140743299136) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 8265096195010743402526) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893165191) (lf 7674611223571009454092) (lf 13893165191) (lf 13893165191)) (node (lf 13577299093589848621104) (lf 8781496949281563050026) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 87420906365063) (lf 864770297587679248) (lf 87420906365063) (lf 87420906365063)) (node (lf 130304812916909) (lf 1008906378532012078) (lf 130304812916909) (lf 130304812916909)) (node (lf 53331750363153) (lf 738678309751390228) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326211) (lf 8781695117560772362300) (lf 3326211) (lf 3326211))) (node (node (lf 116558434312324) (lf 819738698957897752) (lf 116558434312324) (lf 116558434312324)) (node (lf 3825623077) (lf 950362884863918092) (lf 3825623077) (lf 3825623077)) (node (lf 15101272217) (lf 882798996190953514) (lf 15101272217) (lf 15101272217)) (lf 3457353)) (node (node (lf 106113677910161) (lf 1008906378532012060) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064487979) (lf 6494019600652427411464) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274535) (lf 801730897383931940) (lf 7047274535) (lf 7047274535)) (lf 113262784528412))) (node (node (node (lf 79791760605864921497911300) (lf 1008922875703066708) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044928033423917192) (lf 7084369471799921393704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 9002812825677532119052) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147447) (lf 1098975073886732336) (lf 8121147447) (lf 8121147447))) (node (node (lf 26939175837705) (lf 8265006115321614434320) (lf 26939175837705) (lf 26939175837705)) (node (lf 34637904994319) (lf 864791188308705334) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728707) (lf 8707601874500905631764) (lf 1728707) (lf 1728707)) (lf 3391773)) (node (node (lf 10330428896601853558792) (lf 7822320290746845429784) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7852236837) (lf 1098994318561935396) (lf 7852236837) (lf 7852236837)) (node (lf 6510321693) (lf 1062947379332612146) (lf 6510321693) (lf 6510321693)) (lf 3318163)) (node (node (lf 352291) (lf 1117002666804314140) (lf 352291) (lf 352291)) (node (lf 4094009373) (lf 7674692286165279014920) (lf 4094009373) (lf 4094009373)) (node (lf 108807751456828358694338600) (lf 8560136017098110894116) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 774711505823563816)))) (node (node (node (node (lf 1204359) (lf 1116999921515298860) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 9150359766565317345310) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575929) (lf 792721504743063564) (lf 4362575929) (lf 4362575929)) (node (lf 1941613) (lf 7674692302657953431590) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767399556) (lf 819734300642738192) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741897609229) (lf 819749694074175532) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027366541) (lf 87970460139534) (lf 14027366541) (lf 14027366541)) (node (lf 1121531563521933528) (lf 9002857882564526833714) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 114909770817673) (lf 711652307095502872) (lf 114909770817673) (lf 114909770817673)) (node (lf 3288719377) (lf 1116998268757737530) (lf 3288719377) (lf 3288719377)) (node (lf 1777875) (lf 846758097833099284) (lf 1777875) (lf 1777875)) (lf 3522863)) (node (node (lf 10671579283) (lf 819747494782369820) (lf 10671579283) (lf 10671579283)) (node (lf 105015642841239) (lf 7231754255613330292744) (lf 105015642841239) (lf 105015642841239)) (node (lf 1990887) (lf 1071984265401319528) (lf 1990887) (lf 1990887)) (lf 734170311808974864))) (node (node (node (lf 9463472261) (lf 1116992774085738550) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 1116979577060016158) (lf 57727649128487) (lf 57727649128487)) (node (lf 11953940559313576148996) (lf 8707601870102859120652) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909393) (lf 8707664936990316838954) (lf 909393) (lf 909393))) (node (node (lf 9731940485) (lf 6346436645261274316816) (lf 9731940485) (lf 9731940485)) (node (lf 97318390292621) (lf 9150449846254446313516) (lf 97318390292621) (lf 97318390292621)) (node (lf 131405532717199) (lf 8560081961807954444302) (lf 131405532717199) (lf 131405532717199)) (node (lf 2015422) (lf 1062953972912341048) (lf 2015422) (lf 2015422))) (node (node (lf 1946329107) (lf 7084324427007554584600) (lf 1946329107) (lf 1946329107)) (node (lf 97318323159184) (lf 9150512907644345892928) (lf 97318323159184) (lf 97318323159184)) (node (lf 6510288969) (lf 1044925284241702948) (lf 6510288969) (lf 6510288969)) (lf 3408193)) (node (node (lf 105014166282391) (lf 3892690972) (lf 105014166282391) (lf 105014166282391)) (node (lf 4362543145) (lf 6272631650169745866760) (lf 4362543145) (lf 4362543145)) (node (lf 6778560549) (lf 7674611236765148987428) (lf 6778560549) (lf 6778560549)) (lf 954852741401444376))) (node (node (node (lf 13355786375) (lf 954870336271843392) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 6715389554328785485864) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 6567833600744187363340) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007157) (lf 8560226092389193351210) (lf 2007157) (lf 2007157))) (node (node (lf 7600770206283894702214) (lf 819734300911386640) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6936768500368374268044) (lf 123151745237038) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206735) (lf 87970862792724) (lf 15101206735) (lf 15101206735)) (lf 3293455)) (node (node (lf 3691241495) (lf 8264961083723387158552) (lf 3691241495) (lf 3691241495)) (node (lf 4094058517) (lf 950357387842568212) (lf 4094058517) (lf 4094058517)) (node (lf 761931) (lf 1098971778305130538) (lf 761931) (lf 761931)) (lf 3440975)) (node (node (lf 123705863905425) (lf 113254932627484) (lf 123705863905425) (lf 123705863905425)) (node (lf 94905178124558541550665754) (lf 8560054936911655288840) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638257863) (lf 8560090981101837107236) (lf 15638257863) (lf 15638257863)) (lf 136350381572124))) (node (node (node (lf 84122371432583) (lf 1117015863829921888) (lf 84122371432583) (lf 84122371432583)) (node (lf 32438747504683) (lf 1008898681950650408) (lf 32438747504683) (lf 32438747504683)) (node (lf 7969930299079227113608) (lf 1098955282677432332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712130791) (lf 8560136023695180660784) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035389090457605750796) (lf 9150512881256066826256) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 61026049810471) (lf 7379562420672666271798) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 6494019607249497178132) (lf 64327135043605) (lf 64327135043605)) (lf 3359007)) (node (node (lf 10330573028832560971784) (lf 9150512885654113337368) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11363716799950966112292) (lf 116009885696042) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 778271) (lf 107762877497400) (lf 778271) (lf 778271)) (lf 3473761)) (node (node (lf 1466531) (lf 1008922871206674460) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 6051171644292049518604) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474212521) (lf 9002947946860493013028) (lf 128108474212521) (lf 128108474212521)) (lf 92369915953192)))) (node (node (node (node (lf 1335435) (lf 107215269134382) (lf 1335435) (lf 1335435)) (node (lf 819747502366670982) (lf 954849988058660894) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691323553) (lf 882793497290637324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676909) (lf 792726996664057898) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403029131) (lf 927820693310242832) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 7822239236948668891180) (lf 59926403964941) (lf 59926403964941)) (node (lf 114362766885004) (lf 6493992582353198022670) (lf 114362766885004) (lf 114362766885004)) (node (lf 136905708339416) (lf 8707718984583891894322) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7674638247921714299016) (lf 7822131139562495524888) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 3288702993) (lf 954876376337989690) (lf 3288702993) (lf 3288702993)) (node (lf 1728711) (lf 1098959680723943444) (lf 1728711) (lf 1728711)) (lf 3424565)) (node (node (lf 10478164980977407000588) (lf 1008898681950502940) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1107989974220161190) (lf 6936615357632695353352) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925315) (lf 6272640672762163413028) (lf 1925315) (lf 1925315)) (lf 878307490117713936))) (node (node (node (lf 10000375941) (lf 113262784528442) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 8265006123018195828766) (lf 31339370061861) (lf 31339370061861)) (node (lf 13490495621) (lf 6936723446222775697420) (lf 13490495621) (lf 13490495621)) (node (lf 7315726385) (lf 1044928579018096682) (lf 7315726385) (lf 7315726385))) (node (node (lf 1171471) (lf 6715389541134645952528) (lf 1171471) (lf 1171471)) (node (lf 130303739125925) (lf 7822347323339725979692) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071970524325265550) (lf 846754799298215950) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 991329) (lf 1062977062656868408) (lf 991329) (lf 991329))) (node (node (lf 1946329093) (lf 8264916047727113371672) (lf 1946329093) (lf 1946329093)) (node (lf 1466419) (lf 7822347338732888768584) (lf 1466419) (lf 1466419)) (node (lf 5973286937) (lf 91270202982438) (lf 5973286937) (lf 5973286937)) (lf 3547567)) (node (node (lf 720663361889681550) (lf 116553870065692) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8120639529) (lf 7231862342004387381256) (lf 8120639529) (lf 8120639529)) (node (lf 15638241445) (lf 6567833613938326896676) (lf 15638241445) (lf 15638241445)) (lf 89620801110044))) (node (node (node (lf 11208417415) (lf 1008913531800387648) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 7822194198753371848744) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877828) (lf 8560081960708442816524) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712114419) (lf 7010564485504485965872) (lf 16712114419) (lf 16712114419))) (node (node (lf 927828394254614662) (lf 9150404794865009737744) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707709974640019669132) (lf 954868679756480558) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573265) (lf 1062937482922655764) (lf 123709085573265) (lf 123709085573265)) (lf 3457297)) (node (node (lf 12282175639) (lf 954846689523875864) (lf 12282175639) (lf 12282175639)) (node (lf 7852154901) (lf 116010423418930) (lf 7852154901) (lf 7852154901)) (node (lf 679963) (lf 1044931881311469616) (lf 679963) (lf 679963)) (lf 3391829)) (node (node (lf 1008894837821472912) (lf 900825483422728220) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 35738222026797) (lf 7674638242969750470664) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911015) (lf 855774093315080228) (lf 16040911015) (lf 16040911015)) (lf 89620801339422))) (node (node (node (lf 84122371432581) (lf 5829855753602429288464) (lf 84122371432581) (lf 84122371432581)) (node (lf 129204227498123) (lf 8265006128515753967656) (lf 129204227498123) (lf 129204227498123)) (node (lf 8560262142083443753096) (lf 8560136003903971360780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2023607) (lf 8560172052492199690288) (lf 2023607) (lf 2023607))) (node (node (lf 97316511015053) (lf 711652306021744664) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585063) (lf 9150449851752004452406) (lf 61027123585063) (lf 61027123585063)) (node (lf 134704470204565) (lf 8707628896098669903892) (lf 134704470204565) (lf 134704470204565)) (lf 3490079)) (node (node (lf 119307280490633) (lf 756691601501437980) (lf 119307280490633) (lf 119307280490633)) (node (lf 1499191) (lf 116010422566962) (lf 1499191) (lf 1499191)) (node (lf 15101264080) (lf 134151156957240) (lf 15101264080) (lf 15101264080)) (lf 3211625)) (node (node (lf 95119098552453) (lf 756691601904173086) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356211743) (lf 720657313635139596) (lf 35738356211743) (lf 35738356211743)) (node (lf 1049465172316979368) (lf 792724797640802342) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 1008913530189774888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568939208748) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 774706000413687838) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638307647519) (lf 666609714423037964) (lf 34638307647519) (lf 34638307647519)) (node (lf 16040960235) (lf 8560090982201348735014) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187435657) (lf 7600743184681767469072) (lf 110511187435657) (lf 110511187435657)) (node (lf 128654337392778) (lf 94561892679724) (lf 128654337392778) (lf 128654337392778)) (node (lf 15772246155) (lf 8560172032700990390284) (lf 15772246155) (lf 15772246155)) (node (lf 8121131065) (lf 846774590507515954) (lf 8121131065) (lf 8121131065))) (node (node (lf 114910844559503) (lf 864774695634042904) (lf 114910844559503) (lf 114910844559503)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 8707655917696434176020) (lf 729159) (lf 729159)) (lf 3211559)) (node (node (lf 972861642219094152) (lf 900806791724777500) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307680279) (lf 134154579509304) (lf 34638307680279) (lf 34638307680279)) (node (lf 106994141370981130044981282) (lf 1062952876890751036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3449251))) (node (node (node (lf 1089541) (lf 136352529055790) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 7822239229252087496734) (lf 1384489) (lf 1384489)) (node (lf 106115624206496) (lf 6493992581253686394892) (lf 106115624206496) (lf 106115624206496)) (node (lf 16040911055) (lf 8560081977201117233194) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 711647909048991760) (lf 11476885643) (lf 11476885643)) (node (lf 59927477755949) (lf 954857684640153644) (lf 59927477755949) (lf 59927477755949)) (node (lf 100948774286038799349235726) (lf 6936723447322287325198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1999084) (lf 8707908135768241799218) (lf 1999084) (lf 1999084))) (node (node (lf 10403094675) (lf 756688304174596120) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 1117015860944044090) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 2023575) (lf 792723705108496420) (lf 2023575) (lf 2023575)) (lf 3424567)) (node (node (lf 10551960965571011592206) (lf 864785690750451740) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 3825655849) (lf 765699906710355976) (lf 3825655849) (lf 3825655849)) (node (lf 8929278100447367282850) (lf 8560036937906308562980) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 774708756306296856))) (node (node (node (lf 13221798021) (lf 136350381572154) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 7822347315643144585246) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 6936741460621285212172) (lf 5302198343) (lf 5302198343)) (node (lf 860209) (lf 7674692304856976687146) (lf 860209) (lf 860209))) (node (node (lf 81604190059559036492267526) (lf 9150359758868735950864) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412305) (lf 8781496933888400261134) (lf 53331750412305) (lf 53331750412305)) (node (lf 3162371) (lf 8560172059089269456956) (lf 3162371) (lf 3162371))) (node (node (lf 116558434312338) (lf 954846689523777560) (lf 116558434312338) (lf 116558434312338)) (node (lf 133052920774802) (lf 9150593980134220103758) (lf 133052920774802) (lf 133052920774802)) (node (lf 14564368537) (lf 801734202898137130) (lf 14564368537) (lf 14564368537)) (lf 3375433)) (node (node (lf 88521357598865) (lf 900819985864507420) (lf 88521357598865) (lf 88521357598865)) (node (lf 66524279021593) (lf 6936723444023752441864) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547813) (lf 8707655926492527198244) (lf 16443547813) (lf 16443547813)) (lf 13086703644))) (node (node (node (lf 40134926016521) (lf 954876383787122766) (lf 40134926016521) (lf 40134926016521)) (node (lf 792726454291169416) (lf 864783491727212584) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 128107132035271) (lf 6936777489418304241676) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547861) (lf 936845484885475376) (lf 16443547861) (lf 16443547861))) (node (node (lf 26939175854089) (lf 7379562399781945344016) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026184060971) (lf 1008922871206674478) (lf 61026184060971) (lf 61026184060971)) (node (lf 1008921229322158224) (lf 738671706507608084) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3473689)) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 7852204069) (lf 950357388916310052) (lf 7852204069) (lf 7852204069)) (node (lf 1663131) (lf 855781796473192498) (lf 1663131) (lf 1663131)) (lf 3424599)) (node (node (lf 1335331) (lf 927851479636181020) (lf 1335331) (lf 1335331)) (node (lf 4362575917) (lf 1044909887320424456) (lf 4362575917) (lf 4362575917)) (node (lf 8121032745) (lf 7010609514903689986084) (lf 8121032745) (lf 8121032745)) (lf 927848736225869854)))) (node (node (node (node (lf 1335429) (lf 1008900885470511148) (lf 1335429) (lf 1335429)) (node (lf 30239724199943) (lf 7379472335485979164702) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819292319) (lf 738678309214519308) (lf 12819292319) (lf 12819292319)) (node (lf 16040943787) (lf 1044926379994841126) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454313395251101828) (lf 711647907975233552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 954857684640055340) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906463941) (lf 666610813934665742) (lf 15906463941) (lf 15906463941)) (node (lf 113643491687329514818043960) (lf 1062947375842525234) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 114909770817677) (lf 1008889885857382424) (lf 114909770817677) (lf 114909770817677)) (node (lf 3288719401) (lf 927847081589604410) (lf 3288719401) (lf 3288719401)) (node (lf 581655) (lf 7674647256766074994708) (lf 581655) (lf 581655)) (lf 3195179)) (node (node (lf 2080612379) (lf 1116979577059786780) (lf 2080612379) (lf 2080612379)) (node (lf 93696104730989123407757334) (lf 6272523563778688778248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876163) (lf 1062957274937262148) (lf 1876163) (lf 1876163)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 927848737836482614) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 927828389891883038) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 7231862344203410636812) (lf 1630403) (lf 1630403)) (node (lf 7449976881) (lf 6936777505910978658346) (lf 7449976881) (lf 7449976881))) (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 7600923344060025405484) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967755) (lf 792711603501269006) (lf 131405666967755) (lf 131405666967755)) (node (lf 16376496316) (lf 1071960072789655608) (lf 16376496316) (lf 16376496316))) (node (node (lf 12013756563) (lf 774702701878804504) (lf 12013756563) (lf 12013756563)) (node (lf 106114751733905) (lf 9150485886046581620800) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973385289) (lf 855774099891798052) (lf 5973385289) (lf 5973385289)) (lf 3506491)) (node (node (lf 86441664369572064459407374) (lf 1008900880973791260) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35737953558553) (lf 1044923083607834632) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 765702100364902436) (lf 7852630117) (lf 7852630117)) (lf 864780748853870616))) (node (node (node (lf 2617368583) (lf 927847087293972544) (lf 2617368583) (lf 2617368583)) (node (lf 57728185999369) (lf 9150539910550412492830) (lf 57728185999369) (lf 57728185999369)) (node (lf 8486430125394151096454) (lf 8560054939110678544396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443662515) (lf 8707718980185845383210) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431687) (lf 954842291477266448) (lf 113809185431687) (lf 113809185431687)) (node (lf 130304007577741) (lf 1116992771199516718) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416017) (lf 765699907515662356) (lf 5436416017) (lf 5436416017)) (node (lf 3547567) (lf 8781695128555888640080) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 7084369463003828371480) (lf 1237015) (lf 1237015)) (node (lf 3825623061) (lf 950340894765252622) (lf 3825623061) (lf 3825623061)) (node (lf 16711885001) (lf 936842191719497770) (lf 16711885001) (lf 16711885001)) (lf 3539273)) (node (node (lf 123705863954577) (lf 1116992771199516700) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576115755) (lf 6936741458422261956616) (lf 34638576115755) (lf 34638576115755)) (node (lf 7449927719) (lf 6936777502612443775012) (lf 7449927719) (lf 7449927719)) (lf 116559171977244))) (node (node (node (lf 79791760605869319544422404) (lf 1008922877850550356) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044931881915957384) (lf 8264961092519480180776) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128107668971721) (lf 846753699786588172) (lf 128107668971721) (lf 128107668971721)) (node (lf 7986798647) (lf 7010609521500759752752) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361882121) (lf 9150449830861283524624) (lf 44531361882121) (lf 44531361882121)) (node (lf 61026184060943) (lf 954863182198292534) (lf 61026184060943) (lf 61026184060943)) (node (lf 1990867) (lf 9002749779680795328532) (lf 1990867) (lf 1990867)) (lf 3440925)) (node (node (lf 10330573011789929414664) (lf 9150485864056349065240) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7852236821) (lf 950356289538883622) (lf 7852236821) (lf 7852236821)) (node (lf 6241820701) (lf 1098976176351641650) (lf 6241820701) (lf 6241820701)) (lf 3375457)) (node (node (lf 1351843) (lf 954876376337989660) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 8560136001704948105224) (lf 12953559213) (lf 12953559213)) (node (lf 136904835915945) (lf 8707709969688055742500) (lf 136904835915945) (lf 136904835915945)) (lf 878296496611885096)))) (node (node (node (node (lf 1335431) (lf 100066497314862) (lf 1335431) (lf 1335431)) (node (lf 100616656707719) (lf 819741997224280094) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 801728703997820940) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941739) (lf 8560136018197622521894) (lf 1941739) (lf 1941739))) (node (node (lf 2885787659) (lf 79168729743376) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 7084369473998944649260) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906513037) (lf 846764700405825550) (lf 15906513037) (lf 15906513037)) (node (lf 136905708437736) (lf 7231979458684443410482) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 114910844559497) (lf 6715326495137909162008) (lf 114910844559497) (lf 114910844559497)) (node (lf 3288703017) (lf 954873077803057210) (lf 3288703017) (lf 3288703017)) (node (lf 1777863) (lf 936830091722686484) (lf 1777863) (lf 1777863)) (lf 3211569)) (node (node (lf 10671579275) (lf 92362869375004) (lf 10671579275) (lf 10671579275)) (node (lf 135801968418983) (lf 7674476113383164837896) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 1099005863165591656) (lf 1892547) (lf 1892547)) (lf 774708755769425936))) (node (node (node (lf 10000343173) (lf 1116999922186387510) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 7379562407478526738462) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681115941660810297348) (lf 8781388846397831544844) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909361) (lf 9002812842170206535722) (lf 909361) (lf 909361))) (node (node (lf 11611021453) (lf 756683905322778640) (lf 11611021453) (lf 11611021453)) (node (lf 130304007577771) (lf 7822320301741961707564) (lf 130304007577771) (lf 130304007577771)) (node (lf 131405532684431) (lf 8707655914397899292686) (lf 131405532684431) (lf 131405532684431)) (node (lf 1949886) (lf 1044949469739221048) (lf 1949886) (lf 1949886))) (node (node (lf 1946361877) (lf 7379472332187444281368) (lf 1946361877) (lf 1946361877)) (node (lf 105564995944592) (lf 8265096213702441074752) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120967257) (lf 1062939682751217700) (lf 8120967257) (lf 8120967257)) (lf 3440961)) (node (node (lf 105014166282383) (lf 105557411610652) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543129) (lf 6493992579054663139336) (lf 4362543129) (lf 4362543129)) (node (lf 15906709733) (lf 8560054952304818077732) (lf 15906709733) (lf 15906709733)) (lf 1008895936929988632))) (node (node (node (lf 10134610055) (lf 1008911876090232867) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402149) (lf 774711498777133096) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 792710503989641228) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679253) (lf 8781695107665167712298) (lf 7852679253) (lf 7852679253))) (node (node (lf 927820697673220230) (lf 7084369458605781860368) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8707709976289488486564) (lf 136347495383086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448465) (lf 846764700808478740) (lf 14027448465) (lf 14027448465)) (lf 3375377)) (node (node (lf 10268893331) (lf 9150404799263056248856) (lf 10268893331) (lf 10268893331)) (node (lf 7852236851) (lf 116008409301012) (lf 7852236851) (lf 7852236851)) (node (lf 1007709) (lf 801737501433020464) (lf 1007709) (lf 1007709)) (lf 3457359)) (node (node (lf 123708011454617) (lf 116553870163996) (lf 123708011454617) (lf 123708011454617)) (node (lf 94905178124558541550600218) (lf 792708304966385672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 8707664933691781955620) (lf 15638257831) (lf 15638257831)) (lf 136352529055772))) (node (node (node (lf 92918464454791) (lf 1117015860944044099) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747488267) (lf 1116985074618155048) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560226109437932765320) (lf 7010609501709550452748) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16712130743) (lf 8707709976285125509168) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389090457605750792) (lf 8265096187314162008080) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 34637770743823) (lf 7600923349557583544374) (lf 34637770743823) (lf 34637770743823)) (node (lf 102762089264516544363790356) (lf 6567806583544469602324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3408159)) (node (node (lf 84122774184073) (lf 8265096191712208519192) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363716799950966112276) (lf 950357389721616432) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1843297) (lf 114359947362360) (lf 1843297) (lf 1843297)) (lf 3514795)) (node (node (lf 1351717) (lf 1117009263874179100) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 6272532573176966791180) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904835670185) (lf 6567806593440074252326) (lf 136904835670185) (lf 136904835670185)) (lf 864783498371137576)))) (node (node (node (node (lf 1597579) (lf 116559171977262) (lf 1597579) (lf 1597579)) (node (lf 1035927981128999074) (lf 1008893184392413214) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 106115557105825) (lf 1044923083876270092) (lf 106115557105825) (lf 106115557105825)) (node (lf 1941677) (lf 6936768498711723900970) (lf 1941677) (lf 1941677))) (node (node (lf 11476770955) (lf 954842291477118992) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350181) (lf 8264961094718503436332) (lf 33538393350181) (lf 33538393350181)) (node (lf 129756332376204) (lf 738668407972724750) (lf 129756332376204) (lf 129756332376204)) (node (lf 136905574121688) (lf 7674728338052042227762) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 7674638256168252833928) (lf 8264852997332330070040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416572945) (lf 1008919572671742010) (lf 35737416572945) (lf 35737416572945)) (node (lf 2023635) (lf 9002857866071852417044) (lf 2023635) (lf 2023635)) (lf 3506485)) (node (node (lf 10478164998020038606868) (lf 1116985074618007580) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1107989974220161174) (lf 6051198663690790535176) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1925283) (lf 6494001601647080685604) (lf 1925283) (lf 1925283)) (lf 927848735286345744))) (node (node (node (lf 11074117765) (lf 116559171977274) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 9150449838557864919070) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 8707610877302113878028) (lf 117111478853765) (lf 117111478853765)) (node (lf 893009) (lf 1062942977796014122) (lf 893009) (lf 893009))) (node (node (lf 25840603766799) (lf 774698304637599760) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460059277) (lf 8265069181109560524844) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 936826793187803150) (lf 1712209) (lf 1712209)) (node (lf 991297) (lf 1099008059235991608) (lf 991297) (lf 991297))) (node (node (lf 5704491029) (lf 9150359763266782461976) (lf 5704491029) (lf 5704491029)) (node (lf 3959873587) (lf 9150539933640156676168) (lf 3959873587) (lf 3959873587)) (node (lf 8120901657) (lf 846768000148668454) (lf 8120901657) (lf 8120901657)) (lf 3178821)) (node (node (lf 855771900802187414) (lf 123151745138716) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8120639513) (lf 8560027915313891016712) (lf 8120639513) (lf 8120639513)) (node (lf 16443613413) (lf 792723698129174564) (lf 16443613413) (lf 16443613413)) (lf 94568939094044))) (node (node (node (lf 13356032135) (lf 1116998271643877440) (lf 13356032135) (lf 13356032135)) (node (lf 97318121808009) (lf 8264916056523206393896) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135164195684672269221896) (lf 8707655913298387664908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905641320661) (lf 8707664940288851722288) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1187857) (lf 864770297587777552) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1008911876090232878) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101206729) (lf 1098966279941685268) (lf 15101206729) (lf 15101206729)) (lf 3522833)) (node (node (lf 10671546515) (lf 1008889885857628184) (lf 10671546515) (lf 10671546515)) (node (lf 4094107685) (lf 14161281080) (lf 4094107685) (lf 4094107685)) (node (lf 1007691) (lf 1062946279820984368) (lf 1007691) (lf 1007691)) (lf 3424597)) (node (node (lf 1008911880453079192) (lf 927847081589604380) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738222026781) (lf 8560081958509419560968) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 936838887815708708) (lf 16577781927) (lf 16577781927)) (lf 107212987383838))) (node (node (node (lf 92918464454789) (lf 684626311284719632) (lf 92918464454789) (lf 92918464454789)) (node (lf 94569476931722) (lf 9150449844055423057960) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695947) (lf 8707709956493916209164) (lf 1695947) (lf 1695947)) (node (lf 16577781943) (lf 8560226095687728234544) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059469) (lf 774702701744455704) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026049777679) (lf 8265042165009354391606) (lf 61026049777679) (lf 61026049777679)) (node (lf 1098997070630109380) (lf 9002776801278559600660) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3522847)) (node (node (lf 119307817394313) (lf 774706000279355420) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638441930803) (lf 1098994319501459506) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709555343520) (lf 855787294031331388) (lf 123709555343520) (lf 123709555343520)) (lf 3309929)) (node (node (lf 125905692598437) (lf 7084306415907579953182) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356146207) (lf 6051198665889813790732) (lf 35738356146207) (lf 35738356146207)) (node (lf 9150634525732254580904) (lf 6936768496512700645414) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 1116985077504344104))))) (node (node (node (node (node (lf 1106053) (lf 900814494413422636) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 6715389548831227346974) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691372703) (lf 6936642381429482881036) (lf 106115691372703) (lf 106115691372703)) (node (lf 15906726091) (lf 846767993437749286) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261177481) (lf 7822104113566684741648) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 864785690750468140) (lf 1417261) (lf 1417261)) (node (lf 14027415749) (lf 8560226075896518934540) (lf 14027415749) (lf 14027415749)) (node (lf 66528306077753) (lf 855781789896474674) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520417976457) (lf 900803493189877784) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416622125) (lf 9150539923744552026166) (lf 35737416622125) (lf 35737416622125)) (node (lf 974937) (lf 9002803822876323872788) (lf 974937) (lf 974937)) (lf 3227943)) (node (node (lf 972865490711134344) (lf 927828389891653660) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 93694038668630720082395158) (lf 1044951125986181200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 1071960076145508412) (lf 1892581) (lf 1892581)) (lf 3539321))) (node (node (node (lf 872488965) (lf 107214597996598) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 9150404802561591132190) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115489988768) (lf 6567779557548658819084) (lf 106115489988768) (lf 106115489988768)) (node (lf 131407344877774) (lf 8707655929791062081578) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 13624500363) (lf 6715326490739862650896) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416781) (lf 1008900880973905964) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 6494019603950962294798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1999036) (lf 9003056040948131495986) (lf 1999036) (lf 1999036))) (node (node (lf 12013707411) (lf 7084306412609045069848) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766697) (lf 7600959383852160712768) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108004269683425430) (lf 801730904363253796) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3506487)) (node (node (lf 10551960982613777399830) (lf 900814488306286620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825655833) (lf 792721504474628104) (lf 3825655833) (lf 3825655833)) (node (lf 7315726437) (lf 8707610890496253411364) (lf 7315726437) (lf 7315726437)) (lf 878296495538143256))) (node (node (node (lf 7231862348606289805445) (lf 136352529055802) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061833) (lf 8265069173412979130398) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893181639) (lf 7010528436916257636364) (lf 13893181639) (lf 13893181639)) (node (lf 7047094321) (lf 8560136020396645777450) (lf 7047094321) (lf 7047094321))) (node (node (lf 87420906365067) (lf 819734300642885648) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 100059450884142) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465169) (lf 8560145012202737745934) (lf 5436465169) (lf 5436465169)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619))) (node (node (lf 954846693886673028) (lf 1008889885857529880) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1089971177395601554) (lf 9150593983432754987092) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101272265) (lf 93469226237994) (lf 15101272265) (lf 15101272265)) (lf 3408201)) (node (node (lf 106113677910169) (lf 927841584031383580) (lf 106113677910169) (lf 106113677910169)) (node (lf 34638710399027) (lf 8560036922513145774088) (lf 34638710399027) (lf 34638710399027)) (node (lf 15369543845) (lf 8781442902787499622436) (lf 15369543845) (lf 15369543845)) (lf 105564055535644))) (node (node (node (lf 40134926082057) (lf 1008919579315667022) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044931881915957412) (lf 1008898681950552104) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 128106595147913) (lf 7010564465713276665868) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117027414004498644) (lf 1044931877552980016) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 44531361898505) (lf 7600923328666862616592) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189316623) (lf 1117009263874179118) (lf 26941189316623) (lf 26941189316623)) (node (lf 696403) (lf 6936714443421567451156) (lf 696403) (lf 696403)) (lf 3522841)) (node (node (lf 31337759301641) (lf 8265006119719660945432) (lf 31337759301641) (lf 31337759301641)) (node (lf 7852204053) (lf 116009483042852) (lf 7852204053) (lf 7852204053)) (node (lf 14094516378) (lf 936846589766008882) (lf 14094516378) (lf 14094516378)) (lf 3473751)) (node (node (lf 303139) (lf 954873077803057180) (lf 303139) (lf 303139)) (node (lf 4362575901) (lf 1062924286098341896) (lf 4362575901) (lf 4362575901)) (node (lf 7047028777) (lf 7231970443788607258660) (lf 7047028777) (lf 7047028777)) (lf 954852741804097566)))) (node (node (node (node (lf 1597573) (lf 1008913530458210348) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 7822194193255813709854) (lf 56628540203047) (lf 56628540203047)) (node (lf 105565935550622) (lf 747685508469276684) (lf 105565935550622) (lf 105565935550622)) (node (lf 15772246187) (lf 1062940778772758566) (lf 15772246187) (lf 15772246187))) (node (node (lf 7379454317793297612932) (lf 774698303697944592) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 1008900880973807660) (lf 59926672416811) (lf 59926672416811)) (node (lf 15906463885) (lf 738678309348737038) (lf 15906463885) (lf 15906463885)) (node (lf 136905775554793) (lf 1098976173398360114) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114910844559501) (lf 1116976278524887064) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737416622097) (lf 954868679756480570) (lf 35737416622097) (lf 35737416622097)) (node (lf 974871) (lf 8707664924895688933396) (lf 974871) (lf 974871)) (lf 3244331)) (node (node (lf 3959660571) (lf 774711497837576220) (lf 3959660571) (lf 3959660571)) (node (lf 93696104730988573316399126) (lf 6493884492663606050824) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876131) (lf 1098992669026058320) (lf 1876131) (lf 1876131)) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1008906383028650038) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 954849988058759198) (lf 31339370061863) (lf 31339370061863)) (node (lf 1663171) (lf 7674584201973245181964) (lf 1663171) (lf 1663171)) (node (lf 909417) (lf 7010564482205951082538) (lf 909417) (lf 909417))) (node (node (lf 9731940491) (lf 7822131135164449013776) (lf 9731940491) (lf 9731940491)) (node (lf 59927477723149) (lf 7822284272944942678060) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405666967751) (lf 6936768483318561112078) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577847487) (lf 1098981670956531768) (lf 16577847487) (lf 16577847487))) (node (node (lf 7748434236364146507923) (lf 6715389545532692463640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446778294416) (lf 7822347334334842257472) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120901717) (lf 882795697656070180) (lf 8120901717) (lf 8120901717)) (lf 3350935)) (node (node (lf 88521357615247) (lf 1116987273641295900) (lf 88521357615247) (lf 88521357615247)) (node (lf 31339772715033) (lf 1062937482117349384) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693637) (lf 6936741473815424745508) (lf 7315693637) (lf 7315693637)) (lf 878307490654584856))) (node (node (node (lf 9597689991) (lf 927848738507571264) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826477860678582308) (lf 9150593953745941037086) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 8707628891700623392780) (lf 1646665) (lf 1646665)) (node (lf 16577880243) (lf 7674728333653995716650) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124972175) (lf 1008885487811018768) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 105557411708974) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223377) (lf 792721505279934484) (lf 6510223377) (lf 6510223377)) (node (lf 3178761) (lf 8781713156148537688168) (lf 3178761) (lf 3178761))) (node (node (lf 2080579607) (lf 7600878297068635340824) (lf 2080579607) (lf 2080579607)) (node (lf 7852204083) (lf 116009215361044) (lf 7852204083) (lf 7852204083)) (node (lf 14564270233) (lf 1044928582776586282) (lf 14564270233) (lf 14564270233)) (lf 3359055)) (node (node (lf 123708011454623) (lf 105557411708956) (lf 123708011454623) (lf 123708011454623)) (node (lf 94902964506261946789871642) (lf 7231889363602151653384) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040927463) (lf 7010564478907416199204) (lf 16040927463) (lf 16040927463)) (lf 123156241842204))) (node (node (node (lf 79791760605869320014209030) (lf 1117009268907638868) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044931881915941000) (lf 9150404808059149271080) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035209) (lf 855760899175546892) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712130803) (lf 7231970450385677025328) (lf 16712130803) (lf 16712130803))) (node (node (lf 44533509398541) (lf 7822320286348798918672) (lf 44533509398541) (lf 44533509398541)) (node (lf 34637770743847) (lf 1008906378532044854) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728659) (lf 6567788569145960087572) (lf 1728659) (lf 1728659)) (lf 3473693)) (node (node (lf 10330573028832560988180) (lf 7822347312344609701912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 7852040213) (lf 950362886608748582) (lf 7852040213) (lf 7852040213)) (node (lf 794719) (lf 103364830920760) (lf 794719) (lf 794719)) (lf 3408225)) (node (node (lf 1368227) (lf 1008919572671741980) (lf 1368227) (lf 1368227)) (node (lf 12886450348) (lf 8707709954294892953608) (lf 12886450348) (lf 12886450348)) (node (lf 128108608430249) (lf 8781496945983028166692) (lf 128108608430249) (lf 128108608430249)) (lf 92369915854888)))) (node (node (node (node (lf 1597575) (lf 10939220014) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 86865311285278) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691421873) (lf 87970325921804) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906726061) (lf 8781496947082539794470) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 864770297587531792) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898317) (lf 7379517379178834346028) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906414733) (lf 1044923084010487822) (lf 15906414733) (lf 15906414733)) (node (lf 136905708437720) (lf 7674701316454277955634) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 114910844690577) (lf 711652307900809240) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737416605713) (lf 1008916274136809530) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023641) (lf 1044916484390191124) (lf 2023641) (lf 2023641)) (lf 3375413)) (node (node (lf 86871821664394) (lf 864783491727163420) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015642742935) (lf 8559919828922833928200) (lf 105015642742935) (lf 105015642742935)) (node (lf 1892515) (lf 1071986464424575084) (lf 1892515) (lf 1892515)) (lf 878296495001272336))) (node (node (node (lf 11074084997) (lf 105564055535674) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 7600923336363444011038) (lf 57728185999399) (lf 57728185999399)) (node (lf 11953940565910645915652) (lf 9002749775282748817420) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 893033) (lf 846770192461004842) (lf 893033) (lf 893033))) (node (node (lf 11610988677) (lf 7084306408210998558736) (lf 11610988677) (lf 11610988677)) (node (lf 103915460059301) (lf 8265042159511796252716) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071971074416656582) (lf 801718802756026382) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16510730430) (lf 1062963868517138488) (lf 16510730430) (lf 16510730430))) (node (node (lf 46731190542357) (lf 7600833261072361553944) (lf 46731190542357) (lf 46731190542357)) (node (lf 105564995911824) (lf 9150539929242110165056) (lf 105564995911824) (lf 105564995911824)) (node (lf 6510288921) (lf 1098968479770247204) (lf 6510288921) (lf 6510288921)) (lf 3473729)) (node (node (lf 105014032031887) (lf 109955994992668) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120705081) (lf 738665109437841416) (lf 8120705081) (lf 8120705081)) (node (lf 16443580645) (lf 8707628904894762926116) (lf 16443580645) (lf 16443580645)) (lf 1008913529116033048))) (node (node (node (lf 11208351879) (lf 1008911880586788928) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824393) (lf 7084324435803647606824) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 6936768482219049484300) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121131093) (lf 801737494453698608) (lf 8121131093) (lf 8121131093))) (node (node (lf 927828394321764490) (lf 7822239221555506102288) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8707655931444491223180) (lf 900825483422728238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085573321) (lf 936836693356052500) (lf 123709085573321) (lf 123709085573321)) (lf 3408145)) (node (node (lf 10671562903) (lf 864774695634288664) (lf 10671562903) (lf 10671562903)) (node (lf 3422855189) (lf 116009483894820) (lf 3422855189) (lf 3422855189)) (node (lf 761883) (lf 96767761121328) (lf 761883) (lf 761883)) (lf 3539279)) (node (node (lf 123708011454609) (lf 123151745237020) (lf 123708011454609) (lf 123708011454609)) (node (lf 1548349) (lf 6936768480020026228744) (lf 1548349) (lf 1548349)) (node (lf 16577847527) (lf 9002812838871671652388) (lf 16577847527) (lf 16577847527)) (lf 774708756708950046))) (node (node (node (lf 92919001325703) (lf 1117015865977405536) (lf 92919001325703) (lf 92919001325703)) (node (lf 58827831894059) (lf 7600923341861002149928) (lf 58827831894059) (lf 58827831894059)) (node (lf 8560262138234951729288) (lf 7231970430594467725324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2023667) (lf 8781496952580097933360) (lf 2023667) (lf 2023667))) (node (node (lf 79724190736521) (lf 9150539902853831098384) (lf 79724190736521) (lf 79724190736521)) (node (lf 61027123585067) (lf 7822284278442500816950) (lf 61027123585067) (lf 61027123585067)) (node (lf 102762974726248130400632852) (lf 765693304271880212) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3440927)) (node (node (lf 88520954929289) (lf 9150539907251877609496) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363716799950563344404) (lf 116010288349232) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 12986944728738600517712) (lf 127554087092280) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3228003)) (node (node (lf 3020234789) (lf 1117015860944044060) (lf 3020234789) (lf 3020234789)) (node (lf 35738356244511) (lf 6493893502061884063756) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117020816129425608) (lf 765703199876530214) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 878307491728326696)))) (node (node (node (node (lf 1335443) (lf 123156241842222) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 1116979577059917854) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115624304816) (lf 1062937482385784844) (lf 106115624304816) (lf 106115624304816)) (node (lf 1957999) (lf 7010555475006696325162) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 1008885487810871312) (lf 13624254603) (lf 13624254603)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 129755929673868) (lf 6936714440123032567822) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255332411) (lf 8560172053591711318066) (lf 8255332411) (lf 8255332411))) (node (node (lf 1204243) (lf 9150296712871999160344) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 1117005965339246650) (lf 4362477609) (lf 4362477609)) (node (lf 1728663) (lf 9002947938064399990804) (lf 1728663) (lf 1728663)) (lf 3522869)) (node (node (lf 10478164998020038606860) (lf 94561087356956) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1107986125593821334) (lf 6567707497755597504520) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990851) (lf 6567788577942053109796) (lf 1990851) (lf 1990851)) (lf 954852740864573456))) (node (node (node (lf 13221601413) (lf 116561319460922) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 7600959365160463040542) (lf 57727649128485) (lf 57727649128485)) (node (lf 15369674949) (lf 6494019602851450667020) (lf 15369674949) (lf 15369674949)) (node (lf 892977) (lf 1098971775351849002) (lf 892977) (lf 892977))) (node (node (lf 43432789811215) (lf 7084324422609508073488) (lf 43432789811215) (lf 43432789811215)) (node (lf 130304812884139) (lf 9150512896649229615148) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465225) (lf 1044913185855307790) (lf 5436465225) (lf 5436465225)) (node (lf 8120967233) (lf 8707718990081450033212) (lf 8120967233) (lf 8120967233))) (node (node (lf 117108257235091) (lf 819738698689396760) (lf 117108257235091) (lf 117108257235091)) (node (lf 100067571941522) (lf 9150593976835685220424) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272277) (lf 1044926383753330726) (lf 15101272277) (lf 15101272277)) (lf 3195205)) (node (node (lf 855771900802187406) (lf 136347495284764) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35737953443865) (lf 8707601867903835865096) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906676933) (lf 6936768495413189017636) (lf 15906676933) (lf 15906676933)) (lf 107213926793244))) (node (node (node (lf 1122313) (lf 1116999922857476160) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 9150359772062875484200) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754491495030974873608) (lf 8781442889593360089100) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16443662549) (lf 9002812845468741419056) (lf 16443662549) (lf 16443662549))) (node (node (lf 9346855575561) (lf 954842291477364752) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189349415) (lf 1116998268757737518) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399313) (lf 6272631656766815633428) (lf 14027399313) (lf 14027399313)) (lf 3375385)) (node (node (lf 10671546503) (lf 1116976278525132824) (lf 10671546503) (lf 10671546503)) (node (lf 4094107669) (lf 129756533358700) (lf 4094107669) (lf 4094107669)) (node (lf 614427) (lf 1071953479075741744) (lf 614427) (lf 614427)) (lf 3490133)) (node (node (lf 1008911880453079184) (lf 954868679756480540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4094124077) (lf 6936777487219280986120) (lf 4094124077) (lf 4094124077)) (node (lf 15503777959) (lf 1044925280483213348) (lf 15503777959) (lf 15503777959)) (lf 864780749256523806))) (node (node (node (lf 110510650499205) (lf 6715299469142098378768) (lf 110510650499205) (lf 110510650499205)) (node (lf 128654404575394) (lf 8265096200508301541416) (lf 128654404575394) (lf 128654404575394)) (node (lf 1925323) (lf 8781496932788888633356) (lf 1925323) (lf 1925323)) (node (lf 2039929) (lf 8707908134668730171440) (lf 2039929) (lf 2039929))) (node (node (lf 114908697059465) (lf 83565970948120) (lf 114908697059465) (lf 114908697059465)) (node (lf 91276186993368266130636814) (lf 9150485880549023481910) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 972894631594852500) (lf 6567833605142233874452) (lf 972894631594852500) (lf 972894631594852500)) (lf 3309861)) (node (node (lf 720660063086346376) (lf 86864505847836) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339772796967) (lf 116011093688376) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101264032) (lf 882808891795603516) (lf 15101264032) (lf 15101264032)) (lf 3457393)) (node (node (lf 774711505958748292) (lf 7600815249972386922526) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 34638576148527) (lf 6272559594774731063308) (lf 34638576148527) (lf 34638576148527)) (node (lf 1117020816129196200) (lf 8560081975002093977638) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 94568939110444))))) (node (node (node (node (node (lf 1138821) (lf 954857689941966892) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 774706001218994206) (lf 1368103) (lf 1368103)) (node (lf 12953575607) (lf 8707529812508821061644) (lf 12953575607) (lf 12953575607)) (node (lf 15906726059) (lf 855775192826708006) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261243017) (lf 8264825971336519286800) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131685) (lf 900814488306303020) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906513099) (lf 8781713105571002810380) (lf 15906513099) (lf 15906513099)) (node (lf 8121032761) (lf 936846584397103154) (lf 8121032761) (lf 8121032761))) (node (node (lf 97316510998665) (lf 927825091356753944) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189365777) (lf 9150593966940080570422) (lf 26941189365777) (lf 26941189365777)) (node (lf 729111) (lf 801722101290909716) (lf 729111) (lf 729111)) (lf 3309863)) (node (node (lf 972865490711117960) (lf 954849988058529820) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 93696104730989123407855654) (lf 720652915320127496) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1925349) (lf 1098981673909780540) (lf 1925349) (lf 1925349)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 864791194952532022) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 864777994169171998) (lf 31338833174565) (lf 31338833174565)) (node (lf 565315) (lf 738667308461096972) (lf 565315) (lf 565315)) (node (lf 7449976937) (lf 9002803834970951778346) (lf 7449976937) (lf 7449976937))) (node (node (lf 7453250302387237781643) (lf 711647909854298128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1116987273641410604) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 765690005736996878) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1933500) (lf 936852081955274808) (lf 1933500) (lf 1933500))) (node (node (lf 10403111059) (lf 8264898033328603856920) (lf 10403111059) (lf 10403111059)) (node (lf 97318390276241) (lf 7822320312737077985344) (lf 97318390276241) (lf 97318390276241)) (node (lf 1777753) (lf 90170691354660) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 10551960982613777399822) (lf 927836086473162780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8120639543) (lf 87970057486344) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 6494019616045590200356) (lf 7047258181) (lf 7047258181)) (lf 819744752580083736))) (node (node (node (lf 1006706695) (lf 900825489529700416) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 9150512888952648220702) (lf 57728186064937) (lf 57728186064937)) (node (lf 13490512007) (lf 7231889365801174908940) (lf 13490512007) (lf 13490512007)) (node (lf 663601) (lf 8707709972986590625834) (lf 663601) (lf 663601))) (node (node (lf 113809185431691) (lf 79168729890832) (lf 113809185431691) (lf 113809185431691)) (node (lf 103915728511117) (lf 864791188308672558) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223433) (lf 8781695092272004923406) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 8781587031169715273788) (lf 3293443) (lf 3293443))) (node (node (lf 116558232961156) (lf 1116976278525034520) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094107699) (lf 1044909887320645640) (lf 4094107699) (lf 4094107699)) (node (lf 16711950553) (lf 846770199171924010) (lf 16711950553) (lf 16711950553)) (lf 3424585)) (node (node (lf 123705863954585) (lf 954863182198259740) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638710399019) (lf 8707610875103090622472) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892455) (lf 9002803831672416895012) (lf 1892455) (lf 1892455)) (lf 107215269134364))) (node (node (node (lf 79791760533807327459983364) (lf 1117005970372755534) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560081976655523119240) (lf 1116985074618056744) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035269) (lf 8707664920497642422284) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023543) (lf 1062946276330897456) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398543) (lf 7822284257551779889168) (lf 44533509398543) (lf 44533509398543)) (node (lf 61026184060967) (lf 1117015860944044078) (lf 61026184060967) (lf 61026184060967)) (node (lf 1745107) (lf 7674584206371291693076) (lf 1745107) (lf 1745107)) (lf 3375389)) (node (node (lf 31337759285257) (lf 9150449835259330035736) (lf 31337759285257) (lf 31337759285257)) (node (lf 4093943829) (lf 950362886474530852) (lf 4093943829) (lf 4093943829)) (node (lf 6510321749) (lf 1044932980823097394) (lf 6510321749) (lf 6510321749)) (lf 3539287)) (node (node (lf 319523) (lf 1008916274136809500) (lf 319523) (lf 319523)) (node (lf 35738221912093) (lf 7231970428395444469768) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500509225) (lf 7674692301558441803812) (lf 66527500509225) (lf 66527500509225)) (lf 1008913529518686238)))) (node (node (node (node (lf 1138823) (lf 1116987276527599660) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 8264916051025648255006) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 765699906978791436) (lf 1581121) (lf 1581121)) (node (lf 1071986469458493610) (lf 7010609516003201613862) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7379454317793767399558) (lf 79167924437008) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538124898341) (lf 1116987273641312300) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906513093) (lf 765699907113009166) (lf 15906513093) (lf 15906513093)) (node (lf 136905641238745) (lf 8560136024794692288562) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97317584773257) (lf 6346391613663047041048) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362477615) (lf 1008911876090232890) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038938879508502) (lf 9002812830075578630164) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3457327)) (node (node (lf 3959676955) (lf 92362064068636) (lf 3959676955) (lf 3959676955)) (node (lf 105015642841255) (lf 6936606350433440595976) (lf 105015642841255) (lf 105015642841255)) (node (lf 1925351) (lf 1062977066146562152) (lf 1925351) (lf 1925351)) (lf 3244417))) (node (node (node (lf 4630814725) (lf 1008913531129298998) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 1008893184392511518) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 8560027917512914272268) (lf 1613893) (lf 1613893)) (node (lf 7449944113) (lf 8560090984400371990570) (lf 7449944113) (lf 7449944113))) (node (node (lf 11610988683) (lf 9150296708473952649232) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511147) (lf 8265006130714777223212) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405666967695) (lf 7010555459613533536270) (lf 131405666967695) (lf 131405666967695)) (node (lf 2015470) (lf 1044939574134423608) (lf 2015470) (lf 2015470))) (node (node (lf 1220629) (lf 774702702684110872) (lf 1220629) (lf 1220629)) (node (lf 105564995944616) (lf 8265069192104676802624) (lf 105564995944616) (lf 105564995944616)) (node (lf 5973385241) (lf 936838893184614436) (lf 5973385241) (lf 5973385241)) (lf 3375425)) (node (node (lf 105014166282395) (lf 100059182383132) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279136281) (lf 6125057697579801018376) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693605) (lf 7010528450110397169700) (lf 7315693605) (lf 7315693605)) (lf 927848735823216664))) (node (node (node (lf 11208302727) (lf 954868685058244672) (lf 11208302727) (lf 11208302727)) (node (lf 97318121824421) (lf 774711497971826728) (lf 97318121824421) (lf 97318121824421)) (node (lf 40136939708425) (lf 9002776796880513089548) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108019665060905138) (lf 8560172049193664806954) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 711647915559436422) (lf 1116971880478523408) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739076749) (lf 116553870164014) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448521) (lf 801728704534691860) (lf 14027448521) (lf 14027448521)) (lf 3326217)) (node (node (lf 3691192343) (lf 7822239225953552613400) (lf 3691192343) (lf 3691192343)) (node (lf 4094058533) (lf 950352989795991572) (lf 4094058533) (lf 4094058533)) (node (lf 16711884953) (lf 1062942981286101034) (lf 16711884953) (lf 16711884953)) (lf 3408207)) (node (node (lf 106113677861009) (lf 109955995090972) (lf 106113677861009) (lf 106113677861009)) (node (lf 94905178124558541550665770) (lf 7674611221371986198536) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16577798375) (lf 7674647265562168016932) (lf 16577798375) (lf 16577798375)) (lf 123158389325852))) (node (node (node (lf 79791760605869320014209028) (lf 1117015860944044067) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 864783491727310888) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1062926485121597452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2040055) (lf 7674692308155511570480) (lf 2040055) (lf 2040055))) (node (node (lf 44533509398537) (lf 7822347307946563190800) (lf 44533509398537) (lf 44533509398537)) (node (lf 25841409253391) (lf 1116992771199549494) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 747678905762365460) (lf 1744981) (lf 1744981)) (lf 3522845)) (node (node (lf 10330573028832560988168) (lf 8265069170114444247064) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11363464596172407341076) (lf 950357389318963242) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 778319) (lf 104464342564920) (lf 778319) (lf 778319)) (lf 3440993)) (node (node (lf 1400995) (lf 1117005965339246620) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 720654015100207116) (lf 1564735) (lf 1564735)) (node (lf 136904835899561) (lf 9002857874867945439268) (lf 136904835899561) (lf 136904835899561)) (lf 819747502097350696)))) (node (node (node (node (lf 1204363) (lf 105564055535662) (lf 1204363) (lf 1204363)) (node (lf 127005875298439) (lf 864777994169073694) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421857) (lf 846764700271607820) (lf 106115691421857) (lf 106115691421857)) (node (lf 1941733) (lf 6567833617236861780010) (lf 1941733) (lf 1941733))) (node (node (lf 9597722763) (lf 900799095143366672) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 7600878308063751618604) (lf 59927477723179) (lf 59927477723179)) (node (lf 129756332376260) (lf 6272631653468280750094) (lf 129756332376260) (lf 129756332376260)) (node (lf 1121531563521933528) (lf 8560145031993947045938) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 6493974569610265067656) (lf 7084261376612771282968) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4362477613) (lf 1117002666804314170) (lf 4362477613) (lf 4362477613)) (node (lf 1777815) (lf 1062930883168108564) (lf 1777815) (lf 1777815)) (lf 3391797)) (node (node (lf 10478020865789331144716) (lf 900812289282998300) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 855784546461073558) (lf 8707493781512778776584) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990891) (lf 1099008062188847212) (lf 1990891) (lf 1990891)) (lf 864780748316999696))) (node (node (node (lf 13221568645) (lf 107215269134394) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 7822284265248361283614) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295834821) (lf 6494001588452941152268) (lf 14295834821) (lf 14295834821)) (node (lf 7315726417) (lf 855777391849963562) (lf 7315726417) (lf 7315726417))) (node (node (lf 774698310208405636) (lf 774698303832293392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 95119232770189) (lf 9150485875051465343020) (lf 95119232770189) (lf 95119232770189)) (node (lf 936862535504150670) (lf 8560090969007209201678) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16510730430) (lf 1098992666072973368) (lf 16510730430) (lf 16510730430))) (node (node (lf 5704458261) (lf 7822194189957278826520) (lf 5704458261) (lf 5704458261)) (node (lf 864788446778294416) (lf 9150593972437638709312) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8120901705) (lf 765703206855852070) (lf 8120901705) (lf 8120901705)) (lf 3506497)) (node (node (lf 105014031999119) (lf 113254932529180) (lf 105014031999119) (lf 105014031999119)) (node (lf 3825541145) (lf 6936714436824497684488) (lf 3825541145) (lf 3825541145)) (node (lf 15638241477) (lf 9002776810074652622884) (lf 15638241477) (lf 15638241477)) (lf 1116999920173121560))) (node (node (node (lf 13355835527) (lf 1008911876090257472) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289447) (lf 7379472340983537303592) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 7231916387398939181068) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564565) (lf 6936777509209513541680) (lf 7852564565) (lf 7852564565))) (node (node (lf 927828394321764486) (lf 8264961079325340647440) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488486540) (lf 927847081589604398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858284177) (lf 1044923084413141012) (lf 114912858284177) (lf 114912858284177)) (lf 3440913)) (node (node (lf 10268893319) (lf 900803493190123544) (lf 10268893319) (lf 10268893319)) (node (lf 7852154917) (lf 116009886548010) (lf 7852154917) (lf 7852154917)) (node (lf 680011) (lf 846773497706807344) (lf 680011) (lf 680011)) (lf 3375445)) (node (node (lf 864779649745617040) (lf 136347495383068) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 4362575931) (lf 7231916385199915925512) (lf 4362575931) (lf 4362575931)) (node (lf 16040911047) (lf 846766893926121508) (lf 16040911047) (lf 16040911047)) (lf 878296495940796446))) (node (node (node (lf 110511187370119) (lf 684626310076760080) (lf 110511187370119) (lf 110511187370119)) (node (lf 90068884478223274941366282) (lf 7822284270745919422504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262142083443769480) (lf 7674692288364302270476) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 2023655) (lf 7674728336952530599984) (lf 2023655) (lf 2023655))) (node (node (lf 88520417992845) (lf 9150593946049359642640) (lf 88520417992845) (lf 88520417992845)) (node (lf 61026049810447) (lf 8265006136212335362102) (lf 61026049810447) (lf 61026049810447)) (node (lf 134704738771093) (lf 6936741465019331723284) (lf 134704738771093) (lf 134704738771093)) (lf 3473695)) (node (node (lf 88520954912905) (lf 9150593950447406153752) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363716799950965997588) (lf 950362887279837232) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 123709622460577) (lf 129753110380600) (lf 123709622460577) (lf 123709622460577)) (lf 3309923)) (node (node (lf 88255274378863047984037892) (lf 6346436652957855711262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211759) (lf 6936615359831718608908) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117020816129425576) (lf 6936741474914936373286) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 1008898686447255592)))) (node (node (node (node (lf 1597587) (lf 123158389325870) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 819741997492781086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115624304800) (lf 6125057699778824273932) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449731119) (lf 7231916403891613597738) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 1116971880478375952) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416805) (lf 864785690750566444) (lf 59926672416805) (lf 59926672416805)) (node (lf 129756332327052) (lf 8560027918612425900046) (lf 129756332327052) (lf 129756332327052)) (node (lf 8255266875) (lf 8707746006181656166450) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422724115) (lf 6346436649659320827928) (lf 3422724115) (lf 3422724115)) (node (lf 3288670225) (lf 1008922871206674490) (lf 3288670225) (lf 3288670225)) (node (lf 2023623) (lf 747687708834709540) (lf 2023623) (lf 2023623)) (lf 3359031)) (node (node (lf 10478164998020038557708) (lf 819749693805658140) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1107989974220062870) (lf 6936642379230459625480) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990819) (lf 747687701855387684) (lf 1990819) (lf 1990819)) (lf 954870333050617872))) (node (node (node (lf 11074183301) (lf 123156241842234) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 7822320294045380313118) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 6567806579146423091212) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315529777) (lf 7010609518202224869418) (lf 7315529777) (lf 7315529777))) (node (node (lf 43433863553039) (lf 7600833256674315042832) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739125901) (lf 8265096202707324796972) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523123217) (lf 7674692289463813898254) (lf 44535523123217) (lf 44535523123217)) (node (lf 794689) (lf 8781505966376422457404) (lf 794689) (lf 794689))) (node (node (lf 117108257235077) (lf 83566776401944) (lf 117108257235077) (lf 117108257235077)) (node (lf 133053122240674) (lf 8265096221399022469198) (lf 133053122240674) (lf 133053122240674)) (node (lf 14564368585) (lf 1062940782262845478) (lf 14564368585) (lf 14564368585)) (lf 3293509)) (node (node (lf 855771900802154638) (lf 100059450884124) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 66524816023593) (lf 6494001586253917896712) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676901) (lf 7674638258362913259556) (lf 15906676901) (lf 15906676901)) (lf 100066497314844))) (node (node (node (lf 22541666230281) (lf 927851487487967304) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 819747494782418984) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 9002803818478277361676) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16712114405) (lf 846773490995888176) (lf 16712114405) (lf 16712114405))) (node (node (lf 26939175854093) (lf 1008885487811117072) (lf 26939175854093) (lf 26939175854093)) (node (lf 34637904994347) (lf 954876376337989678) (lf 34637904994347) (lf 34637904994347)) (node (lf 15101206673) (lf 6493992585651732906004) (lf 15101206673) (lf 15101206673)) (lf 3408153)) (node (node (lf 12282224791) (lf 7379562404179991855128) (lf 12282224791) (lf 12282224791)) (node (lf 7852236857) (lf 950352990869733412) (lf 7852236857) (lf 7852236857)) (node (lf 1007643) (lf 97867272749106) (lf 1007643) (lf 1007643)) (lf 3539285)) (node (node (lf 8265006124671624741008) (lf 1008911876090232860) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4094124061) (lf 7010564463514253410312) (lf 4094124061) (lf 4094124061)) (node (lf 1908841) (lf 1062939679261130788) (lf 1908841) (lf 1908841)) (lf 878307491057238046))) (node (node (node (lf 92919001325701) (lf 684626312090026000) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053936882281627786) (lf 9150593959243499175976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1663115) (lf 9002857861673805905932) (lf 1663115) (lf 1663115)) (node (lf 66528440393785) (lf 8781695110963702595632) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 97317584773263) (lf 819738698689249304) (lf 97317584773263) (lf 97317584773263)) (node (lf 91277957943850287122169870) (lf 8265069186607118663734) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1098997070630109332) (lf 792714902036152340) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 86865311154204) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638441930791) (lf 127557509644344) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101198496) (lf 936852087324147772) (lf 15101198496) (lf 15101198496)) (lf 3482023)) (node (node (lf 1026915284316102818) (lf 8264898036627138740254) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576148511) (lf 6493920523659648335884) (lf 34638576148511) (lf 34638576148511)) (node (lf 1117020815994978472) (lf 8707655927592038826022) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 107213926809644))))))
set_option maxRecDepth 524288 in
private def p26476 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2740104ff58ce61a527f9c50b02d53fc6030816a83ff16e40ff44c98a6213242ba4fef87a20ce41cd46fb8e721bea7f6cd6d1b0e0d8c6944feb89be15ea7f4c7830e453f9e3b78fe38f061b827e7c6710cda168a52bc50f0dba1e343b0469b931a1a6c33786950a8e296c2b6854f123e152c52b84c70a8229642b38a531f0a1db43c586e9031a3f8c7e7819a9f8715b40c785750ed61e340a684011f853f167e286f09fcb14d42b6818f1fa206927e7c66f0d360f543558fcf0d5d3f8e337869b0d2a153c2a0891f026a29627f0c2f71ce93f7e27384fe89f710dc27d4fdd89a611ec24c4fdb89ce13ea7ecc18d07b6066a7ebc19b1fab3e4c36f4fd3831605347c681a49fa33bac0b64091829a3ed2047c08f000a02427e7c6950d26152c7dec5cd1f3f16cc2fc47eb8bbe1a6234dc69b14b6151c3378f9f0fd21fac35386af0c063e5c2e686988d371a6c7ddc6bf14a91a6e337869b13ee1d6e20486b08d3726347dd8a5307be3ef40c785710d3619443ad8a5b0a523f3609d8fa29f6f04d47d1c4e51f451a6e7db869b1f730fbc6bdc66f0d611a6e7cf8fb913ee3f3452a869b1af60f944c6469b8fd2102c5288a5306760f5c34d4fcd9f3e102420f469b8d3635827dccfb914aa294c3378f9f0fd21964358840714a20cfc19d898d07be35827dccfbb1f72062c4c64fcb8a9e06027dcc5291f721394328898d07ca04ec7d14fc98a5213940a68137034a3e9427a4fc7874a0e227e2c78d0ed53f0e37881a49f83199c34c4fbf8a9e3e6a7dec56b1f753ece0c980c503711d661d987589f5314bc2728fa891633e9c27a47378ee61cda3acc4e50a5e053409b816d0dba1b7c3c6878b0de21d640d2855509e91d6e0c5856b09ca07547d981d31162247c297814d09ea1d643ad878b0f061bcc36f86eb034605ac0ccc0dd03313e7e7cf8fbb8cc229627dcc5671f6f3ae452d4fb58ae20fd40c781a49f430cec1b94f9f87aa19441f68f9f14b63e844fb81cd1d713e864c68fb30ad613940c58fa109ea14bc48f81d31d713ece2a38135123e3ec60e9857c9f3f26342b584e50ca214a47cf8faf827613d27cfc3ed131a15ac1ea875b0f061bac7d789f71f3e0f540cd818d14a53e7e0978135123e153c7cf4faf8eb61e0c375856b03163eb609d819a9f571e0c3ad4fa989ea05b47d3c7590f161b7a7d2c7590f161bca7d1c4f51f431d6c3c186eb03353e7e0e2815503013e762e686ae9f3705640c04f99817a03ca7cbc6590cbe168a7cac7730df13e4e3c586e89f231bc43c6872e9f1f062c76d8f8d83363e2e378878d0dcd3e2624185649f0f150434a4f858a6a15d27c1c193037507de01781f69f0310dc27e4f7f8bba176c2924f7d8cf21ac21a1c5970b3604ac1a14f7b8b36163c027821c9ef316cc2fb4f778b6a17da140c1ef01360aec1404f7581f202da15fc60701360afc1404f73814615927b8c54b0a493dbe2a781829e4f17643058f2704413db632686949ed716cc2e982570bed3da60f883449ecf174c12b8f409ecb192c7a84f63824a0cf60f8833c9ec3025417782769ebf07c41c7821a9ebb19cc2a585f30d2d3d6e050827e886b109c21a473f8ed21cfa7acc48d0ac93d5e092803902810ac615882809eab111c0104f53884e13c42194f51824a3d3e0f883429e9b14fc2924f4b8b6a17e25dcc04109f2051a34dc64b067d1a4e34985150d351c362dc8f308d8b1c343628f168d871b0c00141b7836e033a372c1eb1771122e24585648d971b2c3724f4980ae14927a3c05b0a493d162e685f89e8707ac01d82cd03f93d0602a821c9e7f170c79ec1eb03fd3cee00881468e031e1c380470583d6010c2e282028d8b1b1438246058856015c25985d708950d063028564842f168c01082170b46008433d8161073d08160f585c30c96081400483409e3b07ac78e4f398e061c2e3c4870a9e6f170c79ac1eb000e0812799c5c31e5f07ac7974f3183d60812797c03b04093cb6303827c9e3707ac78d4f2b8852010c2e2843e9e53181c1404f27801e09fa792c54d08ed3c8e0f580430b8a0802790c60d014a0a0278fc64b06853c762e1864b0686002410247758d8a1dd42c14f1b867a0cfc004858904093c6629e857a9e2f07a402582ef041d3c563698f138f1a1bc206bc5cd0be9035606a800f01ad3c4602485c9041d3c3e52e85e5156d3c3605285649e17028430382829e131dfc3a445ff8a8a13842bd45fd8bfe16142fe4f0789ce14f42924eb98a8e15f2322c4d10c7f11ec25b46378c6e191431f8eb88c6f399431b8e669dcb3b940e0847983260082239c4790a2611ca782c6090ac93c0e24085649e0315340c14eff8a9a061277ec76d1df71e2c3ac4ef98ad206642ba86e90f161db277bc1eb03da09a277ac54509aa15e2779c44508f6133c25b4ef189b615e2777cbbf17a608d45ed4eed8c160a0a775c6f10f1a1b72774c54f0309061e0c683df07a105f60c3851702f93b9e05182809dcb056c0c881c09dc716d42fa4ee18c263b7e30b85a29dbb3b744ea83d913553b761ed83e715493b6e2b8818b1da13b6630a86190b453b5e1d083f11dab0cec1c44ed386760f5c1b94ed187f230aa767cecf07660e9457c4ecf92ce0e844a94c2b82a2069204ec099013a15925dcc03f04092e460928340805b2ee4016802917212ee661580251771) (q (ReplayFast.packedGroup 6 0x7bc13e427f83de09fa19fc1f1067d2e460f88b90a0ab0564774457b8a8a15ea15fc1ef057d3d9e0f68f669e4307bc79050538bbe1a4a27fc54109fd41460d1855d0945413e22284d708ed411e0088144a07311ec24d4fe5829a3f92811c111011d3e7633b8f9ca0371114292500f8302061409e8a5a9f471194292457b89b615ea778c66f0d3130ae3a286df02d6142c0a6845f1412132c80d47478ca21a4a387c15903050ef606280c900410ea604f819486373f5c0b4405f868a17fc1d487470636017c2a085470a960ef202fc31b1af60cbc1f78747075217fc1a283b1063a017c1ed8fa28dc31a4435185df0c22192227fc6610d29017e1d8892f154a13fc2bc83e508261ccc3c186e100bd0c6e3a383a90bfe0d14823900f06361c3c35d8ac30a8a14f4615470f8d7624ea18dc5ff068a0c743a383a90d7624ec561857d0af20c6c0eb84e1022204542fe8ab71e1e01945ed431b8e8e2b0c0e5833706351bc62b8814d03490c6e3a38ac3068a17fc1d4904703960c6c46143bf8ad604d47ec43a98bfe0ea42a785490d7e413a0ffc1eb03fd0ea62ff834507520efc1ed83ed063a0ec41978e5e877f19bc1df8aa30ad61afc55290192066281c328818b07ca3f34778852b15410efe3309032875317fc1a286bf2072063482983bf07522b0c54e831d0afa19e40e381d10af21ac43579023118612ec1f7861d0ae2414454781a70de21bdc3c6877f0da61c3c07982330601414e2ff903907b6063435f8345063a413c2be81c703a2408c2b883f508261cbc3c686f1034e1aec828c8c301762a3a827c6bb158540e62ff900f8d762a9a02fc16900be019445d84e1154122c626984968e8f1afc2ff47378f061d1a1decab5154a2afc49c8065077a22c227fc12f026a13fc55146f98df21cdc2094fa387da397a7c2d04108251bbe39c86ee98572adc5608065116315ac09a81691faa3f623a4c3d50d4917fe2ff8c2b155e151c7788c2b155e17fc2a3874912620d1455480650cde1abc7c283b711613e163518fbd0d2130ae1a28a9f0bfe1d244988573031a3e8c5548c2b1526412c0ed8a85065e0fb418583df1aad30ae29a85690ada0eb40a7900f0dba1b843c687830de21dbc6158f85141213042668aab1ff222f27d1c5690ada131c7c286e98dd21db23a4c5ff153e06342a7866f20722abc81986510cc22ab41ef87490ad63bc47d1852b155140e62ff866f0a9e2a7c0c685690d2a19443308aad07be1d242948fa2a03b19cc34c4749825e04ec27f8aac8bff0d14558904f12620f0c35c8aaf0bc61d2450485ff117a0cdc81c831f0a8a40722ffc34515620f0c0e5857f0bfe2aa42fe806517c6044c542830b1cc91ba63c586e92009413e8278a0915620d1435c8aaf0a9215f42bc81d1097622f418f84d1155602f48088ef1155140460319010a09f413480c8aaea09b1ae4558504b88163df2824c0b1004113ce27284f2a08f0efc1de893aa08b15ac77750419f261cc2814c603123d404680880f30e8e1e0c36b4749926205340c58571034214ec81486dd0dc61e343bf86f10e9206941f789310a76178c82090438a2a1ac2820c9310afa15e40eb84bb09c213645548aab00ca40fe221845ea07b1dfc3878300a0771d343695039868a22f418f83371cca3bc42fe50378a8213fa81ac56b1f4540ce2a78694a0631a642e88524a05f19bc34a4c2b8ae23ee461546c780061da4363502d8b66168a815c14d02d940a60a683c3201d409e0ac8efea04b15c42018c2a8ee73e4c36a475d8ee61d72811ca110d76282236dc7390db540867f186d68e9b1e343a6431b868a0c6c80e901f8a8a3bc280ec345011e2f4c02f806312653ca604e8031016d05c60f78f2882d305c42838168916319443308aad026613942b5852f116205c280dc1cb117940660e3898ca02f157c2a9819aa02b3f8c39944ff89ce13fa809c4e50a5a04ec32a856b09e913ee27384fa9f03139c7c050118bce14dc0318443097e117a3bec77f0ef93ebe28b85230d293bf62b4856d0cc22ab427285291f5e3bf42ba4faf8ca219847d78aac9ddf04cc7d444ff8cc213fa52cc52f14b11c7e6fe824b1ddd0e2e1c5871f0f1a1b74807c13302d91c4639c8710a01b08241c547238efe1c3a1a2c34514aa1c8a805cfd502d9402632886a4a00f178422f5005831a0f7c099819aa00711ec2b24399827615ac32a8fa2872f0e5c2918398a00305347d44fff89be15fa7fdc4af01a929760418efe8f033bec3c04a5b80f201c40104a558cf2101c3584a5387120f4439087298f161ca2528c78d0e3d27de19d8e84931b15242be47618f1a1d84287491f8cea19dc2d14753869e349a34dc77f0ea50d16528898d068a1c8c52a89f71ff6296c0e9891f0d3629741d7853b02a2062c2b88a529ffb01840b74ffb8d361ae452e4a538266294a52ac69b14ba073435c8a5a8e47295434d86bb14b90d1652883450e4627da529c16d0dba1e343788c2b07fe294a52cc13502d91c8e4c6869b14ba05440c5857114a60ffc61586f50f061c8c3f4c669074e3b521a2c98d0d36297452883450fd2296c2a4853d123e29640a783af1f7715ac09a8a4f8caa3ea23f4c5150eb63eea1a2cffb0812294c52887e90d62148c33a81bb149e06441fe83450676358a7fdcfbb0afa296a0c3c33b030d3fe60668ef29fef) (ReplayFast.packedGroup 6 0x118455689311346113c45e8aaf099a40443b785350cc213ec5548061209d17fe0a783af14b11186557904d12622abc29a89a3026a15a422788bd099a40443b68efb09e610bc27a86510ede3f8c39b8461126217fc7e18f5d00ba2a4c0a7816a88c32aa403084610bbe1d1a83aca57126214d429d8aaf1d722ac2827c7371fc6413a833cf6104d9414e0a680bd02d63fce7f1906489e3110c05e84f120c930ae83384f489e31cdc22f446188c2117c2788ff28e8f24c42978fab0e8e13d252bcc2b20a612ec22788bd1262136c2688aa91556018429c844314ae2ac42f0845f0e961b2c4d18133077605a2830c1350ad641840b44a579856414c2bb8a57155a19847ed848f07da1aaa52bc93120a6268c0998c2b09b62aa42688aab088615bc29c844f117a018427290750cce19cc549814f14ad41d682989a30ad624c40998c2b09b62aa422788bd00c215dc83a5083829a3c9e05e8f26a103022483fc011028141d629c86950d3219442ef907509e941f634d86f6a0f73f4c23a4c2b9262414c7048ab10a76113c45e89a303ae418c2bc8aad0a8a15ac09a8aa9209601842f08a931856053c1d78a9f1f263ea40c6865120f31d240cd5077807202da287c50f1e12117a52bca5702d541d677d8c2aa0e7005c0a0506f8e9a129a832c6f50ea23c9a829c44f03c1413e2a090370cc204bc7ed816b085e142c22d4d8d88fe12620b7c14f075e05ba542c443094519fe2dd8696889f363433f84bb0afe19fc25d8d8d1c122ac483289310a7636340e58a09029a268c33f84bb089e04d4542816aa00f05340c581a29b1b414c557867f0bfe131c2608aa9155602142a585f3209d19fe6c684df0cfd3f3629e857c9f93110c8034d8d955e1ae46c64fb782b600826c6caaf126219fc5588d8d0eda3edc4d14d8da0ba159c5568cd58a8219847ed848f0d4519fe33f857f12623f2466a83bb1561335633f8fc91f9a2ab48378cd50a8219847ed8d8d008205041a681251ac941c62ef8696a0df24c47e483bb025e3f34556903715613f3655785671f9941b623d84b4a0d7187c253500f8aba128a7e4c67f1ae504b60ad812c9977176411047639e0a1892363c6110d5519fe807867e8b071b1c2c1467f926232ec55883bb0ec6268c33f8cbb1562072c5048931029a14ec542816e8ec724c465d8ab1155e0eec49889a320221dbc7f1867f026605a233fc9a319762ac47e481cb14124194227c931029a062c2b8853b09ca15ac09a8a8514b20ebc5499069155241ac37886f30df63bec27984f5089e19fc3b1506b87de3df2834c5450af12a160c586dd1e262a127e4c93113463f245574fb79f2615a47db50679f4e05aa832caad20c714f42bc4f818a7e3e02830c68309e9414e8268aaea0a3010c2e28f30a02315a482e4cbb9976403e80784df155d403e4d189311f9315a47e44fd38a3e1a6265dc9a31976403c2a085691fa5403e65d85411f9a3f4e2bc8aae9f9b268c7e48930997732ec4d18931155a15ac26f8aaf1f9341743b68f931f6f401454f4cbb9f6e32ec4d18931155a04d42b5852f0bfe41743b6876f1df61cdc7f184f502d61944285814f15263d74554905308bd3f0e2a585f308ea147c34b4a85834a2a142008a9e9977268c4988aad026a15ac2978cbb09be13742698aaf03b62aa4555905d08861db477d84f50ca23f240a78a930ce63f0a7e4c1350ad614bc82e876d1df613d4328876b0ada13943b086671f8735ec34a81af0d4614442438564997732ec7dbcaaf1c13151c2bc4cbb934624c455681350a5e32ec0548787031a2a7a65dc9a3126204d4297856b20ba1db477d84f30bfe01742178fb71552115422787710efa1dac3a6857303b6127c3088fc902ca053c54986731d663f0c08c8cbb0606095c3248a8505f638227e4c9a3126215ac297905d0ee21df43b5874d0ae6076c2b684e50ec2199c7e181190606192430e86ae9f8702e406681b31556129c30e86b49f6f17cc23945ff8bfe268a7b0c033006e13f2028c0510a493cb621e8fda9e4f15bc8284f118a86403a77cc5671f913b4e25f90108f1b15ac7e6478b8ae23f4a3c4c56b1f6d1e1e2b68ef88f0714d47e147598ae21d623bfc3a11da513262b684c883ef16c40fb477783da3cb23b4c1ef1e590ac60f782b08ecf079c7b047658b5a10d23a0c1ef1e4d1ce611b8f10834f15c40d3420f83ce083a13bc1e904ed10c621384308867109c21944a38ade128a27ac4e509e906ae2b881aa834715c40d141a98ae206a2254c56f0951129e2b784a6894315bc25044a58ade129238ec7390e391cf63c4873c8db31dfc36c46c98f061b22384c7830e111c663c187188e2f1e2c38b47278f1a1c9a396c72d0e811b463b486d08d871e1c36145838eee160a287c7650a1d1d8e3b3850e8d931d8c28740038d92000a108c1e70421417e0a881a58ae2069282ec5350aeb15b42ba505b84fa165c13d9059802e3d3a27dc53f09f5415e0aa81ba9da315c4768501d8a9e40727adc1ef1eb53d060f68f409e1707bc7854f1f83e23c7a776c1ef1dd9080e0f58202887f10a421f464f89d6193a773c1ef1dcd04b6276812c840307ac10041fd83d607f210fc1ed043d08860f6822084f707bc13d421d83da087210dc1ed043508660f682188a03139c28044fd89ce13f2225c42b08950a0e0f7828284fb))) (q (ReplayFast.packedGroup 6 0x433e0a890cea1af3e5439250d38182430e86181aaa1a3334c1a78cc8a19f0ffc3f44fd182a23f4482f446b888611aa866c4f51c4f1c4c1b94c5f98be0a4471350cb87fa09c471650b7a16e43348658e1b054e30f2866c287053a0a6c62150cb851e0a4462a50b7a16e36f461182951b4d42de85b8c21054236b2860c287053e0a6c72350bf851e0a4c73950b785160a246144c4f850e0a7462750b38b221992823c005208d42ae01f90798b863cc2829c3ff1ac540062b39000a04f19545814fa9829a3f44378446b80c2414a231c46b08c614922e8c5d10b9e14927d0c3dd1f413bae2e18664952f16d48604a958b7e0b3c7984a4f819a06e23aec14f02d91c6e0a68a248e271d7438d470b8e161c4a460c087204d223609990b68faf3e4c0ce41499f8a28220a1c1490012050a3eac3af14091e4e82784a68e8f174c11045f1889e17c43a389370f26295454c479383aa230480f8ab30a7201840e68a0d100e20245508ac1154605bc7758a568f03001c0444747889e17c44468a550e8d06660a6818b0a5e04d42b58c2b09ea1d5c3af8f130dde06640d147478f2624b43d287a3154224ec296901f1266178480986550f021d1a3c9c1350ad607343c987d50fae28140a78aa114220ebc52747938a5e04d42b581d5031605343c9867d20f23ea454b8a9500c230ac32886830d4a0f5418d4fa9829a062c09a856b075e3ea42ff5079826a15ac86790d11f533ea47d2cfa50dbd2a5e2a28a969f4b19447c990788f27053429781350f263e9454e901f156e01840b586dd1e26295c5534fa5829a062c29781350ad635ec86583ef0ca21e560d28fa509e91e4e0ea87930f2a230c550c54721552a5e80f8579152a12ec2688061152e110c82945f1911a113c2f88abf21722afc2b4893714aa431c5508a991546283485986e69543401455145f1889e29542f840038e5a000a3a2c03b016d17c655086ff111a17c449c86b9127517c62278745039242fc86790d9026a15ac35c84cd1022203c54e84090d6228240a783ad0d66145428f86750eda1dbc86683451df63f8c27a816b0ca201843558ab70c0617c285fc1350ad642fc54d8ac3029e293a85fc6b9153a230c0a784cd217d1d1622781d901b61d1486990d721b32a6c1d78ac2a1af1ae486ac3a51539434e09a856b02da3ea436e86df0ca23c4c7c990d3141e2a6c0c590251519434e35c86a514220f5484950d1917217fc46150cd8ede3f8c3b68f93026a15ac1ea819b031a4332867c8b9075e230a866caa70bfe2a42550c88d0dfe113c52a90c7154143062d986aa954315ac0ec80db2196194432f8aa112722a6c09a874521812a86550890f03161e341ef892e954315ac09a874509ea30ac7d487571df63c4c3b68575098e191c3378d7b154210642a586991f3a17cc1a2821b1e7a08cc11f8d9aa19735ec20b86a4a1930cac20e50c7881235ea862c31101e5430e83e84a6a1830e947d450bf82da3f9c50450bd826e42de1d2816c955f294436e4a098ace15d2446c44f141207540e6888d12f623ec4d4852f155e26b480f89a500c242dc85dca55133d42de0b786dd1e26295c4d04aaf8a5e07344bd814d03aa223470484bb026e407c4d2806102d61b742688f130e9a2abc4d350ab8cde35ec3578417205e1a64353865f0cb217345544a099356113c50488fb216e42aa85cc6b9158142de4d489a50ace131c6bd8409134226743c1897aa16b0c4405d80f29543282c54a8a57154142ce7898a56a16317342da85a2a15f100c05d81a8941328242a590ad935642ae35c89aca113063c558c401034d282622789ab0ada1ae447d89a9135a35ec33783ef08121a544d0897b0ca2063c77c45f1941217b42f885a2955716ec3324aa98c06168a498c0bd1262129254fc5f30d312a4e2f98344941301740b38a9e934702f40d14745829e053445c81c914091bfe37f89370a6a2afa37fc52f0a5224e237dc72d0dfd113e3a2844f0a921bec2be48bd8c4618842d147478cd20e9c34546fb889e1d144d181c71412062c2b881d1117a152480f8579155212ec2688aab088602f437d8ab10a6e4294333867921562a4a37dc44f0e8a071c50481d1117a15242bc84d1155602f480f8aa9088612ec84484a70eaa1bec3a350ab82a241940d186c90dee155c34d84a2a14b1abc358861d07de429425350a983160692853c44b0a4942963aa86fb034d2ab655681a2a1473c4c0d350a187da1a9a84fc47d0c1d427623f849ca137011c0015099812e02da84bcfb31e21425677086a2a127062c0cd509180ea055c7b7508f8a460602826c43f0b7a126a793c05504412abe2218f268e8b2abc3a2904c9dfb3f142ba4745955e113c2a787451552131c77e89a2a11b3e742fc508b810205f2844c61d210f19bc35750858102061277ecefd205d41d62f785a2a0c3148c0c24a9f953e13ca827c69b0ee13f0e0aa81849ebb13d477d876d0ae92ab628584a2953f10bc23a4745955e268c02f904d089e15343a24a5787fe063c82f49318aba068a3a3cd7b07de069c0c78a9e8e8b17cc7784461809e0992227c46114ae113c45e8745099615ec554474588c2295c7e68a5708c23ae455890751262113c45e89a3155a1d1c55480610bc215fc2688aab0886117c3a2874b1df61b2c830474794ae15ec23044fb9fce4042230caaf209a) (q (ReplayFast.packedGroup 6 0x7543408d6f0d0626fc468894901560eec0998c5319fe1a2604e90768d0735ec6b790ef11720eec344868311fe0eec43e851b0a2a06343c680ab129e44748898c3c9adf272c5778953144a23640c681330156065c3738f1321ca1bc238ecd2b0fae06ec20d8a5521de0fac1ea86b10cee19d428d85150d6635ec6b789cb160e20c45778833031a15a47258b051dce1a0445e891f1602180c56582710e3a386470b8a25069207141818da69c9720cc4188529027640d43288fa09adf34ac3eb81bb0836295487783eb0d661ac435c8aed07aa146c28a89c9031a35bc3408ee71c962b241388e190696385a773c6631e59392e56482711c32385c67883490dca369a6b7d027160614b43c64d2b94aa0fac6bd8a9d222a0fac52a8a911af62a743eb81bb083643bc358851b0d66074c4968681077622e672a8e61079638623ebc1bb07d629543eb8d2b1536075445c8311150134ae52a831906122b2452a81d5118911e623c801b21f51f5e1f58d7b14aa1ae454e830915951c76138818d080203040d38e1d1c961bcc15287d686ef404c09d875f0e3a0dda340cf210c163b9c2b243038a2a07ac87a8f310b0e162c23c41bb94aa1ac428a857d037634ac181868107d61acc35c882315da3d0c5644d2b9a5606ec1d3868106761ac428a857d0a461acc52a8d6f07022b4469c84031e4e06fc5174479923e198c23c86a29a571ae40dd430383761ac428a857d07d60c0c35c8aa48ee708dc6cd430383760fac52a86b10a2a15f4340833b222906ee34083eb1af629540dd8aa706762a720ddcd7b14aa1acc35885150a460fac340857d1826439c69590fd1f0606fc79380b9037606242b483d515a6108c181911914e60cac47080ab099a06743b980f0a2330e8c1048d38a1fb0cec7c1caef1f0609ec5658f4384e235141a4834d069634846a890ab199534ae52a8d7b0d021ac428a857d18260fac6b18d2b1e85439e4eb833b13953d0e1ea8d6321ce35bc7a1895313960d2c2b4878a9e8735bc1a58f42a1cf358c87390fd22230ffc2018ad2a1fb254c4e58aef0e36448a873c37b21ca2bba695c3d50a4614542118185030204bc0198f4315de414c69590e588022b2a695cd6f069234aa829c25b03f93d0e19d89d70ad2062c84986e71e2640945694d63a1ca2892609cb2306762c1a340c3eb0d661a04411c60b04f920860c790cf07fe43f2340ca5521de0fac3598d7b223220843408345153a0e8c7428e2922362a3a340ca5521de1a044108d691a860a4c14c8d251e86304a410c42322321a04358851514aa43bc1f585230d6635ec1959129030a060403f807504b644444118d63028e44b44218831219620826b1c01721ce02dc6b190531c6236a41558c3e9ac72bbc5698a310806358a896c51b0a2a4474351866309f2247c304849c9047211441990cb10454446408880f2222439c7c18020a253357c89490d5a1aa24ea894d1292257251c4a990cb12b944a61d28aef159609c46a15127927626b45538ac3153a44960a791238a6a402a88fd11f2246396c1438dd2a2470a341498db8a243005c0a3511f9c62385c14f8da8a2331ac428a857d14aa43bc1f591191abd43ee28a90ff220e247c00a90faa23b02740de80b6a2370bb41798e011e4e32d288ccd4322320e9c35c8ac8a2330e9c88a8271222f1ae457651158d722a6a889d10907760e9c4968271129144261d383bb12791a0652a868121de350a340c6a10d66180c3588a5521de0fac33b85231af6108c8898f3d1ef21a0419891092222414c5778a7303ea0e8c6e451138d66108c35086b10a2a295487783eb0a4635ec88981850302098403f8681222a445a829c271143a414c56551178c0619dc33a85150c2e3b7c88384291fb6051a88ac80f108609c441051138d66180c87784790286185c87f8f311d4b3a948898dd506ca3382889c36306c2343a752ce8d1a0e0db46e446818d023a943418e888d031a1c3408e8c88f3145423c8fdb0b7a441a887d10f184a0a1c62843998a5a0e62888caa7153a414c508510f85220a2c6dc510d90161ae4407510b8c063d6405b81952213440c0df5107803a007c48f5105987e385c14e8da8a20703343124f3d8b7e3cf2880c039028d43fe005800d123d43f6390872907993c9e2ec8f26833f2a9405588de832f065c2aa819ea1f70504010842909f943e60208020a1ef12942a88574a1eb00fc02184fc8d6f088433b85d90d6d43ce03d82670076046a2abc6f70d361bd42b880bd08861b242ab84a2a1e314ec0b644799fb611e47ef50ef867e19343584479808205021decf7f044106f601c803d09f9057687383bd21ce06fc0de815d08f101ce03d807300412a5601d8a94a1db025c06944fb89f62962875c589067d11d628b852108e9112633a8ee08197112406584b6a1d3165c33250d1a1d243441aa83511a5143a66678d6106ce3492873c19102b606ea872c33b146104b60c8812ca1c70cfc32586a48e4b0ffc0a890cf031e1c947ca81aa9f431a8c76fc6031dbd1c4e27a87131f41438630d86a69c4f404c09d83df0676389a805c1330ad2402a86fc1910ac9402e8059004a1bb433c86b8a568e37053c38d4aab8d6219d43528aab0d4d3ede0ae8fb69fa304d4297818b1fa1436e2be85150eb5143e2b784430a1d3bbe2b5814f1ddd436629d806102dd) (ReplayFast.packedGroup 6 0x265e2f18996976717844cb47738ee608f41188249175d1dce3b9824304562efa3b9c773176531266248e451bd20a1c7384c4998920a2414d8db2989337041478e22988b0d142f18f0e985b30b46228e2b054e30fa622c28f0522318a616cda91b960a546124bdf97be379c1488c7697bf0a541478c2c9557390c62482a71b610ba655582e918860a4c61442e985320ba2555cc7b1bd60a447234a97952e0a541538db4952f31341478c3093ef0904700492f9b9a0f1c6d448bb845608c46de4843835a210a45cd11715dd210e04f80ce88f307bc305847904fd1f5e0ca85648f0f16fc1004683895e189223cc01b123d0f262948f5c878b1a1c635438b8d0e38d20a4c52902910dee1ef878c8377067c35886b30d4e180c28a8d7b15563b9c883851b0376070423c801b085a15940ca81c5083d06ee0cf86a70376295430d88010676200a0ddc19f0d6219dc28f851b0a2a1acc6bd8aab0d4e3b9c301910703761894269847b0aca12dc88183a885bf108485b81c9013a06547ac41bb850a0f1435886b3033e1a9c65381bb05be0e2c1bd8dad0d621acc0cf82df050a1a9c65381bb07160dec1e283491c690f16359819f0d4e180c0f7827f003607021c5c285078a0f241c582a7104631121c5c285104636ba16fc2df0d661ac40cf86a70a2a180c33b86250d720e2c340c4d10af10e2e41f884103810dde32a837687072a5c2fb437f981e0a3c605437b850a0f2c639829905223af46538de285d30aac6d642df9af6295416f88311066070216fcd7b0676210c42281c0850300ec0fe41c1833e1ac428a86b31af62aac3538ee7205106ee0cf86b10a3614546bd911d1555067e6bd83eb0d06067c0e0830305020ba40dd82df0676073c470830715a50c0e19d8aa683830a040cf868307d635ec18181c1074a24ea0e0c30305d20a040cf86830376106c52a90ef07d61ac433b86750a361acc6bd837b06fe1e1c0e4882303820e2c04e8383001602da0e0c6770cea148c6f981ed1e4e07040c98383187e0a741528da9194e38c21c1c0b7001a00ec76f911e86f7146c3408287051a37346538e9886070ba4140819f0d0606ec20d8a5521de0fac358851b0a4614543598d7b038a073c0e9838306f60e2c3408303104630fa340c6811c590dee55389ad1422230c56183a3031a05441ff8569068a31940748d2b17be14c40438ab685d30a040cf86830376106c52a90ef07d635ec1748aa7074a0cec49d8e59038a0ffc50842e98502067c34181bb07d61acc6bd8a5505d2071441182df21de35ec1d2912a85d30a040cf86830376106c52a90ef07d61ac428d85230a2a35ec1748e5906f61e1e1d2895d07fe24721bdc1cf07063144181c2f307fe262c05588ae85e7275c05588e085d30a040cf868303760f546bd8a5521ce0dec6b1818b20be1bcc7c982e903a6304c2b4834b21250ba634182811af6067c16fc33b074a2572140c19f0d0606ec20d8a5521de0fac35885230d6635ec16f82811caa398487383811bf23c9c17491111ac50ba620d8cab1caa0f540e681c9038a208c0e08c13117206242b4895d11c214d4099831b015603943c342df954e0cec74283ff142207340e2912685031a0c0dd8a5521de0fac35886750a3614543598d7b05d20a0416f81c9038a208c18182f3223a1f5a181c3cb06050bce620829d054a36ac653892e85bf1ac435983eb03760a0428d8a5521de0ba40cf86831af6358c16f81cf03a60bca140cc611c6e27dc305828085bf0ffc16f42f38a36148c28a8d7b03b20e0c88889f6833f1a0c0dd841b14aa43bc1f586b10a36148c28a86b305e607140e781d307060e9c0cf88bb05d20cec6b789f798da0a7415289f69adf35bc4118c41050e0a346138ca718dd27de6ec8ca71d6122ee45d89f707fa0ffc50148bb9342281c45d8aa502a2062c29985691a5631b42018a829a57037c0768efd0345067e8778c531caa398419d8d2b0d72067a6b7cd2b0156229c20188c69a5725fc20189b087170a34145910f194e319a1c1c09d016e00c401c818285e71a0c1d382f30d06295487783eb0d621acc6bd838305be0e2a497c8231c750ba638e86811c510b7e17482df06061c74541430385be0e044978a83050e0a3414583031bbe180c35084791bc2050c1ac8ce286070c0c0a18ca718de345c01d83591e62170c75d4ca78c0616fc87f8f30925f07b40f58803050e367a174c2e903da07bc6fa83811c510ba633a88231c520e046fa8f27194e0ba454187d7060611e46d58603053e38ea3ebc14319ea0d641aa8e3d1dd636aa1c5c38b0fae38da1c5c66718c224bc4d08a830a76053c16e838a87071a0c52a90ef070627da630c287051a0a2c6ec8eb1152a31b23ebc51b0d021aca1c1c2f30d0606ec52a90ef07d60ffc1fe838306761f5a23cc5151dce11e23ebce290e3a280c4ce892b039a14ec0a7900b15191c76143828d051637247458a9518c10e0e41186b285e71a0c0dd841b14aa43bc1f583d50d661ac41798383104622e21c1ca550d620f541f581bb08361a0c179851b0d66444c1c186811c390e0e1fe910885e70e9c87786b31caa39841c083831bf23c9c65582f310463862179c2f3150626c449f853b026605b467f86df02863e4c1818197052236ea341c1bb08360fac1ea86b10a361acc6bd8a550fae34ac38e81d3039a)))) (q (q (ReplayFast.packedGroup 6 0x11be214842b0b26162c2a284e108de11c404285f69c0719bc28647cf89ba1f3a0b9c1730a4935be7528d19069233aa5efc25b040111d623a8efe95572f7c555487587d60ca4212482f83e60ba41548a968ff31944295878c837715ac0dd47e78cf237d23efc429025e04cc27e85430f591f3e214842b0106153423847c798a631bc1468c40838b09746b7416d838a1afc2d18dd102d91ed62a784e9085638720b6c7d702d91e561ef818d03351ba6204819e8adb1ba4808416d885213a4215885d0cde35ec23483ef10a214a42b3816d0a9e14940a581550fbe40bc32881bb0f8d05260a481a4837704ec0c5879482db10a423488511af60fbc2b6800d003e1eb40a2813702da06ec414904b1e9e20dc3ef8fe5031e333c1a68ef8837714a40a783a50f8e402c41b416d885211a442887ad026e14a4216842b0f1220a40a783a502da3f8c3b7870b0976131c26688490f32152c0dd84708f13412c0ed41c58b46374421488750ff2071442c866f1af611a443587cf0f6a0ecc3c447cf885211a443584e90856153c29281b102b21f9c41787cf1bc70f94701478990b21ed43c488410a5e04dc0b686df1f260efc3e74789829a053c6f187e6838b168c3fc8dd110ea007c0e287b510823d3c3c4882f06760e947168e2f885211a2716c7b5001a007c4358145026e341a3c4c5a30ff2007c7a788411ba221d40e286730f6a10a4006801f08d221ac0a2852f0f9e0f7c0c68e2d0f12105c328839b0a2e1a52716c13707be06346848d11069a37320e2c841038a1f9c3e7818b0a9e10a4274842b07be11a4435813b0ad6066c3738f1314ae20bc70ec6731beb0564292481f8a962a7a3fcc5a31ba221d43fc881f085211a442c886b001a007c3e7814702760f94669481f903e0f54214846910d635ec337885909d210ac4208df50a9e14940ac8155105e1f9c3e78e03827615ac7c74df587aa21ac006801f0f6a05143e7813707de15ac3c58ccf0fce0cec6f1c40b105d36a62a7902e903f007c7a747f99bc6168c6e888750ff210546bd47f9803e3d3c20f87f9080e20ba3fcc841001a007c00d801506761fe46d4880d07ba38ac138881e8ff30de400a83250ff2087c40f83a3041238026f9cf31064a080a6f1c5a3084a374443a881f0852003400f801b002a11a41f5886b0f9e36a44068147108209c4184813b19e1374635c86bb10b21f5e0cf84090abf10b4274801f00361f5a158c09b05610f3e27c843e879b0f3c2af83cc9b9f17ac83a4dcd8a5e1e2245fcdcd151202ec45f4dcd818202f445b46a98b861aa26d7c76d0e153676002800701b11ce613d827d000e36720f3c1e70e7136a60f7827f0b3200823c3c03b0f0d36762c382009b2b026c13d4d6f8b7200ec1004d5d81fe0352695c18f0de1342e2dc825f006a0802653c5d9043531ce56b80bd119131b6027821c98cb013c630c5d3043914c62988b26841f01241074bbf8bb20872108c0490421083e2e5820e977704141314a0981423bb2385c52914110c8e170870b064527de2ec8f408a1b153c34c4387871e0cfa1c2c3870a1a0e12497c05b00aa12da40ac60705663d6a341c6030bb21a0a385c70b04ed201603488038e5a1b3a400c8011a0e0d9c6e4480186a20d3c67147f18a9207447f543958a461abc35885d9072a08823f6c64b1ed11bf637e8d131bb60d54743477386c20d2c6dc46fd8dfa342c1b08dce8dfb0d241a58ce68d6f1adc1b0834b1ba51ade6ef83551d150e4609483911ed111a62a086611fb500de23485b7006e10fa33fc5b30cfd11e6091809f0041108602a86b6878f140c28585751f8a06920bfc54300f204fc0bf42df98aa36f41558e7284cf3ad473186391d65078e6ca8d5d0c7236420ddc105022212620cfc19f03761a9a0e0c1c11bba368c1198bba83830704113823f178907065f182291c1506ee0f181c10d62162c359861b08f2186c0f181c1001a162c798861b033e078c0e0800d003606ec20f80b7021210720ddc19f03c60704358801f037619d452a82671ed230b2133c1e3038210b4358851b0aca078c0e08d7b1022007c00d86b10a2a099c35c880c84cf15f40e6819483c706ec0cf86b10a2a07c40f581ef03c6099c16f8c2d0d4e2004247857885bf1254353426783de07ac0cf8805033e1ac433b8d7b064a0e0c3f641e383de07ac0f6858d0376067c35886770a3e14546bd81e305be0ca4168842103aa041408584710bea099c5df87730ff61ae43fb42df833e0b7c8648d7b101e06ec0cf86b10cee0e0c1a285e3177d0b7e0f7819f03e207ac00e800b003206ec35886770a36148c3598c2d0d4e0b7c084910a83c7067c35886771af60f1c1c183c703de067c0f881eb03c616340dd86b10cee35ec11188150fde30b43f88dcd1d2600bc2d881f70dfa1cfc218844d0be920066bd910c8fe3200c52a880107fa1ff21e3c1ef033e07c40f581bb0fda20543f88dd11d1e3a5c717828f078e200a40ac1ef03d6067c19288058c360b4a3f8c1ef03d607c40dd819f1af61fbc616880f0bc2201480f86b910151fbe0058019016d1fb60cf81bb177e07bc0f881eb03da1fb44fb8da91b9637346ce82ed125e20523f6ca550fde1fc43f68d7b0ff607c40dd86871d091fb61fe87ec93ef2efc0f681f1045627da5dfc1ef03e207b47018e8f1d2e38bc1e382ed1029) (q (ReplayFast.packedGroup 6 0xd741b58d7899cb16dc21f443188a610c2670c00f000e022a54bcce1152e346c1b4834f1a1d33866708ce51bde0d646e54ce586a20dac6ea4ce199c233941a98cea9a372a5c68483571a352a5e1b6836706aa3a42174c2e9152e0ab414b8c208ebb0eac3ae4ffd89c241a27aac5391ff936360c881b8827b33447b18d5e808b020c2a684371f0213740228471027a3d540568d8c863b0c7c18e88c8a357048c0ca51a98652108a8d3c1eb03da098a8d2c6250d5d466e0e78874a33309b4132804f0441200e8cc919a88f3200c218404d830a0604026803308f1468e01a85b9040545d684580810dca098a809c4ed09ce051a381c64b067d01a60c7815107fe06aa012c047004a037403441e78b4e1c0c0f346efa02604ec3af86ef032d0b7e16f91749d5b141c285845e82cb14e4285816508bd2a0e5418a8e9d1b3ab46ea8e9106b63a32756d1a31bde0d2475651a3868e0d3c6f051a187ba09c4715519f8746082419d8e00a33b36ec6ee82311b3d466e6918d27048e34c2671cce306b2378216fd19b05be0a6c14e8c7a85bf466c62d82a705bd466e15482ab053e31528bad19b22ea308c15682dea2eb0a8c8ba519b9b8630c41508deaa333466411e82391ae946666ac82411aa9465e7bf90a6a32b103c1da8ecea32704cc3c54aad8e9a3c4c556517982460502725c4cb1c951836066860c8987130c8bc881b0ed61552381c7030e7a10c28c8c0250b4a463e22a8430a31b0ae47e2518b867a0cfc00885910441462606d915f09962ca21bdc18d06f5461e09a8fa89507280c54190dd230b29545405183826a1e2a8c0c82722ab0564339806ea1ef0e8420945558352069c283855492631d34789915490371bdc87b869b0a06129a35ac0bd1e261d348b383ef0d6a18744984637903605b2306c1cb0c6d029630680a4a23b139c88e4557897e155a615c52f185545fe2a086611fe93f4e2898fd2a2fb1afc4754ae1817a02ec570517b84ae0cd28bcc4c322cd45de09b83c8a2eb0a9461451738ce21a628b8c5b90dc910f683c843d1e6145be6e7826aa2c303048b0504fa09e128a391c7230e1545b626080c10c3e43dc0d4514d898e45328b5c4d3023145a600a801b0856033c25b51678e9a3c4c05e900f8352069c285900ea2cb05340d4516387760e9c4a5516187f606a2200c40115d1029e23f80a6a2bf131c26688e2a2bb175c312515b893a127c23d84e2a2b313ac332511188f6444425c51578926123425a4489891215928aac0bd1261454e203893c926324c428584a69d7b02ec7254ab1831e2ac217fc27105fd1c8e75e876a85ff069c17f87230ded15562aa8574a2a319e420386b4955b02f455650f78dee3c4c34d876b21ed2ac605d8ab0a00304dc800514f87c22c3a8a6c4c116493fde28e81571fed452e201818b20bd45260208470a28f3f7c352812f07aa3aea830c51520c145161f0844ea28704d427a4fbb829a0eec7dd5141801600740a0513f810a0c9c885513d87760ee4492513b8526351a89cc03f028d44de7ce91358bea3b8c35143cf80820f3a899c2ab1ab544661fc91188b8b171421f51318166186c21d413f807e07f2022c54d027e0112821d0430af93ed67898fb4a25f00fc7d8510b89ba442a806c15108064032896c4bd08860304896463f89a618fa896c4010c3e430a835c6110f8e0a641528e188673110c83542fd8de61bdc3948723079a0bf419c912b840e0e72820d041033941368268498a2530204193818504da098c0ab8746a24f15440ce511b9e2a03ca872d0e5034d44661fd8ac4887b10f4280443b88f6134c24d41bd81560672022c43b1ec206f487a8044a2270c84187887aa22314642b2510d8166127a885c0b3023544262a48580a147428c3975103895a149287ec40d0d6143ee06090a488b31cdc22c50e98a361aba7aac42b1ea9439e36980f2a1cb3c5407850db8cf21aba78cc4d91e31432604285f58b6617d2862c30f063a2992400c8011bae3a0c1aa8d10a17f176425c50af8b16164c2fa50938ba217d2847c04d019d42161928424a0eb3e741c15021a04203ca829c03f1f8940a604b80cea04f086410d80591efd02960528282888f111c72c500b8a2a145c1ce4feb84da098c2e98ee29fcb35dc66c8167175933a60a689a28d6f1adc68b8ce9069234327e2c5bf1e613ec62e182029d7b3c4c75e4fa1888a3962230c46104d934ae2008d2a88c311840444f8f87de067a7c1c0bd21493de62c390e89ebb02ec0d34f4d800a001c0674317863a0c5c1a24f43813600827a0cdc31dbe38925d9c42b09d214924cbc9970bce2eca796c5110a3a0602787c515211d3be66038bfb053e2ffa037c1f103da0e72036c51b09d63d3c1ce400180da00040374eeb82b2421226ac54509aa160231bc4d90b02144c28b84b70ac606e2133c63704cd208619d8820911b053c446468b8a761a2a1e4c56707913b7e14390be9d7b0544857416f8a7605ba75dc56921250f3e2e083ce9d6b17347bc439580b20e523bbc03520a50286050827a83ef151c81741e583ca07da159c2b30eed3ace15987689d3304dc29a856709ea1d5c78986f089fb14f427e4e978a923ec2747c1cd21b52a865508eb89cb3139c7a6468b8cd20ebc3454e4b80c2431271bc1c302aa06147d98a5a9c5b13a4215854f0cde149270ec0810bf1) (ReplayFast.packedGroup 6 0x332c01e8d9706c6351201ec03d09f20f3c0a3814302a63bfa366c0971ee91b0e0f98361023d00060358001008e036c84c8c8e840b4714696411f9a4e0a4c6a24023850a3cfc85585c320f23cbc1118023008600d4606907b175a07fc12791911a9e33646c591c11b1e3f9469f81e90126109c2e4804900d61b3438086c30422047c1bc82051ad1464614c8ccb1a9235346a28d3708aa46440b3804918331cb4367806a981b088c1428bf9155a307460c8b8703fe093c2d68c1b181a305422a804902ce11e403551bda37a305c60782971839471e6908d33052e34a26cbcd510526365a5abcb5705262d728e2cd8b0526352289dd1c5055244ea8e2cd4f051e360a5d6cbad05322e8a5efc03517bd470e8e18d21054e351a8e1c295052234a28e0cd8f08aa362a8dfcd4d052a36028ded1bd1a9e0a546c151bd855a0a646a351bba376303c1438c0aa3770a741458d20a24f0a2c6a350d3982e0a24607507ba0f60a9414c8d40a0f7353c1458d5a955b304460e828d181d1b560408ee8862b02f40c580ab062a03c436986d5155a3e4c8935015a02a104a807c3f5031e434a3a7c74f0de6403a54fc54b20f51bee2a58673153d10ce2d8843303cb1bec0f2478b8ad604d41fa83db0f153ab67db85248daf132c85a80bb0da61b5c78987371d5a06a28dcc66f205e421c32c86990d4e180c6e751b78656020408b51b5888612fc2534b6b96ea2dcc1be8b6a860b0f9c182841289e704d4279448b89ce1984234848b0d4546ce0ea8ffea363072c7ff51af8cc2150481751ad8ad6450a23bc5f308ed463e0e6857c99ab152466a8578a30b3c4c854514583a23ae2884c1d12211448e1388d46a2333e5c8174f5d87f63d727c8c4131f220242869c3b3026e3ea2841cf051b9d41c62a58698a07f054c7e54ff78c360fb221cc56309ba10e405884989f8311ec7798445093203d423844778a9611da1cbc1f103da0e5a2d3c5a7231d393628985210a32174413084650bf130ae7228e1305de33025e7ce4d08aa2f3a016c02b00592b1621b8496951f021c77f4a8d8cba0f7c19d83a5067e3a0a544c6bf089d28561fc83f515dd034e009801901a5284e130817c916b23ac1888adc862f0c5c2278313063222d2501ca03142a287c1f98a12942b0fc41fb8a14950f1cb4367806680a3055c0284a0387ea44623fec7fd1a451ffe14c8da68ffb35041488c108fd72b3450b83ff158d0e061e582ed07022b123b0c5251e0a45723a1c15902aa10320e9c1531fed05ae546816b125615242bc874303a6113c4ce81c7140607442a487ff0ffa12ec3b086bb151e19bc817850d00be1abc32c86211b9d1d860c58a89117e407c54384430d762a3c33790a482d72a344ce816b21062a3c2b7c54709cb137c2bc416b9f82113c8418a8f0a8e22dc0b5814f150219cc70484bb21a62a1c03083b3026605a43718f090fd63ab20b5d083151e382445b9083151e3f048698a8700c214e425d844f0a8e1344544816b09ca1d2c36583b31ea91396545844308b610bc234416b888615bc29c84e5026a15ac615816b0ca21b7437187611e12199c838903ea1a7151c3378a9f00bd3f060b18743081e17c483190d321062a3c0b18743081e17c483184bb133a0734501818b03aa151c26888b700c214e40a68a89134613c42ab85df1f81420e0b18743201a103c2f890632106434e26d8a86a10740348c2874303aa22dc4ce81cd1406053486c86dd1e263e3c8544743931a24ac2bd8a870a723ffc2be857f116e151c25d84d100c22a3c54485e1088640fc3a18f130e9a420c5018e8f201b1aec2274fb58a9207447754f7190461aba76fc5f90bee19cc7b84deb9bd6430476f8e1a9bd736f46f5828d1b593eb6297814d031604ec8c98fa906be06ea748c23f046636826f7c5cd0c0605b26eace11044e379a6e5c3691b9135761a98e8c91eb23d41a683631b9523d66eb83571d0507fe12e81fe91e709742fc48ed8a1a16d46d448e78a0e3ed437348dd8ad63eb246ac54f153d22b60d98d5c91370b043bb48859f7e415401981468f3f0e8c806479d8886434a3bfc147030501a6034877f14aa239a034c069115a1dfc37488e680d3235446e879d0efe239c86e806911e91e7646a88dd0efe239c3cf879d110a0e940a788ed115a226c89190dd11e62a8447a48ed91aa221446e889b029e0e943bf88e722463a3c479477f9baa1dfc20786bb11ea3ae447681d68fd31fa4557888c8eff1dfc35d88f491df016c10e477f8efe232e2058d7a8eff235433785471af61abc80c8e0907de187444288cb097623741d5889b07b60c3c20987310e6a1c5c3be86e10ca204cc3bf48ed80d2226c2a7879f0f3a19bc6f788d50d5e40bc82588dd1a36196432f88ad119606340ee88bd1c1223bc25d80c1214a110c80f88ec9bdf01a447383a111360f946bd83ef11960c3c209872f1e263b6c45690191bab1afc479406980d2295446a4069a18e22b47018da90b6a23743cf879d0cde1abc32c8e970c3a22f446588f311de1304060881b00d1346e82a8fbf02b2153c337902f210e407432c865f1eca17342d1839d04b23dea03bc15700ee3bfa687c3dd104133ae1d086f920bd02d62d98692815f02bc05a80208ecf0f6c8a246c58d8a1d9a280c4950a010dae1b58cd31b0e0d946b6436b86d633441af8cda86d7))) (q (q (ReplayFast.packedGroup 6 0x24b21d6ca55033e0fbc1d6818b0d72159c294815109fe417c8b684c70de63bec38387a50f4624ec49a89330da2421a383d18322860f5480443ad8316159c540892b02a23f448c18149075a0f542668345084a0cac45b47018986113c85d899d098610c4227819f07de00ac2b3852902a242b44d087bd0f7623ec843878322da131c4d389a50da3188c310854b22311726328837a89871afc0154303881e2a9c3b38a9d06060e8436844ad875e3bba218c02b095a10c485c802b0cc6130c52a86e9033e2a0c38183ef215a15a435c8a9d14222a9c1ef91930606062c49d8a570de63e4c0cd85c9039e105c20c88c30622395a2e4c12f0a86357c0be83611ec23cc469244ff8ad2062c77e902489872a240154431895a130c21883ed0d4910c635283d500562954374819f15060fbc21890ad0ad21ae4508818b2326409449d86f30a863e4c8a344c3895a42e401544ad805619bc2568f87205e152c5599033126e1afc263844f218e28345458aa3135215a43c144ada10e18746bd83ef0cde197c32c86611012201c35f88bd089e2a2c55c8a55218e130454c8703141a2a8c0a8818f01821e742618ab300d2152c26e86990b922a4a015c4ad158619bc01584ff157d00ae015904b15361ba42278aa507ae0e8419d86d113551bfe74586351d111b4609d83ed1d063d8c68846cf8756053c2f4c3bf1faa2962256c02b0dd24032015c4ad158600ac2568ac314aa4032256c9ab101a202c256865f210e196445e8abb0cc22afc0b5861d1af60fbc3378aa5141e063c1ef856b232624e42868def0d4e0fb452a8a9b0bd205442f98ab5097a1e72256cd7b07de19bc5078f8720662afc37f8939095a113c52a8a9b13560e947e846cd80c2110c05f84bf01e640ec25346c7a02a3d52361ce0b047a37e2342ce91178517a61a28a9b154a05ac38185a786f208241d1833b0b4e38022e4c33b07463a1a2e2c4dd093516b601c8f3a8b5737ec65682ef1c35169e6539086895b2a94507900f157d12462eb8f96887b062c29791868863445454e421b8436329c33b86ae884f3e5452b41e9837e148c3ad41679e7a3cfc355411fa146104a08ec0bd1262439a061c56b2305019e0c58fa8809701848108f548093110425d840b0d5e2a9c50884ad031e43ec55e404791ba1b9c7c98a510e4e1cc41c283cd05ba104a01ec50514a500c61a086a280572a6c50790dd154900a686b8ed680070bbc0258f1701861b4438340018052000414c80311816000c69684910c7634ba011c28507d9000e011863500020a641468029050a00c46918c0b023e34c40018cc902ce00f468f82571ece32340158d2f021a0cc2015c047005616b4229843101ca2a1a01eccc902ce0a64605828d1a4600ac2d68049046600f46978453183210c201eccc916aa0a14086834b1a4a01ac01e80091e3d000e014803100020a64605828d1a46008c14280390d9a32340238003005616b421e8163028e13bc2a1811d0e5a1b3c88e80db021a019c2298d2e823b00ac3b24003805616b421381e9002e047405b80f9021a32346978095008e000c218443d807200ac21381e9028605042778017023a10d405b872d01f2323404a909a806318d40008299050a00c460d8d75007641e46c9843d0dca16247a8834d1acd10f6142803b20f2364c6ba836519ad00c600082990c220a1401881ff155900c6142870c804718d4011800105320a341428031087a2e945c381c5175510f61428d0b11363562018c029174200a431a8d31050a00041468d230532302c21e846d0062041c21786c2887b0984402425b828e0504108c5431fb5079e787850c80d70d9469a40238b5a00041468297005218448e38d570046088c12d825d049e35b45d48d811a7600ac22a80490b92169c39d873f0e5a1c043bd86cf042217a41d7806a804f115401581e6804718440148027238d00066a280291a4218441428001004635440fe803f06ca332a013c285050246f2000c0291a42184401186c7044616ac6a485ad000211340148d210c220a1421e802303fe226c1278d511a9a2e8c69b86850b92009a21ec0291a421844142907b1a822ab421e8f2e8b5700a469085a5850a4142000c0291a420a1400090511a91000630880291a421ddc00085ab044609746a685a5049e34dc2e48ba308aa35140118d510d0a009e2f487790e7a009a2d5c0291a420a1409f80291a420a1479f8d5119960d946a2400180523484308828520f62ab401d81fd050a00a46908d4100021b9421ec5b90c723532013c02b0b4d000614280291a42184483d8aad00761ddc5d18ccb0002352421e85c48003009c111828500523484308907b155a00ec2d5872d0d9e35140b3800108aa3534386c5b91e5d16ae013828500523484308907b155a00ec83c8d510b563d4c22a870d1a991dde0148d21050a342c6a687770c7235025abc03503f91dde0148d21050a1dda402c1070062338405b46c3816e11fc308849680530a7c1498d410556303c0148ba3020e00c43088b57040b0a1401ec09d016d00a614982ab181e0a7c6a085af0c2207cc142805d005200f4102811f047e1b0c6658039175a352c2298805016e11fc24b4bad8072043405b8017028e05042a181851fb605643f683491a85201606d80f9021a323c6a58047100a10c201ec2930556303c02e86110d86) (ReplayFast.packedGroup 6 0x1f4c3db855f209620cc1d5814f0bd21f8c436408d89d210ac2a187e680cb01943cc81450fea203442e808d1092018c2c585930bf6179c006801501160c7c19a8bda811b203442e901f1ba101960a287f5101a217400685930b16005419188590fe21eb41e1846f109217ec04685e700c90c8e406885d0ae637420a2c8fb0a1e1e64111880d028a166400d85931052113425e90af10320a0c312861f1ca63b2c138827504e6113c1938e7f0646331c0808d909257063c8964829901a217428788290f3123ee2878799101a21742f08829909211bc6e8450f901a21740a2800d002a036c26288fb121e1eb429d855f209620a4334814f203e42bc424808900c217845a3850e921f40642af48fb901a374442e48c38ed622fe3a691b4905f063c67447af8f5e3a941a6835719c50ba6015882f05d122de20b819e91373a3444d8dcb11e9226e746835f11e91b46368818290d73bf4854486786c2357a432cdc91caa0a1c71448638cde16642c991a490bf072c75c484d8342157a36ac1c30da920e6337840f21f920ae0aa8e2c901b16742d0858b0b32164c2af816d0f3719bc406879a902310a4408480f901e3732408c46910d501960328be2901f19440fb480d9af606c475c48078852003400f87e3828213f23e7c18b1fae40aa0a2c145109a16642ce85a10b26162c35d816d10ce151c75c866f1af62ecc0d8855e8f93071c2be414b9d1e157a0a2c8390296051443390dd0dd21f8a3d7cea51ade0d2c1aa8de08f37151c5d94145828a052e52a882a8293097c8d14145828a21940a48e970f5d05267178863028a21943e485470a5e223436e918f1e26201c3f14145803e16741bc8f691c5e218c0068839067605243d78145026e0e946834149907238bc43190c71c5a1f8c0a5818f07fe052426384cd10be1f3c3cd480ba276471a404c59d0b42162c2cc859302d9201e52a883914ae20aa03ec0b100fa046a402c6071eb506f61f081bc8adb15a42b647d585823cfa3bcc14d0ef11ef601f82008f770f7c0c3813b202d1e968df8c1a8f3f13442bf479d98a6309c1438c408ef7294427847778062050a3a7d0eb04051d1e5db822f1b411cf6131874704d91b560aa86d48d93198435245f18ca21a8a2acc2271cc913c60a7833b1f8d017e0308537029a13c4343805e8aaf155c36485591345118629c8ff080bf02f425f8443029a3fcc7aa40498a2a1aba015c02b0092113c8d9805e82d738e43a78e6480bf1e7c0158049089e3a5c3bd857302d6067c52a8e8f0eee017c23085f10afa145435788231c721d3c73284150d4e180c26880d50c4a176439e474f85ba0b847058f271979118602f87770f3e0124227819f14aa00ac7e6853d082e1a9475487030f463a241a78ddc80bf00ac024844f1d2e11842f8802b0af61ddc024844f1d2e1dec747805f0e9e134406a88bf192111863cf802b0092113c74b819f00be3f3429e841708321a943d1802b0a7a1e74622906708c11e8e87a90788f3b407c01547778f3e0124227805f00561e7434387768f3f00ac024844f033e017c7ce879f082e1a9480f8ee28f3f3e742bd91348f3b3a5c52a90d48eef00ac024844f1d2e1dec268805f005601242278e8f1d2e29543bb80d5117e3254024844f033e295420b86a519821c0c1a38cb68ef700ac83185f10afd1de629c806109e11dde50887d5121d1d3e50885e114151cf67058cbd05de38e2024c05f009110f626f906286071524340404980561aec4d680491422412c21e853d06062b0221ec6bb0056012450890191276412c54e83ab135a103c2b9857d0396230c190843d1582139c0b5833307ee39840d981af1956159405f847b157910f601590191276412c54e83ab029e296436f8f93077e2a9a08fc43d0822030a024c6bb135a00ac1f280490a2a14f42a486b1158224ec1f780c280931aec4d6802b0ae605ac024868115790126015857909760f940c586bb07f60c3c0608ceb0e9e047c54e8f9307663df433c804911ba24ec56084e70fcd017e01585470e7a017c0fb866f0d32421c7ce87bd0f763e5c30190a080bf00ac2a3805f0d0200aa02fc02b0a8e19bc34c873d00be17ac84383ed0d4e1d9630186248ea73d1c8cb473f87563bba39ec02b081e3ae474b80310be11cee0c58ebb1f160692396c4ed21bd1c86294837a8e1b11f424e4707873a096463247019b3e0d5470046d182b216de7b2839c8a13192c5c844c39a7a090468f44318e2e1c82018c4e708d2198481b86931f0e10a42db8041228219c433691790062168a1d6c3a5224906ae6af87531ad904f60199080818f19541d38e268057130c2278a55005610c429486b9027a031c54e8a911b5217244cf40c7805610c4261844f027a0eb435c819f07de054406386d10cde421c6d488ed0c3a26744d087bd0f7619640c788bd134e1304060879d0356430c4d286f50a1223547f4879f06891b4601584310986113c35c813d075a42b4063c151033e0fbc294818b029212ec26084c7099a1b444078811157a2adc4618ef3088a020c2a680c708e2073c0418a5d00ee05f40a990f88da3067c1f78da90ca206ea1d6c6b90dd214a45088a071b5217244bd413d8986113c3748a55086213bc2f883ad140a281c487833b026e0e9409e43ad898610c427785f10056113c0cf83ef14aa159c38083ad1f5a)) (q (ReplayFast.packedGroup 6 0x1592560ccff1a2e0a3467a46ef81561bba093c011024e429a55ec66f20e1130e55e84c31a712af655e8d75044e34c255ec22b046a349a024c0490af92ade024902686bb186c2f8435b829a14d43154351956e105419282038356080c55d8f6506cd080e10181ab83560d446b0835d06b60d7c692912f1ad50d461a4834d068e0d2c6c38d29225e334a0d5cd6d1abe06ac1a8835319a244bc6bc435d9abe35841ae8cce86cf0d9c6b68d2906c2334a1b3cabd1a4e0d9c6684abd86b60d746644abb9fda2aec1b4835f1a4d2aee6bc835b1a692ae65dc849c86d734bc6b983491ac9080e101836b1e3e00247d84203807e3d442c48202956f0fac20f4ab5839e01e40be4ab389ba186c24f4aad8c36456a552c4c10182206a551c1cf01020cac8ba82630b7209aa326c33f0e06193481948b188f622c2522ca451edd2a760c18a4582fa05540ee49fd9032370c712829118b51f8605d80bf0fc2103c00f80db13fa29140ee86bd148e19bc68d90fc947b1d4c1ce49fd817602fc4c2818d07b60fcc18686bb148e19bc66a8a9d14863e4c09d873103ee104c32883b1206a27f429588d514792a7666a88dd14852a6e8208412953343fc883814695270f941eb89d69443285451283f11461280e20a819e8f8741ec556440194061f0c20083fd0806289a200c40114412a465488a931cba0d246e34a9386c60d346dc4a919cd236ec1ab8e549517146c7828fce9513373c349420f91fa187c4834093812608a4148820e950f19643274a8381f243b2123c247090a2112540cadb14362b8c5648de31375294e5078adb0d762b9a479c5b911e5284629281b780a606da507c6b90d7e2b72238c54b08e128362ec8ca7043a016c76f4a0b86760ff41d38e84940f1b9c2839184940b001483f49ad831a3e3455848ed91da2f0a4d5c2431a51269e10a839e934b04ec09989629347001c83949a186762bda4cfc13713b926761dd81370caa34624bdc4c709fd109e1ff8427030d24ee2a8900492730eec87849378012022a264c56909911b0e7bf86c2926b29ac19d8a7091db23b47094933826e242a498c18d11ba40144a743cb826634241e58cf6925b3ff40eb490f85de0bdc70a48fb85a242dc0154505911a14142784427884e1caa47acbd5046e39c2476c2431b4122b62a78ff489d307bc27584e90c0e40b215ac2b51045226e15a802a90db003c776486b89d613a4858486784ca08e41a2485996e221645af8867169e21241a58b6e90cf139c276913890c7173443145818a220434084858090b321645b8486389d613a42d98aa890bb0b54015485986c20d245a78b6f09d63d42426c0392025212627584ed1e9d2116288856490870a2463d4837850a0a343728bfc905320a441b8c3d052e315241bc2ad0532386a414cc5b1c4a0a5473947c7a0d61f1c1458e3a904b41ac733481990320a74152828b1b6920660678c31050e3132067c28d053e308200dc0150036033a25ac51f0d5a12d23fec7fd11ea3a32406c3c303b9201e0088017019d1ff66ae889a8c0306cc07f841903ae07742a4868111590c0e86d840c84ef0c0c0eb420f8c020bc41078f3904ed17fe12a85fe8feb0c8418788cc8f3b1e743fa8dbb051636aa3fac29d052238623f5d1bb0ff91f8e3f18e7f0c6a3a023f1c6290c5a39f23edc8bd210d1f4e00f880909a215fc00f880909a210a4216849908561914274801501ee210c2b2414b8632052a3e1ca030fd510ce2b58fac80fb137403e43e78a720f9a0f4c40903d100be01784328f6f073c8db44f38a5e13ca3d6c6791ee11e6633788ec80db13b403644358b6210d2016c05d00591e1e29791ac858710b43cc41c5858607121cbc2cf0f0d0c1e1868307089d085e1cb82168f533bac894406d8a3a01b23ccd169003d1c7e1da913c886b00bc21a46c3844201647a3462f8ce2174c286462b8ad221aa0bfc15502fe0572313c1510e750b6e16f82db005517fe0278bbe8bf704ac78f434386863c122f3c1f5176a16866ee82371b3d156614f82a51815091e2be84e2848b377c1528c26845b08b42ac871f048e09145e24559845a2f046fc82491c1508b61168559045e08c45f14559845a2f4c11b8e64845b08b411a823317b508e611c8559233a08b411a8dc0847316843618239048237f22d0cd9f1b36091c6d14559844a08ac2ac459d980630241a68c0083c7078c2ce862b0c5e363a2cecd5b0c4e3562173c2e7053e0aac61b8c5d05f62fd2173c2e71bfe3a0417d8cb285cf0a7461d82e7190d16662cc85a10b3a00aa2d0cd9b1b8a0bec64c459d854a307c1738c328b33370c6d282e51941162e1aa88668a1f0d541b683611caa1c0c734446f999a3d8c6a943819b1235a46a783811a7d11ae0a3802102ae3c4201ec3df06760ffc0c78151074a464c03385530079069e06083fb034d0f9e25f846a878715fc2bc854903ad0f0635383238c3600aa0a5c0ab01e1007e426814b003e0c8c1e183e710821f0c3d48e8f106e0f0421684e9100e412c41e8565104a15ac09a81890bfe3e9477743e786460f0c00f901910810f0e191814b003e1af437488368647007c3ed414b90c6052a18ac3e706290c7e05f8e4a8297211400fc5990b3a16842c9858b02da052c00f41459c86388414d8db080cb070c0aa8a5c803f20244068065121e1aec214800d003e) (ReplayFast.packedGroup 6 0x2c0a0e6c9a9203e07540e68069068a27945898969147e052c2d38b38829702f441784c50dee1b640a58779954a00aa1a2c9a9039a075480f83450b4f134423d86810a2619145528f4d213241321a2c9a9039a007c1a28e090976169c3f28aa08b4f007c0ea806915421f2c42887b0868b26a40ea8069039a0d144ba8a4b1682132c29c8061017a230c3bc4345803e26a40ea8069116e073480f81a5033e1a9c55291370832185c309876900560d1448f8909145a169c50c83e115d5242641d805f1372062c484483b93d620ec4b649b9817a110c25f90a4935306944f88987963e22dc0cf86a7154a10643b4802b15c60f841388ace918718b438348518cde151c34c85df0ef220ee3fd8ade8e0f132c22191b50ea21d5439b86db08be190c07946ed9212261c4f2877913d5169e4f881cd130d100e0ac854f20aa19cc7df850d0d2a3d9438341a5880600a441d81a50b4e271c35c89f3154a421c4dc89a90c9a208c1848271067618dc8d041a59076242437685a7138e053c4c383ff031e06943798729154a26e44d4833b07ba2f02376c6e91075169e52a883a837b020c8854029837a00a42d3840b1af630ea2d3c1bd0806274c2d38767005630ec8438823187a0fb4138833b0d4a1c0c71545a7880606f40148a230d7e169a2d6c55b0949169e428884f13a630ec30d90870cde1a8c30e8c3d0cbe196438187db165a169c36a88d500d22c9c05f88c30991169e2d38a76805300a451181bd0abe05642b98c3b21b6153c8aa901d1a36173481781dd1f2e197c309847d0c921a9c0c183ed0166126c24e84dd079d00a620181bd0b3243f433389d30b5a1af462b8bff02a200a22d6ca3721ba2cd22ccc66f21f906f651184030ad216b43748aa5163200ac13883e10dda166403481bd1f162ac22ccc1cf16ba280c2cc83091a812d766048d468ddb1ae45254649810638722d6ce030bbe15a42b98aa5210e00ac411861d07c216b403481bd0dda1df418c84cd0c92184400088b70d4d18de5018e168b5b073c8438aa5104600ac7018f9d1b5219643cc85ad0c261a8489186368b5b073c00086a716ba280c2d6813f17a52ffe5828a57149506f60c681bc9447100c5118c5b17fe412c61d8d7b07de15a41ef91930d7e28da62dca551447100c5118bff075a274a61ec6bf15b12c6635c8ae495d709c46a38419159f0c2470d4a23959e253c2b486e9033e2a9451183ef00560f848c94acf875a250c1fe86e91232295c3798729154a00ac1f0827106760f32552c3eb21c10c161d5830493a71afc57a483d8e4e061a201c40313a520ee35f89dc8807100c61e883b145a431c41e483b987a2b3c41d8a5515d50ce606083389077452c41d883d8d722c8241dcda90f3220f441d90870cb2187445e8aa5163130ee35f8c3a98af1af452546978b72170c34b477f843a31b4002877e989b12e400f4403987a29542014c49829a0fec8544c45815a4122201c403187b1afc58644038dd2100a61dc6b916692ffe35f89628807256429a8aeb13a628b45ff83a5159e100c0334c2185960cc202fc4bf00bd2f0613883cc90cf0f9467547fb899602ec75e8f15200d10d61158bc083cb079421a434583de07ac0f68867189208e41328c070d0e1fea168d0b705a20d124d2c3b31001267e4d2899f1205306671a82ef19711c063808cee92531c7c1d983b1125105160a28c21051e3062610cc211bcd30966128db9054a374a61bc1cf21152a468879104869b1e745488349069a2e8a61acfc520f21aaa175ce4905d632a2619ce2318b20a547384c319cda315c14a8e1e98470a2c1508e44984305141448dbe9833390c1438e6e8537303c60c828f0536350260ccd2305123482607cd291a8e0a1c6ab42a3805637ac6078c1905120a8c6da4c199b860a5c6d34c0f9bd643041548f40905320a40154c0d822209aa604c7690d4d301e6038dd71c6a0a1c72f4c07980e386414d8daa980f0a3c1448dba9087197435248299052301c604828b108530266038e4705423132603c2a3054a0a346214aa38d422f4a172c2e51bed00f6099803c8b1f002c00e814682f3001c0518b8682e705e4809817285cf2954050827d0ed2208c6ca827b0ffe163c007822105cd16b652a88b707d6422c0408aa320c20e5435786c31e4e32ec2a185ad0f6d300e0088005028d166652a80a10ed2208c6ca87ff0f6e086c173c2e70b3130065e9809b0ab12ffe09d813312b12ff62a187a2956b2dbc8d5413f83fa04fc55a4be39f9e1a525e9c00117c62f4c6ad4be38002353a5e9c2871a652f161f58769116e0fac3ff88199b2a156640c85591a660a7460e48199a4644cc608429390320a4a0dcc0a303712eb601a8d0b20f21a4a3d1d0510f452eae1458cfd1a0a0d3467f4ba5854a385a4fec9fd19ea38f41ac8e2893fb27f467d834b1c6527f61b2834d19e52096412828b0532340a412cbff051a301a3ffc27d04f6161c79a47c78f8e20923d1c7a31fb50a4e4fe829305561ffa149cc23052630f25d1cc35051636da095c12b1eb12e8623e8564970f404c2b24b6396c62d92280c6a10a011dce3b98b8719fe0d5472a4b8786c20d2467e47739b761dcc66f4b71802e002405b4b6f800e44825b1cb6910922d7e1a68b6296ab00cc0a04b4fa2f21592561c849158509161228dba968f139c2b24ac38bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x40744568f9d0cb23e5c3ed860b0c06182435383ed15860e748bd864d09da1dfc12c82530306213416a452b82ca0df46bd83ef0cde103c35790190a56157c2069155203a22b47ce86511f2e180c35383d50b2d193623187528b2f062c2cb452b9af60fbc20790190cde15ac8a288a707b604ec3ca8f930e62103445188ad061e1944209837b076214ac45088d51155165e46e8a070f19140e33f865f0d4513d62c8859686fb1afc2818165081e0df40ee840310720df682587f50a9e19bc2b5837d15da2b241ed813b0f2a0fcc3758f931f561cc420983b10d2a29ac32888d509ea14ac57d437d8cde05541f290870fea103c2a784ef0d2a1a641be83ed0c9a0cd4163826111aa29141e78aac8c9b05542a7866f0d2a13bc20787f5210e0f941be86a10d32173432f864d0d86086c1d085f916d6399c231863b1cc51b0e2a7866f0d2a196434c8d7b07de421c41587f509de04ec1d0863f19fe2dd40c4858f21050df62a786950cbe1964326869906fa0cd41308a450b1e37bc353437d9cae2ddc72f837d0d8637ea36cc18d0db1140e35f81650a9e19bc20784ef1af6421c3a18e2d07ca1b84206901d22aa22b47ce86510cb2197c32487db030604bc7b28503073a0c3c3718a0d09da1dfa371c54f11aa095c129875316ea2dcc1a48b608dc336a432f86d50a9e19bc34c80652119140e50d8ad108bf062c2b5819b11ce40d20b2c45f02ca151c20787e50dc6232c889879b07ca382425d90870c3a35ec1f7866f0ad613bc370818d03ee194432c865f0c7e1e9c43e893d117a24c41bd894d0dce140c05f906e8dc3382425d85470ad6252409d90f70e621cd477d877d0dc2194427a901f0a56255a371c547081e1b8c3f2c1d70af91b8e2a3866f210e382430e84bb0dc60f944078e090976421c30e8d7b07de232c2a3866f11a20c8441d87e48dc704d4297814f07561d7477785e90dc619443be86e106420c3c463480f831a203a41dc7310e6a3bec3be87870ca21b820b2c45f02ca20ec35f856b110e246c4a2895b07b604ec4d6483b82ca117c35f904b110e0c844a8895b031a0f6c36cc3f10c7f20ec46e416588be1afc0b2863f0f16047c1fd8ad08c7f286c51783f30db1059682581350a5e1afc3fa8d7b210e0fbc31f86230c4221041df818d07b61bac7c98dcd0e6e3f8c39886510eba104c46b902f0d26152c2ef8afb08c2132c0b24841908220fc5768f9707561d747f1873308261d2476e463fa10e187409a852f0cde18fc1df818d07b61b9c3758dcd0e9a3f8c328875d15922bfc46b80bf205e46d42a58afa8c7f04d42978ad116362bb446f80bf029e0eac3ae84c51dde012c3718651162a1df42a586e088bf117c42f845f0d7e18fc09d8945061e412c4a88d7b07de256c1ed856b1fb220ee7c9873121ed165e2cb86248c7f1afc31f482f80561d2630d86a28c7f412c6bd908707de18fc576818d07b63734328902f0d26144c7ce86a30ade1d9231fc1350a5e053c1d5875d1dde17a47f1865115a21ccc1878749082515be066863e88bf15bc22f4821881e103222fc45f1af60fbc41086bf1235208635f86d88f971944376c6a31fee1a9236cca2f14360efc1ed830f1f261cc43f2445f881e076c6bd83ef023e1afc27781430316103c2b5894512b60f6c09d819b19a61b9c1f68f132262069c4b742ff8ca21df43704091812200f417f845f20322b945258b35031615242bc84bb0fe201a47ae86f7203e1a0434d8b3b06722d0222fc03d05fe117c59a42ff8d760bfa182c18d07b6067217fc091007a0bfc2a4898d038e074451b818b146e01a456c80bb0af2136c3408b27226e2cb406a85e10c3e26e466386790d5a1004662414b925a15ea048c14b1042024436c814b029e0eac376830515ca0c3c1fb8b2107b6104c3998fe3236201a47aa87ca860b1bb4048814b0756292c0c58ed107f23c4c3978ae5061e0c14209802b07aa4382048c14b0122208635d89748123052c3768b05164202448258a4a81230f6c1fa80911e261cbc57287fb861e1f961d984128f97407c59d46ed8d76052a36cc14b007a117e61d86bb1689052e01e82ff0296258c80f9137166a407c59385e115ea14ec58686d900d2436403084cb0dba1b8c7898f0914ae0d1422f8a37165a1104268847b0c8a15fc5c281ad0ac91b6626f8fff0af2072c28a90fc8b4f187402442ff807a2cd435c8b32829700f44b18c3b16663df482590db07de2b645868a370296169c0a6861d1ffa2c9c4958b2d09b215e428991310c8a113c05c830905fd18de4e98b028b4f00f44b180690342075c2bd8b270ff62b621a2c53b00c23f220e6c4810c1d06960ab81848297062c0c68a2c807b069401e8e9713e2052c74b81cd08062c0c58f833b0c9a3a5c58f8869154a19bc8438e030f322b8c0158a871bde208c18482710c6e1a9a0e6ce97130d052e0d2803d1d2e27c45a28e97163e1ba452a8aa514922c0c0158ae307c209c4410403d807a407c0e68eb91ffe01a42be85150afe13442d384bb02960d122d3c97512d21ba44848918868b27cc4f285e10dd21bb20a5c03d039a052c2bf84d10afa149c7ff8069203e1ba40248a43147e286430e8061017e1c1a0a5c1cd007a3ffc034857f09a215f428a901f0316052c4dc883a82972c4c0a58b38807b069458f897313e21ba45248a55007a) (q (ReplayFast.packedGroup 6 0x418c01b84df11c20f6c2d4814b0c6d047e09380370d2223641908037024e1a4446c81310a7a3b9c577818d07b620cc418906309763f34207901f0d022bf458086ed0cba0c6c0e38a21144a047c4dc8315017a1b4c2918677123e00ac87280f31db211f4054805d093a13e40c1431b91b2254c767806102660c6c0b48acb0aa21b7405f87ca8d2310f409845b7963a02fc56945af95c2287405f8a468b5b121430f83f8824f00dc0238091024e04c429e904b02621394098840f0fc916a60998888890b04cc4a343f9826625c2093c1310a7a0fe47c0901909fa15e434084850a7a139c33c87e721b615942eb81270b07112c248c00f03290fe60ac81310a7a139c207901f0d0219e437687530b6d0f9645f872e860b055484b4273806e22bc139818b19d509ce46c83f9115d083652384431481082e193802a83ef10ac2168c4c826300dc3be818d008e02440fb87351012150c273840f0d7e04c44158a5307ca2c1c33c87e721b611042eb820b0c4a2d0c30186090336030459e90a509762b12105d0db0a863b9c45e81398cba1bb2098c037008e02440fb86bf10de21cc3be83db0a86103c82587a7060a304c1d08a53061e18dc87b812f026204e439787311fbe294439387170ca21c0c1c28187079a0dc4105820d0d3a1a7c13882730b0600ac7c0861b0b5e16a489b8ea287cb0fe40c5830f10cd07de01b83e50e36103c549882b14a61df41f986bf12ee0c3c0fb43e58d7e00dc4bb8b23031a0f6c573830f07e60ecc09984130c6e1b643978b070aa61c9c0af867908163fba1bec3f919d5084e0eb8fcc82c30584109839c836319844564037a35e00da0b2c1d11e3100de0d88037008e0df42a38eb90d9e45140348321115a196432f901d0f6a45540ac86730a8e421c7ce87db1f2e1824561901f073a1b8c0b2437d806e20e20d8c037008e06c48bf80290ce6103c4088a4910d20f940c58d7b210e0fbc30e8ae3061e07dc4b9854f02b2346c456901d03ba197c32c8f9d0c921f6c0c18b3f1eca069c060839d06fa1bda0fbc6f107661be20d8c047006e46bc0148d7b07de103c5248b0307ca062c675830f1501065e2a08690806f011c3ae8037032e40640184197a09601a470484bb20323ae42a3866f0f3635ec843850307de06c40d781b30c3a050c1f28321032e1ec44ac894f12860cec1d090f703ee1cbc32c8a510e4e1d343ed8385030e0f344b682ef0b59065e1f28e090a8e103c09983b308261cc43998f931fc6065c0b480dd00c22d2c26d86ed0a4a3c1443084908ff7457429247e186e61c6439947cb8e9a2a1201bc75d008e46bc01b463787420fc487b86d90e5e154c41e403780521f2c2a7840f1af6102c31b83ef0cde01a458f87e115c60f940c6833b074243dc397873114a21c9c7c98385030e0f341048553202e09c453e819d025e2afc46a8a4501523bc401b8aac8f9701a4014840f1af6102c31b83ef163e1f844b983db0756104c397873314a23f8c3e547e1861a2b8a3e5c3f10a091e2e8aa87b51e211dfe25b801e8ebb011c8d7885f081e00a458f83db1af62b8c1f7840b061e18dc1d0833b21ee1cbc3998a511fc614141c2875d04121b5453e475d805225ca38dc18b031a28c2373c0810e1d0aae1558c168db30f6c7c287948d9f103c27281d686fb081c81e419182aa153c0e18e3706fa0644527463f801e088222fc45f073917a60ab80710309165e268906c88bf14947bf88ee86fb05542a786731f7e221403284ed024a28f2164c4df2219059634a8f4b0d31047e50a88d922ce2c02023c1651526103c02382c91efa0fbc08f42c982ca2a4c023840f142a047e3e58596808f0b2409d8165023e011c2b59019146222bc3ca83210dce1d341be90db0c3a28742a48681203e291c3f091b514810df60b28a31031a2a4c510863f14490b2608f87f1008f059402383e50276103c41582c90ef9011e22f904b02ca0df420787a70efa283c19d804688bf412c0b28b0715ce0df45918c13008f06341d083e5008d0efe69d82ef1a8d0df63bf8aef07ee2b4a182cb0707e22c8a0a5c30f0642233a08fc165029604ec207895d07b6047c825891d05931f2c22f419b8182110c25e90a48297047c0b28a932096052c3738f931e261cc41648a1d03361fea164c78b18922b4a0cdca1d07e628c20a5c1350ad60efc0cd818b1461047e0b2814b023e254c6f1891d07ca46c444483210db225720a5c165232a13bc0a1840f026a2d4c08f856b05921c6c52c90450dbe19447c986a50d46052c1ea9137033634540c48565090e190468942c989de050c2078165232a04d4668852f023e072c18288d907ca0c846888cff15de0fb41bd82c90be10c160b284ef0286465409a8cd1023e072c297814f1dde1d742f486510dbe3e4c549830505e61d245534339897a0ce208fc80f02ca0df436783ef023e20aa367cf7d0d9d20ae35f8a4c901f412c367c1650d9d1fd62b58a591f4e13ca367c77d0f4e1b3c1be47a78d7e2c1a3bfc3f307e22b2a15ec2bd0ed11df635f8b228e6b1afc43846c38d5e185448f455f995a3f8470d452ba13e247a182c56b06090df635f8976860b065c182813512b906e67768a0903710b4e0088153214d0a8e16982a285ab0a4c42e416589de05941be90190a9e19bc2078d7b0d5e14ac06d8e090a06157c206874322aa) (ReplayFast.packedGroup 6 0xbd419582f885eb015c17c832505ea00ac3598717883211b217ac6a705960ccc24986b308320bd2174c2f105d10f6e32086311d910bd66c286311afd0bc632c86a485d31fbc770405785ea0f6c47d805705e21bb202bc3db11f60bd438b86a70dda08c417484092052035402b915690232d9c5bb828710b102d62dd80b487b70bd41ed86ed94ca1ae48438a668c7f18b42e7cde918f20a4472242f585ea1bb4319822488db470c60b42f585ea1a1435388510ea61bb42368631102111b62d98e4d08da18fc7cf85cf02e91d4e5b68b67044e2df238bc717210e1d0238bc2f911f61d4c17d80f50e2e1a9a3a9c23110d91c5e112861b062d08961128dfa85e308c407b82f0847b08f46fd88bb1ce10bee3a987171bf50be617d82f910d91b0e30c86c290d33e5c35246ed9c2a37b41138eaa8c7f11b4811455f8c7e1aba171c2e30abd08ee11d8dbd17aa090c738417b8dda05ec5ea47e590d22ea2072c0e50fc901662e98c6100b601621c1c5d30705223633c821a910b22145d4462fa03a18bc1104885935636021e9c285065d0ade059802a8117022c1e9409b81360adc3a2452b8a561aba0bdc17b1cdd220e356852490e70bbc62148719ee63bb2437c8c9006e223a17dc2fb10db421c5294869982e037464940e581ca31dc06e8cbe81cb03ac0728bf68b5732fc1778e4285bb0a14199423185ba16aa028c68d0d1e0142112c2251b7901467d18050845f23d4118822f17d5089611382251cbd1d4e38b87531b79219e3548bde90c32f7c68585c30d25217e16c8f21093521466948d3b044e35b2420ca770a520dec537483d806a3ec2405c33110160cd23a0c741006e29e435c8a7a90772b6c01b89ba80b3016476f480b9016067a31fc5db0c7e09ea41cc62f0d32152c04748338b723d12418cbcb17da0a645c7482ba2a22ada414ca55194d20466ea8ea6901f233c35c88cc901710641a8468590161a14702480b901608a47488dd690172edc1138be090130424405475d88f624ba23bcfd308ed0bd617a875d1d52089c6f447e597d22e3c0708b988f97015454147b18f623b0c22b8be68f6311442298bea8f5b306470243bf877e324a3d3c34906c234223cdcdad1b420bbc64e475d8eba0bd23bec77d1bd22edc1258dd68efb1df411f824117d50ede38f8273076e259a3becea904862f8217bcec91c8a0bdc660475d846a08ac6eb43db85f60be6174860105e108de47682f9045608dc5db42f99bd22fac1148e1285e30f6c69d42e985e20ba470a82ed1c910bc671f8ebf05e2383a17ace131b42090470242e985f20bd46fb42d985b20ba217dc2fb1c2a37dc17b8ca285f70bec48782f119850bee72482fb19511d4e1148bd487a70f4c62a417b81ca32b20bac17b02ea14923a3c6b913c11d064cd89950d7a266239ac1490231196e32d8f86847b08f411282311bd108f66d0823d1c2517562e685d50d311cce142827c85cb1eb43a042dd85ca32a416e8ca285cb0b8417242eb85d62ea2376c6ed17d2039c5cc473184ca17648cc45978b2e144c340472f8076010c24e42d781a2014c7a4408b81162e3c06f8b9881c70b5c414408b81c603a45fb40518116023c2a78050849309241178e1280a7014c06842eb81de35fa0efc1b303bd0b8e17582e305c2330a11dc23b176e09246f4423b847a08ec5f547178e8e08ec1128bc28df31abc378c5db04411bb607780e3197d0ac630582b08dc716fc1628bde8db322a41888a168d9f2bdc56d820914f10c2e8628a7906162b6a362c86d19751a7605f89da87ef1a741fb89b107e226ba34ec9cd13660ff44e043f787e60fdc4df46918d2226cc190888e8d230c4418788948c6f21ec06088828c0f181c63980bb01822392303c8a9146a02fc50b45cb93422c3a2dbc0bb017a26da2d6c607014a3dcc14145a9912a02f44ed4381814a1592000c0010701154e0008cd88a4731ac282cdd7052238d2155cd83055634a2279cb5703fa00fc0be4125824a44020dfcded18fa0a447244157815a3c440a981571889013602681be890b3e3480341d383a6061222ec47b1589104e330814288233f8c44643f98cf6269a1edcd8505e2351a0fdc1fb00550f4e5ea80dd19590f461f883f715a10f161cc809086fb0f1463c431b885610b400f8bb3019a12e435681be862b001c18a42758d3e09d41e941279df610bc093431588fe4132163c2c7005500de35d803682ff070c0bf414b829622d2139c40f125108360598ab2819f0a9406741318cda2a1a093c56b09e5025601e89dc8097040c7fd4003812a000a023c4d71f8100de0258047006e024208fc5cb0d89024e3338ed68097047c20786ed0ca20e84098853d0d02407c01b811f04e63f3402581c70e362a4c18a81271442418c25d832108261cbc39887331e262944393874d0e2e1cdc76d8d63148208345238371070a0f341e886370aa6156c0978a9b094213f4049862d085e117218aca3106420df2025c273026214f408f9063097600dc80f8681062a0f6c208804a862b049c01b840f1d9e04c429e8681203e09cc08f90630976012c093840f006e3b3c1f880db0296104c3998fe30e5e1d343938a51067618dc2828385079a16b41fc848512d60bbc8da404b92ba2c5c0a783210b6e012a139c11f02623f340938037062a07440e38a93029609ca18ac131023e))) (q (q (ReplayFast.packedGroup 6 0x6c13f82f904fe201c02b86a70c3600ac00d860300ee2a5415f8811013a3d6413f81450c4a1a94246835109660d6c1d485f514a603941838dfb1c360bb473586ad036e06d480d908f0a9a077a1d4c66f1af61a3c508435b81ee0bd21a8c6a70036180c312807708563bcc11884b70bea148428f864710d2397c03788170742204a161c10505e90ae601b86bb0d7e27d213fc0570203124c353405780ae1a9c00d860300f5015e02b86a70036180c1a886a700ae186c23d88b480af1a9c00d860300f6015c03b86a70036180c0f585bf21c2121c080801f0c4a138c48f85cd0d6209fc55e8a5301ca08c418380d516ee06d42b2410180361a9c03b8603095e09f41188a530fa60bc43ed405780360ae4353805702010ae616186a70036180c15c83518c4a0be62e6880685731a9c161807700ae294c00d82b905e712c430d88b4857308c415c882285871a9c00d860300f6006c353860309a618942e6807700ae294c13f823101fa09aa13fc603057209fc79b86a481bf18640b640578d4e006c301805700f7237c47d405781be35ec353801b0c060b0c31285cd00ae186c61a90f30366367202bc6a7023201ec02b42c38d4e07ac00d86030c463f74214886881bf1a9c00d80df11f6186c2438871083e00aa06fc6a70036180c269801f0c4a164430d80de831300dc35f89ba81cb039435c917c81cb23a435d88f6811f2cdc01b89f480ef0624047819f083201dc1a8833080ef023c353819f05e601dc24982f880ef0b0c17980e5011e1a9c0cf801b0d5a106452a86e9031217343b285f51de61a9404b9029036e01dc22390470e064342161c6a7011e0bcc0cf849305860be620c82e99b0219046bf42c38dd2062435382f30036023c192849305860ba2179c0e5011e0c9401586a7033e3acc38b40e58d4e2a5404783250d4e16fc12e86e30056067c75984190dd2062407282f31e9a37ca179c7e5101e360443987ad0d0e448c17940e58036023c19286a70b7e067c20c87d70dc61a94855817d04ba07ac75986ad14aa1ba40c4881f05e21f6c27180d501ca0be4194cc2b0c8216ac70842f9918e2314466888f075a21ea0c4c6a70036023c17c83290656180c0cf827d08320d6c07c81070d0a06241df84e883131a9c17c819f020e1a1407c83ef0c060ca413e8a550dd20cac1788495091a1a9419f8469007a19441d48ef11c0621140a1818908721eb43d3879a887329944908e9913f10ea62e68fbd0d1e011c3b2435b811e067c20c86a700360be4194802b0c0609f423642f986520cac79e40d98c0617347de8625096611c2047c0d90d4e006c30186e90c36237c015808f05f223ec4088f59013a0b465b88194811f1a9c00d860311be295437480d9011e0b4447d8425039e03dc082823105f6299452f892114c20eb44c742d18c2e186c1cb8f2304023f7401a8d9d0231040613282630b9a432206cc6a70036180c30d88df00560d6c168808f0dd20d6c00d86a70c06237c30d8101152a036406a84b111690d6e353861b0056006c30188df06b618c485b435b8d4e006c080808f100e07ac30d86030b9a17d44318625200610e47e24101811e1a9c00d8603083a102430d88df00560bc408082c301be0b4613188fb10223ca2080c7d701be18c447d40df83d62eb48b740d98462037c407408f8d4e006c047810107521074249835b0c0610247fd80d9047a237c16840d98b7e186c46f8201046200d406c84e887531a9c00d808f06b609ac13283a90d4d0406459801b0d4e180c047835b084a040408880d911c213a2459c01b0d4e023c1ad8c0d084913a653386b914c90d6e30185cd0bea18942578ef2811f1a9c00d84e91c06235c1ad808f157a138a047c4930c0612bc779808f01b2022c45988e18462237e30d827c86b7235c2748e030cde12ec353841d084a1a641f784090202044428880d90b5a08c4532892113f20d6c4c748d789d2380c20e842504d6102408881d889d3006c35386030b9a1894255849311ae23ec274887091af1a9c00d86030b9a07ac3e98868919704a419e48c38b463f3c32c903303b10ba62e682e8917f3e5c5f148bb8c360cca45ad051093121ce61c8bf71d6621ca451c0fb100d2286249880690db3b145f484551d81201e40386470c8239c2327c64f1db1201e73786431d8905ee249817a81cf11b401540e197960a445db40df81ce037c070477f851631da216c03710a9056e0ad8d8c885710ac216877e81cf039c5fb40e1995a038473740e798aa039c63b4781801e1e0225ac0090679006e353861b0d4e1da400d40df81da037c65f441f96ce2ddc14e8b48875300d41a0c61b1f890be630d8f3c845f0b140ff40d9845e03646fd42eb8fa63b8202bc61b1869006e00d80570493092473a862d1ce1092631986431d91036611780d880af015c35385bf03d61abc7ce86750c2605b206cc2491785006e35380570b7e0b1400d88a102060be41958201000a001c359840901b211ec25a401b80ae21b400d84190d65006e02b886d0d4e228487485bf03d6107c204880700360bac1d48340896b12d435748a180ae1a9c2df81eb03ee1abc309891e90db1a9c162833290a30b1479e42f585ea23ea318cbbb08490bd60598c0f00550bae48f86ae83bf077c1758d5680af015c47d86a70c36124c01581450c62191c73a405780ae) (ReplayFast.packedGroup 6 0x3c9c37c4077801a005407b86a7057e01dc17a4015801a1a9c00a807780ee1a9c0068097059e006c1298745001a03ec07b82e880ef006c006805500ee1abc86d86f080ef006c353800d0c06176434182f30c4901663d8886c804f3f7431240159e1623ea006c01b002a003412a85ff00f5003600d8015009e00346368c610bb20922006c00d003607b4353802703ee016436186af21b6176c07a4059804e005400d825104b21abc8a885db2331009e00a801b04a2096400680590d4e1cc452a904b01ca294c03b82bf004e186c0158307180e32b470d8687017609c4518407784a208f2006c01b002a013c02c86a7001a31b47bd8c610b2608ea006c0150036096435380590492013c12c862f0d2609440f686030bb21cc47cb86fb001a022200ac01500b2006c353807701be039c61086a700b2005403b801b0706037c073816d021a0b82073c80b0115037e0728a55043501de02c801b03da1a9c03b80e701be07dc35785db0891037e16580df0665039e3538077002a01640b680e702f603920b6c6a7057e005402c82e302f6203a073c6a700ee006c06fc6030bb2189452a8cbb09261d7203bc0590d4e01dc45d801b00ee093c19280df0056006c52a819f0abe1c5a06fc02b0d4e180c0cf827d0e2d01de00a8059003607b4353808b101e01dc0fb82e30d861da203bc6a70036005402c808b01ca295465d86c5000a0d0447d4027836e39c200ac01500b21a9c013807705960cca03bc0df004e01dc40340df8202009a03bc01b03da1a9c2e990870926180c13f4027802a016435388bb003607b435390870c06176430d82f105ca23ec2df816c802b0164353802700ee3084353801b004e01dc00a88a080ef009c02c801b0d4e02d403b86930cb2039c21580df07b608c476240df83da176455440778d4e02d402c801b03da174c12b841d084a124c215840901be180c46140278d4e01dc02c801b002a089440383310c3207b421586151f9e1a6401385110bb220aa112c6a70036016403b80e7002b16cc63080150c260b0a03bc05900361a9c1588077064a093c01580e7056608942e740e781ce123c54f40e79fa607b42718613090e12e42ec80271af6101c07340778d4e006c02c82b1100e09b47e981ed0c26186c243848f1f8a2a7c00684e3217e01da158c25704a608f647d861b0ed108ee0f680b5004e3f3c41c410d81160e5c11d40df83ee006c35385b30ba601640f6861311850166353801b01be0ac402c82cb065e20a40868107058a042415f8397110a08f437642c58ba616cc63085f91ed6016c24a84708563037c00d807b0d4e037c02c83970036180c2ec862518da087400a82b104760b14170c8290e810b1630185d903da009a158c6030bb207b475a82b11f79016602c80df00f6006a161c1ed0ba617e42a588be80f7223435740598036037c16188290d4e006c19782c50bb2087400a8603194e19e42ff81ed0c323b6435884eb1ebe016403d877d0e810b0e00d80df0d4e180c2ec862518da45aa158c4d704ff10ac434423d85ee08c61ed862d1d8d037e06f82310036095c084810d05d108c606f83270056006c12b824f0d4e08c475981bf8c7e06fa11bcca905223272118c0df064e00ac00d8257049e1a9c30185d90c4a0b942e784d3044b190455540e181c22e3a0efcbb7173e0d545ee41b799820b8472240f594a60884171800f02e1037e353801b01be1abc2ed81ed03ee1122073c0151975037e3538603003617640f680e705ca037c27585ac81cf039c35386030036176431280f511f63bcc35282c31fd503d61288a9522d5039e35386030036176431280e709a610aa073c6a70c06006c2ec81ed10d10366003918c80f73f3c7cb864e80ef0bc47cb8a88804f3e5c349401b804e01dc353807b072e006c83a8741047a08dc1658107066d006e353802700f601dc13f88a101b21a9c03b802700f609fc6bd866f072e006c30185cd1f7a152c31280f5012e06dc80d88630ea6039a07ac2bf072e03d4118831d044903663538077004e01ec13f839701b208f445180f5857e08c453286bf14c503663538077004e01ec13f801b0926077c07a849501b109fe165832e83bf006c35380270b9a16cc03d839700ee180c249842b05e2168c0f780e705860bea03dc07b004e01dc353861b065d06d621687cc81cf1fcc35f87f680f7009c00d86a70c06186c0b3807a80af13ac438402780ee1a9c02b80e70596009c07c8332804f1a9c03b805701ce0b2c01381070665009e353807700ae039c16583330d4e006c02b80e70562042424a802700ae039c35386170212006c03b81b5085609742e687651de617d417887db03e234a46b683491ac106d61658145821a0cca073c05700ee1a9c45d8057028a040c07f80e705d1051602b80770d4e22ec02b86a7064e00ac0a286e3021e3acc236414580ae0c9c00d882300ee051452981b501ce0ca20a2c0570d4e3acc35381b50d4a1984328861705e219bc21580e700ee3bdc23b850d0fb60ca40a2818915b62b648a69176836b1a9c02b8eb301ce015c08981150d4e123c013414583122502013cc931b02351c69d8ba91afa0bbc01340e78d4e015c03b88bb00ae1a9c0a2881504ba0c9c07f80e6828b015c353801b0b9a1d9403b88bb0b9a180c23d8ef309a61a942fa842b0cc221a4005904c80af)) (q (ReplayFast.packedGroup 6 0x1bdc02e869b0306129409785511359037e078805f006e006c2a486810af212ec80c8e970fe2407c06f85990cde152445681591af6181c36c8a1707de187c8da87550db61c44079830100ba081c36840f180be00dc059801b20323a5c80f8b11165628ec05e804915b902fe0ac839c80bf02cc00d85490d023a5c3f8901f017e017c4f0889513b2276c337811c80bf02fc059801b0a921a0474b87f1203e017c44b8899113e224c337818f02dd017e05f80b300361524340801f0af212ec80c8e97203e017c4f789d113c619bc0c783f5064235ec28183ed0b6e26dc206861b0e92439480e80a90bbe3e7436b805d02d9017e05f80b300361524340801f0af212ec80c8e97203e02f419081690cde1ad402f86d300ba03c40548d7b0a060fb430d87491de23e74206816da2aa1c3c45f83cf0e1905a605e901f13d2275c02489bc817f02cc00d85490d02007c2bc84bb20323a5c3f8901f01ce037c4c589810f72261419084430cde35ec843850307da1d241f7861d12fa10343a180bf203a129c7ce8755117e1c4423e8301158644aa059c01b0a921a0474b87f1203e05a401b816d031602cc04b88e501ea43740bd40b382d205b40c580370cfa006c2a4868120323a5c80f83d501662c2c86e839915e602440ac867921b6139c78385d70c4a0b4c22584911e0902ce80f8e970a9215e425d8037031602f40db89b9016619e45748049158d06de05e818b006e2c24392839915e22c9c0ac86791f061104783417b91a619e40b7c19b10dd05b60b480370cfa006c2a486810af212ec80c8e970fe2407c1ea88a901be28d429b85e1088644dc1f68a27050a06341cc80d50db2285c3038cb10c3e3b4c16084a7193e1d440f2845882d3006c2a4857909761a0480c8e970fe2407c35d8895130227644ed85a90166270433c811d937203e60c789cc8167110c29b857102a219a42ab906480bf1ad436980f88037006c27285470a2a3ffc0ea84df20c60fb430d80b3093e126c3a4847d0b8219942c891312349012619c907d2111006e00d85470afa22dc00d85470afa407c1ea81d70092017c481895f12aa06348d783ed12c61fe43a4405f8a8e412c340901f07aa46bc1f687490ca2017c44a809701ea01a429c837a80bf04740b4816d031a3734596805f15b105b6585805f159905a65788b27029e0e94822411d93b627644d9805f8622187c36640498036151c2be81d720961a0480f83d5006e01244838877120a240447f832107e2083c47e90f7017e0f92024c0370036151c2be81d720960f5402480f511220eac1f891af07da1a44034874921ee0cec09b86510fc1012601b801b0cde151c2be81d720961a0480f83d50d621abc0d9861d235e0fb434881430e921c0c024805f0d9a27440df89c480bf00dc4d881bf135d01264f189cf138626d44f2833b017e04dc644401b8036012426888b70afd012600d901f00be04740b4897112d62224747891d031622dc0cf80490d5a26e20b4c11d003605a4747887914aa21fc31b872510f905a600d816f00be05a400d411d80be006c1ea8e8f02da0474457816f007a3e3c061411d803605bc02f801b007a04d41f588b7028600ac08e857e82db006c0b6816f916e3f320b6c53b00363a3c02f83d5007a15ac09a816907d629540cf802b07de030c1dd8655114e1c4c4524169807a0f541f586ef005504760558bf9092636542a9405f8036017c4868877120e3a3c47c80bd14aa240439288fe80bf006c80f805f13d2227c4f7853900c212fc2218e8f1316053405e83e720ca04bc39b845b085e13f409b803c80bf006c1f588b700560eec2be8fcd0a2a00f40a181370d5e280c4118ac10d42267200dc01b09a21a042bf880d0a26145432281b30d61006e80f805f006e006c1e181d7097615f428a811d1102257c4b089170886062c7c1411d80be00dc00d81d71f9a00542be8527203e0f54821804907de187406188a9146a28cc03086070e0d006e02f8037203e006c4b3895f0bc2412c89b894b00f625541f6833b0e921c0c744401b80be00dc80f801b012e23ac29c904b11a6053c43780f507fa1fa200dc05f006e006c598904b15ba3b3c30f8037203e2cac2218061099604cc0b486dd0dbe1d347c984a112762c4200dc05f006e412c00d811d15e643643348ad70dba2c2c1fe877a823b132c01b83450e961b2c36d90d9063e2b1a00dd04b00be00dc80f8af1075e053c56a8b0907fa04cc49c8aaf0035017e80f811d13b62764481889513c2017c25f834500c21d2c365904b02de270208ec1b702da407c0bd83c30976075c35d89e913de262c03083210b4e04720b6c1b702f60f540b686bb13ae0c8482589cb037f0eac0a783f10d8d05b680f816c836f1aec486417b8d76227a0b6c6bb13d1017e4ec8903112a27844ed805f130104367308eb10c723aba001ccab1c32000c6fc40fb8bc2270a07cc4c51f3103d646d80371125039e45480371115037e51980371305025e4718037112d01ee8b18ece80ef062c513401b8cd2053c76a401581220252006c015003601ec00686a7102a186c015833301f203fc236401b801a006c03b8a55002a0c94015801b00f6003435388151ece015479382210bba06fc8ab87ca80f7006c00a86a7049e214200ac01b002a003403bc9f700f5005600d800d00aa005403b90292096) (ReplayFast.packedGroup 6 0xb168e1837f08d90ac64dd899913aa467c4e4427d87460ee44e5426f8bd609aa12ace5f0d0e39c2129d01f0bf9093649a8e54840f054c3f642038a861c1487a8fb1042107de267845c83d3446c8b241e5867e1c0c7b641a58bd645ca03ac07503490766601817c839312d43a741bb94fe00044cd41b794fe011c4cd419d8982133444c416d892e0afc24c40d39eca3c7c0dd8182815334941a58d26808f1ae40cf83ef14aa0674023803d0152034c26685290e1618ac3b581511e2605b2054c19d007a00040db80a88377004449b4191832200320cec03d008e06ec3288da9033906ee09d84cd0791067601e813b008e036c000857303b2050c0ce83eb210a080a0cecb4d01b6000401580ab17f202646ca8f590aa505b65588aca81cf3d944564047807a14a4000857314aa05b4023819f07de02a4069911702a219540dd40d3833e0fbc52a8aef0276054439d83e90ef102a635c8a30808f05b401e8047031635ec1f7866f14aa14a40548da90ca21e340dd83e902a200ac8cd88d08153062c2948001027610cc4a480e7127e054482f881f09fe1cec0dd86f51246191c320835f06d21c240544047a10e05b452a803d000215cc4538a1f008e36a42a787991c06034c8cd819187d200aa023c001122a053c1d284fb0fea1304263842f145628a42a5804682db064452a803d0ae61ae40ce81b7033e0fbc09d83df001a1cec50183eb02a200ac46c8acb04e20c240b641b78d72295400085731ac604ec1ef800d143a280c1f5802b05ce09c41848cf11ec6385a0cec191007a14a42e48da8832300f40a1819114aa1ae40e4819f033a0fbc0db41c9800224741d68a248323050c01e8d7b07de06440ce81b794ae1bcc7c987290f7506762b981b707de0f5450183eb116e030c015915302760c2466641918ae606440ce81b7801a0f843bc419d8002280c1f588b7005604ec1d68ccd061224420c8ca55000215cc489813b07be15b40068647140622dc66640d39f3a073c324887502fa00340c2882322e2280c350815300564404149402986c63322000c00100521ba401b81f681530824126400180521ba401b8001235e2c32000c0290dd200dc33780a90002153c2b48529210e1874566813b062213342ba83c905fe1dc2054c00100521ba401b86e111b500a601486e9006e079401481ef03da07c4374800102aa00dc2a79181067646bc3379087109e163c40b813b16a233b4679852504120bbc3f98c890daa12cc0694029806e1ba42b98029209646bc158833b07be06dc27384ef03220a1400081550ad2186c3a486510e0602a42268f81086e04bc3ca86eb0e320dcc1ba83a3074e00bc56e8e9f099a18d41fe86291d363a747498ea10d5a118a054c1b70ae61ba401491af0ad200dc8c480a9099215d42998b2a815300dc37481b70ae6462482581910e921c0c014865d0c3646bc158833b07be036c00085431dce139c0c681550ad21dac3b687271f261e540ce827d0152294c1fe83cd04de14ac45e84e309363a5423e86ad0ff506de2b986e9005246bc000854302aa03940e18fb306363c42014c5730dd20644014852906ba0dea0c8c3ed0ece003207ac15503863ecc12987b503210336002801104a9000600086e92096033407a86e9006e081a07ac0010dd2412c07a80cd8596133406640f5800200dc37485691102255402e91af0f2a258c7c984cd1b5d033601b80f5075a234a000c001209603341658573058a00dc26081b7075a44c457940cd8002412c0668037000246bc10340cd806e25541ef8573058a15a44cf8963028614a44a589550676186c3a486510e06433468683a30c7a24941938cfc80030724204904b0eb607a435990ef0cee03342108a090c4a180c00091a900550b2e29a8037202215b43b7841115d10b1601b844f07da0b0e1f4800c856715bc28c900285631ae457c409981320b4213fc223076d033e15280ce84fb00dc3ef405f806e017a03dd19500f50966336865a84af006c352425588d60502129c1590f1506468aa819084a313b41694173806605ca067c837019d093e3389030849321241a1423d989e2e8a11dd0b702e20b7a118cd950b8a08967908769044901260608048844b09f413d8d95014612742c38007168e10fa107c15900dd081e35c896683ef1ae458841b7836e131c58441e58d72216a0dbc4c11ff22c2a0b6c1cf1a8205b40508d950f6e1ce2026c155009a415a0bdcaf7006e27220b7c2850fd605c42ac416d850a35043b4881882d328e401b8988823b14a429840f382a61742078c417082a2f4a073c90112ae24fc48a897b1291037e2c290b2817b09c468740b3800a00d465d826a80cf0fd47c840638316121202fc3b3074223fa02ec12f206e267a00fc53b02660eec033401ba03e006c3f88e9720321524340805f006e007c04b80f511ca039c43786070091007e02f80370166006c2a4868120323a5c05e8b310b32017c01b801b1d2e152434080bd161606340598b310cde212c80f8b25203228d400f857909761fc41ea901d115a05642ef85b51af6181c56b83ef15620c4436b82fd21ca017403182710152060c53a844f1eca17ac0988ed902d902f602f80f10cde037c0c589b901e219bc00d85490af212ec06f86b50da6017c01b90191d2e407c1ea8b090b3202f401b854902b22b54558861f216a)))) (q (q (ReplayFast.packedGroup 6 0xab46ef8da504662ef20c8c2a903222f941138bc6832308fc1148e0c82af1f4c0c881d30466377c11e829702ae36aa0e9c7d31b4a0ab414b80f302ae36620c8c7d3177a0ab414b80f31762055e0f78f4282831a5c3de411381e60aa45cb823f18dd03ce5c48c1f0466309a066c0cd003a04c474b8a55154a00ac00683dd044641d410d81d5117103360988223039e2a9401580cd00763cf439c91bc819b2a941118131040216fc35440b58fa63112041c2431a4d01e62f285e31679007600e81070262073c552802b00f2219c0a040798fa603cc00e86e30446020c05a85fd022644240988079020e2a94015904d1086002c77081f505c200340c880cd04fa3772079c01d0dc6073c0988107154a00ac79082c4816b1f4c00e8131010601e40898157016a153c0838e030c921654364904d062a15840798a5a82af2a944308113020e217a09fc7d3020e02c40e9413194060072066c3e90446265c2f289e8803b073c2128a55039e088c552813f02ae1a8401581f516c60af430b80cd003a164410f82390bee153c0f28130803b1f4c0058aa50056007419f8c451eb2048c3d74157954a055c790823082af29543e98223154a04fc0e780cd001600ac1498c4502a629742768157016207d417b83130472370c2fe8ce50c52153c7e5824f11623714091876284e70e8c1dc8af8847b0aa41568c26842f453459484bd165d01ae0ee80298052085c1b0806a842f35e41b68d268153085c2c580a8842f333c6688349199100a60148cda83db1c7c1398a7a838f457c8c488e882df05bc5b28b8306ae2de20b7c16f16be2da20b7c34906c62dea05bc9fd016e074200ec79d003a01bc1b283631722071c0b78cde83bf38a46d5835519e902de1b28359016d07465d5859c838f2e447b48cf519f600241b18fc519b906d67c39033028505be1458bfa82830b3c155413b954a1ffa067c13b02820d2c0678cf082832e9461f413b904a0a3414c834b18a104ce3e3813b069604ca09dce5b18ce0a2c7184133904a33e2078cc251cb60a7463340b78e3a3952037c34d1521007611e8c5f1b8d004e01991488017006405b8013001604cc3ee400b816e00643e280b70032002c413815100de216c41a8fb900260f7c00e873b0276213a00ec019016e01bc8d7885a8017006405b806f10b6004c2b981eb003a002c0f891550f5614d43e2814100ba00042b487dd03b643446678cc907aa0d243e7406f816e0064037816f0fba0bcc078416f816e0064099801280df006405b801300de04ce00087c480df006405b87dd00de209c86e8834816f1afc009c019036a002c00e80b70282006c0f581f1002600dc4d287a0816f004c01b801b00de1efc00983a1006e07ac00e800b03e21aec3e886c9028e2002009c01910aa006c05b87c50266004c3ee883502de01bc413416f87be062c1ff905f21ba1bcc42d8f930d92237442741338032006c0f5801d001607c40a090d10026075a05bc01910aa04cc00c8855003602dc0b78834816f074405b416f80321f141ef81ef003a002c0f887ab02820f2c078c0190f561f14078801f10b504ce3ee80138032007400580b7038e05043e2801b03d6002c0f880130396071c3cb87ab0266407c423808900c2077c5cd834f173903c600c87c5003a002c0a087ab086640dc427406787660f5c03340b79f9a006c0f5801d001607c40a38a970b3e163475c8664803303c405b88b7154a00ac00d801d003207b441f821708460bd4416840500da06540b742f5816e2a94015801b107e085c0f781eb03e20cec548911f10ca1a841d284950f5e1ecc108858e842f1f4c00d8aa50056167c2cd81ef003a002c00c858d03e2105410b882d0676432c40e40f1816e22dc552802b003a006452a80f10f7e0004023819509ce280c0b7c1ef03d600640b78f5917a503c605b88b7154a00ac0f781eb03e2280c21180f106762a4488f86a1092a1ebc2c78211228103c61f788b707aa2a9401581ef03d600643e08001008e1f640a8873b01e205bc097850083ab0e8c2f340b7954a00ac0f781eb001600640f8819f05ea0f740068e9722822a5c18081d5083202da17ac19f03d607c417a84190ffa0c04552802b001a0bf417f87ee85fb07bc0f581f105fa30b2180c59f0b1a3ae47e6866485fb07bc0f582fc85ff0bd420c81f1065606aa17ec347069e36ac14a8c2685eb2a9401581ef03d642dc17a81910f810bd6552800b00320bd205bc0b7216d07f679e81fd0076038a17bc1ed05ee0862066c01300e203340be42fb8102469c17bc1cf154a0cac61b8081019a0bdc39e82210b0a1b9217cc2a71b6503363e9800f01990bde135917104c50bd68d980b685e70fbc7be840085db124c2bc420f829e42f209cd1af008d0236335877480df19e410740458cf20564037808d05c2295427385430fce19e482586af02723c14310804504a2160a022c6790d5e0234273854305c2295409c834302b2117c33c808d0a860b8452a904b05da230402281dc85db006c35388431dce2aa435741398a863b9c09c85a285d32c4401b89d685cb0fa41ee83e313990b8e4fd803712f10b8633d81590a86139c29285d70d5d0b7e319863d1d990b4e0b78c01057a1faa168c21520150b3e16782a9054e3072167cc0b055a34ca165caa5082a206407840298052334206bc5b901ad) (q (ReplayFast.packedGroup 6 0x58455a80728337006c6fa81da832f1de400d81db203a063e3bc8598830b0e3c8c5417f832e050a0b5c01b03ba02a2081c01b038e019c081816882b725e40338994822f41747f3820e821b1bf4381810d19ce37c41b28dda821b043468e83631a2504361b0836d1d6d040e26684c7115503f603389de81e7006c4ff806714f1035e06b8b2f098a23a206bc4cd09822392065c217006e093a064c5b50c96002c2e680c584920082049cc8b19360d5465a40678d7e019a039c5d102623c0c2254067818a01cc20790870192006c049817b0ce6063c0d0803700160c3c033890b02b2153c456901d0362100c2ea865f0cb2031c0ee8185049219244f6839d0306066c60189e70df60872062c6bb0189032600d883a818b00dc00d89f480e7006c35f8072812700dc00d80c5012627d486e89d4812703140a88379034200dc20786bd13ae295c37a8fe9012643f2062cd7b06f2068441040b5a10e188431180c7205d029e2d2849c812b1f540ff869280fb02f43584079961e01ce01b89d48057070c7e140038056000c2b9805f8046010e172800c805700ac14083c0805700ac0fc800303d60c8c02180f30386000482583f700be398431e8eb08087010c27a802b03f607e40f586ad081620bc19f8073019203140d9801d057a13b40968605035613dc0a186d50cc901ce015882f0ca20f0444d804309ea102c19f8323056e000c0f580a7022e070c0d78079093e04640398085079e04b203cc00109761afc4819177012a122c3a3405f80be240c1d289c08057000c000802b0816329c417883d0e0a0834419822d0d7e2652015c04306460adc382849d0ac2158c3b186770d61000e065801b008613d4825817b000646bc6bd8023067e0ad419182b7050220bc328802b014e045c0e181af04b204b403c81eb020501e608c84dd1e5612742b087630b9a1764116826f124e29f44cc873f14f100ae065800300460a0402184f520960cfc6bd801b03d603240628f2703661b8412c812d003a00d40fc807d056220cc116803714f1000e02184f5019607ac00181c302aa3ecc01182b7050220bc01585c30cca045c30284e70a86220c0bf40038196412c021807b000601e405a86250b9a008c191828104cd01e60118323056e0a0439a82668007032c825807b003605ec02184f51076036c0d084dd01ae03f40118323056e0a0444d882f02d6029c2e1866500f2139c08b8111047a04340d787630b8e1764001826b0615045e0f5815b022e040e039883c81fb3c9c08180fd04d608b418581c9049908f61e883fd161d032e8d883c1001a08f48a789de808711ec26980cb0566064c0214259828600fc8bc848a849f093c4f684bd13cd093e26384c113c502b619182c8814f02b40c980a6816b0314064860900871cb40f5801d016a010c24c40e781ce3d8a11dc4e70cc215047d78259049e05720fac28503e90516142814483fb0a140fe41bd850a08ea015c1bd00550b26164802a815f02bc0154225850a089204cc28501310c061428bfc85ff0a1483b42fd850a447217dc28518690bde1428f32841b083401542f5955a00aa173c2850f450b3e1428d94859b0a1418b4171850a05c2165c285100907fe14281fe81430a1405042c1850a41e215ed13f00550aee3d4802a855f0a147e242ad850a414a155c2850ed10aa6142882285330a148554297850a416a149c2851e410a361428f1c850f0a1478d41f983f200aa140c2c1005509f6166802a84f70aec0154279855e00aa11ec2851db908ce13c802a84030a141004231850a0cb2114c28504f5089e42c822705120a1c5b3422796ee0a3c5b0421984320a841448b8a843f316414a8e2284332e3414a8bc882cf02c4552816683ab3554691850f069211ba058ca03116e2a94015821903aa006421182d3059602c4350848d005221345a741d5916e280c10c86e903a90866552802b1e7a0a0439c87c283ab22dc552802b08460b4c1658b7101321a8424681d50052212434441f58ed21a8a0f2c0291e3e02a20eac6a1092a21143d78fdb2201074e3058020815f1f4c057404d8fa601320e7c7d3117d06de3e9852a83571f4c756419f8fa63f3a0c8c7d3151505fe3e9817e830b1f4c3ed415d8fa64252039c7d300e5055e3e991b882831f4c7db41318fa6373a089c7d3154103ce3e9815c819b1f4c45e40c78fa63e5a05ec7d3123d011e3e98ee480431f4c2d1401d8fa6008200cca5500320cac17d4019803a3a5c023801914aa29aa00ccaa50056007474b804714ca0c244cc8019007a0de453883e104e20cec00680c7140606dc173854f03ca385a023c019008e007452a89911d2e073c55284f3017a264c35c833b036e153c0f28aa50056280c6d4898f05ce1a8488f40bd954a073c2798a5503562aec284836680331f4c74b801d039e006418280cd154a00ac52a91af01e627fc5388a6514d602f453f40f394aa46bc07986b914d903ce8d780f313f2299c86e8a6081e7067c1f791af01e61ae453940f3954a00ac1f4833b04e20f343958f9514ae1ae450040cd8fa6073c00c8305003a2a94015897914aa26448d78993131e02f44cd401d954a00ac0fa87d3154a00ac00e80cd039e153c2f4817d20aa088c10c818502a641840a081310d0a044c1788b9100161da46228c2d01e60d1c14a8daa822706440ab80390226) (ReplayFast.packedGroup 6 0x45e40268245035a071c1fb8691195d01960328085140a1cf20d5c0c5064606ac139c56302462ae20d5c0c503563e7413c85b50646002c7718013036e16d400582710c4212ac435856484e31d8c27a84e70cc9004e12782610016004c80990030ec606da130c5210a3e146422287610d5d06ae191885d0b6a02945a391590ac9015e35781ab014a015a062c82f04e21c0c7ce80c50b6a1de42fb8ee3041609840b5826702aa3c02138c6790b6a03143bc86af20963e742fb80c9041605aa062c5b5001609c4325833f1f3a031486d42718ee60c8c137c63d0d6d099e00d81e1015109664b28067123506060c08159119508b62ac8c0105fd01ae00d806a815f027405741759e0206042328174815f08b442e40758016048c0d7917900ea02ba12ac7af13460a0a127c54d0a7e050a125c84d05a9091601b801b0366063c000807914162b6a078c0f10ee508f600d81db005108d64f98037166904fe5b7800b058e0bfc084813e8413270410489b281b3029443840d781b200dc06b40f181e21adc1228c25054a0d2c77c40f1853a0a7c637834901e108b60518f0c843b000401b8a3b15f202cc31341ef94f200dc4cc41638a9e06920b0c03700b901a60b18161112a04e4475901900d1058e0b0853d02c61f24089416382c6412c469416382c605841bc81130036225446d8a8d04ad01a608980691f7622a40b0811304ae19443c387571e2612b4469904b1192236c69588a883d7093c11e41d185c219920e4c1d10a4506f60de83b1076a0e8453641bd84e629ec1d38a68833b0774099c13314f1059e11a824b175d02ce0598a2114760ffc57c410180360404025857f02120b72059ca211621012e74787790272006c02585150cea19dc8d9820d05da407c34085f5055607bc0f582ea80973a3c3bc813900361a9c35886af0556407c8d99137016610642bf84d10926012c0b3822d033a306a0b3c1670ef21e940cec6870339059e3bc81c919260a5464740b38272006c353901f226e46cc35787790556295474b8e8f043a06f40b380b305f509365fa8bf705122fca0dec1bd0133089c04c8f58843b1de40078781197609ac0b38227013a23ea10bc2610d3104e609c820c8293052434c41cf8fc6190c16f41398016151c33786990cfe421c7ce8603039d044e10b8791043a22240898887027221da10ec21d10fe21ec13886e910f22954687887c843b1de410bc881006e21da0fcc11505b907be0f780d503f2083c0e4837d0d0e14120fcc0d503a21a1c0e48217052a09520e8c1f9052a087205bc0b713fa0744126828b1cba0d2c734424d816e09346384255854e325a127cc3105160a84720424d816e16741a58c68847b30c41448c4683fb312c0fe8c7883eb1a840fa42379c861dfc737422d83922fba0fcc1f918d5087e22b8453190506766b68d45052a305206cc21f033a13144f640a785260364053421f833a2272107c237042d07be2e781ef052a083a10ecdab18820a9c71a421797e62fc41478bf6841f0a3c617420d80361a9a103c8450af107ee10381fb05420a5410f86871c31081e12a837d05160e2c72241fb83f6314c1448c4083f707ec34381fd851231620fdc687189507e6620828f184d07c61498f73045107be17c8c4a81b303640b841ed83fa23ea0f1c9f5206e27c20d5c1ef0355074e0f8864b004104ae276812a839316bc47888af0182233a0e3c69d136506c6595803713d104ce0008994819f1a8406785a505ee0a64146813305261272067c1c70c2206c417b82990b860a3406741c78c220b04149872e836727840008b3683631a84160800704520bdc3e341538036076c0a941ab8b9a074a0cbc3b5074e063e57b80011381058647480011129040e13f81ec81e70cac05840bf806e0f541bd80770f1901b6036818e80e3056c0798037108101b62a7807302b2040c32c866102c21de400d81dd203a0564339854f00da02fc0c1406d82b20c8c3bc80e700e20294630839f00da21c41814161a03a19cc7df80bf9ea2300c63080be820744bc41e818281cf043c082885c80e701cc0738161020640740b9c7ed0a1240fa0b0c1970ef201740738073064619840a1813199ae18d466c410381ce01cc191877902060a042e1813103ce078c0058661156a06442864131882604c20a9c197133e335c66c8639199904c63308197133e335c3218ccc820701cc081866102c1040e03980a901ce002c00d87790a9e01d40a982bb02060dac271813108f6213405781230ac9054e547808702a62ee423a413180e602a400d83cf05e9039e03980e704c204c40e3817c826317cc073820b003617ac4798073058e0c8c0988161015213e48ad413182e6002c32581310bf606ca073c07306461de40d880e71eca06aa073c0e70d1e3f2c7cd8206836301cc3bc81b1038e05f4845814902d5071e0b985eb0d1e17bc0058661039e2ad40d941b18be606c40a183cf08d106ce782908683631de40398323035740dc0cb899f0337336431e8ccc832f006c01b80670d7e26220b9c68d00e6139c2b08ac302e6050c5ad8b5906962d320b9c5190a3a3f2c0b98ee882c3050c05440738646006c3bc81db03ba153c105818f0dce01cc273884d20262dbc01f885d1dda436a039c779003607740ed854f031e1b9c0cb8673033617cc0ac86730a9e002c07386590cc2))) (q (q (ReplayFast.packedGroup 6 0x88c008803309ee2d5427c813d22f20484226802f00f619e41308e58802300a43bc8323003a004c00d81e1057201bc273826703ca17ec3818011001204a433c90db01123e8429f876080df050c4cf813080d7007401487790206004c191801b03c235d431a8d7680cf070403384351769019e12185a0807335d40418ba68057003c0ef809305de1c0200ec03900521de4843866f003200ac033870301920074825820b00d5019e014877900320c8c35b82670152082c08a801d0c76043201cc01900520c8c3bc800f10ba421c330802b00720adc133403986461de438180c92096054a014c067001e008c45b8aa3004622dc014807300721a8c24a809d04b6048c037407380ce008c45b82d280df019c00786a300de05bc7ac40679406008a028c01b166e00644b2404780561a8a00bc98b00ce2782007c017003201fc44d827900360144007804704ca08e40dd807f0ef2011c44d800f04f2014400b807302aa06e413281c3003608e40ce86bd03dd011e00780a30b0a021c028807f113609e402382390141011e007805100fe226c13c8264801f028c2c280870b1201440398a0900160e54776800f000e41645b78221177e011c33c80810735028e051807f105d028e03f80731dda005c00c889b064609e404280ae8143005c00c807f0ef20f54171815b00ce062c53d839914ed020600b807f113609e43bc826d04ca02041c7816a810f01cc305807f0646002c01086a280e7005c00c807f1136004c03f832304f2073a028c07f002e006444d8012802f01fc00b904b1136021c03990870cbe03642888050810f01fc05280172096226c19182790ef201ec00981cf10e22dd45c0863916fd005e00b89a32356021a00bc0a1003601fc3bc81db113608f40f285fb002e021a050c01b00fe1de40ed889b0151025625d84c120722cc2043c3811dda43a203fc1f500fe0a4c15480a10046021c3998229059e028c20d909d09362114888809501e6091a04ac587086e119c7bc81370d31021e14b813b0f5e0a4c0bc822880ff2f1401140738032421c3058283002e0cf412a4071841a0aac0388e09003601cc24982a305ee1aaa039ce0900e2012c0a2407180e2012c75c81f91c1101c600d82f10016151c0f680e3034a0baa036c29302d9015e29e801b087a0b9c17e82dd11f500fe3a389de80632efc357402b8032104a00ec0190036007420d8788803b00ac00e80190eee02a2015d04b003a19cc00c802b036a02c411e402b803219443258d7b082a0e4401880710cb2197c424802305020e1c261868f0ba2074c1248302803b02541404019803a02c401f802b003a36a400c81550a9e1c0c339901d0c963d44424817501a500ae00c8da901ea070c0b9401980560064370803e80570074058801d066a007400d854f00562a746d4912f0d4200fc7e1865f0016421c6bd80b51de23e7402881af04961d8a028c66f00ae3bc201fcda9004601b2015cda9003a20f40158779064601b401f8335028d00fe0aa8da9003a153c019901300a23bc2015cda9003a20f40158231059a1dcc0bb87730d4208b2015c0b1003b153c015801d115a40cc3498faf0cda060c12f833f0f5d0076015803f01e204fc0118073064601fc043909102c6153c00580c70cbe19640a0812d003a064c24182330c1e051c0c88148828f09bc3b941418a9e0cfc7a78ac30ce61204128413f807e00ac09f40f1807e00ac078813f9ede0554011807281e3153c3378216807f00ac01f841b1426079a01fc0190ef200ac2a780cf0d4222dc0c0817d1e5a03c403f8204805736a4015854f0cc21a8409f8273005619842a7813f0d42058c00580c708fa12740208b868057058c005802b0a36051c0ae868d0cc2031c136803f02810576015866d02c6002c0ae4147805619b40b1800b00fe057428d800b0cc2031c0a0c141028d00ae46a854f0d2a0f3c0b1800b08d2031c0159101109a05060918ba08057153c34a86a111aa0f3c00d802b0102456a015c8d50a9e1a541e784690d42006c0a088b7004601b4015915a8283300c2a790551f8601cc067873c826f146c0058f89033d01f6309807c804319743318020826709346528295195904960fe8c231865045e08b812505420a546a04125a24e355a08bd0d3182100d601a82ae805f349c0178d7081fb006c07e816881f3019c52440e580360962035c07302fe01aa06bc1c10482059a062c01b0b95027609282111ead011e65d840b02be011a01ec03d13ae012c35c89d4807b027409c89d514aa26fc364803d018a0064374889312fe133439189b0818b0274364803d0272275452a82f1067e26fc4808143026e0e946888d0706a64004374897e813b04e44ea8a55137e1f04058823b007a1ba433785290ace25fc4d8881f139e131c39188930032045c480408589ce4562009c32300261a8a03bc1330d9e0004104407580360f541e2804c80cb01940c6807680cb03e44c0404d8d72277a009c0c50356213413d82c71eca16d419187791f3a027402691ab0aca3b8c7bb824f00ca021413183950026042c26b864d1dfe19e403d81d50c7a35da032c01b03ba11ec24480d706d5013606281ab109a02740058039028216d48258f9d04f60b1c191877900360ae47718f77049e019407281b7009a07dc3108a992035013601c82c71eca1de4005827100ea) (ReplayFast.packedGroup 6 0x4c519805913b204e40d8904b04ae007480c8af10ca2257c1d7814f208a005c59340138026018a059c01d002f005c1914063801a018c59380590342036c1094063801a02cc05d89d90ad6004c4af852f200e04d40cc86f500c63f8c1af902a802701642a4800d13b2068406d8059001a007401182ed002502ce0068ad480df0134019845300dd02c61eb800e815f0034065405f801a076c05540278d5e037c2d2802680b3008c006805e80970afc005400d80960032001c00300b102ae00181168153000c41840a58006083a051c003024902860018236813b000c0f54099800607ea04ac00301c1024e00182fa8123000c871408b8006022a046c00301c5022600191c2810f000c16d408380062aaa040c00311f501fe0018b4880f7000c63f407780061a9203ac00318e901ce0018e4080df000c736406b800630a2033c0031bc901960018c0480bb000c631405b80062dda02bc0031d0501460018ec4809f000c754404d800639ba023c00318ed01160018b8e8087000c6f3403f80062fa201ec003175100e60018c548067000c5ea403180063272017c0031c6900ae0018bca8053000c635400d80060032008c6130e66002e001800b00960036011800d05860f7401e400b8006008c01488fb0546124c015800b00be000c038910900f6301a005c003001600a415188fb0926008c1e180108057002c014802b000623ec0118099054500ae00180290546185c47d8493004600ac03882571ffe418c27282e501ee1994289802e8057017c011400b8006008c0148227054623ec7ac82e50c26002c30b80bd092600ac2bf800e805706bc3584029800600a402180228053000c014802300e2040416e87f100f60722014c0030052008c01584e5008500ae0018023005200ac40482d88057000c28980230052002c01582eb05ca00cc0188101001900ce07f802f800619e482586b10606003432284f48057145c017802b00460f4c014859107f20854168840b1e9e04ac018810f03b609a480f91368063000c162402f8006008c1e9802900161a9c0ab86130d4a1a3c063821504d2041c08782c48057000c01183d300523ed4021402985ba008a012c5850b220742011c0030781008683e9160803b000c353401b88a611e401240198006418c006401780061a9c15580568027000c3538681000600dc16e860701aa0aac126813301560c24437401183ba000c14d400f801a000e00e801100061de4067800f14aa004c00b82ad050e02da00bc01d0022000c01087788027007400880030ef2033c54a86a28007004c6bd83ef003219f400881f300360f5400b904b235e000c01b81610002214c42b805115ee2c3c41d8b330d8203141d2818d0ad614bc866878f06de195c329871514a21c9c27882750119000e00b80131fee011c84380190022006c011800303c1008e00c867d003a006c01186bf03120c3c0f189331999005e0098d7b07de00647fb801b03b6011c81b80170d7e008e00c801d00ba066a00bc01b07aa03f40b480e5018600a2009c011004609f47fb801b07aa0ae400b802b0d46170c32e8013005e0ba40d98b370e362cc451d80950ad215b44b3804504062be405990fd04460cec52b842702a20f1c33386f30dea1bdc2ad869f0e523fa434d83cd071a128c08f84a0805f3fdc00d801100561a8c2e1865d0026194415c801703e60f54018904b000200bc5298197018a2c3c597866907fa187c1b8871514a21c9c3a683850712061c1e6850b0ab60bbc254403180363fdc3518651057200440f983d5006200cc1d386b9018a2c3c51c83710862433a019c01b0d7205ea018c02b00360ae400b804505e61ae400d8a39003e0392017c01b0572412c0c7402b80360ae400b80911fee00bc015852d0caa0dec05f904b222d00be00b801b07aa06cc59b871b0a5217c43c6402b802207cc1ea83a706ed00a600d80f91665008606786a2803b280c00880230501004e007800b0026033405e86ae802f006c01f40138c420732008c011005220ba008c0290646003c008801304160082009c0290ef2006c00e801100260c8c0078741002e00bc073802a805f035c033402b802e006c014801d0ef21d0400984c2802f0074014877900361d0415c80130ca2086c33c86b100620614027805b0056005c01c801b0052007400887790572412c032801303b604540228f2500ea300c0d88b37098e1bf200bd04b0036040c1dc8045166e005c1748721046900ae01480110646003c010c2b710b900460158021002200a400e86510ef2006c0ee82b9005e1c0c0b5812f00661ae403c817b21ba05a2019c01b07aa2cdc10e8016805f006c15c80651182011403a8b37002e0ba411a811d06f500ae014801d00260c8c3bc904b0e06412c00d82b9031e06cc1d3804d0002031437f4021802200a400e802f00d6412c019870300521de482581bd0026006c10d823900ce05dc3808077006e0fdc15880210d7a180401589bc80d700a400e802f00221de400d81dd006700a400988030986086c02290db177e17fc0ec402f8ef2006c3a040219bb2381c1158eae802301ac014801d00260c8c3bc801b03c20ae4037801104d200841338703030a0e4c3584021872a139c00589a309ee28147bf83bd0042436c82591ab1e090046014877906460074009801b03c20ae403784ef00d6)) (q (ReplayFast.packedGroup 6 0x1640018219011a407c0098001091e027422a91370145000602c901f000a000400b40078076024a002c00500b23ff40389136800b00740038495001a001c082800302160074004847300260014144800f057e2f3c22884571799003e0018009000a0a242398013057e3944727845317a100162398013001e00540028bd8802b114422b8bd6801f11cc0078012800f0074004801f00b23ff400c805909be004c0048e0920c6005479585e1000d006602c801d001200340888e09002a0aac04c40078006001c150800f9cf6003c5ed4007800e087c5ca400f88a639e2004c01d0012407c02c400980920024006cfff00b1002601c800b0dc6012408a810903fe004c00485a5000600340038295179d00360288c85052a3942004c049003a003425d800f0ac601647ff91b120c60424826831500120652007c4bb001e11ec1038058801f003403b8613097602bc7048579040e003c831851508fe009c01b400f8b023d62006c059097641a2003cc81172632142398020800b39dc22a8e7a800700140068007001e071402b8002801f003c005400d8052006401e8025003600c406e800d000a00cc0148019007a009400d803101ba003400380670086114c020401b8036003e015800700c6003a00dc0290522006400d823f005d006e0148019007a009405280dd001a0a4400380730b6200b4002801b01060454044403d803a001440a8029004a012407f808880530094035802906c60d841a4807b00ca3d9402e4025800e00140158025000609740078e0904a500660158039012a02a40038005003208bc001403985560072019c1151ffe003a00cc1150079001e00e848f003216f40198f2b087e001c01bc171001500ce01b802b80920016002801d092a003c015801d00960012015c01d000a124c002801d072e000c01585ed0bd644da015c003003a15e42a285470be9001600e80390066001408d802b007e01140e5800e808b0204795830120c6017a015c005006600ac020c037002500ae050806f0082114c022828b0055010603a828b00e500fe01b80048073009400240379ffa003a019c00505960464012c4df001d0016006808b00720b2c006808b006600dc01c8025090e003c26d84d1010202ac2bb803f0b7e159404f81ad01a20b5c029800500aa0804135868d212500fe12b800e80730034046803303e200de02d80e900fd00ce18c8032804b009401b804d01d600e201bc0ef01d2011a012c033007e03b4022400388e6000c009402188aa004a00fc2ab0101003602c8069001a005c01090db04ae08342dd804f00c20fbc33c8139002a00dc0208085003e044c2a48159004a440c3b2402180d20164006804f00420182034c05902721aec00a4061841a095c2dd807c801b00340344057801a0512027c00d0f2d012600682dc808300344544037801a2252010c00d0819005e00683c2802b00340208037002e243402c8015004226f402780771dea194400980011316012444f84d920c61d6411a4049861e036c2658048809f00340208037137a0fcc1744049801a06841fd80bb03ae07a426a80610025005e02c8549002a1a040104015808200dc4de804f002a005c1fd80c10982187c40d81a9034e1554285855d209d00560068015008200dc4de804f09b6012200ac041006e26f4027806d221224340a6801500ad01b6006804f03420f0a027c059008200dc036898a8083003402788eb00f2010451d81b309c20002020c00d0082008456e861f001a01040108add0182278403c84bb009e23ac047801709c20122047c18b0ad2206c0d185070a161e4c2ba4079801a0104010804f11d62b744f080590af215fc7fe85150396004c51d8443031612f487d4041801a013c475805909b201044f08079147644244b384d908f61e7c2bc8513096e02e407b90070932049c3794041801a08d4006804f11d601044b3816513c20ba41ef800e80830034020807914762b744f0808f002e15a43c182e8811f003402788eb09b2418a020c00d0122023c25d804f11d62784884906312ce08d409a84bb20c61904323847b0f3e15e42cb85130c4612dc07f80f70876126482685f500823402048c08f0026131c00b408f80b200340278ffd11d501e6006804f11d618340d9404f80b20034027806d1475013e0068add009e008480f804980260124174404f801a036c027827700db407c0004057a03e004a027c04f0f3e0082027c00d01b62b742bd814b131a004c30f86cd12cd008600689ef006e2cc200bc00d011d005601083388003016400680130272412c12b90190ca2000400b8015009e2be44b389e1029e1e1c09a875f0d9611848d88068809f46c40068139041a44dc011822505ba002c54a8098802f003405940018002412c01b8139002e0ed489b809107ae013c02b833b01f5000600086bb002d0006006806d00d2273400091b100f101b6009800d139a000403c81392096095c1748ae90ca240644aa90d90d9617843c2868a802f00dc009801700da27d48259019139624344de80972362227a04bc00d05d20c340df83d9004501b60068139016201e200bc57300b1004e0068013036204e402c40138d76003400b895f0026025c3f8805880c7137c03680ac802f0034584800d13b2063402c83df002e2c9c6e6865104ad005e0068013012e10f402c4013801a) (ReplayFast.packedGroup 1 0x4600740008035002100060018001059e002a001c0090002007c0434001800a000404d80a7000301640388009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26476 : (runProg 6 (evenMask 217) (s26476,get4 s26476 0) p26476).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h26 h56 h64 h78 h87 h90 h92 h93 h102 h120 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26476 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4322,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z932,Z5205,Z932,Z932⟩,⟨Z1586,Z6906,Z1586,Z1586⟩,⟨(R u49 Z2694 49),(R Z7512 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z184,Z4741,Z184,Z184⟩,⟨(R Z1093 u93 93),(R Z5419 u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u109 Z1930 109),Z7016,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u64 Z3063 64),Z7682,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z388,(R (R Z4910 u78 78) u93 93),Z388,Z388⟩,⟨Z1173,Z5690,Z1173,Z1173⟩,⟨(R Z2206 u110 110),Z7233,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3498⟩,⟨⟨(R Z614 u92 92),(R Z5063 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1371,(R Z6554 u92 92),Z1371,Z1371⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z7365 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4410 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z988 u87 87),Z5248,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1675 u128 128),Z6933,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u127 Z2827 127),Z7572,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4768,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1109,(R Z5455 u93 93),Z1109,Z1109⟩,⟨Z2017,Z7078,Z2017,Z2017⟩,⟨(R u126 Z3202 126),Z7715,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4938 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u56 Z1221 56),(R Z5740 u93 93),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u107 Z2239 107),(R Z7294 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3574⟩,⟨⟨Z724,(R (R Z5091 u78 78) u93 93),Z724,Z724⟩,⟨(R u26 Z1414 26),(R Z6764 u16 16),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u113 Z2520 113),Z7402,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z4050 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4536 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5282,Z1004,Z1004⟩,⟨Z1784,(R Z6961 u92 92),Z1784,Z1784⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7598,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z320,Z4807,Z320,Z320⟩,⟨Z1132,Z5496,Z1132,Z1132⟩,⟨(R u56 Z2057 56),Z7140,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R (R Z3287 u62 62) u63 63) 64),Z7776,(R u64 (R (R Z3287 u62 62) u63 63) 64),(R u64 (R (R Z3287 u62 62) u63 63) 64)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4969 u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1304 u90 90),Z5840,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2271 107),(R Z7320 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3641⟩,⟨⟨(R Z776 u111 111),(R Z5128 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1432,(R Z6796 u92 92),Z1432,Z1432⟩,⟨(R u113 Z2556 113),Z7429,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R (R Z4146 u78 78) u93 93)⟩⟩,⟨⟨⟨Z159,Z4598,Z159,Z159⟩,⟨Z1034,(R (R Z5329 u87 87) u93 93),Z1034,Z1034⟩,⟨Z1863,(R Z6982 u92 92),Z1863,Z1863⟩,⟨(R u126 Z2984 126),(R Z7644 u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z357,(R Z4856 u93 93),Z357,Z357⟩,⟨Z1151,(R Z5569 u87 87),Z1151,Z1151⟩,⟨Z2093,Z7191,Z2093,Z2093⟩,Z3434⟩,⟨⟨(R u107 Z558 107),Z5014,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u26 Z1321 26),Z6302,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2322 109),(R Z7344 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3716⟩,⟨⟨(R Z829 u78 78),(R Z5154 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1527,(R Z6839 u92 92),Z1527,Z1527⟩,⟨(R u56 Z2645 56),(R Z7451 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4348,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z5212,Z941,Z941⟩,⟨(R u127 Z1608 127),Z6915,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u113 Z2719 113),(R Z7525 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z189,Z4748,Z189,Z189⟩,⟨Z1097,(R Z5424 u87 87),Z1097,Z1097⟩,⟨(R u102 Z1973 102),Z7042,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u64 Z3071 64),(R Z7692 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z393,(R Z4915 u78 78),Z393,Z393⟩,⟨(R u56 Z1205 56),(R Z5708 u93 93),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u43 Z2222 43),Z7239,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3510⟩,⟨⟨Z618,(R Z5068 u78 78),Z618,Z618⟩,⟨Z1383,Z6716,Z1383,Z1383⟩,⟨(R u113 Z2508 113),(R Z7373 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4476,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,(R Z5259 u93 93),Z992,Z992⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6937,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z7578 u92 92),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩,⟨⟨Z247,Z4774,Z247,Z247⟩,⟨Z1113,Z5464,Z1113,Z1113⟩,⟨Z2022,Z7098,Z2022,Z2022⟩,⟨(R u126 (R (R Z3209 u110 110) u125 125) 126),(R Z7736 u92 92),(R u126 (R (R Z3209 u110 110) u125 125) 126),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4949,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1241,Z5756,Z1241,Z1241⟩,⟨(R u43 Z2243 43),(R Z7298 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3591⟩,⟨⟨(R Z749 u16 16),(R Z5096 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1418,(R Z6770 u16 16),Z1418,Z1418⟩,⟨(R u49 Z2526 49),Z7412,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z4080 u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4556,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z5298,Z1008,Z1008⟩,⟨(R u107 Z1828 107),Z6965,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2863 56),Z7602,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z331,(R Z4816 u87 87),Z331,Z331⟩,⟨Z1136,(R Z5527 u87 87),Z1136,Z1136⟩,⟨Z2067,(R Z7173 u16 16),Z2067,Z2067⟩,⟨Z3327,Z7788,Z3327,Z3327⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4991 u93 93),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1309 26),Z6066,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2275 107),(R Z7325 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3656⟩,⟨⟨Z811,(R Z5133 u78 78),Z811,Z811⟩,⟨Z1471,Z6806,Z1471,Z1471⟩,⟨(R u49 Z2579 49),(R Z7434 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z164,Z4674,Z164,Z164⟩,⟨(R Z1039 u92 92),Z5353,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1879,Z6990,Z1879,Z1879⟩,⟨(R u43 Z3009 43),(R Z7650 u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z365,Z4863,Z365,Z365⟩,⟨Z1156,(R Z5653 u93 93),Z1156,Z1156⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7198,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3452⟩,⟨⟨(R Z586 u16 16),Z5023,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u26 Z1325 26),Z6342,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u45 Z2333 45),(R Z7349 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5162 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1536 26),Z6850,(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨Z2652,Z7456,Z2652,Z2652⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4360,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5219,Z960,Z960⟩,⟨(R u64 Z1638 64),(R Z6920 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2734,Z7533,Z2734,Z2734⟩⟩,⟨⟨Z193,(R Z4756 u78 78),Z193,Z193⟩,⟨Z1101,(R Z5443 u93 93),Z1101,Z1101⟩,⟨(R u102 Z1982 102),(R (R Z7058 u16 16) u92 92),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R Z3099 u128 128),Z7703,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z397,(R Z4923 u87 87),Z397,Z397⟩,⟨(R u56 Z1211 56),(R Z5714 u93 93),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u107 Z2226 107),(R Z7248 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3543⟩,⟨⟨(R u109 Z657 109),(R Z5076 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1398,Z6724,Z1398,Z1398⟩,⟨(R u113 Z2512 113),(R Z7389 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3974⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4502,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,(R Z5265 u93 93),Z996,Z996⟩,⟨(R Z1754 u38 38),Z6942,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7584,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R u102 Z286 102),Z4784,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1124,Z5470,Z1124,Z1124⟩,⟨Z2038,Z7113,Z2038,Z2038⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R Z7744 u92 92),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z465 26),Z4956,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5771,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u43 Z2247 43),(R Z7302 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3615⟩,⟨⟨Z756,(R (R (R Z5104 u78 78) u87 87) u93 93),Z756,Z756⟩,⟨(R u26 Z1424 26),Z6780,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u49 Z2532 49),Z7417,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4568,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5315,Z1018,Z1018⟩,⟨Z1849,Z6971,Z1849,Z1849⟩,⟨Z2946,Z7618,Z2946,Z2946⟩⟩,⟨⟨Z348,(R Z4838 u93 93),Z348,Z348⟩,⟨Z1142,(R (R Z5537 u87 87) u93 93),Z1142,Z1142⟩,⟨(R u102 Z2077 102),(R (R Z7178 u16 16) u92 92),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3388⟩,⟨⟨(R u43 Z531 43),Z4997,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1313 26),Z6190,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 Z2299 45),(R Z7330 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3683⟩,⟨⟨Z821,(R (R Z5141 u78 78) u93 93),Z821,Z821⟩,⟨Z1489,Z6813,Z1489,Z1489⟩,⟨(R u113 Z2604 113),Z7439,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z172,Z4698,Z172,Z172⟩,⟨Z1044,(R Z5368 u93 93),Z1044,Z1044⟩,⟨Z1885,(R Z6999 u92 92),Z1885,Z1885⟩,⟨(R u107 Z3033 107),Z7655,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z377 u16 16),Z4886,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1161,Z5663,Z1161,Z1161⟩,⟨Z2175,Z7215,Z2175,Z2175⟩,Z3460⟩,⟨⟨(R Z591 u16 16),Z5039,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1329 26),(R Z6410 u92 92),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7355 u16 16) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5178 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,Z6886,Z1573,Z1573⟩,⟨Z2670,Z7477,Z2670,Z2670⟩,(R Z4270 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4384 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z983 u87 87),(R Z5229 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1659,(R Z6925 u16 16),Z1659,Z1659⟩,⟨(R u126 Z2778 126),(R Z7568 u92 92),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4761 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1105,Z5448,Z1105,Z1105⟩,⟨(R (R u102 Z1991 102) u110 110),Z7070,(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7708,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z402,Z4931,Z402,Z402⟩,⟨(R u56 Z1217 56),(R Z5732 u93 93),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2232 107),(R Z7255 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3566⟩,⟨⟨(R Z693 u16 16),(R Z5083 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1408 u92 92),Z6739,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2516 113),Z7398,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4528 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1000,Z5272,Z1000,Z1000⟩,⟨(R u102 Z1770 102),Z6950,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u56 Z2853 56),(R Z7592 u92 92),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z300,Z4801,Z300,Z300⟩,⟨Z1128,Z5488,Z1128,Z1128⟩,⟨(R Z2048 u111 111),(R Z7128 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 (R u56 Z3281 56) 64),(R Z7759 u92 92),(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u26 Z476 26),Z4961,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1254,Z5796,Z1254,Z1254⟩,⟨(R u43 Z2251 43),(R (R Z7310 u16 16) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3620⟩,⟨⟨(R Z772 u111 111),(R (R Z5109 u78 78) u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u26 Z1428 26),Z6786,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u113 Z2552 113),Z7423,(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4572,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,Z5321,Z1025,Z1025⟩,⟨Z1858,Z6977,Z1858,Z1858⟩,⟨(R u126 Z2973 126),Z7635,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z352 u87 87),Z4846,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1146,(R Z5545 u87 87),Z1146,Z1146⟩,⟨Z2084,(R Z7184 u16 16),Z2084,Z2084⟩,Z3395⟩,⟨⟨(R u107 Z548 107),(R Z5006 u93 93),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u26 Z1317 26),(R Z6250 u16 16),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 Z2308 45),(R Z7338 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3708⟩,⟨⟨(R Z825 u78 78),(R Z5148 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1521,Z6823,Z1521,Z1521⟩,⟨(R u113 Z2614 113),(R Z7445 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4210 u93 93)⟩⟩,⟨⟨⟨Z178,Z4734,Z178,Z178⟩,⟨Z1078,Z5377,Z1078,Z1078⟩,⟨Z1889,Z7004,Z1889,Z1889⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7668,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨Z382,(R Z4904 u78 78),Z382,Z382⟩,⟨Z1166,Z5669,Z1166,Z1166⟩,⟨Z2201,Z7223,Z2201,Z2201⟩,Z3465⟩,⟨⟨Z606,(R Z5057 u78 78),Z606,Z606⟩,⟨Z1360,(R Z6494 u92 92),Z1360,Z1360⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R Z7360 u16 16) u92 92),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,Z3794⟩,⟨⟨Z921,(R Z5194 u87 87),Z921,Z921⟩,⟨Z1578,(R Z6901 u16 16),Z1578,Z1578⟩,⟨(R Z2677 u120 120),(R Z7502 u92 92),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4326 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u90 90),(R Z5208 u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1589,(R Z6907 u92 92),Z1589,Z1589⟩,⟨(R u113 Z2708 113),Z7517,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z185,Z4744,Z185,Z185⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5420 u87 87) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u109 Z1936 109),Z7017,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u64 Z3065 64),(R Z7688 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z389,(R Z4911 u78 78),Z389,Z389⟩,⟨Z1201,Z5693,Z1201,Z1201⟩,⟨(R u43 Z2212 43),Z7234,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3500⟩,⟨⟨(R Z615 u92 92),(R Z5064 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1372,(R Z6562 u92 92),Z1372,Z1372⟩,⟨(R u49 Z2505 49),(R Z7366 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3861⟩⟩,⟨⟨⟨Z35,(R Z4412 u87 87),Z35,Z35⟩,⟨Z989,Z5252,Z989,Z989⟩,⟨(R (R Z1676 u92 92) u128 128),Z6934,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u127 Z2830 127),Z7573,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4770 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1110,(R Z5458 u93 93),Z1110,Z1110⟩,⟨Z2018,Z7086,Z2018,Z2018⟩,⟨(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),Z7723,(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3205 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4941 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1222,(R Z5744 u93 93),Z1222,Z1222⟩,⟨(R u107 Z2240 107),(R Z7295 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3575⟩,⟨⟨(R Z746 u16 16),(R Z5092 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u26 Z1415 26),(R Z6766 u16 16),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u113 Z2521 113),Z7406,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4542 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,Z5292,Z1005,Z1005⟩,⟨(R u43 Z1789 43),Z6962,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7599,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z321,Z4810,Z321,Z321⟩,⟨Z1133,Z5500,Z1133,Z1133⟩,⟨Z2058,Z7142,Z2058,Z2058⟩,⟨Z3317,Z7777,Z3317,Z3317⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4973 u87 87),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R Z1305 u90 90) u93 93),Z5844,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2272 107),(R Z7321 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3652⟩,⟨⟨Z808,(R Z5129 u78 78),Z808,Z808⟩,⟨Z1433,Z6797,Z1433,Z1433⟩,⟨(R u113 Z2557 113),Z7430,(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R (R Z4148 u78 78) u93 93)⟩⟩,⟨⟨⟨Z160,Z4652,Z160,Z160⟩,⟨(R Z1036 u92 92),(R Z5330 u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1869,Z6983,Z1869,Z1869⟩,⟨(R u126 Z2989 126),(R Z7646 u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z359,Z4859,Z359,Z359⟩,⟨Z1152,(R Z5572 u87 87),Z1152,Z1152⟩,⟨(R Z2100 u120 120),(R Z7192 u92 92),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3436⟩,⟨⟨Z565,Z5015,Z565,Z565⟩,⟨(R u26 Z1322 26),Z6306,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2326 109),(R Z7345 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3719⟩,⟨⟨Z830,(R Z5158 u78 78),Z830,Z830⟩,⟨(R u26 Z1530 26),(R Z6843 u92 92),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u56 Z2646 56),Z7453,(R u56 Z2646 56),(R u56 Z2646 56)⟩,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z953,Z5213,Z953,Z953⟩,⟨(R u127 Z1617 127),(R Z6917 u16 16),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R u113 Z2720 113),(R Z7526 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z190,(R Z4751 u78 78),Z190,Z190⟩,⟨Z1098,(R Z5425 u87 87),Z1098,Z1098⟩,⟨(R u102 Z1975 102),(R Z7043 u92 92),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3076,(R Z7693 u92 92),Z3076,Z3076⟩⟩,⟨⟨Z394,(R Z4916 u78 78),Z394,Z394⟩,⟨(R u56 Z1208 56),(R Z5710 u93 93),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u43 Z2223 43),Z7242,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3519⟩,⟨⟨(R u45 Z622 45),(R Z5070 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1385,Z6718,Z1385,Z1385⟩,⟨(R u113 Z2509 113),(R Z7379 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,(R Z5261 u93 93),Z993,Z993⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6939,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u56 Z2844 56),Z7579,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z261,Z4775,Z261,Z261⟩,⟨Z1114,Z5466,Z1114,Z1114⟩,⟨Z2025,(R Z7108 u92 92),Z2025,Z2025⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z7738 u92 92),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4952 u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1244,Z5758,Z1244,Z1244⟩,⟨(R u43 Z2244 43),(R Z7299 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3595⟩,⟨⟨Z750,(R Z5097 u78 78),Z750,Z750⟩,⟨Z1419,(R Z6774 u16 16),Z1419,Z1419⟩,⟨(R u49 Z2527 49),(R Z7413 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4562,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1009,Z5300,Z1009,Z1009⟩,⟨Z1833,Z6966,Z1833,Z1833⟩,⟨(R u113 Z2928 113),Z7608,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z333,(R Z4820 u87 87),Z333,Z333⟩,⟨Z1137,(R Z5529 u87 87),Z1137,Z1137⟩,⟨(R u56 Z2068 56),(R Z7175 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z3339,Z7834,Z3339,Z3339⟩⟩,⟨⟨Z512,Z4992,Z512,Z512⟩,⟨(R u26 Z1310 26),Z6102,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2276 107),(R Z7326 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3660⟩,⟨⟨Z812,(R Z5135 u78 78),Z812,Z812⟩,⟨Z1477,Z6809,Z1477,Z1477⟩,⟨(R u49 Z2588 49),Z7435,(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z165,Z4676,Z165,Z165⟩,⟨(R Z1040 u92 92),Z5358,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1880,(R Z6992 u92 92),Z1880,Z1880⟩,⟨(R u43 Z3019 43),Z7652,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z366,Z4865,Z366,Z366⟩,⟨Z1158,(R Z5657 u93 93),Z1158,Z1158⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7200,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3454⟩,⟨⟨(R Z587 u16 16),Z5026,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1326 26),Z6354,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 Z2336 45),(R Z7351 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3758⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u126 Z1560 126),Z6851,(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨Z2663,Z7457,Z2663,Z2663⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4374 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z970,(R Z5223 u87 87),Z970,Z970⟩,⟨(R Z1646 u16 16),(R Z6921 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z7534,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4757 u78 78) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z5444,Z1102,Z1102⟩,⟨(R u102 Z1985 102),(R Z7059 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7705,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z398,Z4925,Z398,Z398⟩,⟨(R u56 Z1214 56),(R Z5719 u93 93),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u107 Z2228 107),(R Z7251 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3546⟩,⟨⟨(R u109 Z659 109),(R (R Z5077 u78 78) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1401,Z6725,Z1401,Z1401⟩,⟨(R u113 Z2513 113),(R Z7390 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4504,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,Z5268,Z997,Z997⟩,⟨Z1755,Z6943,Z1755,Z1755⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7586,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4785 u87 87),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1125,Z5475,Z1125,Z1125⟩,⟨Z2041,Z7114,Z2041,Z2041⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7754 u92 92),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u26 Z471 26),Z4957,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1251 u87 87) u120 120),Z5774,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u43 Z2248 43),(R Z7303 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3616⟩,⟨⟨Z758,(R (R Z5105 u78 78) u87 87),Z758,Z758⟩,⟨(R u26 Z1425 26),Z6781,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u113 Z2549 113),Z7418,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4569,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1019,(R Z5316 u93 93),Z1019,Z1019⟩,⟨Z1850,(R Z6972 u92 92),Z1850,Z1850⟩,⟨(R u26 Z2956 26),Z7624,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R Z349 u87 87),Z4839,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1143,(R (R Z5539 u87 87) u93 93),Z1143,Z1143⟩,⟨(R u102 Z2079 102),(R Z7179 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3392⟩,⟨⟨(R u107 Z542 107),Z4999,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u26 Z1314 26),(R Z6194 u92 92),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 Z2300 45),(R Z7332 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3684⟩,⟨⟨Z822,(R (R Z5142 u78 78) u93 93),Z822,Z822⟩,⟨Z1490,(R Z6819 u92 92),Z1490,Z1490⟩,⟨(R u113 Z2605 113),Z7440,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨Z173,Z4699,Z173,Z173⟩,⟨Z1056,(R Z5370 u93 93),Z1056,Z1056⟩,⟨Z1886,Z7001,Z1886,Z1886⟩,⟨(R u107 Z3035 107),Z7656,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z378 u16 16),Z4889,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1162,Z5665,Z1162,Z1162⟩,⟨Z2177,Z7216,Z2177,Z2177⟩,Z3462⟩,⟨⟨Z593,Z5042,Z593,Z593⟩,⟨(R u26 Z1330 26),Z6450,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2435,(R (R Z7356 u16 16) u92 92),Z2435,Z2435⟩,Z3763⟩,⟨⟨Z883,(R Z5180 u78 78),Z883,Z883⟩,⟨Z1574,Z6888,Z1574,Z1574⟩,⟨Z2674,Z7490,Z2674,Z2674⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4398 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z984 u87 87),(R Z5230 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1665,(R Z6927 u16 16),Z1665,Z1665⟩,⟨(R u126 (R u102 Z2780 102) 126),Z7569,(R u126 (R u102 Z2780 102) 126),(R u126 (R u102 Z2780 102) 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4762 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1106,Z5449,Z1106,Z1106⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z7072 u92 92),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7712,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z405,Z4932,Z405,Z405⟩,⟨Z1218,(R Z5733 u93 93),Z1218,Z1218⟩,⟨(R u107 Z2233 107),Z7263,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3569⟩,⟨⟨(R Z694 u16 16),(R Z5085 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1409 u92 92),Z6749,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2517 113),Z7399,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4530 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,Z5274,Z1001,Z1001⟩,⟨Z1772,Z6955,Z1772,Z1772⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7593 u92 92),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨Z308,(R Z4802 u93 93),Z308,Z308⟩,⟨Z1129,Z5489,Z1129,Z1129⟩,⟨Z2049,(R Z7131 u92 92),Z2049,Z2049⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z7764 u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩,⟨⟨(R u26 Z478 26),Z4963,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u26 Z1255 26),Z5804,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2252 43),(R Z7311 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3632⟩,⟨⟨(R Z773 u111 111),(R (R Z5110 u78 78) u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u26 Z1429 26),Z6788,(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u113 Z2553 113),(R Z7424 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1027,Z5322,Z1027,Z1027⟩,⟨Z1859,Z6978,Z1859,Z1859⟩,⟨Z2975,Z7639,Z2975,Z2975⟩⟩,⟨⟨Z353,(R Z4849 u93 93),Z353,Z353⟩,⟨Z1147,(R Z5546 u87 87),Z1147,Z1147⟩,⟨(R u102 Z2086 102),(R Z7186 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3399⟩,⟨⟨(R u107 Z551 107),(R Z5007 u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1318 26),(R (R Z6254 u16 16) u92 92),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u45 Z2309 45),(R Z7339 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3710⟩,⟨⟨(R Z826 u78 78),(R Z5150 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1522,Z6824,Z1522,Z1522⟩,⟨(R u113 Z2616 113),(R Z7447 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4212 u93 93)⟩⟩,⟨⟨⟨Z179,(R Z4737 u87 87),Z179,Z179⟩,⟨(R (R Z1089 u87 87) u93 93),Z5379,(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7005,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u107 Z3045 107),Z7673,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z383,(R Z4906 u78 78),Z383,Z383⟩,⟨Z1167,Z5675,Z1167,Z1167⟩,⟨(R Z2202 u110 110),Z7225,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3467⟩,⟨⟨Z609,(R Z5058 u78 78),Z609,Z609⟩,⟨Z1361,Z6526,Z1361,Z1361⟩,⟨(R (R Z2483 u110 110) u111 111),(R Z7362 u16 16),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,Z3799⟩,⟨⟨Z922,Z5198,Z922,Z922⟩,⟨Z1580,Z6902,Z1580,Z1580⟩,⟨Z2678,Z7503,Z2678,Z2678⟩,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4334,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u90 90),Z5210,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1604,Z6908,Z1604,Z1604⟩,⟨(R u113 Z2713 113),(R Z7522 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z186,Z4745,Z186,Z186⟩,⟨Z1095,(R Z5421 u87 87),Z1095,Z1095⟩,⟨(R u102 Z1970 102),Z7022,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3067,(R Z7689 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z390,(R Z4912 u78 78),Z390,Z390⟩,⟨Z1203,Z5695,Z1203,Z1203⟩,⟨(R u43 Z2213 43),Z7236,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3501⟩,⟨⟨(R Z616 u92 92),(R Z5066 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1381,Z6654,Z1381,Z1381⟩,⟨(R u113 Z2506 113),(R Z7367 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4472 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z990,Z5255,Z990,Z990⟩,⟨(R (R Z1677 u92 92) u128 128),Z6935,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7574,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4772,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1111,(R Z5459 u93 93),Z1111,Z1111⟩,⟨Z2020,Z7095,Z2020,Z2020⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),Z7725,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4942,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1238,Z5754,Z1238,Z1238⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7296 u16 16),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3578⟩,⟨⟨(R Z747 u16 16),(R Z5093 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u26 Z1416 26),(R Z6767 u16 16),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u49 Z2523 49),Z7407,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z4064⟩⟩,⟨⟨⟨Z87,(R Z4544 u93 93),Z87,Z87⟩,⟨Z1006,Z5293,Z1006,Z1006⟩,⟨(R u107 Z1815 107),Z6963,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2859 56),Z7600,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z328,(R Z4814 u87 87),Z328,Z328⟩,⟨Z1134,(R (R Z5521 u87 87) u93 93),Z1134,Z1134⟩,⟨(R u56 Z2059 56),Z7147,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3322,Z7782,Z3322,Z3322⟩⟩,⟨⟨(R Z509 u90 90),(R Z4974 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1306 u93 93),Z5854,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z7322 u16 16) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3653⟩,⟨⟨Z809,(R Z5131 u78 78),Z809,Z809⟩,⟨Z1467,Z6801,Z1467,Z1467⟩,⟨(R u113 Z2558 113),Z7431,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z161,Z4656,Z161,Z161⟩,⟨(R Z1037 u92 92),(R Z5335 u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1873,Z6984,Z1873,Z1873⟩,⟨(R Z2996 u90 90),(R Z7647 u92 92),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z360,Z4861,Z360,Z360⟩,⟨Z1154,(R Z5574 u87 87),Z1154,Z1154⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7193,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3439⟩,⟨⟨Z573,Z5016,Z573,Z573⟩,⟨(R u26 Z1323 26),(R Z6310 u92 92),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R Z7347 u16 16),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5159 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1531 26),(R Z6844 u92 92),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u56 Z2647 56),Z7454,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z954,Z5216,Z954,Z954⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6918 u16 16),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2726 113),(R Z7527 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z191,(R Z4753 u78 78),Z191,Z191⟩,⟨Z1099,(R Z5426 u87 87),Z1099,Z1099⟩,⟨(R u102 Z1979 102),(R Z7053 u16 16),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z3080,(R Z7695 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z395,(R Z4918 u78 78),Z395,Z395⟩,⟨Z1209,(R Z5711 u93 93),Z1209,Z1209⟩,⟨(R u43 Z2224 43),Z7244,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3521⟩,⟨⟨(R u45 Z628 45),(R Z5073 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1386,Z6719,Z1386,Z1386⟩,⟨(R u113 Z2510 113),(R Z7386 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4494,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,(R Z5262 u93 93),Z994,Z994⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6940,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u64 (R u56 Z2845 56) 64),Z7580,(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨(R u102 Z277 102),Z4778,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1115,Z5467,Z1115,Z1115⟩,⟨Z2028,Z7109,Z2028,Z2028⟩,⟨(R u127 Z3255 127),(R Z7739 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z455,Z4954,Z455,Z455⟩,⟨(R Z1248 u87 87),Z5768,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2245 43),(R Z7300 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3613⟩,⟨⟨Z752,(R Z5099 u78 78),Z752,Z752⟩,⟨Z1421,(R Z6775 u16 16),Z1421,Z1421⟩,⟨(R u49 Z2528 49),Z7414,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1011,Z5304,Z1011,Z1011⟩,⟨Z1837,Z6967,Z1837,Z1837⟩,⟨(R u113 Z2934 113),Z7612,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z335,(R Z4821 u87 87),Z335,Z335⟩,⟨Z1138,(R (R Z5532 u87 87) u93 93),Z1138,Z1138⟩,⟨(R u56 Z2069 56),(R Z7176 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z3351,Z7843,Z3351,Z3351⟩⟩,⟨⟨(R u43 Z519 43),Z4995,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1311 26),(R Z6170 u16 16),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2277 107),(R Z7327 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3680⟩,⟨⟨Z813,(R (R Z5138 u78 78) u93 93),Z813,Z813⟩,⟨Z1487,Z6811,Z1487,Z1487⟩,⟨(R u113 Z2602 113),Z7436,(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R Z4170 u78 78)⟩⟩,⟨⟨⟨Z166,Z4684,Z166,Z166⟩,⟨(R Z1041 u92 92),Z5360,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1882,(R Z6993 u92 92),Z1882,Z1882⟩,⟨(R u107 Z3028 107),Z7653,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z369,Z4870,Z369,Z369⟩,⟨Z1159,(R Z5658 u93 93),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7204,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3455⟩,⟨⟨(R Z588 u16 16),Z5036,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1327 26),Z6366,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7353 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5173 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1566 u78 78) u90 90) u93 93),Z6852,(R (R (R Z1566 u78 78) u90 90) u93 93),(R (R (R Z1566 u78 78) u90 90) u93 93)⟩,⟨Z2664,Z7458,Z2664,Z2664⟩,(R Z4258 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4378 u87 87) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R (R Z5224 u87 87) u93 93),Z971,Z971⟩,⟨Z1653,(R (R Z6922 u16 16) u92 92),Z1653,Z1653⟩,⟨(R u126 Z2769 126),Z7536,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4758 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1103,Z5445,Z1103,Z1103⟩,⟨(R u102 Z1988 102),(R Z7063 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7706,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z399,(R Z4926 u93 93),Z399,Z399⟩,⟨Z1215,(R Z5720 u93 93),Z1215,Z1215⟩,⟨(R u107 Z2229 107),(R Z7252 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3563⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z5078 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1403,Z6726,Z1403,Z1403⟩,⟨(R u113 Z2514 113),(R Z7392 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4514 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,Z5270,Z998,Z998⟩,⟨(R Z1756 u38 38),Z6944,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u64 (R u56 Z2851 56) 64),(R Z7588 u92 92),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨(R u102 Z292 102),Z4789,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1126,Z5476,Z1126,Z1126⟩,⟨(R Z2043 u111 111),(R Z7118 u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7755 u92 92),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨(R (R Z1252 u87 87) u120 120),Z5776,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u43 Z2249 43),(R Z7305 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3617⟩,⟨⟨Z764,(R (R Z5106 u78 78) u87 87),Z764,Z764⟩,⟨(R u26 Z1426 26),(R Z6783 u92 92),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u113 Z2550 113),Z7419,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1021,Z5317,Z1021,Z1021⟩,⟨Z1853,Z6973,Z1853,Z1853⟩,⟨(R u26 Z2962 26),(R Z7633 u92 92),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z350 u87 87),Z4843,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1144,(R Z5542 u87 87),Z1144,Z1144⟩,⟨Z2080,(R Z7182 u16 16),Z2080,Z2080⟩,Z3393⟩,⟨⟨(R u107 Z545 107),(R Z5002 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u26 Z1315 26),(R Z6234 u16 16),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 Z2301 45),(R (R Z7333 u16 16) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3688⟩,⟨⟨Z823,(R (R Z5143 u78 78) u93 93),Z823,Z823⟩,⟨Z1519,Z6820,Z1519,Z1519⟩,⟨(R u113 Z2612 113),Z7442,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4194⟩⟩,⟨⟨⟨Z175,Z4700,Z175,Z175⟩,⟨Z1057,Z5375,Z1057,Z1057⟩,⟨Z1887,Z7002,Z1887,Z1887⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7657,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨Z380,Z4891,Z380,Z380⟩,⟨Z1163,Z5666,Z1163,Z1163⟩,⟨Z2178,(R Z7217 u92 92),Z2178,Z2178⟩,Z3463⟩,⟨⟨Z596,Z5044,Z596,Z596⟩,⟨(R u26 Z1332 26),(R Z6454 u92 92),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨(R Z2457 u16 16),(R (R Z7357 u16 16) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3769⟩,⟨⟨(R u26 Z894 26),(R Z5184 u78 78),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1575,Z6889,Z1575,Z1575⟩,⟨(R Z2675 u120 120),(R Z7491 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4402 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z985 u87 87),(R Z5232 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z6928 u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2787,Z7570,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),(R Z4763 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1107,Z5451,Z1107,Z1107⟩,⟨(R (R u102 Z1994 102) u110 110),Z7073,(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R u45 Z3124 45),Z7713,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z406,Z4934,Z406,Z406⟩,⟨(R u56 Z1219 56),(R Z5735 u93 93),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u107 Z2234 107),Z7281,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3570⟩,⟨⟨(R Z695 u16 16),(R (R Z5088 u78 78) u87 87),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1410 u92 92),Z6753,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2518 113),Z7400,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4532 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,Z5278,Z1002,Z1002⟩,⟨(R u102 Z1774 102),Z6959,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u64 (R u56 Z2855 56) 64),(R Z7595 u92 92),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨Z309,Z4803,Z309,Z309⟩,⟨Z1130,Z5491,Z1130,Z1130⟩,⟨(R u56 Z2055 56),(R Z7132 u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 Z3283 64),Z7772,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z489,(R Z4967 u87 87),Z489,Z489⟩,⟨(R (R Z1301 u90 90) u93 93),Z5808,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2269 107),(R Z7315 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3633⟩,⟨⟨(R Z774 u111 111),(R (R Z5112 u78 78) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1430,Z6789,Z1430,Z1430⟩,⟨(R u113 Z2554 113),Z7425,(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z141,Z4580,Z141,Z141⟩,⟨Z1028,Z5324,Z1028,Z1028⟩,⟨Z1860,Z6979,Z1860,Z1860⟩,⟨(R u126 Z2978 126),Z7641,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z354,(R Z4853 u93 93),Z354,Z354⟩,⟨Z1149,(R Z5548 u87 87),Z1149,Z1149⟩,⟨(R u102 Z2088 102),Z7189,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3432⟩,⟨⟨(R u107 Z556 107),(R Z5009 u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u26 Z1319 26),(R Z6278 u16 16),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u45 Z2310 45),(R Z7340 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3713⟩,⟨⟨(R Z827 u78 78),(R Z5151 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u26 Z1524 26),Z6830,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2617 113),(R Z7448 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4214⟩⟩,⟨⟨⟨Z180,Z4739,Z180,Z180⟩,⟨(R (R Z1090 u87 87) u93 93),Z5403,(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7006,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z3052,Z7678,Z3052,Z3052⟩⟩,⟨⟨Z386,(R (R Z4907 u78 78) u87 87),Z386,Z386⟩,⟨Z1169,Z5677,Z1169,Z1169⟩,⟨(R Z2203 u110 110),Z7227,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3495⟩,⟨⟨(R Z612 u92 92),(R (R Z5059 u78 78) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1362,(R Z6534 u92 92),Z1362,Z1362⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R Z7363 u16 16),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,Z3829⟩,⟨⟨(R Z930 u90 90),Z5201,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1583,Z6904,Z1583,Z1583⟩,⟨(R Z2679 u120 120),Z7507,(R Z2679 u120 120),(R Z2679 u120 120)⟩,(R Z4314 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4346,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z5211 u93 93),Z936,Z936⟩,⟨(R u127 Z1605 127),Z6913,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2714 113),(R Z7523 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z187,Z4746,Z187,Z187⟩,⟨Z1096,(R Z5422 u87 87),Z1096,Z1096⟩,⟨(R u102 Z1972 102),Z7031,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u64 Z3070 64),(R Z7691 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z391,(R Z4914 u78 78),Z391,Z391⟩,⟨Z1204,Z5699,Z1204,Z1204⟩,⟨(R u43 Z2214 43),(R Z7238 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3505⟩,⟨⟨(R Z617 u92 92),(R Z5067 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1382,(R Z6715 u16 16),Z1382,Z1382⟩,⟨(R u113 Z2507 113),(R Z7368 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4474,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,(R Z5258 u93 93),Z991,Z991⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6936 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u56 Z2841 56),Z7576,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z244,(R Z4773 u93 93),Z244,Z244⟩,⟨Z1112,(R Z5461 u93 93),Z1112,Z1112⟩,⟨Z2021,(R Z7097 u92 92),Z2021,Z2021⟩,⟨(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R Z7735 u92 92),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3208 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z443 65),Z4947,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1239,Z5755,Z1239,Z1239⟩,⟨Z2242,(R (R Z7297 u16 16) u92 92),Z2242,Z2242⟩,Z3589⟩,⟨⟨(R Z748 u16 16),(R Z5095 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u26 Z1417 26),(R (R Z6769 u16 16) u92 92),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u49 Z2525 49),Z7411,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z4074⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4554,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,Z5295,Z1007,Z1007⟩,⟨(R u107 Z1819 107),Z6964,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7601,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z330,(R (R Z4815 u87 87) u93 93),Z330,Z330⟩,⟨Z1135,(R Z5522 u87 87),Z1135,Z1135⟩,⟨(R u56 Z2066 56),Z7164,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3325,Z7784,Z3325,Z3325⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4976 u87 87),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1308 26),Z6009,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2274 107),(R Z7323 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3654⟩,⟨⟨Z810,(R Z5132 u78 78),Z810,Z810⟩,⟨Z1468,Z6802,Z1468,Z1468⟩,⟨Z2575,Z7432,Z2575,Z2575⟩,(R Z4152 u78 78)⟩⟩,⟨⟨⟨Z163,Z4664,Z163,Z163⟩,⟨Z1038,(R Z5337 u87 87),Z1038,Z1038⟩,⟨Z1875,Z6988,Z1875,Z1875⟩,⟨Z2999,(R Z7648 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z363,Z4862,Z363,Z363⟩,⟨Z1155,(R Z5578 u87 87),Z1155,Z1155⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7196,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3451⟩,⟨⟨Z579,Z5018,Z579,Z579⟩,⟨(R u26 Z1324 26),Z6314,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u45 Z2330 45),(R Z7348 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3724⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1533,Z6849,Z1533,Z1533⟩,⟨Z2648,Z7455,Z2648,Z2648⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4358,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,Z5217,Z959,Z959⟩,⟨Z1625,(R Z6919 u16 16),Z1625,Z1625⟩,⟨(R Z2731 u125 125),Z7531,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z192,(R (R Z4754 u78 78) u87 87),Z192,Z192⟩,⟨Z1100,(R Z5428 u87 87),Z1100,Z1100⟩,⟨(R u102 Z1981 102),(R Z7055 u16 16),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z3092,Z7700,Z3092,Z3092⟩⟩,⟨⟨Z396,Z4922,Z396,Z396⟩,⟨(R u56 Z1210 56),(R Z5712 u93 93),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u43 Z2225 43),Z7246,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3540⟩,⟨⟨(R u45 Z634 45),(R (R Z5074 u78 78) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1397,Z6722,Z1397,Z1397⟩,⟨(R u113 Z2511 113),(R Z7388 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3889⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4496,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,(R Z5263 u93 93),Z995,Z995⟩,⟨Z1731,Z6941,Z1731,Z1731⟩,⟨(R u56 Z2847 56),Z7583,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u102 Z283 102),Z4781,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1123,Z5468,Z1123,Z1123⟩,⟨Z2032,Z7110,Z2032,Z2032⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7743 u92 92),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z459,(R Z4955 u93 93),Z459,Z459⟩,⟨(R (R Z1249 u87 87) u120 120),Z5769,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u43 Z2246 43),(R Z7301 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3614⟩,⟨⟨Z753,(R (R Z5103 u78 78) u87 87),Z753,Z753⟩,⟨Z1423,Z6779,Z1423,Z1423⟩,⟨(R u49 Z2529 49),Z7415,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4566,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z5313 u87 87),Z1016,Z1016⟩,⟨Z1841,Z6969,Z1841,Z1841⟩,⟨(R Z2942 u125 125),Z7613,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4823 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1140,(R (R Z5536 u87 87) u93 93),Z1140,Z1140⟩,⟨(R u102 Z2076 102),(R Z7177 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3359⟩,⟨⟨(R u43 Z522 43),Z4996,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1312 26),Z6182,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2278 107),(R Z7328 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3682⟩,⟨⟨Z820,(R (R Z5139 u78 78) u93 93),Z820,Z820⟩,⟨Z1488,Z6812,Z1488,Z1488⟩,⟨(R u113 Z2603 113),Z7438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z167,Z4697,Z167,Z167⟩,⟨Z1042,(R Z5363 u93 93),Z1042,Z1042⟩,⟨Z1884,(R Z6997 u92 92),Z1884,Z1884⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7654,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨Z372,Z4883,Z372,Z372⟩,⟨Z1160,(R Z5660 u93 93),Z1160,Z1160⟩,⟨Z2155,(R Z7205 u92 92),Z2155,Z2155⟩,Z3458⟩,⟨⟨(R Z590 u16 16),Z5037,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1328 26),Z6406,(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7354 u16 16) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R Z6885 u16 16),Z1572,Z1572⟩,⟨Z2669,Z7459,Z2669,Z2669⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4382 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z982,(R Z5225 u87 87),Z982,Z982⟩,⟨Z1654,(R Z6923 u16 16),Z1654,Z1654⟩,⟨(R u126 (R u102 Z2777 102) 126),Z7567,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4759 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1104,Z5447,Z1104,Z1104⟩,⟨(R (R u102 Z1990 102) u110 110),Z7069,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨(R Z3102 u92 92),Z7707,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z400,Z4927,Z400,Z400⟩,⟨(R u56 Z1216 56),(R Z5722 u93 93),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u107 Z2230 107),(R Z7253 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3564⟩,⟨⟨(R Z692 u16 16),(R Z5079 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1407 u92 92),Z6727,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2515 113),(R Z7393 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4516 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,Z5271,Z999,Z999⟩,⟨(R u102 Z1768 102),Z6947,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u56 Z2852 56),(R Z7589 u92 92),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4799 u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1127,Z5478,Z1127,Z1127⟩,⟨(R Z2044 u111 111),Z7123,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7757 u92 92),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4960,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1253 u120 120),Z5780,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2250 43),(R Z7307 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3618⟩,⟨⟨Z767,(R (R Z5108 u78 78) u87 87),Z767,Z767⟩,⟨(R u26 Z1427 26),Z6784,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u113 Z2551 113),Z7421,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4571,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1022,Z5318,Z1022,Z1022⟩,⟨Z1856,Z6975,Z1856,Z1856⟩,⟨(R u26 Z2966 26),Z7634,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z351 u87 87),Z4844,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1145,(R Z5544 u87 87),Z1145,Z1145⟩,⟨Z2082,(R Z7183 u16 16),Z2082,Z2082⟩,Z3394⟩,⟨⟨(R u107 Z547 107),(R Z5003 u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u26 Z1316 26),(R Z6242 u16 16),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 Z2306 45),(R Z7334 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3707⟩,⟨⟨(R Z824 u78 78),(R (R Z5145 u78 78) u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u26 Z1520 26),Z6822,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2613 113),(R Z7444 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4196⟩⟩,⟨⟨⟨Z176,(R Z4733 u78 78),Z176,Z176⟩,⟨Z1065,Z5376,Z1065,Z1065⟩,⟨Z1888,Z7003,Z1888,Z1888⟩,⟨(R u127 (R u107 Z3042 107) 127),Z7667,(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨Z381,Z4895,Z381,Z381⟩,⟨Z1164,Z5667,Z1164,Z1164⟩,⟨Z2197,Z7218,Z2197,Z2197⟩,Z3464⟩,⟨⟨Z602,Z5048,Z602,Z602⟩,⟨(R u26 Z1333 26),Z6458,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2479,(R (R Z7358 u16 16) u92 92),Z2479,Z2479⟩,Z3773⟩,⟨⟨Z906,Z5193,Z906,Z906⟩,⟨Z1577,Z6892,Z1577,Z1577⟩,⟨(R Z2676 u120 120),Z7492,(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4404 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,(R Z5247 u93 93),Z986,Z986⟩,⟨(R (R Z1674 u92 92) u128 128),Z6932,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u56 Z2797 56),Z7571,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4765 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1108,(R Z5454 u93 93),Z1108,Z1108⟩,⟨(R (R u102 Z1995 102) u110 110),Z7077,(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R u45 Z3125 45),Z7714,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u1 Z414 1),Z4937,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u56 Z1220 56),(R Z5738 u93 93),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u107 Z2238 107),(R Z7293 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3572⟩,⟨⟨(R Z697 u16 16),(R Z5090 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1411 u92 92),Z6755,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2519 113),(R Z7401 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4534 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,Z5279,Z1003,Z1003⟩,⟨Z1781,Z6960,Z1781,Z1781⟩,⟨(R u56 Z2856 56),Z7597,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z310,Z4806,Z310,Z310⟩,⟨Z1131,Z5494,Z1131,Z1131⟩,⟨Z2056,Z7139,Z2056,Z2056⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7773,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z500,(R (R Z4968 u87 87) u93 93),Z500,Z500⟩,⟨(R (R Z1302 u90 90) u93 93),Z5838,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2270 107),(R Z7316 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3639⟩,⟨⟨(R Z775 u111 111),(R (R Z5127 u78 78) u93 93),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1431,Z6794,Z1431,Z1431⟩,⟨(R u113 Z2555 113),Z7428,(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z158,Z4596,Z158,Z158⟩,⟨Z1031,(R Z5328 u87 87),Z1031,Z1031⟩,⟨Z1862,Z6980,Z1862,Z1862⟩,⟨(R u126 Z2983 126),(R Z7643 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z356,(R Z4854 u93 93),Z356,Z356⟩,⟨Z1150,(R Z5566 u87 87),Z1150,Z1150⟩,⟨(R u102 Z2090 102),Z7190,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3433⟩,⟨⟨(R u107 Z557 107),Z5012,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u26 Z1320 26),Z6298,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u45 Z2311 45),(R (R Z7343 u16 16) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3715⟩,⟨⟨Z828,(R Z5152 u78 78),Z828,Z828⟩,⟨(R u26 Z1525 26),Z6831,(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2628,(R Z7449 u92 92),Z2628,Z2628⟩,Z4216⟩⟩,⟨⟨⟨Z181,(R Z4740 u93 93),Z181,Z181⟩,⟨(R Z1091 u87 87),Z5409,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7007,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z3056,Z7679,Z3056,Z3056⟩⟩,⟨⟨Z387,(R Z4909 u78 78),Z387,Z387⟩,⟨Z1172,Z5688,Z1172,Z1172⟩,⟨(R Z2204 u110 110),(R Z7228 u92 92),(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3496⟩,⟨⟨Z613,(R (R Z5062 u78 78) u93 93),Z613,Z613⟩,⟨Z1365,(R Z6550 u92 92),Z1365,Z1365⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R Z7364 u16 16),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,Z3830⟩,⟨⟨(R Z931 u90 90),Z5203,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1584,Z6905,Z1584,Z1584⟩,⟨(R Z2680 u120 120),Z7508,(R Z2680 u120 120),(R Z2680 u120 120)⟩,(R Z4316 u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26476 ok26476)
