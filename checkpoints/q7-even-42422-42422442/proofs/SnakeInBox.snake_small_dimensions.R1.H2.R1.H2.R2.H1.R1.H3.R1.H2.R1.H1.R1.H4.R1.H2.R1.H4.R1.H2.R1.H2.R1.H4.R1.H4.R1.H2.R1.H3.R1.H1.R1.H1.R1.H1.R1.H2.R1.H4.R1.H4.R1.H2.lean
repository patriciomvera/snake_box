import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s34885 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 8486322021408760414342) (lf 7822176171160722800656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047012361) (lf 8855301946572114755638) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 846770199440212004) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 92368641532038) (lf 3424633) (lf 92368641532038) (lf 92368641532038)) (node (lf 130304007577765) (lf 8264898036627138740254) (lf 130304007577765) (lf 130304007577765)) (node (lf 132505178595473) (lf 9150539936938691559502) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 16376103028) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10035389090457605750792) (lf 1008913530189774888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1548437) (lf 102265856147496) (lf 1548437) (lf 1548437)) (node (lf 2056395) (lf 8560027915313891016712) (lf 2056395) (lf 2056395)) (lf 16712130793)) (node (node (lf 10671579275) (lf 954865386523361338) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 9150539918246993887276) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443580645) (lf 130851414065166) (lf 16443580645) (lf 16443580645)) (lf 3326223))) (node (node (node (lf 1597587) (lf 3457359) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 116557896908816) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 9372026953419035902006) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 8560081975002093977638) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 102265185058846) (lf 62125695672337) (lf 62125695672337)) (node (lf 134704738771141) (lf 9150666047623862812768) (lf 134704738771141) (lf 134704738771141)) (lf 68727329415253)) (node (node (lf 114909770817677) (lf 1116987276527599660) (lf 114909770817677) (lf 114909770817677)) (node (lf 12282388647) (lf 7084387486198430908456) (lf 12282388647) (lf 12282388647)) (node (lf 2072797) (lf 104462731952136) (lf 2072797) (lf 2072797)) (lf 17114816747)) (node (node (lf 88521357615255) (lf 954868685058244672) (lf 88521357615255) (lf 88521357615255)) (node (lf 140200686117047) (lf 131953610063926) (lf 140200686117047) (lf 140200686117047)) (node (lf 16577798375) (lf 104463537258516) (lf 16577798375) (lf 16577798375)) (lf 3473693))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 15637749897) (lf 7822257235954015617040) (lf 15637749897) (lf 15637749897)) (node (lf 1695823) (lf 9150539925943575281722) (lf 1695823) (lf 1695823)) (node (lf 140203907735759) (lf 134151828045866) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789811215) (lf 878307490117713936) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030833297) (lf 9371765731446508404766) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777863) (lf 122609506451536) (lf 1777863) (lf 1777863)) (lf 136905641205973)) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 136352328237224) (lf 9150593959243499175976) (lf 136352328237224) (lf 136352328237224)) (node (lf 1013431976714764496) (lf 6494019602851450667020) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054703804)) (node (node (lf 123158188531870) (lf 1144030866671910996) (lf 123158188531870) (lf 123158188531870)) (node (lf 175926223028272) (lf 136352327729216) (lf 175926223028272) (lf 175926223028272)) (node (lf 7584161833) (lf 11141382182) (lf 7584161833) (lf 7584161833)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 9371900831738748370960) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 9298086860234290741312) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 12752224318) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 927828394321764486) (lf 954870333990141982) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11289920815357025861650) (lf 8265096195010743402526) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 761883) (lf 13959323728) (lf 761883) (lf 761883)) (lf 16712130803)) (node (node (lf 10671546503) (lf 17046683715) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 139649520484396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892515) (lf 81373390077966) (lf 1892515) (lf 1892515)) (lf 1148553160883421374)) (node (node (lf 10773348923200854310916) (lf 6198817656675055681552) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 139653010145376) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1540256) (lf 7315742763) (lf 7315742763)) (lf 3277107)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 9371702673355143708688) (lf 22542605918217) (lf 22542605918217)) (node (lf 7047094281) (lf 7822347328837284118582) (lf 7047094281) (lf 7047094281)) (node (lf 13429788193594314358828) (lf 8560081973902582349860) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033271307) (lf 3539321) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 9371702681051725103134) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353681) (lf 9372026966613175435342) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 129756331606096) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97316511015053) (lf 1116999921246863400) (lf 97316511015053) (lf 97316511015053)) (node (lf 2007189) (lf 123156577386536) (lf 2007189) (lf 2007189)) (node (lf 1810525) (lf 846773496096096264) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 837756402512576650) (lf 1080966172666970147) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956087) (lf 9298167914032467279916) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906676933) (lf 103364831641620) (lf 15906676933) (lf 15906676933)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 11342766217) (lf 138548129792016) (lf 11342766217) (lf 11342766217)) (node (lf 14027366541) (lf 7600923351756606799930) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 846773498377797674) (lf 1957999) (lf 1957999))) (node (node (lf 1140957189) (lf 3539327) (lf 1140957189) (lf 1140957189)) (node (lf 62126769446929) (lf 123155906297886) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002018649834406036) (lf 9372081019704308629600) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 68727329300565)) (node (node (lf 114910844559497) (lf 12214255651) (lf 114910844559497) (lf 114910844559497)) (node (lf 16577388711) (lf 9150422822457658785832) (lf 16577388711) (lf 16577388711)) (node (lf 778271) (lf 846754804666581004) (lf 778271) (lf 778271)) (lf 9372081034555501134010)) (node (node (lf 105014166282383) (lf 1008913531800387648) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551866527) (lf 105565599039546) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047)) (lf 3408159))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 9297996761853464100880) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465414) (lf 9298167921729048674362) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374758) (lf 1044938479454978096) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9961593089371192508422) (lf 1134996725959720976) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132504104607889) (lf 9150422816960100646942) (lf 132504104607889) (lf 132504104607889)) (node (lf 2023635) (lf 1826976) (lf 2023635) (lf 2023635)) (lf 16980549861)) (node (node (lf 696341) (lf 15033983072) (lf 696341) (lf 696341)) (node (lf 11585104751532957843482) (lf 9298275998224501112872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 8707655913298387664908) (lf 843877) (lf 843877)) (lf 1139544861982818492)) (node (node (lf 303139) (lf 1135030259721961539) (lf 303139) (lf 303139)) (node (lf 106115691421857) (lf 123159127523406) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789404841) (lf 11409817642) (lf 132506789404841) (lf 132506789404841)) (lf 3195179))) (node (node (node (lf 73735) (lf 3342701) (lf 73735) (lf 73735)) (node (lf 59926672416781) (lf 9371954874934276915216) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192783) (lf 9150539929242110165056) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 13154877508) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26939175854093) (lf 1116999920575774750) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 9371900839435329765406) (lf 16308953267) (lf 16308953267)) (node (lf 1007691) (lf 78074452492296) (lf 1007691) (lf 1007691)) (lf 17114783987)) (node (node (lf 153933104447496) (lf 864791194952532022) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953559227) (lf 9150404810258172526636) (lf 12953559227) (lf 12953559227)) (node (lf 1990851) (lf 10738581518) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 11611185285) (lf 6862900443329807499280) (lf 11611185285) (lf 11611185285)) (node (lf 11953940565910645915652) (lf 138555109113976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 1044949473497514064) (lf 16846266603) (lf 16846266603)) (lf 3424567)))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 8264916043329066860560) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477237857751449608) (lf 8265096208204882935862) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16980484331) (lf 936852087592583204) (lf 16980484331) (lf 16980484331))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 7600833264370896437278) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 9298167936022699835476) (lf 1745107) (lf 1745107)) (node (lf 1085497268139327664) (lf 134156391448686) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114908697059465) (lf 819749693805658147) (lf 114908697059465) (lf 114908697059465)) (node (lf 1499191) (lf 139649252048936) (lf 1499191) (lf 1499191)) (node (lf 8389369941) (lf 96766150443016) (lf 8389369941) (lf 8389369941)) (lf 8523833459)) (node (node (lf 156136825372684) (lf 1116994973108994106) (lf 156136825372684) (lf 156136825372684)) (node (lf 69823216705567) (lf 9372026947921477763116) (lf 69823216705567) (lf 69823216705567)) (node (lf 15369543845) (lf 10738630676) (lf 15369543845) (lf 15369543845)) (lf 3408153))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (node (lf 97318121808009) (lf 7600878292670588829712) (lf 97318121808009) (lf 97318121808009)) (node (lf 15906414733) (lf 9150449853951027707962) (lf 15906414733) (lf 15906414733)) (node (lf 69826572574799) (lf 936852087995236394) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940491) (lf 9664225296) (lf 9731940491) (lf 9731940491)) (node (lf 11216124835161333661712) (lf 139648580960286) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 974931) (lf 9372081032898448162936) (lf 974931) (lf 974931)) (lf 139104933028083)) (node (node (lf 7674638247921714299016) (lf 12482797626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 2039991) (lf 8855301938875533361192) (lf 2039991) (lf 2039991)) (node (lf 1826975) (lf 765699906978791436) (lf 1826975) (lf 1826975)) (lf 1711436586065756268)) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371810785588751548574) (lf 131953878499386) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9076870068535266164902) (lf 792723705108496420) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 1053936882281627786) (lf 8855301925681393827856) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644899552838074382) (lf 9372026955618059157562) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 12617908272) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113809185431687) (lf 10940039198) (lf 113809185431687) (lf 113809185431687)) (node (lf 1080969475564863632) (lf 7822284265248361283614) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 2023575) (lf 14966669354) (lf 2023575) (lf 2023575)) (lf 2023543)) (node (node (lf 1237015) (lf 16643981347) (lf 1237015) (lf 1237015)) (node (lf 103916399648939) (lf 102266124582956) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892581) (lf 1044938477039058956) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 12953559201) (lf 123159530176596) (lf 12953559201) (lf 12953559201)) (node (lf 1117024664621465828) (lf 11812470832) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3178801))) (node (node (node (lf 2751602697) (lf 3441009) (lf 2751602697) (lf 2751602697)) (node (lf 97318390292621) (lf 9298275985030361579536) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223377) (lf 9371954901322555981888) (lf 6510223377) (lf 6510223377)) (node (lf 13577312604388730732592) (lf 13960183888) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 44533509398543) (lf 13087604776) (lf 44533509398543) (lf 44533509398543)) (node (lf 1548467) (lf 9150666011339979096094) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 792721504474628104) (lf 1810643) (lf 1810643)) (lf 16577781943)) (node (node (lf 18790645768) (lf 1008913531129298998) (lf 18790645768) (lf 18790645768)) (node (lf 16980091067) (lf 8264979109117012951084) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 882808890587643918) (lf 7047258149) (lf 7047258149)) (lf 3326211)) (node (node (lf 10846928731713944436742) (lf 8855148803294062952464) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1026937276495052932) (lf 7822257256844736544822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943819) (lf 1071984265401319528) (lf 16040943819) (lf 16040943819)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 9371720687753653223440) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328513094792527882) (lf 9371900852629469298742) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507057823917) (lf 114360215797796) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 9150359766565317345310) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 9372026969911710318676) (lf 1744981) (lf 1744981)) (lf 9224480056519836713138)) (node (node (lf 88520417976457) (lf 954870334929666092) (lf 88520417976457) (lf 88520417976457)) (node (lf 11437512784544503578646) (lf 8264961092519480180776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843421) (lf 1044938476770623496) (lf 1843421) (lf 1843421)) (lf 16980599027)) (node (node (lf 10551960965571011592206) (lf 1144016568389754938) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691405495) (lf 105565330604086) (lf 106115691405495) (lf 106115691405495)) (node (lf 7449927719) (lf 96766955749396) (lf 7449927719) (lf 7449927719)) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 9297978747454954586128) (lf 128104447385737) (lf 128104447385737)) (node (lf 1062963874826322060) (lf 8855364999165921312826) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 13503521126143666995278) (lf 12617859114) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 11610988677) (lf 878304191582781456) (lf 11610988677) (lf 11610988677)) (node (lf 97318390276241) (lf 7822239229252087496734) (lf 97318390276241) (lf 97318390276241)) (node (lf 974871) (lf 14966423564) (lf 974871) (lf 974871)) (lf 16443662549)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (node (lf 1581225) (lf 8855392010868080934952) (lf 1581225) (lf 1581225)) (node (lf 193520556818524) (lf 6272631652368769122316) (lf 193520556818524) (lf 193520556818524)) (lf 1711436585663037532)) (node (node (lf 123708011454623) (lf 1117009268907638868) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 113262583201856) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642341) (lf 1098968479770247204) (lf 66528037642341) (lf 66528037642341)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3342691) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 8855364976076177129488) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297862) (lf 7822347334334842257472) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946225) (lf 129754184122416) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 711647915559436422) (lf 819741998096760862) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 32439284424723) (lf 9371810767442782191646) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711950553) (lf 1540179) (lf 16711950553) (lf 16711950553)) (lf 8523800691)) (node (node (lf 450583) (lf 16912769148) (lf 450583) (lf 450583)) (node (lf 105015911211163) (lf 123156845821996) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (lf 140204578824383)) (node (node (lf 10773096719422698307588) (lf 1144046255204073539) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1597507) (lf 139652204838996) (lf 1597507) (lf 1597507)) (node (lf 1117024664621465768) (lf 107764757299268) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3326257))) (node (node (node (lf 756683911430455428) (lf 3228021) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884139) (lf 6715371534432717832222) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948559) (lf 9298276011418640646208) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 1071986466303623276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44533509398537) (lf 954870334661230632) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685041829) (lf 9372062969021915398174) (lf 12685041829) (lf 12685041829)) (node (lf 2056415) (lf 10738532360) (lf 2056415) (lf 2056415)) (lf 206716307161204)) (node (node (lf 221195) (lf 1144021519950659638) (lf 221195) (lf 221195)) (node (lf 139101174472877) (lf 9150512896649229615148) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852564549) (lf 12617629710) (lf 7852564549) (lf 7852564549)) (lf 3195149)) (node (node (lf 100616656707719) (lf 92368640737296) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 9297996782744185028662) (lf 13893165191) (lf 13893165191)) (node (lf 1941613) (lf 16375873652) (lf 1941613) (lf 1941613)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 8264898028930557345808) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047094341) (lf 9150449851752004452406) (lf 7047094341) (lf 7047094341)) (node (lf 13429788193594314408036) (lf 8707628904894762926116) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92368641532036) (lf 3449251) (lf 92368641532036) (lf 92368641532036)) (node (lf 103915728511117) (lf 8855193846986918133790) (lf 103915728511117) (lf 103915728511117)) (node (lf 16175079633) (lf 9298113889528636407886) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 127556503011396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10035389090457605734408) (lf 1080956280485314600) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 2007229) (lf 105564391079976) (lf 2007229) (lf 2007229)) (node (lf 1663131) (lf 6494001586253917896712) (lf 1663131) (lf 1663131)) (lf 16712114409)) (node (node (lf 12550660251) (lf 954870335869190202) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 9371900847131911159852) (lf 35738356244511) (lf 35738356244511)) (node (lf 15638241477) (lf 738678309751390228) (lf 15638241477) (lf 15638241477)) (lf 3375377))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 123154966773776) (lf 11879653543) (lf 11879653543)) (node (lf 15906463941) (lf 9298276005921082507318) (lf 15906463941) (lf 15906463941)) (node (lf 15906676909) (lf 855787294433984550) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 105563719991326) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 9372026976508780085344) (lf 134704470204565) (lf 134704470204565)) (lf 68727597867109)) (node (node (lf 114910844559501) (lf 1116987273641484332) (lf 114910844559501) (lf 114910844559501)) (node (lf 12819292327) (lf 7822257249148155150376) (lf 12819292327) (lf 12819292327)) (node (lf 794719) (lf 114358336749576) (lf 794719) (lf 794719)) (lf 17114816699)) (node (node (lf 88521357615247) (lf 954868679756505152) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200686117023) (lf 136351656640566) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257863) (lf 9002893894868871446548) (lf 15638257863) (lf 15638257863)) (lf 3490077))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 8560081976655523119240) (lf 8264979093723850162192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61028331806735) (lf 9371900854828492554298) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485263) (lf 855787295105073200) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 43432789794827) (lf 1008895936393117712) (lf 43432789794827) (lf 43432789794827)) (node (lf 106114751733905) (lf 7084387480700872769566) (lf 106114751733905) (lf 106114751733905)) (node (lf 2023641) (lf 1310803) (lf 2023641) (lf 2023641)) (lf 16712114405)) (node (node (lf 172051) (lf 15033172003) (lf 172051) (lf 172051)) (node (lf 1531963) (lf 9298167911833444024360) (lf 1531963) (lf 1531963)) (node (lf 8302034753247350751392) (lf 846770197829599244) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054572732)) (node (node (lf 1008911880453079184) (lf 1080987068958376032) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 21475369008) (lf 138551351017536) (lf 21475369008) (lf 21475369008)) (node (lf 8121032745) (lf 792727003643379754) (lf 8121032745) (lf 8121032745)) (lf 3309863))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 8855446040869469945872) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223439) (lf 9371873836529263165504) (lf 6510223439) (lf 6510223439)) (node (lf 62129722695729) (lf 936856487249707076) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 927828394254614662) (lf 1008895937332641822) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319406406267060242) (lf 8855392005370522796062) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 680011) (lf 15972810835) (lf 680011) (lf 680011)) (lf 17114800375)) (node (node (lf 12282224791) (lf 17047249022) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150619963546) (lf 6863008545114027376684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990891) (lf 103364831592462) (lf 1990891) (lf 1990891)) (lf 9408965512754617893054)) (node (node (lf 11611218085) (lf 6346391609265000529936) (lf 11611218085) (lf 11611218085)) (node (lf 1630403) (lf 136355548954736) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 12751994942) (lf 7449960523) (lf 7449960523)) (lf 3309875)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 94567664025616) (lf 57727112241189) (lf 57727112241189)) (node (lf 1477237857751449668) (lf 8265069186607118663734) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 139104396091627) (lf 8707655926492527198244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2885804043) (lf 3187075) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884109) (lf 94568603549726) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670224) (lf 9298276019115222040654) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8892402629997261095088) (lf 130855843250256) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114908697059469) (lf 1135014319756378152) (lf 114908697059469) (lf 114908697059469)) (node (lf 16443220117) (lf 131952670539816) (lf 16443220117) (lf 16443220117)) (node (lf 6510321749) (lf 7010555456314998652936) (lf 6510321749) (lf 6510321749)) (lf 8523849851)) (node (node (lf 156132396138508) (lf 1080966176089964602) (lf 156132396138508) (lf 156132396138508)) (node (lf 69823350956063) (lf 9371954890327439704108) (lf 69823350956063) (lf 69823350956063)) (node (lf 15906676901) (lf 936836693356052500) (lf 15906676901) (lf 15906676901)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 15637749927) (lf 139647641436176) (lf 15637749927) (lf 15637749927)) (node (lf 15906513037) (lf 7822284280641524072506) (lf 15906513037) (lf 15906513037)) (node (lf 69826572574827) (lf 8707655929791062081578) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3020038157) (lf 136352529055779) (lf 3020038157) (lf 3020038157)) (node (lf 11215908654132547092496) (lf 131951999451166) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 9298276037806919712880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 13724936103172250681444)) (node (node (lf 114910844690577) (lf 12215148598) (lf 114910844690577) (lf 114910844690577)) (node (lf 9076653868811560468630) (lf 9297996775047603634216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 846758103201513484) (lf 1843423) (lf 1843423)) (lf 2072701)) (node (node (lf 8191075032088930599054) (lf 1080969471201927232) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 113262180548666) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911015) (lf 130851816718356) (lf 16040911015) (lf 16040911015)) (lf 3440927))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 9371783738148436525072) (lf 129205167038635) (lf 129205167038635)) (node (lf 100948774286038799349235726) (lf 9371954898024021098554) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796814) (lf 1062952877964492848) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 87420906365067) (lf 1135014318145765392) (lf 87420906365067) (lf 87420906365067)) (node (lf 864788446778294416) (lf 9297996769550045495326) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728663) (lf 116011094540324) (lf 1728663) (lf 1728663)) (lf 16980549845)) (node (node (lf 14295408787) (lf 16107044899) (lf 14295408787) (lf 14295408787)) (node (lf 11585104749883086422042) (lf 9372062974519473537064) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 876645) (lf 96766418878476) (lf 876645) (lf 876645)) (lf 2089087)) (node (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 12953575601) (lf 131955220676686) (lf 12953575601) (lf 12953575601)) (node (lf 136905372803301) (lf 103365905481776) (lf 136905372803301) (lf 136905372803301)) (lf 3244331))) (node (node (node (lf 1140924421) (lf 3162479) (lf 1140924421) (lf 1140924421)) (node (lf 59926403915789) (lf 9150666003643397701648) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 9298113881832055013440) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225344864161882050265136) (lf 1044949475376562256) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 44531361898509) (lf 1134996726899245086) (lf 44531361898509) (lf 44531361898509)) (node (lf 12550824083) (lf 8855446048566051340318) (lf 12550824083) (lf 12550824083)) (node (lf 614427) (lf 720657313366704136) (lf 614427) (lf 614427)) (lf 16577880247)) (node (node (lf 18790662164) (lf 878307492667850806) (lf 18790662164) (lf 18790662164)) (node (lf 106115557187757) (lf 9297978762848117375020) (lf 106115557187757) (lf 106115557187757)) (node (lf 8929278100447367282850) (lf 846766899428884494) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260675)) (node (node (lf 15369347237) (lf 7084261372214724771856) (lf 15369347237) (lf 15369347237)) (node (lf 15369674949) (lf 139654620758136) (lf 15369674949) (lf 15369674949)) (node (lf 15906726091) (lf 1062963872007028816) (lf 15906726091) (lf 15906726091)) (lf 3506487)))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 8855211853688846254096) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477237857751433224) (lf 8855392018564662329398) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 15906726061) (lf 1044938478649671716) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 7822194193255813709854) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728707) (lf 9371954912317672259668) (lf 1728707) (lf 1728707)) (lf 7852679219)) (node (node (lf 97317584773263) (lf 837764099630121004) (lf 97317584773263) (lf 97317584773263)) (node (lf 34638307680295) (lf 6863008542915004121128) (lf 34638307680295) (lf 34638307680295)) (node (lf 761941) (lf 855787292420718600) (lf 761941) (lf 761941)) (lf 8523833451)) (node (node (lf 1279072873453092876) (lf 1116999922454822970) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823216672799) (lf 9298276000423524368428) (lf 69823216672799) (lf 69823216672799)) (node (lf 9003074085041038983332) (lf 846770198366470164) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424537))) (node (node (node (lf 4630814725) (lf 3473751) (lf 4630814725) (lf 4630814725)) (node (lf 128104984289445) (lf 8264961079325340647440) (lf 128104984289445) (lf 128104984289445)) (node (lf 15906611341) (lf 9298023806540972556346) (lf 15906611341) (lf 15906611341)) (node (lf 69826438324303) (lf 1044938479052324906) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 95117487743109) (lf 13087408144) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333628944) (lf 6863008537417445982238) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 679959) (lf 855758701561626632) (lf 679959) (lf 679959)) (lf 16712114419)) (node (node (lf 7674638256168252850316) (lf 13087752250) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12953510057) (lf 9150449844055423057960) (lf 12953510057) (lf 12953510057)) (node (lf 1843297) (lf 792721504743063564) (lf 1843297) (lf 1843297)) (lf 1711436586065756252)) (node (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287689374) (lf 136351925076026) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1908841) (lf 103365100175396) (lf 1908841) (lf 1908841)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 9150449830861283524624) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 9298276008120105762874) (lf 131405666967695) (lf 131405666967695)) (node (lf 1974385) (lf 107763951239216) (lf 1974385) (lf 1974385))) (node (node (lf 113810124972175) (lf 13087522846) (lf 113810124972175) (lf 113810124972175)) (node (lf 1080969475564830864) (lf 8855301933377975222302) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798002143725928598) (lf 116011228954686) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523817079)) (node (node (lf 188435) (lf 16644333688) (lf 188435) (lf 188435)) (node (lf 103916399583387) (lf 105564659515436) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925349) (lf 1062952875548573708) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550)) (node (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 106115557105825) (lf 131955623329876) (lf 106115557105825) (lf 106115557105825)) (node (lf 9150666052579048063144) (lf 103366039699506) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3211569))) (node (node (node (lf 335881) (lf 3457393) (lf 335881) (lf 335881)) (node (lf 130304007577771) (lf 9372062961325334003728) (lf 130304007577771) (lf 130304007577771)) (node (lf 7583965201) (lf 9150666030031676768320) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 1062977068025610344) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 26939175837705) (lf 878301994170105896) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466533) (lf 9298239963929923944478) (lf 1466533) (lf 1466533)) (node (lf 1810635) (lf 103364831543304) (lf 1810635) (lf 1810635)) (lf 9372063017957968363702)) (node (node (lf 1269787) (lf 1080971125167358006) (lf 1269787) (lf 1269787)) (node (lf 139100906021037) (lf 8855274919476792344620) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852630117) (lf 936852086116188174) (lf 7852630117) (lf 7852630117)) (lf 3350935)) (node (node (lf 10847144912192706764834) (lf 9150296708473952649232) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 647239) (lf 8264979114614571089974) (lf 647239) (lf 647239)) (node (lf 16040943787) (lf 15570567272) (lf 16040943787) (lf 16040943787)) (lf 3162431)))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 1335435) (lf 1335435)) (node (lf 97318121824421) (lf 100065222246416) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695947) (lf 9150593966940080570422) (lf 1695947) (lf 1695947)) (node (lf 16980517101) (lf 127554355527716) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 35737416605737) (lf 9297933719155262193694) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327135043605) (lf 9298276022413756923988) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 97316510998665) (lf 1008900885470511148) (lf 97316510998665) (lf 97316510998665)) (node (lf 11437512780695877238806) (lf 9150404808059149271080) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16980386013) (lf 1071960074534895624) (lf 16980386013) (lf 16980386013)) (lf 16980599019)) (node (node (lf 10551960982613777399830) (lf 1144021520219095098) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691405471) (lf 113261912113206) (lf 106115691405471) (lf 106115691405471)) (node (lf 7986798631) (lf 1044938477575929876) (lf 7986798631) (lf 7986798631)) (lf 3375389))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 11879653513) (lf 9371765723749927010320) (lf 11879653513) (lf 11879653513)) (node (lf 1062970472298791052) (lf 9298086856935755857978) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 140203907735787) (lf 107763548586026) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774698310208405636) (lf 864770297587589136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833321) (lf 8264961087021922041886) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422855913029654) (lf 104464342736958) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 139104933028069)) (node (node (lf 3422773267) (lf 13826023502) (lf 3422773267) (lf 3422773267)) (node (lf 2040001) (lf 9150539916047970631720) (lf 2040001) (lf 2040001)) (node (lf 193520556818512) (lf 6493992581253686394892) (lf 193520556818512) (lf 193520556818512)) (lf 139105067180221)) (node (node (lf 123708011454609) (lf 1135023667417153620) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 116561118134336) (lf 175926223028272) (lf 175926223028272)) (node (lf 7584161893) (lf 11007164452) (lf 7584161893) (lf 7584161893)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3178857) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 9150512881256066826256) (lf 26941055131661) (lf 26941055131661)) (node (lf 8191291231262545068174) (lf 8265069192104676802624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 130853695766576) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600770206283894702214) (lf 878301993499017246) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 63225878470707) (lf 7822347315643144585246) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354476007636) (lf 1728700) (lf 136354476007636) (lf 136354476007636)) (lf 7986896951)) (node (node (lf 3691241495) (lf 16913031292) (lf 3691241495) (lf 3691241495)) (node (lf 138001528610987) (lf 131952938975276) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (lf 1148555360443678942)) (node (node (lf 10773348923201055662114) (lf 1144046259834699888) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 565315) (lf 131956428636256) (lf 565315) (lf 565315)) (node (lf 1117024664621449384) (lf 127555966599272) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162419))) (node (node (node (lf 79174032212100) (lf 3252619) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 6862945487022662680606) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448465) (lf 9372062987713613070400) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074417) (lf 1099008064067895404) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10035244958226898321416) (lf 1008898681950502947) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12685041813) (lf 9372080983420424912926) (lf 12685041813) (lf 12685041813)) (node (lf 1826971) (lf 6125057697579801018376) (lf 1826971) (lf 1826971)) (lf 1693419988264583272)) (node (node (lf 483355) (lf 864793387331960867) (lf 483355) (lf 483355)) (node (lf 16980091053) (lf 9371873825534146887724) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 114358739402766) (lf 7852564517) (lf 7852564517)) (lf 3293453)) (node (node (lf 819747502366670982) (lf 6715371526736136437776) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503777927) (lf 9371783759039157452854) (lf 15503777927) (lf 15503777927)) (node (lf 68727060930667) (lf 6494001601647080685604) (lf 68727060930667) (lf 68727060930667)) (lf 3375425))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 8855193839290336739344) (lf 1384489) (lf 1384489)) (node (lf 5436383241) (lf 9298023804341949300790) (lf 5436383241) (lf 5436383241)) (node (lf 13429734148749317144620) (lf 93469494558756) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 130304812916909) (lf 9150341752166807830558) (lf 130304812916909) (lf 130304812916909)) (node (lf 15101206673) (lf 9150666037728258162766) (lf 15101206673) (lf 15101206673)) (node (lf 132506789224625) (lf 130855037943876) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 79724190736521) (lf 1080956277062393896) (lf 79724190736521) (lf 79724190736521)) (node (lf 1351829) (lf 113260972589096) (lf 1351829) (lf 1351829)) (node (lf 2056347) (lf 8560036922513145774088) (lf 2056347) (lf 2056347)) (lf 16712016089)) (node (node (lf 12550627475) (lf 1008908582051905594) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 8855446056262632734764) (lf 69823350956091) (lf 69823350956091)) (node (lf 15638241445) (lf 765699907515662356) (lf 15638241445) (lf 15638241445)) (lf 3408145))) (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 97318121824393) (lf 131951059927056) (lf 97318121824393) (lf 97318121824393)) (node (lf 13624713357) (lf 9372062982216054931510) (lf 13624713357) (lf 13624713357)) (node (lf 16980484269) (lf 12617826342) (lf 16980484269) (lf 16980484269))) (node (node (lf 1140957195) (lf 3473791) (lf 1140957195) (lf 1140957195)) (node (lf 62126769446953) (lf 113260301500446) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406084) (lf 9298276029010826690656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727597867093)) (node (node (lf 97317584773257) (lf 1116999921515298860) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819292311) (lf 8264979106917989695528) (lf 12819292311) (lf 12819292311)) (node (lf 778319) (lf 127552476479496) (lf 778319) (lf 778319)) (lf 16846315707)) (node (node (lf 88521357582479) (lf 954870336271843392) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 138550679928886) (lf 105015911309471) (lf 105015911309471)) (node (lf 15638257831) (lf 8560226080294565445652) (lf 15638257831) (lf 15638257831)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 8855274904083629555728) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 8855446063959214129210) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452495) (lf 882808892869345328) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 43432789794823) (lf 1080971122617221136) (lf 43432789794823) (lf 43432789794823)) (node (lf 132504104607913) (lf 8264979101420431556638) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777815) (lf 1728672) (lf 1777815) (lf 1777815)) (lf 16712114389)) (node (node (lf 5704425491) (lf 15033720928) (lf 5704425491) (lf 5704425491)) (node (lf 34638576115755) (lf 9371954888128416448552) (lf 34638576115755) (lf 34638576115755)) (node (lf 1013431976714764448) (lf 8707628891700623392780) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548160517701820)) (node (node (lf 1008911880453079184) (lf 1117015865977405536) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575613) (lf 139650862661696) (lf 12953575613) (lf 12953575613)) (node (lf 108807751488355205487820840) (lf 103365502828586) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326247))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 9150593946049359642640) (lf 26941055082509) (lf 26941055082509)) (node (lf 7583965263) (lf 8265096213702441074752) (lf 7583965263) (lf 7583965263)) (node (lf 62129722499121) (lf 1044942878306795588) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 9150539910550412492830) (lf 12550856883) (lf 12550856883)) (node (lf 1007699) (lf 846753704886501384) (lf 1007699) (lf 1007699)) (lf 16712130791)) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 9224218816401005428890) (lf 7600878308063751618604) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925315) (lf 1044923084010487822) (lf 1925315) (lf 1925315)) (lf 3162371)) (node (node (lf 11342749829) (lf 86871082516496) (lf 11342749829) (lf 11342749829)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 1062957274937262148) (lf 7449960491) (lf 7449960491)) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3375433) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 6715389541134645952528) (lf 26940786663433) (lf 26940786663433)) (node (lf 1477224662940811272) (lf 8855364996966898057270) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16175177963) (lf 96768029491236) (lf 16175177963) (lf 16175177963))) (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 6936768500368374268044) (lf 6715389548831227346974) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 696403) (lf 9372062995410194464846) (lf 696403) (lf 696403)) (node (lf 1085498367919390896) (lf 130857453863016) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 88520417992841) (lf 11544059948) (lf 88520417992841) (lf 88520417992841)) (node (lf 16443023509) (lf 136350717116456) (lf 16443023509) (lf 16443023509)) (node (lf 8389402717) (lf 7674638242969750470664) (lf 8389402717) (lf 8389402717)) (lf 8389615723)) (node (node (lf 1279072873453092876) (lf 1080966172667043898) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 34638576148511) (lf 9150666019036560490540) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443547845) (lf 1044923084413141012) (lf 16443547845) (lf 16443547845)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 6863008529720864587792) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611397) (lf 8265006138411358617658) (lf 15906611397) (lf 15906611397)) (node (lf 69826572574823) (lf 96768432144426) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9887652990688889487364) (lf 9663963152) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124835161333661736) (lf 136350046027806) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 9003002017000365523092) (lf 9372063014101892137072) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13724918087124272316500)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1581239) (lf 9371783751342576058408) (lf 1581239) (lf 1581239)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (lf 68727732084845)) (node (node (lf 8191210140627843104918) (lf 1080971125838446656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 864796144299327646) (lf 116560715481146) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16577781927) (lf 134150351650836) (lf 16577781927) (lf 16577781927)) (lf 3473695))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 837764100167843978) (lf 7600923328666862616592) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100949364644900102929465358) (lf 9150666026733141884986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374734) (lf 1071960077219250224) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113809185431691) (lf 1144021517400522768) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564863656) (lf 9371783745845017919518) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 2023623) (lf 122608164306980) (lf 2023623) (lf 2023623)) (lf 16443547861)) (node (node (lf 14295408773) (lf 16107044931) (lf 14295408773) (lf 14295408773)) (node (lf 94905178124557991190806554) (lf 9372080988917983051816) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 876647) (lf 882808890453426188) (lf 876647) (lf 876647)) (lf 14093884496544902529118)) (node (node (lf 352291) (lf 1144037459110920227) (lf 352291) (lf 352291)) (node (lf 12953575585) (lf 136353267253326) (lf 12953575585) (lf 12953575585)) (node (lf 132506789388457) (lf 1044931881311469616) (lf 132506789388457) (lf 132506789388457)) (lf 3309867))) (node (node (node (lf 2751602697) (lf 3342703) (lf 2751602697) (lf 2751602697)) (node (lf 97318390292645) (lf 9298239956233342550032) (lf 97318390292645) (lf 97318390292645)) (node (lf 62127843434513) (lf 9371900858127027437632) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510795824) (lf 1062963873886077008) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175854089) (lf 1135014319085289502) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308986035) (lf 9298167906335885885470) (lf 16308986035) (lf 16308986035)) (node (lf 1007643) (lf 8781316786604770230280) (lf 1007643) (lf 1007643)) (lf 17114783975)) (node (node (lf 153933104447496) (lf 954870335600754742) (lf 153933104447496) (lf 153933104447496)) (node (lf 139101174472891) (lf 9371765739143089799212) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 846770197963816974) (lf 7315726437) (lf 7315726437)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 7600770206279531741200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295801989) (lf 139654889193596) (lf 14295801989) (lf 14295801989)) (node (lf 15906726059) (lf 13959954512) (lf 15906726059) (lf 15906726059)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3539273) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 9150359758868735950864) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 9150539923744552026166) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1062952877159186468) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 8264916051025648255006) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 9150666041026793046100) (lf 1990867) (lf 1990867)) (lf 16846332147)) (node (node (lf 114909770817679) (lf 878304193461829676) (lf 114909770817679) (lf 114909770817679)) (node (lf 30239992635415) (lf 7084369471799921393704) (lf 30239992635415) (lf 30239992635415)) (node (lf 1024093) (lf 882808890184990728) (lf 1024093) (lf 1024093)) (lf 8523833403)) (node (node (lf 156136825323532) (lf 1135014320964337722) (lf 156136825323532) (lf 156136825323532)) (node (lf 11732417495893935570974) (lf 9372062976718496792620) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 7449944167) (lf 93468420816916) (lf 7449944167) (lf 7449944167)) (lf 3473689))) (node (node (node (lf 9463472261) (lf 3490135) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 8855256889685120040976) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472298791108) (lf 9371810782835944980538) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 69826438291535) (lf 1062952877561839658) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 9731940485) (lf 878301992559493136) (lf 9731940485) (lf 9731940485)) (node (lf 91882494649641645356941328) (lf 7084369466302363254814) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 974919) (lf 1044909887320645640) (lf 974919) (lf 974919)) (lf 139104664576213)) (node (node (lf 7674638256168252850312) (lf 12885426211) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711688375) (lf 9371810772940340330536) (lf 16711688375) (lf 16711688375)) (node (lf 1585320401457348688) (lf 103364831576076) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1711436586065690716)) (node (node (lf 106113677910161) (lf 1008922877850550356) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019871287656606) (lf 138550948364346) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 66528037642343) (lf 882795697656070180) (lf 66528037642343) (lf 66528037642343)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578863022218) (lf 9298023783451228373008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 9372062984415078187066) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856946281) (lf 114361021104176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 113810124955787) (lf 819741997224189982) (lf 113810124955787) (lf 113810124955787)) (node (lf 8855301943827363070096) (lf 9150449838557864919070) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101272277) (lf 114361826435152) (lf 15101272277) (lf 15101272277)) (lf 8121147495)) (node (node (lf 253975) (lf 16643981379) (lf 253975) (lf 253975)) (node (lf 138001394393259) (lf 113261241024556) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 1098981672567603212) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718)) (node (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 12953460897) (lf 136353669906516) (lf 12953460897) (lf 12953460897)) (node (lf 1080992019110461608) (lf 11946688562) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3244337))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 92918464454791) (lf 92918464454791)) (node (lf 95119232770189) (lf 9372080975723843518480) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192721) (lf 9298239982621621616704) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107217) (lf 1071984267280367720) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361882121) (lf 837761900606865448) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466517) (lf 9372026940224896368670) (lf 1466517) (lf 1466517)) (node (lf 2056413) (lf 855771899257929736) (lf 2056413) (lf 2056413)) (lf 2039929)) (node (node (lf 253979) (lf 1116999922186387510) (lf 253979) (lf 253979)) (node (lf 12953559213) (lf 9150422824656682041388) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1044938477173276686) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 10847144904496058220550) (lf 9297870661063897497616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 581639) (lf 8855274924974350483510) (lf 581639) (lf 581639)) (node (lf 16846250155) (lf 15839002732) (lf 16846250155) (lf 16846250155)) (lf 3211583)))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 102264245534736) (lf 11342766245) (lf 11342766245)) (node (lf 1925323) (lf 9298167919530025418806) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 130852890460196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605713) (lf 9371720695450234617886) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544200348022960848916) (lf 9372062998708729348180) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727597867123)) (node (node (lf 114908697043081) (lf 1008913530458210348) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503480342) (lf 9297978760649094119464) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810645) (lf 12617580552) (lf 1810645) (lf 1810645)) (lf 16980598971)) (node (node (lf 10551960982613777399822) (lf 927847087293972544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117051) (lf 116560447045686) (lf 140200686117051) (lf 140200686117051)) (node (lf 6912794663) (lf 1062952876085444628) (lf 6912794663) (lf 6912794663)) (lf 3391773))) (node (node (node (lf 10000375941) (lf 3539291) (lf 10000375941) (lf 10000375941)) (node (lf 15637815465) (lf 7084387473004291375120) (lf 15637815465) (lf 15637815465)) (node (lf 1062970471896088716) (lf 9371873833230728282170) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 140203907735783) (lf 127554758180906) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 864780748316999696) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 9150404802561591132190) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777875) (lf 114359947386960) (lf 1777875) (lf 1777875)) (lf 139104933028053)) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (node (lf 2039977) (lf 9298113868637915480104) (lf 2039977) (lf 2039977)) (node (lf 123709890896033) (lf 846766899294666764) (lf 123709890896033) (lf 123709890896033)) (lf 139104127525053)) (node (node (lf 105563922088080) (lf 1144030862041055267) (lf 105563922088080) (lf 105563922088080)) (node (lf 21475369022) (lf 123158187999296) (lf 21475369022) (lf 21475369022)) (node (lf 8121098345) (lf 792724804620124198) (lf 8121098345) (lf 8121098345)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3228009) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 9298086833846011674640) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297806) (lf 8855365002464456196160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913457) (lf 134152230699056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 927820697673220230) (lf 837759151492251678) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11289668611578869858322) (lf 9150512888952648220702) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 761931) (lf 1540191) (lf 761931) (lf 761931)) (lf 8523800679)) (node (node (lf 10671546515) (lf 17046683683) (lf 10671546515) (lf 10671546515)) (node (lf 7010609527555859234970) (lf 136350985551916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 127552744914956) (lf 1990887) (lf 1990887)) (lf 1148555360443547838)) (node (node (lf 88255274378863047984037892) (lf 1135043458626453624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 136354475212896) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 129754989854828) (lf 7449976939) (lf 7449976939)) (lf 3195187))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915728511141) (lf 7084306415907579953182) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353743) (lf 9372081002112122585152) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 15839232108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10035389073414974177288) (lf 1008898686447255592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443220147) (lf 94569274638376) (lf 16443220147) (lf 16443220147)) (node (lf 2056403) (lf 6493992579054663139336) (lf 2056403) (lf 2056403)) (lf 206716307161192)) (node (node (lf 3959676955) (lf 864793387533336634) (lf 3959676955) (lf 3959676955)) (node (lf 1135012671898730668) (lf 8265096202707324796972) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 6778560549) (lf 9003056021156922195982) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 1035927981128999074) (lf 6862945479326081286160) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035941177349128326) (lf 7822284278442500816950) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68726792478765) (lf 8560036937906308562980) (lf 68726792478765) (lf 68726792478765)) (lf 3408193))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 9150341744470226436112) (lf 26940786663461) (lf 26940786663461)) (node (lf 7046995977) (lf 9371810780636921724982) (lf 7046995977) (lf 7046995977)) (node (lf 13429788191944845590572) (lf 846773497975144484) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2885787659) (lf 3506553) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577741) (lf 9297915704756752678942) (lf 130304007577741) (lf 130304007577741)) (node (lf 16174948497) (lf 9298239990318203011150) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 127557308317776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 88520417992845) (lf 1080971124227833896) (lf 88520417992845) (lf 88520417992845)) (node (lf 2007205) (lf 116559507521576) (lf 2007205) (lf 2007205)) (node (lf 9224371956932425629850) (lf 846770197561163784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1121531563521933528)) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 9150593961442522431532) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443613413) (lf 792721505279934484) (lf 16443613413) (lf 16443613413)) (lf 3440913))) (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289447) (lf 136349106503696) (lf 128104984289447) (lf 128104984289447)) (node (lf 15906513093) (lf 9372080996614564446262) (lf 15906513093) (lf 15906513093)) (node (lf 9298240007368016167084) (lf 127554489745446) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 3020005387) (lf 3506559) (lf 3020005387) (lf 3020005387)) (node (lf 62125695639569) (lf 116558836432926) (lf 62125695639569) (lf 62125695639569)) (node (lf 8117540287063797563540) (lf 9372063005305799114848) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 66528306045013)) (node (node (lf 114909770817673) (lf 1144021519279570988) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282290327) (lf 8855274917277769089064) (lf 12282290327) (lf 12282290327)) (node (lf 1040479) (lf 130851011411976) (lf 1040479) (lf 1040479)) (lf 16846250171)) (node (node (lf 105014166282391) (lf 1008911880586788928) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866551) (lf 139650191573046) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577847527) (lf 9003056024455457079316) (lf 16577847527) (lf 16577847527)) (lf 3359007))) (node (node (node (lf 7231862348606289805445) (lf 3473761) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736873683535806474) (lf 9150422809263519252496) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028197556239) (lf 9150593969139103825978) (lf 61028197556239) (lf 61028197556239)) (node (lf 9372026984762366017742) (lf 936852088397889584) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9961376916589078724614) (lf 1134986279256350736) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 132503030800529) (lf 8855274911780210950174) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728711) (lf 1310815) (lf 1728711) (lf 1728711)) (lf 139104664461525)) (node (node (lf 172037) (lf 15033172035) (lf 172037) (lf 172037)) (node (lf 11585104751532957909018) (lf 9298239969427482083368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1013431976714698912) (lf 846773496364531724) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9335178535360133824700)) (node (node (lf 123158188531856) (lf 1135030259721961507) (lf 123158188531856) (lf 123158188531856)) (node (lf 106115691421873) (lf 116562057658446) (lf 106115691421873) (lf 106115691421873)) (node (lf 136905372803303) (lf 1062942981286101034) (lf 136905372803303) (lf 136905372803303)) (lf 3162411))) (node (node (node (lf 1140924423) (lf 3309933) (lf 1140924423) (lf 1140924423)) (node (lf 59926672416805) (lf 9298167898639304491024) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465169) (lf 8855392024062220468288) (lf 5436465169) (lf 5436465169)) (node (lf 13577312605488510992464) (lf 1062957276816310340) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9346855575561) (lf 1080971123556745246) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 9298113863140357341214) (lf 12282388627) (lf 12282388627)) (node (lf 679963) (lf 846754804398145544) (lf 679963) (lf 679963)) (lf 16712130743)) (node (node (lf 819742003734659206) (lf 878304194132918326) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227823600260169882) (lf 8264961094718503436332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1071944681774759950) (lf 1925283) (lf 1925283)) (lf 3187075)) (node (node (lf 15369314469) (lf 6715326490739862650896) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 139654083887216) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 13154648132) (lf 16040960235) (lf 16040960235)) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3408201) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 6862963493724590800912) (lf 57727649128487) (lf 57727649128487)) (node (lf 1477237857080344584) (lf 9371873831031705026614) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 132507057873069) (lf 882808892064038948) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 6862963501421172195358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 680003) (lf 9150593983432754987092) (lf 680003) (lf 680003)) (node (lf 1085498367650955440) (lf 134155988795496) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 97316511015049) (lf 13087637548) (lf 97316511015049) (lf 97316511015049)) (node (lf 1098981675118133396) (lf 138549740404776) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 794717) (lf 8560081958509419560968) (lf 794717) (lf 794717)) (lf 8389615675)) (node (node (lf 156136825372692) (lf 1080971125435793466) (lf 156136825372692) (lf 156136825372692)) (node (lf 69823216705591) (lf 9298239971626505338924) (lf 69823216705591) (lf 69823216705591)) (node (lf 16443547813) (lf 1071944682177413140) (lf 16443547813) (lf 16443547813)) (lf 3375385))) (node (node (node (lf 4630618117) (lf 3359063) (lf 4630618117) (lf 4630618117)) (node (lf 11879653541) (lf 7084369458605781860368) (lf 11879653541) (lf 11879653541)) (node (lf 14832672909) (lf 8855301948771138011194) (lf 14832672909) (lf 14832672909)) (node (lf 62129856897103) (lf 882808892466692138) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 95117487743115) (lf 10939924496) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914660876304) (lf 138549069316126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 680007) (lf 9372081028500401651824) (lf 680007) (lf 680007)) (lf 13724936101522781798484)) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499305) (lf 8265006128515753967656) (lf 1499305) (lf 1499305)) (node (lf 2089183) (lf 738678309214519308) (lf 2089183) (lf 2089183)) (lf 14020088513050675347548)) (node (node (lf 8191210140627843104910) (lf 1116999922857476160) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1144019871287689398) (lf 123157785346106) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15503777959) (lf 765702107344224292) (lf 15503777959) (lf 15503777959)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3162467) (lf 2617434119) (lf 2617434119)) (node (lf 1053944578930204834) (lf 8265006115321614434320) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788341966) (lf 1098981674983522352) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 87420906365063) (lf 756694358199435294) (lf 87420906365063) (lf 87420906365063)) (node (lf 1080961228892078224) (lf 7600923336363444011038) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1630359) (lf 14966620196) (lf 1630359) (lf 1630359)) (lf 9298276040563618513108)) (node (node (lf 116558232961156) (lf 16107724912) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559979) (lf 100067101294636) (lf 105016045559979) (lf 105016045559979)) (node (lf 106994141370981130044981282) (lf 936852085981970444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902398014)) (node (node (lf 417827) (lf 1144037459110920259) (lf 417827) (lf 417827)) (node (lf 12953559217) (lf 138552290541646) (lf 12953559217) (lf 12953559217)) (node (lf 136905372803241) (lf 1062946279820984368) (lf 136905372803241) (lf 136905372803241)) (lf 3326251))) (node (node (node (lf 139273) (lf 3408241) (lf 139273) (lf 139273)) (node (lf 103915728511147) (lf 9372026932528314974224) (lf 103915728511147) (lf 103915728511147)) (node (lf 7584096337) (lf 8855446067257749012544) (lf 7584096337) (lf 7584096337)) (node (lf 13577312605488242360368) (lf 1071971073140834384) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 44531361898505) (lf 1144021518340046878) (lf 44531361898505) (lf 44531361898505)) (node (lf 8929061901273685835922) (lf 9371954882630858309662) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608356753915930) (lf 81372987424776) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783927)) (node (node (lf 18790662152) (lf 1008906383028650038) (lf 18790662152) (lf 18790662152)) (node (lf 12685107373) (lf 7822257251347178405932) (lf 12685107373) (lf 12685107373)) (node (lf 7852597349) (lf 846773496498749454) (lf 7852597349) (lf 7852597349)) (lf 3293443)) (node (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 7084387493895012302902) (lf 15369543813) (lf 15369543813)) (node (lf 16846282987) (lf 1062977066146562152) (lf 16846282987) (lf 16846282987)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 57727112224777) (lf 9297933711458680799248) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 9298113876334496874550) (lf 7181295691) (lf 7181295691)) (node (lf 16175177957) (lf 12617809956) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 3473789) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 8855211861385427648542) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 9298239993616737894484) (lf 1728659) (lf 1728659)) (lf 16846315699)) (node (node (lf 114910844559503) (lf 954857689941966892) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307581975) (lf 7822239234749645635624) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305045) (lf 936852085713534984) (lf 15101305045) (lf 15101305045)) (lf 17114833147)) (node (node (lf 1302559) (lf 1144016568389681187) (lf 1302559) (lf 1302559)) (node (lf 11732696719070832541726) (lf 102266795671606) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7047274535) (lf 846773496901402644) (lf 7047274535) (lf 7047274535)) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (node (lf 15637749925) (lf 9150404794865009737744) (lf 15637749925) (lf 15637749925)) (node (lf 990906280788394124) (lf 7822347331036307374138) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13503584177088541573222) (lf 1098981674580869162) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11611021453) (lf 837759150552727568) (lf 11611021453) (lf 11611021453)) (node (lf 106114751766697) (lf 7600878300367170224158) (lf 106114751766697) (lf 106114751766697)) (node (lf 581655) (lf 9127485448) (lf 581655) (lf 581655)) (lf 16980549875)) (node (node (lf 7674638256168252833928) (lf 12886237248) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711606441) (lf 8265096200508301541416) (lf 16711606441) (lf 16711606441)) (node (lf 1585320401457348688) (lf 10738565132) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347548)) (node (node (lf 123705863954577) (lf 1080980471888609364) (lf 123705863954577) (lf 123705863954577)) (node (lf 1581121) (lf 139650460008506) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 1062939682751217700) (lf 7584161895) (lf 7584161895)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 9371810759746200797200) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 9372080998813587701818) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946257) (lf 127555160834096) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 113810124955783) (lf 819744752982736926) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 9298023791147809767454) (lf 1466419) (lf 1466419)) (node (lf 16711885013) (lf 122609506680912) (lf 16711885013) (lf 16711885013)) (lf 8121147447)) (node (node (lf 188423) (lf 16644595832) (lf 188423) (lf 188423)) (node (lf 105015911276715) (lf 116559775957036) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876163) (lf 12617613324) (lf 1876163) (lf 1876163)) (lf 140204578889967)) (node (node (lf 1466531) (lf 1144046255204073507) (lf 1466531) (lf 1466531)) (node (lf 869299194305052832) (lf 138552693194836) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1117020816129425576) (lf 104466222415934) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3309873))) (node (node (node (lf 92918464454789) (lf 3178869) (lf 92918464454789) (lf 92918464454789)) (node (lf 130303739125925) (lf 92369580261406) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206735) (lf 9372026958916594040896) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107185) (lf 15570796648) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 44533509398541) (lf 878304193193394216) (lf 44533509398541) (lf 44533509398541)) (node (lf 2007219) (lf 9298275992726942973982) (lf 2007219) (lf 2007219)) (node (lf 1810587) (lf 1044923083607834632) (lf 1810587) (lf 1810587)) (lf 1693419988264583272)) (node (node (lf 221203) (lf 1135014320695902262) (lf 221203) (lf 221203)) (node (lf 16980123837) (lf 9371783753541599313964) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 1062952875682791438) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 88859811120682653817520134) (lf 9371657637358869921808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503843527) (lf 9150422830154240180278) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 15973220462) (lf 15772246187) (lf 15772246187)) (lf 3244351)))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 105562780467216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 9371954895824997842998) (lf 1663115) (lf 1663115)) (node (lf 16175177901) (lf 846770199574429734) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446957) (lf 100066161770526) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262509879316) (lf 9372081013107238862932) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 66528306159701)) (node (node (lf 97317584773261) (lf 1116987273641295907) (lf 97317584773261) (lf 97317584773261)) (node (lf 12819292339) (lf 9371765736944066543656) (lf 12819292339) (lf 12819292339)) (node (lf 16980353237) (lf 8560145008904202862600) (lf 16980353237) (lf 16980353237)) (lf 17114816755)) (node (node (lf 10551960982613777367054) (lf 954868679756480547) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691372703) (lf 123157516910646) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040927463) (lf 12617678868) (lf 16040927463) (lf 16040927463)) (lf 3440925))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 128104984289417) (lf 7600896307069098344464) (lf 128104984289417) (lf 128104984289417)) (node (lf 1062970472298741900) (lf 8855392020763685584954) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 132507192058063) (lf 129753781469226) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 17043571204107) (lf 864770297789153296) (lf 17043571204107) (lf 17043571204107)) (node (lf 132504104607917) (lf 9297978755151535980574) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827033) (lf 116012436684880) (lf 1827033) (lf 1827033)) (lf 16980582645)) (node (node (lf 7748434236364146507923) (lf 14227767363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688361) (lf 8855446054063609479208) (lf 16711688361) (lf 16711688361)) (node (lf 123709622460577) (lf 8707601870102859120652) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054703836)) (node (node (lf 123156108132496) (lf 1144030862041055299) (lf 123156108132496) (lf 123156108132496)) (node (lf 175926223028272) (lf 131954281152576) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642281) (lf 103365234393126) (lf 66528037642281) (lf 66528037642281)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 9371873810140984098832) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 9150512907644345892928) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 12617924658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927828394321764490) (lf 864780749256523806) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11289920813158002606098) (lf 9298086841542593069086) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1007709) (lf 1827004) (lf 1007709) (lf 1007709)) (lf 8523800631)) (node (node (lf 12282159251) (lf 17046986878) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029098) (lf 138550008840236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 134149814779916) (lf 1892547) (lf 1892547)) (lf 1148555359906676926)) (node (node (lf 10773348921001831055364) (lf 1144052856904466556) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 614467) (lf 138553498501216) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 134153036365940) (lf 7315742795) (lf 7315742795)) (lf 3227955))) (node (node (node (lf 92368171745412) (lf 3408249) (lf 92368171745412) (lf 92368171745412)) (node (lf 97318390243469) (lf 7822176178857304195102) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573265) (lf 8855392031758801862734) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 15973449838) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10035389090457605750796) (lf 1008898681950724136) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1548453) (lf 100066832859176) (lf 1548453) (lf 1548453)) (node (lf 1728667) (lf 846766899026231304) (lf 1728667) (lf 1728667)) (lf 206716307144808)) (node (node (lf 10671579283) (lf 878307492936286266) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 127552879132686) (lf 15906709733) (lf 15906709733)) (lf 3293455)) (node (node (lf 1035920284480454790) (lf 7084306408210998558736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047012421) (lf 8265006136212335362102) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930661) (lf 6494019616045590200356) (lf 68727060930661) (lf 68727060930661)) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p34885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ae2de86fca05311bc29a5027892a141a812c5a50ba9408e25a8410a043146480fc4830a813fee1b68ffa9f2b01bc0b44f6582ea1c2c1c8818f1eca3e5280ec18f20373d9444e50178a62405a800c70b20023a5a80cc4710a6d405e1cd8e9ea02b147c2545013913e22747d850118a1e14e2807c8031096212429c4f3789223cda806c53902aa21340cd87b1900e1ec2805c519090a150a804c5050e851fa644187e8a00f143c29c816b200b2114801c8830f251b8637286e10ad540067548fae9ee73dcc0cd4fff8e163fda7fec7151fed3fee38e87429ff312ec3c7889f105d3fde1c48fa99f523ec27b7cf6f11393fd63fd83ba90f321ec43c4ff38a4e3fc62878fd89fdf14bc1d181ad0a0a1d727e3cfc70f4d3fb6390871f0ad53ef624a871f0d313bee2488efa8f5f1ebc7de83be9fd714bc39183a90ec53fa6248851d09513f9e24884a89fcb11ec20d84369fc715fc3134fe1814606427efc191014604b27eec49109493f6e42588489fb33f0429c4fd782f6063a7eac18f1fa73dec3c84fcb82ea05547b4819a9f0b3ab40b5408382aa3e8a040c081000e020a795c51b0e851b0e2e58f848d77167c2bf8f2a8d671acc361856a8d631b8c29786b10d761c5c7e54f8d829212347c64fd185ca0d727e7c70f0e653f3617283609f971d6c7e4c63b0c7a15aa7e2c5271f893f1e44f88409f2b149c7ca4fc58a72210444f8f958f4e22747ca4f878a4e3e1a7cbc5151f2d3e6e2468f9a9f873a647e0c3bd1f7f21247dec84b10053eee4208fb9913e22727dbc0e703193ed638e8fb38a42186c3a24fb18a4e1b7c1c4874e9f5f149c36f83930e9d3eb61d281631d3d3e5e1c58f969f571d3c7d4c89d113e3e9e3fd83bc9f0f14347c38f6c9f1f14ac7c74fa5912622427d1c529070605f40cd4fa1904a224c40748279106209a7cfc513091a127c7608e989f3b149c3858f6d0e9e224444988a09f37127c0b58f99904a224c3c84f978a4e1c2c7b6889111261ea44508f95833612e43a74f938e461b8c7c8c52f073a1d727c7c4d91ef13e3624f882711061e7c0c74f8b8b3e1d6a7c4c7331f0f14e475bceb711213e16371852f0b8e15ac390863b0eb53e0e34d87329f031ac435d856a9eff212c3d74f7d9d72063a7bdc8930f393de628d85449eef212442588869eeb0e1c7508f73877a3dc63d38f6f913e1fea7b6c70b0e653dae0ba8ea11ed3063c7b3c7a71ecb227c3cd4ee58a563b927b1c1810359077601981dc9ec3024c77445af8b5e16b42694f5f8be619227aec7231eb71bbc3ae4f2983a616bc7944f598ace156c02b81fe9eaf221c7aac84b0f2d3d4e04980ba9ea31f6c3d94f4f8afe174a7a6c5830bad3d2e08480ba9e9317b4049827b04a53d1e57e837516053d161558ef39de61ed27a1c09d0a0d10fe2d585f3087e080a7a0c5ed049d3cfe2f28f389e7b16941138f069e77065c1d64ed78982130c76b4f398116091a79bc51709513cd604c82509e67147c3a143e987b60fa2405c83f10153cc613880930499181e2f086069e5f0f2c1694f2d8f6a3bcc1564f2b8ce61752794c0610401217643d885c9e4f179c3134f25830e06140114779911a1de2791c5210e853c863e587691dc53c7e2b186488ecb1d940024f1d81d20aaa78dc18506c11ef63de888b1e331f441554f178b16189a78acf0305653c4e21684230a0d1f6e44587da8f3305bc3bac7750f313c46280843a8e931f7c43d87ca8e831d0427a87489e1f01842694f0d8b3e1752785c59f0ba53c2677988628ecf17840e687669e0f016c0ff4ef3911a1f4a434c1fb03fa00442ad82548ecf021c30288610ece3bca3b9c77310d1216644587bc8f83218430247698ed21f022d4c54f0ee6216222bc3e300ba115c2d483fc8bd717a42f585069e0b0ab4781c7bd11161f42780c7bf0f9322343e44ef78436074478081ed0aa2154c77b4f01800e00240ff855b04a11f862f6825085bb04e416e476d8eda1f8277fc7c70eed3bf61f080450b220fc277dc4d709551f1e44587c69df31efc3eec88d0fb93bde0ff843f8022094221cc43f09e610e277ac41f08751dee41f877a9de71f1c1234ef183a201142c881ec9ddf21943dbc87b0f6d3bb62fb809f04a5214e3b488530a9d3bae04c8ee98be60942773c7c711162182772c51709aa150a771c1cd009a07d2770c89f0f4d03862c185d081bf037c00880e09dbf012c2cb81f49dbb027c2834edb813217b412a4ed99102220c3ff4ed78a5614fc3ad850108b105b625b816c9dab2214769c8751025176e2ed8a850b7a2a0a2edc5c10b862bc22ecc5db0aa21762768c52b092213542694d01841e081c6804ecf8a5613642a24ecd8a5611dc20d845a9d97024c13880ba9d9317cc3254ec78bea0942762c7270e4a15aa761cea5036617c60c080228bdf17c42f785069d83210c75fc893104902860c080a09d7b063475dc82711061e7a75cc79d1d6f224c4214eb58e461d7a759c5170a362b9a758c41b0869193e2f982548c9b193c2ad864c9d5f05bc756c7a7113e1e3a755c74f1d531ebc42588a69d4f05ec1a3435f8bee141a1aec35f0a0a0d72752c15d02fe06ca751c5810ba13a8629481751d393a7e0c181ac9d3b0e1c74b4e9b8cb6195c7394e998a46142c29c4e9782b6066a74ac52308ea14ea04ac091012a141a749c1c903b9) (ReplayFast.packedGroup 6 0x43f4890910909aa44b4828912fa2562e02896cb83225701cc894c5130292449e0b88fd31fad448687e8b7516ee2dc436980730b86135437e8b6f110e0524425879702e144568288b86a06f445428785232022414442188930f3a3f5c0a08149206e2e0a88ccafd16a61f9488c9121211243b45b88a95224b01cc891c15502de3ab47d15121a1fa448488490ed8a3643b2890cb7516ee419c5475119a232447e38b911d9eb60d0288dc51b2061446657e87e516a643f42989119222e442288ccafd21fa14c45b891178a36407a87ed0fd222644567ec8b94a227148c808911190922114425888300e6170c4438793221f438c0b7510d8c5216cc347510b8c361cfc35b86c91f914146293871520a144265c38b8b0b861b4c38a8385220f1bf443e889d913e149c44e874ea1ff14ac7bc50898e2e148c88186d1211243fc88186ef16d244161c08ff0a20714bc3ae837f1fe144062919010a1ff14bc2918b752022170c4208849113e212c3d388870dfa43c436884b916c61d747ad837f151e05d40cd4fd98a1e21ee29183851fb11f7e43d87dea1fb148c5ba8b772022170c36990fb9eee1bf287cd00302e143de3c7889f113a43d638a8527071e1b7c3a750f38a1e1c540bd90f2a06314ac0db9030a1e70e447e250f18dae1bf27adc53107563d6a877c0b50045422e246849c8fcb422c28d90b90fc943ae0ba87aea0ab42b41e147e5a1d62d4c3f2908b0a5605d487790f120aa2e52878d0eb21161f945a9817521de43c429582cd0bb22bf486e9055172143c684c8afca1df2bf41c590ef054a05543d750efa0ce2e32875c7e52116146c29581970e3a43b426a90eb06e21d0c34d90ef20ab41541a050efa0be2e0a875d08b0fca065c28d90eb21db14ac2a28541091206f2875d08b09aa146c3f28b530e3a2bf41b887430d36419c82f8b80a1d305247cd50e78a3642e23d7c5290f5d439629483c10ff61ffc44f88830f4e22040cd90e389721bf2870cf7b0ff9437e1668dcca1bb16fc72b50d587e61042845c7e521162d4c86a815521ba1e9c44f878f21b543760ba85291d42066c5b3838b21762e2a86dd03902d62df486cc14121af135c80a50d5a1160cc43f2908b16a61c7486890d52182425a86acb6d21a70e1c86650d187164332862d0bb169d422e8628b58a0cf0e2c369852902aa422c83350cf8fc61dbe002883f0edd43362878175201b14a480650cb86ba061c774c1d51dd143260aa816aa18f107c28350c58fca2d4c0cb81c10fca33241a090552182378c1c58b60a18701b40b750c18a524044420889f0f4e05d41bf90bf82aa066a85ec141031d3a5e29483931d2d42ee29790548f0b3dec3c250b59da61e523f2c7e5216a2a2a415c84b10551e36403878ca16b146c85c90b49037227c40d50b98e3a0dc435f8742a16b060c85a83411f9b1c741b88fcca16f0a941518a12a16b0e941a050b3806a02ea3f0c1d50fc142c637186b10d871c1c7de86c28fcb0dc43f250af89da137c0c750ad82d642ae80187fea02b124480a50a987e6119c20850a7900a0f0a852c38907793fc62918ff0a14721d443950a18a42186c39f509f8dca171c383509d87fa134a84dc159200d424e290873e8fcb424c3f28a8a9f7f16fc37e4eeb8a463efa3f2cb590e3a0ea40c1836103ae3bac3f2871d212e2d721f7c3ef008d1f9616b85232022211444187931092212c4438841113e1f9457e8b4f0dae421c37e50978a5e1b8c3ae4eeb8dde3bac7f5509396c22d4c8498a8aa02b1af480a5093a126425c38e818306c60d840eb907101323eb457e81c701a6044c08a82510be617b4346909916aa2d6c3188e4ca1330a945ad509796b22d3c84ac3891fe5424e5ac837f1fe542462908744a11f4044846c8491096200c1e1508b913e1fec43e878f07821bf410c816e9f7f3efc8085089a022212442588870b861bf2843c159063608440b750858e1e1b4c83d50838292063a7b9c5291ee5418e37c8891a0c62242840c38302aa0ef47b88fa2a0ff3e943fe4eeb8e460e9c0c18eeb20e141f638a907b87223aae2938eaaa0f3145424681490d4a127c83bd04b0df13eae2938faaa0eb1a6c3a15057891a052482b5073829a052c01150718a62058c0c181b2a0df16f4208506d8a3e1d1a835c41b0a0d41a605180fca067148c286870b2065419e3d3889d033613b43a748258a222092832c16b1eae1be27aec3990a563d72831c89310fd41863d1884b1131209638586d3091a1a94412505f8a2605240aa8f9aa047408c37b4eab9d56066a82ec6ef207b14bc81e505b89ea13dc1b05059891a415e352849e8953124436584a89f5b14c47d65055874e3d72829c5150d4a3e32828c6d3070a3eaa3d7c7af0335413e22980de9edf3dbc1df504d8a5640c2412c49f104a20ac449884b10fe228444c86f70e9a1954397504b9d7e21fa7cec6d31f393e26291850d1f111f9e18c83470fce1fbe44987eea093227c3f2504790fe1be2822cfb910f920be44f882f0975410e37486ed0ad53efe7df83c09f5f13b47d74805900e2012820c8a5104321d4410503f82921a947cd503d8e2e1d7281dc06f02dd3cce3658f32a07305240b550018a520e4c800503789221b2c80a50358a461b5c38a838f20671d3c7dd8538a06312242a34eeb9dd60d8a817c381077940b629883a91d3d)) (q (ReplayFast.packedGroup 6 0x148c814511d82b6066e294819a8a6f148c29b47538a4e1d4a74ec5291d393e2e2978f8aa01714ac8054f638a623d8a88cc1bb20993de62978f789e7f073479f4f3583aa3cd2783c1d31e0d3d860ea8f609db7075476d51178b563b22763c1d51d8d3ad62978eb48c9f075432743f187c20fc234cc4950d3104fe24b813e83db07440f6420183a60802101c1d3040509360ea824c8a8f14ac2a345458a5615122a1c52b0a851506295854083ff074c0ff41fd83a607f20fdc1d303f512b624884ac894f124425344ab892212aa22dc52d08b50ff61f183fc84ab075412a424f83aa093a129c1d504a509460ea825088bb14b422e44598a5a116222fc52d08bd1d8e29787628eb714bc3ad475f8a5e1d7a177c1d705dd06c629881b0835714c40d54e9f8a623a7a0d6c531035906be29881ae8ebb14bc3ae47618a5e1d82838c3a520e1445638b9096a2230e8482e4fbd8dd23ef27a4c1d51e913cf60e98f3c9ddb07547764ef784da3bda752c5311d4906ce29881b2a21f0664275844a8a6b0564291816f200a14d2884c41b08751e663cc884ca1fb00d403c50bf824e0202278c50d0e161b4c27850b782b20c727c5c6ed1f151ad636386b51f91426e38b8f5a881f170c20750998c16410a844c5232135408628a8fd6902705d480047e5905622623cbc52b204114e62c285d4894b148c8888538881f124403987e5097212d40b787950f2e21d44258813110e103c37f83e70d361292842c875096a204c20850578d4a4054825d04b0df540de06580cf0045405628a90569f4701cc2e1910e9d67148c29c4b7f8dae1be25bec70f1f1124567ea817090e7055484247e58922170c3d386fd096e221444388751096204c3cb840f02e20f9c0a084a68f4f01cc2e1879d82de1e4e7ab86fc8cd3146423b843489e3418c39944a995fa1f9448a86690952135c26c9118895313c425487170cd2425c371852f0eb618a41bf891516a61f9457e87a7054a0ee4400887510e61e4c28d854108c21afc335c7070e7e16cc2fc866a8f272bf45a9866909521c5c84b837f0fca13c448a87a7054a1e4c1dc87fd11261e748478b7d0d7a147c80a884986021d0a3c9d11507721ffc441879310911e9e5c290b716e519a648a84a909e22d4c3f28afd206e3acc5bf82a51f460f0c3fd87fd0ffe200444f8893110621d43d3879d110221cc84786689f472e1c26a912e96ff2e1426a8b7e9d672d4c57e87e509e212a448a903702f6422415283c31d661ff4449879d211e200443a88730ffe220c44087fb113e1e9c334909915313ace0aa83831ee519a657e82a50e2e14bc39585bf0dfa1bfc36884b90d361d6c7d186290cd217e41a0873f1eb63acc54a50b18a5242fa84cd11f0951423e28981491fad422657e87e516a613c42548915206e1c5c2978b851ef242c488e81bca06f1c5c2978b7516e62dc42df82a50a360f0c3ff8d9b1106118444087930a821bf426a84b920722dba6cdc52f0ffe20044418875110221cc37e866f0da218a43ad491589e22d4c48a8afc96ff44ac5bf4915a132201e291908e895313c45a987e515fa12a440384d709b2245488c480796a62bf43f284f1095240dc403908917222e2c1528d9b07720e041988b6c9b3743fc3fd87ff113e220c3d3879306622db47508a9d036e286403691291b3605c2844c715070a422485b82a507723eac3ff84b911061e4c876c07302dd42de87f90b1216e284c1dc806d0ffe44a44418b7f0f26405486dc14102e142c60db9125152d42265c282a507723eac3ff84b911061e4c86d503789522dcc15283c30ffe220c3c99115109301cc0b8480796a2148c7ec8b91054a423a254d0fd10922d44403851b09522e545c882a50b7e0f0c3ff888311021e4c37e86ff09721a6c81c816b17062e060a08fe68953146c38a838520a22e3415283b91f561ffc25c88830f2640e40b58b81028212a2424c849206e2dd2808c71b0e3215aa6cdc14121d9212629190111092212c40188871b363f641e182a51721366e5b98b770b7e1b4c37e491789ee14143a344f1a11213c426b8b5309b22bf43f29119122a1c5c26184bf0eb6442488b8afd09ae1c5c26184bf0eb6143c89083e70c7618f40bd90b1122e12f46cd870505e20bfc34c8fc90c2a164a890c50f093a2d5a408c8831021127624681491fae3aec24e4d9ba1621c5c3a086150ce619dc7e4869905ea2d5c0a491291b3608646cb49178d363e047c68916a2332dc48958b7c922b148c48a8b6f00e60524808901fa00a05c248acfd9225913c6844901f0dc613c435f870689e31f94844901f15fa245438b86e30a5e1d6c2e586730d7e1d0439f82f109e2147c34c90b11f92445e8958916a16344ac48c49158e2e1b8c297875b0c7a18ec48989151f0242c4383867305e21d02876d0151705407e8448b530fca2bf488c9121203e445c5c5501f96a6422457e913321da146c298901ea26b05640b75133870a01cc8948b7d202a05040b891318f26220c3ff83bca2432d4c8448afd0fca44645b891178a56445a88cd1190a1e3f648968073202a050489351198a4601cc808884511061e4c0b891158282052480a8b6ea21743841dc508995fa1f945a9911921fa1c5c26184bf0eb642245ac84d5221201cc8948b56a213244c48a87170a42442a403d11517151e9640387a4a1fb) (q (ReplayFast.packedGroup 6 0x3dec0a4901520422a645ba839f06d245e2924d24917122e1c928c1492279492674c88452006492474c88452006210c75f8149202a2a645b481b502b23e5450a47f586762d4a1cac8370fea0e52927c14921114936902888aa4972d5c9238b589e2f17b478b5249a37e2daa923c1490a2649160ba8f7d9efa4402921cf7b031d4906810923f9d72440291ec38d1105465e8cb844ea47720cc5bf52398126094291bd17f108148d623c845ca467015c87e523187ca141a917c3e7086d48b62858536a457190422c52298d363fea913c3cd222948962cf8feca28301bc2de91709f5f3ee47708faf16ee05f48a052239fda1d6a910cfbf15f9487e2fb809f04a11fae3f587e91efe48764518faea437060c7e652198da61be290bc55304a148568dc8b62a42701b457e521185ca483e3918360a41b1c2c369872f0dee19543a651c981824724226516ba2d605ba905c0c10331482616b81ef063546e60be91b8a40f07b400381fea40b05640aa8a0d036a2a32901c32d06722bf42df86ff21e21a945b5520186722bf2729c06d0a693666729849b1b3147fe36b86faa3fb05d474b51fb8c621c2c7dc91c50ea202f41bf81b0a3f305d40cd43fd87fa134a89dc15b227547de41986fca3eb206445151f38f6222228f8c08f017547be3918762a3db05d40c750998c2a42628f5c61b23d3121c34851e78eca21828f2c5030875478e2c683f0a3c3034401151df87e2162421d51dd80b6080a8edd1a90e8d476638e83710e8d3ac623c8eb08f8320ec3e051d78bbe1fe28eacfc70a6d474e38b91d18dc61d6a3b8c7710009455e408883322ad473e4108846a39b0e340be911ca39718c4227844d096e47262758198a38f0dfc3ae51c59f72206c38586310e9a12d422751c387ce1a6c7ee51c19ef606328dfc159207146f61d581aca37714043a35077a0ee127a80cc06f203146e61c890b0a36f1a6c24f48178a4e056436f8817114e1d328dac44920821d328d9c155018205a48b3d00322cd46c626881aca35f0fcc06091af22cd437686e849ea35f204420851ad902210320b6c4130822126c0b651ab8d3612b41f39161a2c210328d4c5010879469e01d807aa34b028c21e51a38dde0eac3b151a1a2d640e289dc17d2275467e385918f8da6463a8cec1550182224a8cdc3a923331c8c3ae519790421eb28cac70b0e99464e0b5919189721be28c7c6310e99463601d80350871462e1f38434a313140421d9187886a01041f85185807a02ea375cf9902e10ba637582e90d31460e274874ca30313b43a7517f9dc23ee47d7cfaf1d2d45f625d8ed30821340626a8d00a2f73fe40b45179830645de172907106c20d743938f34a2eb1c2c8b9c6d30e9945c689a8f5721e145be0c181b2a2db00dc03d516b8eea22a20afc023027f057c09f516981323ba28b3c7ab103e224a8b2d1351eae2dfa8b1c7650f65458625b816ea03316f480c515f896e103280cc41308220f9c25b84b502d21bdc0a09018a2bb1b4c3a74b818d362e028add0110e8540ce3699032a2b30fcc22551578d4a408e2de9022a2ab161c3135153883a141a44fc165113d452e8a58822a2a313642a04ebd8a2a052475e9014a29f05540ba81988e771cec283514d8a1e3acc0ba884122973b840cc51499f763aca837c3f320dd451e0ae8022a28b1b4c8a1c70b0e9d45061c6819a85cf1b2c256413f85ce04fa89fc41b08b144f63528511208f127c7cd8ebf0972411a89dc715071a3aaa779ce931de60ad289cc4eb089544de0ae813e9f433e8420651338bde192a897c7170ebd20e63b78838a25b1bbc3ae5125880220ba871d0031066438c81c51218a2a3f3a887c149202a43767cc8168a00f043403b8872888f111c3fc4fcb90663f2c80383e720331a6c256500f9eee14ea803c5bd0dfd3f2e40888330b7a102c25a86fc9f1b1c5c3ad4f658d6a1d6a7a0c81b08913ce620d845a80b301642694edf87d63f72761c69b028212aa680c5170a81227e0af802291271494887488d8a2a3d92445c523200d220e2948fca9103144c7c648758a46403a439c5311d8521b60be887290d70a9486e476784c61d9a2bec523203107762be81dc90d314547b6486383aa21a242fc1d51e81215e0e58f38887f075421f4855841a340216ec1cf05b9212e1088ede833b14a40ce41f1839607c229dc5230a750b8e0e782e285bf073c16f42e1839e0b820fac1cb03e907ce0e581f2848f073412341db8392076a0f0c1c903c1112e292844a893f123424f474f8a4e1d3a0ccc5290331067e294819e8ea3149c3a8474d8a4e1d323aac5270ea911462928450889f149422744498a4a1122226c5250899077e0e481de83b307240ec48179096205a3c5c84b0f151e8e42587a2906f223441b47b5911a1ed2428c88d10c51e2643a87889033220c40c483391062202418c89310611fe644f88328fdb227c3f647718ff21dc2427c7f910d920fe3fc885e883320fc20c477f907e1dfa41dc88b10751d964458764907b222c43547f391161fca3bec88b0ef9153e42a854e9077213c2a7483990ae153a41bc8510a9d13be41e84ee906b20ec2774833906e13ba418c83909dd12ee41984ba903320c425d4817906a12ea20cc81708311dc640c8418800b1dc4002476b8ed6001288fc6d320f71c540be907a83ef165c0e581f6a053) (ReplayFast.packedGroup 6 0x3ee43a652bd87a2151295dc4f509ee0d8a822c6f9208a1d32659c52502b21b5c1f9806f24fe32cc7fc52b98c3e0a4a1fccea5257206cc439850307f2116a95cc4cf02c2116c2108022a56f0f346e852b584a217cc2f6868ca56700f402084a6a56316f47465037a53e40da7b2c71721323d9225dc821097540de81b85f1a53e06c40d781610be14abe8218760a55b01dc03a8022a557023c06e52238c82106c34784590b92173426692229f231c8c7c852a9836a0e6c1eb52a78a0210d2952c39b03060d82951c183035d4a8621a850121413dde5bf8f77220103461fc80d108b54a7e0bf815d035944de0bf9136a53b0e6c0d7529b8a4218943a252999086440294bc69b20c94a5630e8744a4b3056492c514782c2451a949c06f02e14a0e28c92829f0b05240ba8f84a52346c42a28fef898613147f751b189ee13d41d191b1251f0e8c3ae528d8a4e149452f4faf8bf23eba945c4c30eb9485628c9214a5131b5c82b517d8a4a0fcc8be504ba096127a943c5bd1be543a6289815921d14a160ba90b0a50712142a352818e1e1cd293fc06f2269447636990789f0b056c7c2911ca3670fcc8d9527d8c82037293dc6d70da6309a93cc4c50a8949de30e8296a4e349c493c92771c5149e612c82651a8549de12f8d46a4e3381c9388e00a4eb09641338e34a4e70984725527184b634f2937c61d051d49b60aa8f85216146ce03791b2a4d7228c87a45a39f7614da2d0c5a30b42134a926c581249949a636986d71475499e0ac816aa4cb305c5738393193d490e36992429edb1f947b652638da61b5c60c52618da61b5c60f525f9066400c37e84b902d549761b08ec706b9496e0048250a4b3055455e525788fa151a929c27b0fc1485e0499216a497138426f8eaaa49303046bc5245856e0a5a921c6a50a2241da90ac4830a8d484e5bf9205a08a43d23e4c7c90fa5480e36b9078a3db05ec28a8190a31311d429b51798a1e47b28a5c50f248918ae3158b569f6f1d743af86e921323f247cdc6c90e813b9e3b9860496db17842b986051dce091a5b5c7c7048d285e1c990cc93c7146c241861b23123eca488c61b1d611bae1cc836905ca416a315cb5316d606e40dd85130c5605244888a1716da278c037861b1f361bac24f4faf8c521a227cdc69b171f0ddc3a04b6da0be1a6c1bb8fae9523400c81c4a1796a6285c19d8b5c942f052450b4911829206e40dd8a13152e05545bd869b15222e3c28d8ffb16e624440dd8a1303722a5c5488b8f172244445b64a9195220cec5c647f18f461fc25b5cb6b16a63edc1968f9aa27b01b40b8507d8a42186c21a501d82f6490a7cdcb53203a2d9c0ac81490a260f447cd501d96a6052492a92051d3221148018339242605c27dbc62b16b53e6e7cd869b1f5f186c3a04b6b96d62d4a760c6a50df12dae5af814906762dac760913d170d3b0674c924722f2210a5c4c48702612dae5ae8b8916ce2e4c5b54b8982b22e2274bc1790edd2e4e74c8ec120292e260a4913d11162e22315c62b16ad2d968908fa50f5124465b291b88c572d4c3158a8d12212dee0aa81750292144c86e849f104620b477087a51f6e0662546c32d16a528363fc879a922324440dc81bb16da283454681490a36144c5bd901d151d2dee0ac924b1ff528360a4851b0a2605d40aa8a0d229601bc86e81690d36400c7fd87ab2429283650686df1d2e41f43d48a0f1d7e46dc7fd4b6d8292146c28981b916da2a3454e922715321b5c91e907702f61a6c7fd8a8e96db052428d8513037605545bd920317261c7438b8b6d24a63ebc3c74b9382aa052428d851300de2e4c86e523d8292144c910cfd5237d480e5068a190dae41dc38b8b938d360ddc3a14b7b82aa052428d851317262dec5b4806f21ba05a434d878f1ff63b848e68b7496f7052426c922716f52e4e0dd8a15244e286254dcfa50e6524460a481b90376244450bca1717262a6a8a5d1bf1d7b3ab48fe4a9ba27a2a6a5c9cb5f152305540ba8ebd202a443c073914a942f44f450b4911837206ec901891117262a644098b689223123426c891115362a3438585190a8211dc548863107e6205a488c4d9029205d49108155122247f45b2c7ab20063e52488c5190a82118423b806f12222d92910ca1720022832901c1490a2606e40dd920306762a645b4923d16e9480e9018a1515322e54391839d0eba130c28c854108c211dc037891116f1480e26c8f9314322a745bdc5190a82118423b806f16f624461f991b28c5718ac5ab47f5807e02ea315cb53065a1fd4901922116a62d640da8e99108a400c92c81492492494c92b851310863afc84583db093e1a6c7bd88410a4605ac0b88151097205640a9815700d624443158b630e3a060c1cd836303663cd42f687408c573ee4289848d02f61c540c687f90e9a0294318862b0ee149668df8a0ca4933a64289814910863afc24f869b2491495e422900310863dec0a4851306da495a924c71707a23c8a910cb53037e49245b38b87237e3d5444386d706724882924c0e524922d4a92bcfd7237e2d8a92ac1491115494e8df8b6ca49b15fc3a0524b8d363e6a80ec17b203a43d2924c1492499480e92587f524062d5a002c5a900ce0012901cb532492480c5c48b87029245e4352887f0f22464a901cb531d32210c422883322f2480c5c951799d7e)))) (q (q (ReplayFast.packedGroup 6 0x486a0e4c1c903b93cc60ea8f30904b149c412473989aa1ce2948c1b925214f3628d9150a7971c541c2915ca7931c741b88f32a78f0bb47de53c588ae3b429e1c2d70696091414982f9052140fe28a903ea44f489c7c753c18c624b143a84fc58e160e2c7e253bfa05211bc42390a30ce14ef637686e91fda3f243af53bb88c60fcc22453b9830614c438e85210a0d4ede35f8740a76b121c21b466987c20f9433453b389aa145c7ee53b187c20f9428c848508694ebe3528e8ea75b136428c8544a6131ca42834e098c92117a6fec23103d934164a7863112c533ee98489c290ab33ec70488551bfa084c68252cfa59e38c29d5c3910e9e4ea625c819aa74f003c00e80bb274b121c83e435986b2141a9d1d045051d4e8638e8506a73f11e483ec3e107ca41f29cec48127314e6e1f083e50a42186c21e539987ca0f8c9154e218c3a0dec3a04e0999f6343c70482091c414e5e2858eb924594e561199374a72705ec440539189ae129a9c7d10b211d1086066842108b54e362d986888e73145c253466d854219b2398c73109be1ce2336c6010cd94e1e9c38b54a7170e348665389a2023eec87a53878182282a806c4df09da4032902d20521e14e161f88434a7070bd41b0538194960e3451d495992b2256c2b552078b4a086c2c29206a6f30934127800926f14dfe0eb81d506c9494e0499252a6fb1a642b54f03809a3c0a425c1cb10954dee02b8078a60b00fc98253798aa607b29bbc09304994dd62c28cd1807e07b265cccd104be32e29b9c5a503f94dc634982e0a68b33241db9344a6df05f4858536d8b0a08e49b5c03903d94d961169364a6d30e445f7536785e20caa3b3c5750ecd1d263a482dea6cb16949b1c05704014d862f082468f3b05543ce4f519ea207829afcbed17ca4d763188bcea6b716ac0fe535987262e929abc2f306c14d5602d81faa6a72a8c5dc80c1143d4d462ee8604a69f0e2c1c98b98a69b015c0ff534b8f920ac29a4c057268f16940ff402d8faa1edc016513b8dbe44ea9a2c52b0a6207029a1c38b07120e14559534180964cba99fc38d18694cf6112933b80ae16ac0ff53398116091a99bc6bf0e8d4cd62f28246a66701349975331809a07d2997c59903e9184e309856aa65b01342cb81f4a65317cc994532b8132193a994c5ab0ca120fe41f87c4a633022c98c82aa83b316ac783402d805a0762993c259264b009c749532380c2016c22d53218bda09cc79a531f8aee4c6c98eceef0c094c6e0168e92a6331f241235317809a165c781c2af1e0607d298ac5490a9a1812989c087048d4c461f9846308954c3e26b851f0d7a3f7231fc63f07ee1162981c51d083611e430b930187d610d201dc58300760fc297ec57f0b0e1c1a97dc4630a6d473e02d92d2873f058c1cf81b50361168e23486310b461d3425a8537239e1122978cd471c0e09ac7255045849e095404982969a071b4c822498b8a42262a67ec9b721d225ca4c5c71706ee1d0c17b898b06ee397a67dccfd042a083c10c8cfa99fb33f410b820b1a0537ee9788e5099fb37ec67e52f19c2e09946ab52e9a5e2385a967ce1104be353a84cc12b1bc1424684890991a86098469e509984c64ba2848cd531c2a097c71a4f4f8416076a70fc58b0e81262e81e911106724bec4c583770e2e1d7c16b93032122179c967498b85ae0ddc1ae8e1f12660ddc38b8f2305ae0ddc1ae91150e2e1d7c81e86ed21220ce47a785e71c3e4264364904311ea26447d993011315387e38b875f2122179c84c930306ee40f48888343261e4c1c97e92d31c3d4c3e1a187170ebe42442f3909906ee3ccc98182d7207a1bb488886c90b160c3c19c930b0402387c129930d801200640a7530b800e004c0a750918e2e0ddc84853018b7e389a70fd3011c3d4bee37681fca1331c5c1bb930305ae40f43af911125f642643a2874120b61b2497e831325f22e5a84cd03d0dda1c5c3af911521320ce47a75099867240f498187170ebe179c97d82d706ee445488892cf06ba39dc18992f9162625944b38bf7213216fc5fa4f4f8ce63d3a04bc1a3012e036297ec1d50be64bf412953098b7a2712967d2cf25654c1e00a801720854c162c581eca6070ddc94dc71725354c061a28e2292eb0c1c3a048f391e625cc8ee8974a5ff25b44c191cd11c14bf600e9042a5f70ddc73052f9868a38e297bc78d10994bd628791dca5e711dc2a052f19aae097c71c52ef8b7a39da976d24d0ba54bae7088d4f04ca391a974c26b1c014b9e0558a46a5cb03a407b91d5a3aa0662971c5371d733ae40c84e0583a2075470252e1868a3722959c5f3049d37ee1088dfaa3bb16fc87d8eb2812b025495980ba832b16ac8ee418b831613840ca46c78a3e1854363873e89bb137429b52df8ebe1d843768feca5bb0e8c81b52db817a05440d5500588e201bc29d900522694b661e28de0a5af157c2b2864aa5ab1a6c7bb52d384061bb42d58762a44711e4911524b82b61b5c1c9924b246f48dc7594f658d6a3d9434652c19066400c960500f88de403c81552d18396073c18d52cf86ba0d840c38250a59b138c22452cb8a1a14da85ac7ad10421eac29492ca882716f4037816f216a104a965c0c107e62064964c4e3089547068e087a8a58f135428b8544a5834b045bf52c589d21122961c83320554b065c0816aa57f) (ReplayFast.packedGroup 6 0x29840ba92e502aa51047b952e594c214540ba949f10863dec0c8884d100a211480188411dc23dd40aa83c302de4b94032946d143546068698b96a1bf0554a424a61a10205540ba851514c2437ca4f8841108621144268ee11ef6400c4028199032205bc1e180e900ca51b450e50df88160edc0aa8175286a3dca530c40b05ca420418890bb14c237527abc6cd07d612b27a8c6b90d313cde1c18ff09bf3106c23d843a986f11bc7e54c218282497a530cde10a2a05d40e7815529420c0c53082ff028e050c16e8df91b761f8c3ed86a30f66077c14d83c30ff61ff43ff88031dc23dec8018fdb033206440b7949f009202144e7876e94c30c0c17882ff1bf237546dd86a305ba00c47a84a418602378251ac2a9077d28261b78de0881750fc90a840b258e4a0c0aa8a09065e28d481f8c192282298251acc9914de4fac6104a098dea02042ec8a088817102c37a81751eea28d48409053187e2fc42de9283148211cc8c0945f08ee30da51ac40b146930e685583c2946b05d48298f75173a1bd419785d9146a0dbca438dda946b1bd42ec83b7146a2f4a606c0ab032128d62de93ef21bd102e84081551dca11dc242846109aa05d428a94a11ee605041bf8f370e721a6c1f083ed0816529c51a8c3923022912205cf7502ea05542058f5723023032a53c6ef05ca47bc181835d294e445c0b2832aa9570a7c1e154a98dea0d0276bced70c8211f427984f508b213343ad54a785ca48441ae81d51e4952868648fd3294152961c586d302aa4fa480684e19082138475554a182ea528282cc51120b151b60ba819103320f0c051946ca7bb02dc21c50c78a3211dc9ee913e913f227c79290c6a9470fac9d951ada35a2112270c4e11d65528628a818ea93f14347595469870e2e928c0c15523014f6e8538888946b1464a348ee509aa11842428477146a4f6aa4ec3c3293752343ff53db89aa28fc86485bd07e605049ed54698f22400c3ba8fa50ffe222439883c30cc61bfa51ad48d14630aa4a34440b946a102c5185499897247daa4bc383176952568308190a927428c44b440b87e616f420554919ba233e41098dba8817145c26a840b27b61e7c85e548fa1c20f0aa46c5bd1066102c25a902aa9170a643445489854a0f0aa43c5bd0b862ce2a42c6d7070e3be2a41c3830779520636991dca8ff1904a3a536987264da2a3ec1e3052d51ee5ed8641179151e61548bdaa8ef0a8c58454758dde0e9c8f7546d817a51b21ddc29b077551ce38b86c9875a1d7235bc6c90d6e15aaa38c2a9078551be7628506a8db0a64096546b8b7a43c2a34c7ff0785519e26a8f36a8cb0a745b05463880220628e1c87d2055102e41988110dfe470c205546185522f92a2fcde9065e1762a2ecef924af1ffc1e0518180de03041f9916702dd4216369838b23011e763ce90850f293b5e320847d24ae3b5c2a0545b8dde1d6aa2cc47f01a13d5e2098f5707ce515e34d93b29eaf01bc2de816f1eae1bfaa2ac2591c2d514e385870f186951462bf85d09df320cc80187e921e22dfc0b5816f06320c7434981391df1513e1c58387183d51365ed829f16b1512e5ed82a5161151260f192769df30b8477c884aa7d71a949f554478d4a1ccaa22c38b17c11f763df87dd05c1510e3768762a8830e1c5cf543f8da60e2c385943d8e9e229c7bf9284a7cf3b847dc93e6a8771c5c94a5439848a0a32638d11f18e150dea1b8c2d0716312aa1bc383072231c2a1acbbd07062ebaa19c5530c320954148543182aa43b2a17c5570abe174a379c55f0ad21bcc9f053098ad215941f29308a84f155c2af85d09c13157c1f1856507ca3822504d427141150b62df8df2a8573ee43a94a09941250a60378cf8a84f170c0398d24a84b020467c52ed9f164bb2a11d41917e5460637c887d1dc23ee48c090b0869b01b43ce41cd839a073c1a6542183f607f402f85ae813f027c12a541f8bda094aa0ec1d103aa0a32a0dc39d27ea1512a0cc06d282f16fc8b8524583c64912a0ac5ed04a94e069c08391072628b2a09c05300f150462a985630d9d503e0aa920aa81b1bbc3b04eed8a5e3bb404985070e42094a8f0c4c30ec5033606691e0a81709241b154098bf20a4aa03cbe107222ebaa02d23b1129500e18c831d05c216742a7521d8f564872a00d00321854ffe1e68de0a7fb1c5c3a253fb8da641ea9fcc39d1d694fde12c8dba8c1f183c2b553f58986466276ec52f0e463b741b153f380de46aa448c8910dfd41ee0aa907aa7ab0e1c1c18bfaa6874d0c9ea8acca7e3001c00480d8a7df0a9414f8afc9f4f0e2c7d393e99dc23ee49f453ed853a0f0a9f5c38702aa45945bf887d11123b84402819f01da0f029f4c38b27cf457427690b0a7cb0e147b793caa7c717242e68feca7c30f8c24984d2815f02bc05980229b2f3914727849b1b2d4f561c193d4a1fb014c87e454f8eda153a9efc8d711b6008a475c8eb11da008a93cc1af036213dc93c53dd8982150a9edcfe70e721a6c1f38ed58dfe3b5420553d98a4e3ee441784e522b94f5e23f85430982131422d850303554f561c0838515814c7e135931ea62f083c98b53d38dae47729e8c25b26254c9e10993269e9f15c47a7527384b249ca908c3a7242110661ef84189f2f05d47cb53cf8e163ec2979c51925e5486e04c824ca37b058c8de41dd874a)) (q (ReplayFast.packedGroup 6 0xfb425350cb88e24fcc7c450b1a802211283ac0c12395413604085d910a93f2e0a09296984316f4a73846f108a30847e54f659eca11ac8e450278182409a811c06f2045409e8e48f65896e113a338c601054219c22d4c69d0b5131c620d864518e10406037810089bb1eb47708821108213742254de9a60651ba638c56b1d8a409a632c6ef07421d82616c41b08f248aa600c463235a4bea5ffcde90876167ca284b3588de440a333c5bd277d0ba62df90f0825f4a0c0cc8bbd05d204bc29081990cce1c741b88b3520ea44044218ebf0a1e3ddc4d38bfc966b04bc1b8871d219a0dfc29082e51f9a0d740c387450c4a184412849a78292127a35ac0a303150ba61748155033204bc9e48c710ccf0ba40cc90cd209a0664174850f065e2cd2174c199177a066417486672202210c4228f7b1066400c35a89a70b7a43c45fe814922f1269e60091bf18cd1ad688088431d7e143c09782e90e2e521c8508149236d199e174812f03321bbc35a8667296a269c6328513267d269e38b91c721991ad638b86b485d304bc9e4812f033242c417490cb1352269c6168bff1eca1b5c8e6912318dd432ea31812e85d3066409782e91779199e31280b706f63ce2174c6ef0d961c5c29081750a1e44048668843108e0dfc7bd90a30ec618a417485bd08de19bc33385f90e8e0dec0c8826916a50ba61748bbea163148436594a90dde42c41b891d90c4a432a858c15502ea44b4597807302de1e3c7709435216152d61b894e8a90f06645dd47938b7e1e4c81c54638d9643341bf851f0e2e05544458141277b4a2c7f3533f82924cfa9b4c14917754cfea1a888298e331c46164b35a96a12948798b34a4771a6c90c512d8a1e521a363c14111151ad635a837f225a52a235ac15502ea42c486687ab15223192174c7170d8e1bbc3ae875b06fe43344d489a70d6a0ba47e45181a77a1d72883c3ed09593d9638b82c71ec9440e2318c5ca09b4da499f8c069fbf09846e24dc19b76081c6e04bf59f56066ea6f83bc833304bc0cc8bf502ea066c7ef904d0b7a441a826cfdf209a05d47d3926d02820524a6c8c989fbf0e2c1c3832f174d3cee42c81f483332fd40cc94451d4705d40aa8f72833344044268805108a400c4218f7b10823b84287817502aa05bc7ef819897eb04bc37a871717ea194c2de8f3b0a3637cc609cf8b28a23a8c39f4bf5825e3cec881851b29ae0dfc963904d0e2e05d48408bf506e21d0c858926d02921a6c3d5923b18252fd65fa8f85187d440ea6b837f258e41340ba90bb210249b40a48c3e9e77440ca31812f2882378ca6d8f3aa207440c0978f3729b64602881c6ef025e1c5c88153e98da64fa48e154e98dde432aa73c46f0a753d962438f6521415336420853aa933213c3e24fb38e2e3ecaa31c32f033547ce36b8ea1224747cc815511382823f5a7efc0bd00ca3f7a883c3bd1ee652643ff50678da6441a591c6d10ec5066e591819b02ea14a4588419b8dea04bc0cd904d0bb22c8c2e1906700e6448c5db83711bb5066e0ba85291646444c0cd8b448a53055429486d327d20e2c755887d0f1e42c427286fd02de518c3d5419b9646444c0aa817500e605bc3c78ee1288a066a889c50f294a129458850e58c364762591c12f0dea2c8c82694d70bb24b1c1bf81751be616f42e18b39186f05249364b238dea2c8c85d8340964704bc8728b2302aa5334a1a90ea96473cdc880884522262c9c2de815521c6222c59181410a3e30da872c1750e2e1bd41a086ef0eba1d6c1bf83230c7a370486690e521022c92872c6f50b8637cc87285d7040e16146dd54e599f236ec1048dc09fbf3f7c1e150bda17a3f9aa71c1d703a60caaa70c3bd0da63eaca6fc7fd1ef642baa41c875290553761c38b96a7ab0e2c9ea53f7a7ee3722826c51b2099536e1b88de0a9b31b2ca3354d79ef2130c81e54d58d36519aa69c32f03295346197944aa99f08349a054cda10231141528b24a997075c0ea835ca1bf3a7486f87aaa0db1b2c8364fdf85323f7a7d9d0a106063ecaa64c7172141531e27a875ca98b1c3c2888a9aa987187c1608296a983034479254bf8eb64f1c7e454b9807a053a097cb3d178605d48298b3d17764b1c097521186020c0c7f350cb874e484417290cb23dd3f862c486269e73078c15c8296844710543fc412f967a2ef40ba815522022104770819910863dec866850f167a1bd47f0812f04450c4e23d8f38844702f48808845200605bc03283411bc204b417882231baa37041898b98825f2cf4097832f297104be0ba850f2202210c7bd8fe102aa21047708199017a21148018487025e52f6032816ea96f1bbc1d394b6a9771b5c80754b98dea17646f985bd0b862cc2a5bcfc923dd52d62528b20a96748fc8f654b18ab6189aa57c46f08c631fa37bc8330ded52b62b38626a94f0fb421b4eaf82aa3abc0cc54a18d4a2df235cc6b905d1521e2528b02a7d7121c09b454f8a9e0b7a863c629218d42161df90e103212cf6a43832f29424fac2058155210a419c9f4869b0f1e43240a0903928ce2cf2a50d3eb0816419ca528b42a3bf477c21b5461a8c228a29f5d08127d6521e2058f7517494fae9f5840b290b42ec5f6546d890a3b92a2fc83b10ed50fe2058bdea7df2f3c0608a28a7d72ed4205d43f08154b96243843894c33dd45cf440b8816) (q (ReplayFast.packedGroup 6 0x2d4c50582d108e60aa472a519d8a3248545ad92830a8a151c50584d908c211dc0378b5d16aa16f41f990d5101a3b8440d919d151654545a982d10552374274dd0bb2a0a4acc3ad4e159c2a3a6c73586551cd938567378e750cc239e2703c11f021206aa700ce0124ea49cc7144e019c0e385412e8e00873f034c1cf47e58d4a44843f29058aaab40045ef52ed8e2e4bb2aa9d3210e81502e1ce898a9f37008c792940a8c2b18547cd4037806e08ec0879412aaa315dc135931aa53b06e494e51ad8a2a46b2a6ed4dd113150e60bd91ed0692028ca1c554f9efe4dba753c70f1d4d553630e93b6aa9721d41df5549870a0ef2a1dc37b2875551e8a9856aa52f11dc94b5183865e460aaa2c6df07122fd2030c06103fd550e2868875205d55063698faaaa7f39f470b82611c71278e29d93ab10811636241861b0a361d143a089e30a021632a9ec71d06e61d12a9dc6170ad530061f98c00a307460c37781d9065554e615687d50ed24cca790cf2110ad54de3718760aa6b10c425655338b4a3c1a500c073140154c62c183f0a673178499c4327898a0c9c10043459bae0d146e24eef8c3e10e2100cf290402017c26941e19dde0782a97cdb31b96081c6df552d9ba235a40748d3680f3004400480788f8b19649a8457b8e0a176216fc69305bd077e2bd803103bd000e3e287cf03ea000c123552b8a0a06caa94c38b1105549e072942580de5092a92c3a3131505fe0bf81aaa79711fc9e552e19bc64b846ea460784c2181aa91cd1d2a43101c73440138026006406e5415832a16ac06f92d70c9a192c7ad85531fd94bdea0a8296a3ab05d48ea40ffa5ee03fa7c1cf8328cd547e584829b16b11cf61d4818323323ad4268916903651cee39e873aaa3b026412a551b80a601ec6dac00901b934f66da8d3caa3312dc208551783061c8c7f5916906c541965a7815916a63dd454590651066400c5bf816b237e1a6c0a08b572a2e519c5ac5065969e2d4c7ba8a8b03061ffc3cf8845112a0ef41e190a522020dfc5b08b5920ca05040a48b5709aa519ca6c869b16be459428a873309da06440798a0b270706dc8055065969e1b5c0ac816b20ca1e4434d8ebf0e464e0ca338b57202a2d7c1b88f2aa7070c049c1551796a64404422900310660d0c0c195192a2e0cbc5a781590dae403487891351df22d842d9806506fe1c8c1b092d300de403c5058b5b058e0bcc12155198a1e129457e551796a64404426880507860a641de837f030621148018833065e2d3c1c490f1226a2d842d980650e464b4c17f8242a5a74b4c8e781610365545694881b916c2545490a8b5aaa2b4b1c5ab9517104a2d7c87f84c5202e16f45a88715065a5452a8bc14916ad54565a7838f20cd4fd65ac8b4f16ba4fd45454cc18bea094a65fccbf1982141a44ec70b071605d43d783bf09722272a89c81b1f721132a88c511204d543e28a8f7b1f4a4084a6a8fceaa1b1e6c447950ba0424484a6ac14129a95426774801103fd4bc604280ac9b73015c10f807e9b6b36d497882651aa536d613582671a8d34f670a8d3d25e1360e6dc8d83093636d21fec5af07f93cae38b8f2aaa0f1b7c18e55058bea093a9dbc37b276d540e28f87170e7d53362388100a7af0edc09751838dde1d8a226c44f089a12d48c153cb81a64f5c0db84f309ee116c26781aaa01b21047dc93cb108a1b4c0ac83891df11146235900d2999067e0cf819d096e12e427584ed08a241043aa55018e461d6a1abc3570c9d46261c48f6f279d43ae1c3815b21d54236154908d231153fe2f68f34a7eb492c5b0817527ea2d7c1bb898b0e2e0dfc7998c3716ad4fd69258b611f8e2d441ce93f5293e210c75f901516ae2114801815b106643c47e38b5106d2492c5b0839d1082412436b92c120b60b5c84392009f8f47347e3949ea06b143c81a54fda06a2d3a813c14911051ac635894c8a01b206c77090269ecb40344208f64a9f7210c7d293d58a1a46da76fc6c109ae3b7a9a1d3d526854f5e0db93d6a1fb0db47da45f7820a43f204fc5f7013d427684f909c812b124404a441388e6104a7e2c50d1f8942d623390b49fc33f8421b54f98d1e109c34453ab82fa3ee47708715275553de1c5863129dd31c62978c70a9eb03045e654a982b652a27b2c46b0a75224e060846b112614dc1bf88410ec63b8440d86291ec953ce1c38ba2a9db45fca7654f18c3e10f2449c46b0a6e403442044dd88d603042be83f31082137440d889295372a6c3fe489d913a1feaa77cee11f721d443a984ed275134f61348d3ca9db210429b4a0180de2802a75c3e507c210f2a74c70b0e6911263148448a9bf01bc503545fa8be1aaa9e0c753096a4f02a6ecfdb293d535e1fb845a8a1714342858c9aa96b11d472954a98dbe3aaa9f3c4d71fd114d603985348b1b163421a5139802e00741f180d908b5403640d8ee10182067c0ce84b72271138680681550da64f9c2705487818618d441c5311817a4c42a37c2a9176148c62499230a247190489154638c3e10eaa15d42b108150d63db931aa67f10f421c841b09154c0e238846f14a14a5e20d845ca37718943a344a3887210ec25191baa46b1434915d49f23973adc39a51c9870653728dbc70f235b180439a512d883611e421d5123883648d26f4c4910a5a106c23c863f1bd141ae296906aa207) (ReplayFast.packedGroup 6 0x466cad555f7890641f2afac531030648c2af9d2912be31c5cacc55ef86ea4912af6c52b09b24f827efcfdf1b65554e0da9552abd71b9caf4c53102c64f82af3c4fd09f2134aaf2c6a520bd578e0aa91ae8c1f186430755e18a3615023c0c5dd0f01577e26c8706abbb17849e855db86ea3782aecc33b17a9575e23a87ac9b6b001c6da52d9879a4b62aead0f516c1574e3188df6aba306d46f04e1f860e387c0f655cf8fd2541aae6c52120d5554e0c1871d07360db40d7836106c6554c95455cb9f723dec8578fb0ab9355842629016ab8f0e240ac903b27b21e3aac2d5850ffd4f06855903a9feb0aa41c493c11fe951761688d4aa7cb056436b838927ca5172ac0c3711f690ec61d893431bc5304e38b8c12a58b0fcc2328631258a45ca442c06f0b7a11cc8158885110e3b4c7aa9580a8bf269c845857928bd571634d89a6ab7f1c54adf55c38a0610d2892c1590dae43c48929134ab8317e48d24dcb8596372a9e0cfb9103618c423693c0833f18c422680c1033d56fe7b78750ab7b0e2c8134fa18a263e8484555bb9f721d528cbc3f30c6203048cb920aa81b0eaca0651678182119c1f9815522ce40ea756cead207546be03791ae9e83144c8414f0f89d63d021fecf0f07f956e668093b30b06120c2ea435f86be0d9aadbc22d269124462908910ab6b3f4c0b455b3871e2d42791c7191e4556c60ac95afa11e56b67e99038aa071b2ca8155ab802e00840b393e0ab530564ad3c803207548963719537244a1d72ad2c4570365568e297935b284213f48e855a186464d6aacfc159218537a628e8de8aaa70bdcaa9559d83fa4d6c2d68760a51f07f49ad86ed1f1906c60d881af09a21414947559b83fa4d540fd855f000e17c2accc01d004206249185597879a262aacac1b91f59409e2899026a1bb01bc86e55939fa6499aac8c74506061cfaac7c7b7039149b60ba926cab1b1a6c874558b8afe19cc313484f90b2212a3c0c6570b32110c0648639109e1e02ac3cde105fe561aa7ad4f51559561eac38dbaab1301ec9b8c011017520fe2cb804d107d04e609c93709e97023c7a5558784c237227efcfdf1bb937f62cb883e9bcf00e46fe4dd39b92097c6dd4dc59b8a097c6d94345868a374a6d7cde71a63101c6f94d2f9b5e34c412c8d2e9b5f099412d8dae8f3b05542de847300de1e7481d55858dae3be2a47d48f0315560e3ff881120065606a8c903aaaff1dec056557d89ae3f9aa77c1b71f594b060ac92c0a5c70e2ca7747ad8a1e05ec05592e2889b1ec445487ad10420304318844c80d7016c06e400580d60012abdc3792529468e8de8505234555e61c38f848707144c0a48383110555de8a384d2889f0fcc233844e8d871b8c361553d8a4254f2845c149211555d628f84910d7a4c3c789873eaae707040975571a47e3f5aa15d42b220155be3528f9eaadb1b8c8cc556b83763b3aab4c15502ea0e2c75555678282558a4d3c513134d55961e18809a15605c21f4c0a50eca20241f455638d8a4f9a0c6c51302920632ab0c1b921fd557e371919a941b149c289848d02f6423c38a8a0caabb01bc89451aba1b646aaaadd0731fcd556628f85069f8b05d47e2553d8c4a54f2aabc175071606443cd8ee11f7247e425c9142a4af16842ea40ff81fe14da401d00324ad1e2e3c58802a3b7148431291daaa2b114c3264ee383061c8c1d4836290af21643e38ee30a9a215aa58c23d0ba920fe0fa883f0b893abe0ba80c11d5d510e3698752a7d307f49ad9442a7231874a9e5387875244527cec5110d4a3e728f9d271051a2d4a80fd01f1d6547260a09466a33b005400d80dca2ab075c0ea8366a18b0aa45134e9d85362c2a04dc09b01b936c68e48a9f07022a82699cd331b6137fe1318dfe9b871544a584d339b86097c6994d11a82245525accba915460e345cc4b55871605d43858fab09723dca546c53d16b10d362df834c8a7b2a345ae8b551a222d4c8ce853d036e2a2c5468b5d09b205d41c38e9d1f0a1eac5ab90030a2e1b147f3814124cd14f65468b5d0a7a05645aac331169d14f65468b5d09b214f4405c5190a8114f6241853c8f0f05040c5453d94162a345ae8d11233a01bc29e846116a613645ad82d1055211dc5aa83f3218a1e1c08180a921ba202c40a87752075202e5ab83f321aa10342dd85c107ce0fa49d9873910160c343dc81c91c1943761f98525091a052428990dd02d21a6c3c78795105e3b4c36890d50b661c1a862c811200610340b483e7028205249c88b569a2346741db862b1a0206e45458175037611dc68850658d8a519a688ca0b00de4e1c7574a8da33a34441db862b1a0241945468b4ea0cb46740dd8a0b00de06e454581751d5e4e1c23e914116b534465a990c51a222d848328b5102f647cc5a781630dde3d6c1d5909b0a0a50345af81b3278a414c5ab51f382b240bc3fe87ff1ef6423c5ab851709aa4b02832cd1116c242ec8324d119a222d4c369905116a247cc5ab927589063402939c309276547ce0a4851320f241dc5af869b21bf146c38e83710e8543166888b53233a2a2c0de908102ea12245a890df1a022d3c5ab90bb02922d841c5926c9a232d4c5ad86f50a3216f48628541090a282c168806f0552395c68882410bb143165a98b5b233a14fc93981b715164fa484091f316c243145a8527396b6))))) (q (q (q (ReplayFast.packedGroup 6 0xf843d695fb07b2359c25f43d98a3e0f6225fc339065a242c729897687b30f6425f8cfb2a4a249c3658e2099f757c447744479276143c235853710863afc223895b202a33ec287853710863dec1f08d6796fa408434d81410a3a12b267dd6011375111e287893b08d61b4c29b88411f721c543a68629109a1e340bd800f002e01ec037893b088e02f4834939a93c706ec94149dd83b6274e90a81bb2c1927164e086a513bd26e64db86a513a924266828d6691d311ac23488c49157423c870947087b30f841ec450ba47e423a245c51520421e9444d8fce87b3147c3658fdc83b7068449d83e111d2366c0ed83d90a3e142c45589c50916539a455c8e91b36076c1ec89491276142c2dbc51f1841142e28f83e11386118c29d848b90863dec2878fd702820b9a1ecc8e907b20684a13893b0aca157c28589b70b7a122c32385b71381122e49c8d9b03b623a41ec85210a1626d4a5789b7115614c42de83e107ca1c5c91881732202143c4218f7b0322122c8d248ab936a0d0c47089e3138214bcaf8448b8bf2189424593be8a17076c49c88e91b36142a2dbc6311d19142e4a4851302f614841ec893b08c64e5c05194eb0bf218944a7866709170a7c48743d98342255a0edcd9b034223a4a13893b07b2122c4e98cfb138a22ac28589dd137211a4965870f10863dec7d28fcf0e6a46dc35486a10bf6249474185c10b6e1954484883b03c61ecc0ed92d71c393a0e1f08e830936408267dc5690aae366c0d088e909161b3ca13922d19f6272c9d789b4a45b15a42ab8d9b12760684474848b13a61b3ca1383e1245a26ec2de8e831d1e126c6d483011ced48b649d81a111d2366c24589d308d2143429b88431f4a3f3c889c6a51281274e4e989c313aa26dc231922d0d4a5314421448b929e068449d83e107ca444c4e289dd08d24b2c387850d10863e9439a91b70bf2249428e94eb086a02dc24551138342509c1f0851d2c36444c67d8e770606589618084aca22714548808b7d10861a6c7bd91130959586e61089ca9be314746104d9b834223a449c893b07c237c49398d9b2c36255c2de96251376423c871879eac4b49444a04d9bac36255ca1387172c4a3cac23285bd1b36589e1bd853c9b370a7c6cd94aaac4b16f41818e76ac37509c0bd800f0042585c4db814f0a26052424e91292c36101420388c5090a3692b0bc3e124e749cc39c4df191d2253c0d08957127237c4828908111dd37c647485650abe191c0d09427127637c40d09427001e005c2de8df3036e233403d806f1a4943fe0a48da89be318c49584d659be2359431880c111993e367c690fe91d324e40d088e92c2d588e0378d1c91d35834afb84891a0223a428c903121022382474c17b0706588c829962111d1588e4769621836e4a0ab0fc17b2c3558761f086cb2765586e0378914ac2f24ec0d089492c2e118cb0d51e7a3ce1812b0dc17b0a1e14ec4218f7b032222cc051939b0156255c487895b0c3e5284a75851d1281586671c8e5104ba39f2b0bc4632c2e15942b4855f0aae4e944ac56178e1e143496588431ef63e9439a85f907c247b4b0ac0a325c93bbe24380b71ddd3e3626192d71f19584e0a487e4ac2306dca36560f8e720c349d9517d8a66070265accb522f958361f0800f07ca007428c8797090613548ef84350c3e02eaa95c3ab1eb6058ca954eb981563ae2b04c14919dd5806286853710863dec8108149128106860d095fd867624e2afdc17d281d55261f08141029257ec4e04ce98a1e14542899548888f149465b8ce9088e349aaf4d5ad20415666387851523da408439a802b010e55c60568eff26c14e9e9d3939aa7c31c5438789de96d7146421e41a196d6068449d48eb89b21e5a373c7150c621d420d0d08111d606849f095710e2a1b9c7ec9548aae30f844e0930f13bd55261f09608a7c3423c0a4879f1ef6400c421926722023e1c984c9d112f2058cb004f87a11e3dec3fe954891d706841f0800f0042007400b88ef11d60e1498788e1211e3dec77dc7fd077906860d08efb27c2238442196072202239277dc70f0a621b9c77d81632bfa250277dc3e10a2a4c24ab8896d12e225e40a08efb1f0d4c267ff954313a11b9e26c96072bd627047fb896c8343003c0108499029e1c3c2888569068615943958729211e05243cd879f1ef61e947dc90030ffa210c44d926722021cd42fc9599034255244e841a18e1e1b9c298872b06860f841f2849309b257a44bc8519086a0e143a89309090618a40d046e78da21b9c4bc83850e9d068626c95ed2bd206845d089792c1718c46c7559991ca4d1428c959896d70edc1a186e316d64204b0588ed27c2210c88088e52bda581c0a895af11c14f861f08f7b1f4a423c810912127c22382b05c52f07c2003c0108717261e5664470814f0a3605240e08d90ac13272c98789b4a7c3050477dc69b1df52dae9f08b6b2c12582c84781490a263decab8884307563a6488a89caac172dac9f0908f1ef6210ca4f8948ac1356c49f04b6b8dc657b40a895af27c11ab63568b6b10ed4f869f08940aae355c44b853e18dc6135c29793e107c2135c37186c51fba12ac18084f51bc2069c3ae560787c21b149d95605a05e42ac93356039faa4322b00c6e72bd957fe38e95f4abfb135c37393e0967b070459e55fb89ae1b1425555f9a176) (ReplayFast.packedGroup 6 0x4ec44ee830a8ea7255c47384d90a561ec44778a9116d61d4c4d94b6b91de255c7c98a9111ce076c49d800f0042007400b85192ad6036c4669607018255240a78d609523239c28c895711ce13642a0848512fe24ec3d888c10182005c0ed801d01b6239c4ab88eb0e9624ec2b2855f135a191c3188d8092ff0cec4ab48ef8f62255c0d0833b12fd22e654887aa8f63255c19887b0916b14ac1f284930a364e823d8c7b1125d06760ba819c8f63239c4ab81a1126622d44b185650ad2157c2ab8ea10f6222a49e790e712b122d60d0893312ae239c26c852b0ea71b8cafc444d88da11320edc1db12922dac4ab81a10ea622d4475898f2abe276a45ac4d92bd622d44758ba0916b581c0ac88eb131e26dc81c878f1f724f3c65b89d48ea7255cb0384d92bd62dac47781db034224ec2b2855f0ca622e43238cbf0c62338445a8a2107121b7c0ac91a10ea53386318800f0042053c6d58ff5029225b245cd6070dc6557caf688b91306054415488e1078532fe46693090552552461ccc3924cd32de28d95fe96d723bc4ab8b6b196e06e49d64cb7918224ec47589ad08da1364af5896b2c0e05644d288c109b243725b5c1db12ae0cec4d448ef83b6255c274894891cf076c4a448e195221ffa274c519036e3b3a26ec6e32a0111ae0a4818a888b071c7d641db92ae11144598957088a005c22384dd003a076c49d848b088a111c26e800f0042053c00b807b08d625b4037960888d711ac2998ce90a6e2114801884102b2149493383f300de557caa486df196e20ba26ec4450a6624ec674848b001e00840a78533037e005c03d84e902aa1372274c8e100de05246754445888a111e0d08932888b24ec2998ce9088a4bec4218f7b091605d44858940888b1114223893b001e0084274848b11c2053c0a488e7090e118c6c548e791de24ec2b2855f0c8e582c47348f98b824352476c463197d13a6222917d066a23b422388f916d613a44ef4b6b942e13a44bb48f991da05d42238963200224ba476c53319d2111c222893b0a4a003c010801d002e23bc9ef86df11da23e4473848707e6118c97d8ce1108226ee0ac882e91f318c48ca88a71fb640a2476c8ed09d3148485c448b87c2135c28e86c51fb9111e222956d06fe43344694445888a557cafe8fad125e0f9424993b91ace3ffc4b144458aca157c22384450dc6192c7f54445888e06d42998ce907ca124c9dc893b0aca157c323848b136226cc4d692fb0e1611a431888410b463a2c6719513088a045440b907112d5122e1f28493277223e424589d508d218c48808e8b1082045440d8fb920e24eec4bb84e91f61122e47c870b0a6633a497d884110863ee47d293cf0e6a17e447c83e509264ee424583e1001e008421c94eb022a1474838814f12da2e840a48e5291f30f9424993b90a6633a41f0846313be552429b8843108a3dec7d29003031642bc39a9267014617e44bc8439022a41c2223d55f090e0f840da853319d20f9424993b91276111c4d989b10e164bec4218f7b1f4a1cd42fc92e5086a028c28e818b02922692223d55f07c214cc67483e509264ee449d88f925ca111c2fc92fb108621147bd8fa5200626eca7487352a9242ba4ddc9bb0292499c198897692331c2c8e548f9aabe0f9424993b90917028c08390712202210c7bd818b02820524aa4956313763ffc4b6430b87c20f942428519086d0b9e0c1929c83b7037483841a18342076c4ab425583764b1a0edc93b0686076c185817b0a1e122c23485371082210c7708fb91ef612fc12a850f07c2242c0c788f90282147c173490b8a1e420a47cc9c12a4a444497f42558616143c49d81db04aa122c234853710863e947bd81a10abe155c4858b6b0e1e46dc89086a50e6a24642fc837523da028c92285d311f216fc73b4b6b8a1e05ec84189ba92170c2c6f8848a91f3242ca5088f8897f1c548c7448b84aa253a1ecc4bf10850c2e4a482550616076c1a1800f00420f644ea961d1b3626dc0a789db02920cb496c8ba1071e36821ecc3e12c26122c4db430b9276076c70e82550aca157c185864707b22704369863120f637dc0dc88e087b30c2c1ec893b07c24eccb0e869b13be4f843188d0286170f6449d81db1c3a0d0c1f0801d002e4a446cd88ed13761ce49d992c7061606ec46580db24910f6649d8e1d07c20f9439585151d06122c74687a91ef60f648f685f901462daa746c1db25220d0c19692fe9d071c3c0bd83e11d06122e39c93b302821a6c2454e839382467c4508519097d394e3188daa9c3b003c24c8021029e09540d09427029216f46d44d9b8a3614acaf94d678aca15a42af855712b133ee35289b493bb02dc31344bf8a2a0f841f28f7b1f4a0644ae08734888f0f841f284be84ab27744a48255274a111a493c1b525b20f5a223c447220112fe28e93b4888f210c2878f7b02f60f841f284870322028c97284370bf214741eccfa51ef605ec0c78149250226ea12ac8b303b624ec22383d90a1e11ac29b88452006210c75f8f7b10823b841f083e50f5a57ec12a8927097e40548f68919014653c2493ccfb124e2704ae28e2084ab148412a4cfb801e008400e80172a4a444447091bf27bd095628787ad0a6e210c75f8f7b0686159400e84bf202a47b448c80a304aa0afc1ba92b887b3143c235853710863dec4208ee10686)) (q (ReplayFast.packedGroup 6 0x33ac4a046f799f6272a375d05f19c226d2323c0db03b61bd42b485570c8e1b3c12a856901b6155c0ed86f50c8e0f8436787390282111c34d89d30ea606840ed893b0332231446685bd0a121b4c37b46479276076c0d080db07c24ecc32389d3001e00840a786f51372509c2de84650dd6055418591af14410c2e2b2855706151bae3528149033236340dd88ca8c8f003c1f093b30042053c37a864713a6509c37589d5029216f46d346eb801e0f849d98021029e1bd4a1381550292443c6d184071b4d191e1f093b30dea274c4db94270b7a3a3a0ccc4672365036e3238949088e076c0d080db0332224c49c890f28161c74abd86eb0de5224e06d8257274d191eafb80da8a77146c9c845298a3611460de85468333036cafb81991292076c0d094a512c5066622390bb129225dc0d040db888e1c740d081db127614a406d853b281611444e189ad0332143c46288e911263d94377838717411146223853b2816036c29481a103b624ec09786471352230422880c1229a18a40ad947512d5191e223853b2816036c0d0852903b61594097893b0abe22cc236864b28ea25247b28387125d14ee4a7893b03b6036c4b189492202210440d8fb92589036e29484470aca157c29d864701b622d422381a11276003c010961d029e23cc4d989a50c6205246c748f3ac3a146c7fd869b2ba6417c4e048b58a3626b47fd92c70d360cb467e40db8aca157c32381a1032e076c49d801d002e22d49eb80db118a030448448b583420edc2b2855f0c8e065c0ed893b003a005c09780db076e04bc37a94270b7a359229dcf8d0a53111c0ed853b0a5242ec4a488b512e61bd40078021284e58740a785bd21fe25b245ac1a11eea23ca294c98f088e14ec4e188b502e623cc0ed89db0a5206824c7c5650abe191c29d81db1276265431889d1131e06840cb81db0dea24ec00e8017284e16f424280db119a03046bf498f9276076c29d85650abe191c4ca863113a21bd40078021284e11942de961d029e27040a48da491e714ec47984470342076c49d85650abe26b44d4898f1366191c31889ad132b1bd4a1392b0931f149485d896b0dae056cb0e89a507e612347fc91be930742d4905453b8a7623cc0d0844712c642ec49c8977a1a624ba29dc8f3034224ec4bb84690a762104a7b893892ef1d2c4d691011082341497148f38342076c4bb89830a1e492c36986f506720cb44794983888e502c4b149778aca157c223940b0c8e0db438e81a1130625dc4e8851b03761d0cb0e88cd0d362dec4e049839386146c0dd87432c3a231434d8b7b136d25de0d081971276003c010801d002e18c44a481bb2c3a036c0a78d811b5603040a48a208de724bc9258962894f1b4cab441a183421bcc2538987132a58744c18149001e00840a788d31b2206dcb0681db0de6068449d88d3094e261c4bb899b0da62654b0e89830292144c83b869b001e00840a783e10aca157c4c786470c622a424cac6f30342076c37a800f0ad200842ab89951362260c367814f0d4a05246d649b183421bcc0ed88d3094e261c4bb899b07c24ecc34d87b092ef0f844bb899524a249cc4c149778a620f94249851b2c3a1c5c7ad89830a0e259c289814902e64882473c36f06c11bce47388d3003a005c3798fad137641c2379c8d30306007400b8b6b13be271449d81db11a61bcc4bb8183116a26c44b586d720f24b1c4d24b6b9276076c46986f312ee131480549df81ba4a724e2c93b03b6234c3798977138a060c45a92c7196e277c4ad4a919d222a4474249c591a61bcc4bcc4d1233525de2688151030622d40db81a7138a46641f0897713be32dc4bc873927661b5c7e549df87c23ffc92887b128ae25b24bbc00f002e232c4bb89df071201ec65949c58372060c45a83e1136225ac36b903f134a1ce47e593b28de7234c00e80170de60ea4816916f137706dc06e46f391a6060c45a853103b61bd437984d51376271480b8e9f136226944d9837f1f3927160db81b9118226c44b589a500de056488749bb83b61bd446985310de613541db88d3030622d45b581da91cf129c4a44509903e228c96244a791a614240d084a71265136e36b89ba894f076c29985310dea24ec00e80170736340c0da84a709b6118c29d884101ba41c48b78ce302a2134469688e703b657e44e24d2d87e61494369882f091a2502671c4a703b632fc67044a79a0606d41cd83e1003a005c06e916f098a338a186cfdd061a129a681c39b003a005c95180dd07364a8caa983e107ca159400e855706d20f5c08482bd0592094431392bb0879338e1b48ce299d71a948df897699d3126c6964ce399c60c2425382f720b5338e1b483e1095712ac7ee82f520b533867bb896c997f05247cf450991a6111c49c850912c632fc670851f2bfd338649d81db08c614ec4208fb910364b144268805108a20cc4218fa50da614242b2855f0ca2359c4a7850f29d21bf41e185f90b66522a65fc50903b6239c65b895b0e16444c7c44b6b96d632de4e0925113bd2dae2b285690abe155c4ac89391ffe24ba548c49b1b5523be0e392a28a131424477894093bb2dfc761926691df1c8c28e95f48a131c8cafa850903b63acc422900310863afc47390bb237e40544bb48e787ca124c9dc47b18da6418c43447538aca157c32593f883b7076c3a988d28617) (q (ReplayFast.packedGroup 6 0x97c1ad4d398a4210ea699c109255534be513955d176534b626b83f09a0b07541ab937c9a07161411985d499fb148421b47c984ba03b44ef87c9055d33ee8a08a2099db140427a9300916711c49f942df91660b7a675c17b0a2a52548904ce387aa3782670d51d068925264a48e60996f1c7c3908fc9255d32ce0198ef29703187c05b843a912322448904b65a7aa566254dc959253116062d7832a88bf135c2c0401787c6036c4da80170c82117a2c0c5810d821c1a429c4f50a891f368e585368a6b11bc29a45818b0616047ee47cb871a308a317c4cd0ec115f6287857c811b073c0bd850d0a463dec3f78fa5106230341a487330e6a0f7c2f1808d048e1a4c2b987cb0f9a1f3c42984190ee618bc302497f838237824b1c1a707591fc681087f11d4d256e54d947092b3145438484f51ef63e940c78b810e65253e1518b0e92934be472f494188ee106c8c3910892770e2c9d491429273196454849338aee0784302427984f2217a497cb11072629da487c38917cd23c60748f0291a7083c99648b38ef61f8a423c36f16a51b3e36787b286470c8c9aa4781843e4d320f9c59903e51d5e2d594d31e0d1b3e3e393608cd30434a0946678afe19fc2ea46498bce192a31cc2252691124e07584928ad3147421d45658b324ccca4c863884cb392c6a382631c51036606c826504d2096c70140d981b234fc12c8d4481b309741338d38803b15442a98648802f005c00e80d88a5b100c73844558a5a131c22a85068abf20cc8018fa28aaf14a40e1435b8bca4d04780824686b30d6c1ac4493809a02143c0447da8f2288a1eccd2f1a65069614282d081ff060c907407b837e0f5a010c02101b611e403d80210aca15a42af855701fe41f44ac40ff81b60f941f1845b01a6234c01089b712c6116431480bd01fe25243859101229a210425c92be82173eec8ba407b81fe2524459800f002e11c4037807b1a4503fe01088eb01b6008423e907d01b6008476b896312ae0f8c1f2847d08b218a44ad870b22ea22847d2961712821a94288872f0bf219a2010c0db004211dc28c854701b6008423b83e107ca146421b83e308b219a476680ff0a5a003c249801d0abe005c083893b012e4a440d28507021602ec3ab828b050e57b4a28807b2a46395a07fc0db00420f8c1f285650abe192422c847701b500864a4894f08de03fc469802101b60f941f1847b08b602f40aa8b6481ff008406d83e507c6034c23d845a804324e41ec855f0aca253c4a488b329ce211c8518845106611d436780bd01fe19244b1802112ae1b4c8154021929222cca73884d0f1a2114801881110863afc23a800f0042005ca66807b091601bc4a0814f0292269c676865d02d903fe49c897f07b224e42af8557129e22cc4a4847529ce211442390a30d9e1bd42e889492a4a256c28688b301fe23c433340ffaa4a256c05e89491166539c426878d10863dec06d80ff08a64ac432c94cc81ff17e41f0843901fe028c8f689328d9f270ca92833b12ae0f8c06d83e508be18a422d9003102220cc4a7855f0aae1bd436743d98abe155c4a78949116624e4a73884721462114801881110662104770847501b60f941f1801d002e234c06c893b08be270c3148cb307b2255c367c5d10b7a19bc48789570b7a256c2b4855712821b3c352915701da35f21ecccb312b61b8c7c98933239a1c3c49783d90742531a478c2a7067223c2659d40b2a4a444449988d3239a24ba49cc94f129222cc49c8c718a1e4232487c4610a3a406207fc9490a1a036c1f083e507c6116c4db80bd129e18044878435087202dc28e80a31166250423a92cb01fe210c0858ebf1f2640544ab43d987ca036c1f1845b08ee2524a73817b07b1042e49c894f055222ca035c08f0216114c035432789a20c9a5accdb116b12dee1d4951696d706d496e4b658a1e47520e9c1d328292a4628a94e883630e8c0d849b38dde3a6a358c9b30d61181e2bb860693bf097499c49db84ee3c5a4eac1b92b91274e37195de93a3179cac549cb848202024e2c0391b7124ee1f2893a9387382406d49c184fe4e524ddc289260926e628e8ede936f4e6406d49b5a73a036a334c66901b526ce9cf80da93633c1c2ad8f34896f12dca0149ad8c66521a4d4c0db2139266e3218c70932b1c8ca5f44a38a3e128a4c7c46d20e925de36993d892e7061c76e496d816e530a49dd13901b5242628d929491e71d34820844e91d32d948e648cd82ea3032465c03523e1231601a8093023a02ea45ad2d9075d224e2bb8e928ea7147488146f79b323972379c5310a0e132c0d645f183aa002400e80990be112ae90d84aa8c8f15dc99244ab835e060412644479ab63a241358e1883b751b428c9384834340b42688fea81b7155c2af85690aca036c4ac81a10956076c22389391f8a191c85d89628dd70a6c403464792723dd449741db81b615942b4855f0aae25640ed84ab1271076e0ed81a101b6111c7ba86470dd642ec5aa8cb68dd749444b6464783b6068428a80db0956191c0ba83e10e724ecc0a0869b031e1e7c41990032325191e0cb8b3d135112ae0ed81a101b6191c0ba84ab065a1bcc4e5897120022742255c4472176111c0ed81a101b6191c1ce86eb07c23e44261836912921bdc34d84aa8def3ddc49746eb8dee0cb437546f78dee0cb488088452006) (ReplayFast.packedGroup 6 0x400c419833b17aa43c489a8339160e567c10c8211144206d4164959b1b79030e880884510663a6c0618bd317b23e4ca358bd481874404422900310662104824815912e6453405e8bd9127a24fc8918f93178e2f54061816b028e1daa4b9d00310662ba47c9833915ca3e8c53f40bf9d3a02fa43ac2d701fd1ac61c48874817f2e74880884d100a148405f8c2b0d6230fca558b6f0c4a0dec4b993fd188525ce4208fb9201a3ec46208709266d1ac684a8c430d62532496a8c40817f4404426880506e2560475480bf12e62f4ca55899f17aa3ddc34d8dad16ad267e1b893870d7e36b45c14973a20221047708ea1154d02fe1b88ea90a4226844d28c6d017e4e1c1d48ee318d23ddc34d91d91b5a1884308904316f625cc265916e817f268c4cf81592202211480188331082412429981c115a243348a6837f222a31a4864812f028e288405f876a9d530564880884d100a211480188411f72412436f8bbb24ce0e247d8942b02de541c0a1831907821f76388820d0fba4d0274ecbad173a148485c8bd524523dda74dca17154d3a1639e8ee2930302ac0c546b193021ac46214d61a172502c64e4979992a42e461f48759d0a0f0426f8874800b51c43ff900310661ff47d28f7b0a2a1c3c4ad869d1fae47b439a8147028602942fd89790d461bf425c86d5000a05ba4bcc5b90b6a20e641c800502ae05ba2ddc97920590fa6a3888010f121ffc80182a900de3a0c81d8171020635842dd815302ae051c1f44e918e1e50e2747cebd22693a362d989d28bbf3aa42ef4e899f82527a742cf6f1f6122a68ba90a711513a0e03795830785354628d8546902f39cc709826b1aa1138e8da84e3102d23e603988f89cbb4d745f641c5838a3742263c51920d5115602e84c70a0e115404d401b801a006c1ba80ba9ca71ce42148d009b0b49c41468afc842f347470b82171ced360e6ab8e7d04c638e26a1c0e3058e4ab409a40d1883603423ebc71d1ff6093e27b8364801f0b240078379049e49bc30e8974801f0ddc00744f3867226ea090cf152659003e164800f23d5038e1f28d82801f0b2492681211b0a07449b687d7036a394c11b813103da0cec18380070012003c0718d430e8613cc31f85d69c6f39446a9cd531c711f5e9b68e53026d1dfe064877f0fad361e71c94551ca1361630d8d8488b30f8c1f2845901b53616090824f065a0b243a08e010d1a0ce41db8afd0d9618ac9ad8d848243093c164867f1c6e048408e8e53067238046c34e53846e4dd271bc67f0e82093c16482651ca60c1c3a0924d067238dc57e85a51b09394e164867f049e09943a083b70d9618aa727c2eb1e35182e1f183e501b612043054e2d81263d246608744971f1c74a8242538126094a305c45922d2487c22d455ba4b607b2127ce2d049e156c1b6885e8ab738b4127885f049e182c5c793c91c5a0b2419c8e4f07ae04842ad4e4f84a2494c1e680110012026403f812c971f4f245c74e4b8b9215aa5c7ce2d049e182c1648b8f0ab6094404c83cd0265156e38e83b70ab52e3e929824e8ab70f5c3158dfb060e0bcc82d8742849f2e3c164824f0aa6156c2f986891c6f0ce438185d6849f38b487e824e9c6b0c1c9d14e2d86f218743a0830712d938ae30e86cb0e8138a642f95050e893876346859f0d21360e1f18d8301b5382e69e93771c0137fe0ba81552b5a06326e7d4071551371e7278d5504b638da6e0c13126561a326a9c25b1aad350e280863f202109961328d431b82096c6a94dc19c6a350e134825d1a8513865848b11161a138453b4db7892255626c3d49115f936166e08dd09b07120422d42598292360c6c382591b0934eeac38db71a76373a6dbd5871b8d34ee12c8db681b3036469d409d813a06aa6f7c51f095935261c890269a8337bc7064d3b9a9234ec1358dfe9a7734ec1308d408d9f021c36795508033006400580ba9bdf38b412f8d4a9bd70104a984de59bde37942018dea9c130e741eb45d39f260e742e98f0b0dda47ba701ca8915062a1c4128a7e8abb157478f4dad8e3a36ae29091ba964322643d1818a92772bfc580838f162124be4978afe91f70f3c6f048e9867202023e1c2ed0d311f0628e84d71fb91db62b987c08bbf0e2c8a186d90dba12c438585270a2a05d47cb889d0eda555c3d48fa510622a442ef857304d21f023b6c175127505f653b817d16011dae36b8f7721e2050c89a80490ed61dbc3b687c30fd304e4425831a82fb2bfc5908dab168214541c6888311fe23ec36b8515071a05f4387815b11d21a743518dad10fa1e3c3cd888f0e6a47343d487ab0fde1fa4753834905b2178489a90f1028e47b418e80871bef012c6dcc597107136b6770936e9b573f1c57f4b2186762c8458c8b13162a1454a414b2196423dd45974b219f8e434c5904da78e46460204fc61f1dde02dc243896d05263bf404f85689b4b1a34348863d1e99368e5d29115174d368685787349b3706dc7c7470d8e1a475c39a4d998c4a4eda6c7c1b71439363696185089b1713649794d818a2a3f540b54d7f853e3a726a4c0d91c1638ac12f8d489afb306c74c8c149acf4f6c37e418784a2487c12781870a0d25ce127897304a135961e88dd09ac32044801916081ff0ea407f4d4580a6114c08880dc9a7f19549a840dd813203722b8c571042e3a4a1adc0870412)))) (q (q (ReplayFast.packedGroup 6 0xeac8de91a329c640dc28180b50b7a2ffa60acaa7279611945e34b3b836e2a9a59cc515236e2c5e83f94aa95cf006c571d08117752b6e10c90f095270bcc147498397b2260c5e349d586d637824c1c63117a525e6609928691e706ecaed4745a006567a38fc5010a060d82308c1bf1bc1150e1ba862a85cf4b6493c401b8c22006c78f8edd0a320b9c4ea871d06da4a0c6a887452a7a2884215871f15250b9e3088edd00363c7c4bc9215275a1464a0d8c9b192a3274572870b1f5a405c1738c15098a02f436f900b0a86288423b88f3190125e63088edd0036485478f8519283625e44c1901705ce13140a880bd2016150c510847715b63c2c64b4adb95b6498c3858ae30f4e0ce459c4ae391e645046044adb98fe32624c1d26315c62ba4573902b10fa20cc7dc850922ea431c56d49798c223b7478f9595154d184676e801b1e3e1464308871d06da4a0c6a887452a7a2884215871f0a79184676e801b275a2f541968edd00363c7c28c941b24c605543d3921517b2184464b8c1722fe470a308c81306722c5a00dcf1f1dba14641db81bb1442006c241880b09863e44308862b015601bc1b48f1b1aae232c68e46118c3e0afc0cfce1d0d1a37ac20d8e9c80373b740dc8f1f0a32006c0cf8b3b130618444bc4983a1722b92308c61116760edc76e819f1e3e54f431581bb1442146405582a12172358460a806f08e645fc3c181028c233b740cf8f1f2a7a0db428c871d0e8a184429589829677067c78f8edd2a7a06ec510836d0a321c743a1869b0e8a18442958b3b00de45944c18ba0967754f41b685190e3a1d14308852b13062cea63fd14118312cee0dd8a01944245045ce498387320db438e8fcd1fa213fc0c3419f94023b740dc8f1f033e2b8c64b8c951f263264409832d1741067e76e81b9154e280476e8f1f02ea2cec63f81bb144206e428c8c9b1306362c8a88c9f24ca320c230819e98ff05d40dd8a210a3205544c18c7f1b1645442308bd91026465c6044c7f993a204c60a498382aa06ec5108f93073a1c8c3ae84c30da24bcc4c18c809677280476e8f1f02ea06ec510851902aa31fc5ea8d8b22a22cec5e34c7f9eba2f62500c32d1dba06e478f8a0118fe2b8c64b8c9910262e8263fcedd03722a9c76e8f1f065a280437a81bb14423c5c0ba8bd920022e72500c6f5037606e41ce87230eba130c40592f30672280467d8ae294031bd451090bf1402176469285bd1d5e31fa78fc01b17592cee230919680373b7400d921516762f4a38fc0ab1a6d006e76e8b3b037206ec510801b0e3e120c28c83b707a23c7c315861f057e37ac346841b0c523cd456d84671ce13cd638a83910ea2229c7bf91b89e3f095c0558f1b1aae4fc48f8471f95c6055489d911f17420cd464a401b80362f62255c4ab2b0d006e59d8edd25221c7c00d92910e3e06ec5e98a212522120c76b80df1e3739c46bc80f101de394468e82c501011c7e28c85472506485423b8a2115c6459c63f401b97a606ec1e983c90a32120c3cb960d09861d743b085010e3e18f46f58b7b001a006c8ef4deb8d2210d46f5843a996f32dc8c04f1799363c2e8a08c169dbf46b4a49866c9a43062c3c2c785020533ee55c8cfb15c923ce31888f2991f14548d6906118192cee59d832d06763b749488339191e4a0c4748a0119f1323e32983390bb206ec1e688e91402348469285db0b7a0e3460a4b3b97b20cec1968653017e323c76f83390ca617649438c151676056487a807322d53b7e76f81b906720f344748a010bb2349469083910bb5323e6478c11240a16fc19c8b369e0f0914a044f018bf257ba76fc1bb036a323c64993fb15c13b7605f8bd08f9b143438787cc9d8746f42828f5a9d7b02ac14e90849d5313d428084369d3b10743284e9b88f610e201dc4870c3e3bbc01d86909b8301bc6004c4182f6303205fc0bf22022114419900306622f541978fa3160d2e0e1c28e88817f02fc5c18dc1173a0cec2878bd517a64f4c6204b83817e2e0c6e0cb9d220a2eea6decdc10521369635f94c8970702fc5c18b9d0a1e288475988452006567c620c339160d2e0e19d8c4117062e74164850f06863acc4208ee11b4a0e8c0da84ab07ae36b617892e09b4b47345534c41973a4e245ec4b838592121c30f8eef016e57bc6d246358c6a1db21cac6350c661a8c34e839496f71834a9d4b6fa11a2e8253fc3731b5926965ce8fff17ad26867ba8b9c818737ec9298d86817f2eb406180bf0a6626844d291011082210c7dc8fa514fe058c7d69071074a071c08980d3022a2b445eb8bd517b22f1c5489175233e17e4314868d17a52b461728723230529fe29981c117762a9c5eb840b17a9269605f81dd018614cc0e094da93430cc405f416ba1762f62061c32d017f02fc0618bad02d62e724b9c0b121dd05ae5eb9101109a20144229003106621047dc816b030605644b989a1177605bc1e18bd90e464b4c4d290f12abe2f524d2c29900ca16cc10c8b071347090c17f935693430dfc1d48ff118d925ce9e78bba82d744044208ee1154e3a845dd40c3975a2e740618973067205aa43acc0d09da46b20b5c16b220221148018833108241241b489a117aa1b5c8788b0705d2421c43a8c9893433e4c5ec499f88520a5a4b9d101108a20cc36f816b17a640acaec416b86d20e6ca659101108a) (ReplayFast.packedGroup 6 0x2fe66c48dd90936377a057c1c70b75018e03180ae97a70dbc7714bc787523ad259cd19b075213448b7409d8752060c1b340698c9e4cac04e402f805e23ac0348331032e2ce46d8902696731b8c520cb392331005e1f2801680d30cc403449678c82036a034c02f1b4a01a245cc75d0a0a06b2034c33d12ce2904034949f24aa210c0ac88b8948319ac58e912b17f1259e371919b23320dfc4b3461589ba190406d87230dc60dc435f90b90c2a13dc9bf899492cf3f0c554453f829214fa4b2c2a514ed256e7f691d091cf0e045d8477787022872337c25b2b3111f67c584fd0b4104a60948438838b1c3c0bd83bf0ff61ff43f68f7b1f4a0d248db9598805f00bc0e283b7029211f40de87768cd70564ad78bb488fb0cc4aaf847d17420564ad78bb088fb1364371847d0e2e44548e993cd0a360dfc31484610cde0aa451a87fd10023afc85189a70d3619aa23ed55f029211f41bf853f0cde28d43fe88b99ef6423c5cb466f829214fc50d447d8292136437185130ec21d7431484f50a82118423e82a90eca19bc15486e30eba1c84384876112ce22e45fc859f13a61a6c4ad466fa11e05ec3d0888121461a6c746866e91731364371875d09ea150423089650d66274c2d98e828ecb499c855947088fb052423e908f0f3e3dec80187fd24ce0cf41e182a513f511f6516926720060cf43ff948913f907160178331038a1d940a49101248e239a0e2c47d0eca0edc0e287f3867a0b4a3b2c3b7038e3b0c371919b02921d92017cae3005d1dde5208d90805f22e41988149005e1d960349101108621147bd9003211e05b69338b9680d32e7c0ac95af175d00be0a483310e960ea45e39101108a400c9338ba11b4632fc289910110863afc8458149108a400c933884d100a20447d28f7b0686065c072874b215e242c0c591ad0e6a05dc0bc802f015a1ddc3f9846f00d205b43318397077d01a61ed806912521d925e3cbdb270e2f7c1988bad173d0c4e0698312975b05249338b070f22400c2fc86011ef61ffc0c583c301462a3414c944b16ff0dbca3e4b578292144c9338b070f2217e475f843907ce422a583c1490a26499c3c88f7b1f4a368247cc46511f122e645c8331222a0edc2908b0696730dfc8134b07a1720eb2574cb65069122e645c8ae389b224fe242880a917322e41988149155224f688088e7908a400c9338a9e91731b8c0aa924711ce136445c928506fe1d7427a84850a81239e1989579183a5104a88484f8a36474c38b86bf13a61cfc19e86ba8a7f44c4933445782ea144c0a4960281f72f5460a80fb15d2006c59c884f21762e7207dcbd508ae001460a8edd01f61c8c1d48ed721761d742dd84d1036e45bc51080bd178e260c5ce40fb81f6446c510853b0a7a0a741e187ff1066400c86f869b0a7d1ec617288e681f714cc49e893f17b22f5c3858fff2a822e741bf8c1720e20b9451080bd0f622d5c1b7905b0e3e03ec41cc48328c503ee051832f160e0a8c07d445788ae2f5229fd1912075115e60a800515c62eb476e845717ae426c88d8b9d1072288222bced7178e24fc49e84a7173a058c1d586ef281a3d6c27a8505206246f40d984571442546c03784672bce14fc6914a0186e23eda4c1c52524fe119c1f9878f10364b2426d48a986f651223c5c3892b5103ee03683c30f1603ea41cd27f215640ba3d8c7b10d461a74369851527da02ac14e87fd0ffe22a47bd8fa51066400c0c8818b29d21bf40bb8179028e17f42ca883889cf145493f83f30f1e1e4426d8f7b09ce3032477d1751f5e2a422dcc17b03210ba61d488ee800b00145e942db85b615bc2dc400597aa280460a8edd000a0ba41a18b3916761b5c0ac8bd907124f9477c82a911462884a2193cb13052cee0c1851b0a560ea481e8eb50986132437692f322652ce67ba8aa685d3280460a80050e560ba45d64a0197aa00145008b3903ba2e7259cca01173a305485d8ae997b23e9c5534a01982a3b740028a0115d22884a3887ff2006221425c903a95d3146c0db8ae912f2320a574d09b15c72cec5ec4a018036213e5d68ae3154d1f9e8828bac8d5b0c3c90482428b731abc4278876800b00145ea45b58a2a05ec3878381167240bc3fd87fd0fda3dec7d28ea7069247b4890873505b6178404385ff0d5900160028bd2894f1b5c0ac851502f61c3c81783812c0a1f9c3fd87fd0ffe051c0a182db20921fb47bd8fa51066400c18e834923da448439a90f1226a012c04386a30bc236e2002c00517ad0ba636b8159070240bc3fd87ff209220cc801831d06320ba45bf90f1226a012c16d85b50b721abc79d8876800b30540028edd1402129cb108c951eea3ffc5744c9598322d5455c4c8397e2414460c44a7894e2e747ba8aa7190306dc2dd44a7973a2eb436b902f25861ffa002c0bf17aa2f5c00d800517762f4c59d870b0da6129c5538c17110a288260bd4ef17a12cee8288bac95cf11cc284881113790fa623983e882d7065c0de840a800b05ac00249bf836e3b0a002cbad000a2f5a4dec06f20dd00165ea8ae700362cec6368c9319322ba44de89bf000a58845104b3b95ce2cec60a8c1717a531fe19782d2982f288449e893f00092ffe5ff8ec2982b006c5dd4bff8756058c377853f1eb6503428295a52bcd2cee5e98bd1182a0c2c24285190dde2cec80584c5154e)) (q (ReplayFast.packedGroup 6 0xe0ca4f88431ef63afc7d2818b21162a4405183e70bf24b921c1c331173d0c4e017898902b23ffc92a8bde838b07142698313106a439c395833107062e8241ac02f038a134c1898be71b36144c1db86bf0662439c5d083af121e21dc4a04313838a134c1898f8f076e2b8c0de453f866e2c42189c4d3038a0cc46cd872b005e20d41898a1b115a22c429f48359b3620d451546ab82922fd41de84b911c1134e2698bdb005e2f9c74c88431ef6144c3558aab246e0cc45d046ab838a252c4a6802f17ce1cac29f908f174207745d844d3838a1aac395802f131a222c506924709a528360a485132a522aa24c6cbe1248e2ac2355c02f141a26345a28b131d32210c7bd908f172e3a644218f7b211e213440294890d552c4e7c38bae941b07140ee898d173e3a64426880529122eb24c6c1c50e5600bc4c4888b829205644458947128614fa4c4c14902b2222c5f04383805e0e0cad883890dbe149c2468989131a46fc87481590f1e1e448018d2520923ee44178ebf0af20c64a83813b8b3a04ea4a0d5b1148921de730837b0a7a0a743b2438395ea0e0c62847858f0a310241acd9906624f3423082a90a7a02ac43b81491a4201b441a4877829246fc7e98e828ecb146c746838906f60efc3a187fb0e12404a189c1490662144c3b2880910ee25047eb8385062525068738331067a2c4a43bc809106b0cf458f48038a423f92355c3371601178e28c89408b5f11dc89f44d386622a7a030c4d30b5e0182170c7fd28e1071619881c5005e28344018caf17420e248df90030ffe51841dc413b8d26149c289848d28be1aac38988770eaa1f6c2f182e1027620d229fc527091a056436f91bf0f1e20bc1c490492a0e167487483190d261e4475f8fb90a2614fc7d84e8d871214f41df8ebd0ff613b48094803838a28340178bed1d1a0aa45d28389100646fa404c06d101251c2746c72d14713a0e4c0853c941b00bc5068ba11ffe2f9a506c1c5141a28d4154918902921dbc5d6c33d15fd2c860558b21235928d67ff8a1a941b07140178ba714561d960a487648edf01b4ab241778eea1e940c7818b02f205dc054876f02ae019c0b447f1870a2ed236ec385175d168e1c08bb686273dec3fe8a34838b2eb47c381490626168c5d681c509b2144c9c1952915950716385852701ca144c2468149093e1a84741817b211e0e1450681c50f363dec3d287f107be1fb47dc87fd1136073c1a49143077e2a44386825d0dba1db2741c513029254a426c938315412eb62d184d9062600bc5d68c5707064e0c57d4bad8b461364189802f175a31441c1938315e92eb618985a3005e13642898bb707061c3c847849d0f4a0f9c44d91b70e6a17e49c18a9d16af12149ee45a386262d5c2d18bdf1d32210c7bd908f1769168e2d18bdb1fb22ec2574c3891f8524e6385817b070a2ba22d1c70b01ca144c0a481c5175e3a644218f7b1d7e3e94485818b21162a4427580a307ce17e42d18e9b175507163858513211e0e143cd87a5038a3ee444d89390ea12d5e0178313168b2f842858bb6962f312c8958b4486270cc4189449f9eda127a189c02f06262fb4399c72d17490c4e18983b70e662c5c9a79026962f1c2c26c8ff727062a7a399c02f0e663dd45d3473389b24e0c3994b07962e46b2399cac115ea2c1c3008a9d090a02dc5ab4313805e0c4a29fc71328bd0c4e18983b7038237841db81c102920c046c8431386620c4c29f45d58a263a0c440889909da1cca29fcba1121e14fa189c3130a2617548418f7b10863a645cf45d586262eb474685d4975b2eb4746ce9910863dec4854bad975a3fdc65445d58baa32a4396c3890a7d1756583872d21d10c4e27683131742243c7e18ff719450c4e27685130baa3a3418984ed09d6144c5cf8b9b0b462e9a2ead58d1d3a0c4e0698313083611ec26084cd07ee1174383801d067a175274ec3b70c9a3a7472e8e7f06de2d7c14f8e5b067a0b3274ec1831d3a3abc1bf8fc317593abe0d981ad022a041c5ab4e9d82a249545d64e8d8d363a0c44c87338e6632fc60e4e839056269a152c2a517c537665788da321d50a961528b0c8c27188c3094db9a1d62ab26d2cba31d422ab2500c70f0b7209a439a49679402259c8974da3a18a2f8a6d0cc971765362660d8381188d34be51382a31619305e513829d16b92cee7648ee305e20272017cb3b005e42ec6c48b3b182e3b0c0db90bb005e34ba6c5d02715593626556838317652dfe0b183ab0dde0bd41954ad187562b4259dcb3b005e2e8c017957915592cee0178b7f1676305c6bed19b09861e5a59dc02f16762dfe5d181592b5e2eca59dcc1716762dfc14c8149005e30e45d14c9fa336327c5e34d6188ee44225bfc02f17d200bc5d1814921d2499c5838791200617e43968f7b1f4a1ffc5f1818b235a52240518b5d16fe2c3264dc6ef0756058c3ae8505237a326c0d94c17982e3582500c7231401305e0178d7d07520eac60b4d7d805e35f4568851317ba3acc4218f7b211e2eca568c16315a241c26bec149005e144c5ee8eb3108a400c9338ba29ac300bc556924717b932760e38ec2982f305c24c8c9c9a4b144c81c8f99211533ee0698c9f8dda3b2264ed08f2b5e3dec0ac88431af9326e08981c6992f0e045d14c958b76071c641c1131671305e5fb924f188d22e626184c51171) (q (ReplayFast.packedGroup 6 0x21148018e8906fe3a7c0a8833d2186219a1fec16d01364254123c247076e071c7d68b9e848f3ffc5ef409b805e026c1fe809b048e11143f383310bbd1f9e04d824717c211160b68445076e071c64e88b10fce286a458c8b1076e071c3f348b1876e071c4589543145122c650e87e7867a5092222c16d088a0edc64e8b9e888b11145d7838117be135c362833d28ee0ee43fe8f7b2042122e0a08fe8888b05b45114247813600bc12387e706622e7204dc02f02da13a404d84450a1e557c1db81c71f5a28ec2458b6e888b557c1db8445183d14fe7629546813700bc29f809a8dcb557c515453f89d2122eaaf853e833b1b943708ec522a5026e017816d09d2026c24588b118e242240a0819c916327344e783e91945122e3798a6881370edc17481c707523a7c0b081830e4645543718feb0916026a379d5672111026e4dc851d0de6266c04d47dd817e3042274d55f17b105b6274816c8e9f0e14a878efa8e931fecae587fc82db00bc0b6874f0e911ac68808845200621047dc90490dbe0e240ac86b12112541c7d8942b063205bc0a187dc911744044218f7b0a1e435c0a08fd7212a2e5a3a4c3310e9221de84a8fd9172d212627b817321791d2676e85d50337435c0a086dd033517561988edd0baa31247fe8c1c8bab175438595670e911d3e017816d0e9e0cc484a8edd067a3fcc424892b00420dfc0a8916f019e032c839956290cf425457f4849a12a4404422900302de01cc57f419b83361d223a7c02f0e9e05b23a8cfe9060a25b23a7c331173e3b7436f83891ffe2fd40a090d717bd1d267d583bd097242b2373c3891ffe3fcc64846c3866226922dac45b01b5091e0178bd082db13a40b641f98a62060c38e957482db00bc0b681f9048e14fcab1814106622f8428791012112210c80e8bfa8a7f122c0c183312ac61b140a087c107ce2f84287895f1bd20cf48448c0f163e01cc60041f99dba135c4da86e32ac61b14383830506020bd44b686c3121a075470b8d871c721a041308e7c82db00bc0b681f907fb3b7486b814107fa2f84287910110863dec7eb8bb687fb435c35e85210e2e21220fcc5210a624e1c0c1871d048e124435e930f1e2647620b6c53f02da0cc42da416d8db2122c26b84910dc6558c0a0816d02e606040fc86e70a1e3df20fcc4910a62058c1d594e316fe41cc0fc806082db050437183fd0dce143c8808843108a3dec8018fd702d91b9e0a08b9f18720cf4a2543fd8a62058c1d58b7f0366034c1fe46d9805e3b722dac02f048e16d42efc50f2202210c4228f7b2006559c7eb926717f516d66258ca91946307c01785b48a7f00bcaaf82470bbe2f84880884d100a2f9ca44853e8bbf2f84880884520062e9cab39266891317ac31340a1816e032c20f82490141091e05f8c92833b558c64c414587ce05120bbc38b2aae227407482a90bbe067209dc385176500be09d8489005e03940bb8247029200bc3b781770cdf0cbc586448982ee2e8a09dc13b10cd00be43395bd02ee00bc5134247865e34ba017c66f02ee1b64556802f091205dc88d8be910ce149c01781770a2612345d9817b211e12743cd87a507ce226c123466f82ee289c36c8867005e05dc33793cb1162362a337c17717c6219c0bb8bb30cde2f3236cc867005e05dc09d8ba329de2ab209dcfff0275091e28c82468cdf0e14847901b0dcd0ece23b918a848f1c3c39a87f90bf2051620a8434811b13dc804402f90ce21dc0bb802f11c23f0a017c86711160c4443b8145011a00ba0a2ce9910863dec4208fb90fda144c0bd8715070a16e41a483471fae1d3c3a8954b010e179412d8247028a1b643a4408d83ba05dc5d9402f90ce21dc0bb802f0a260edc337808d03863784470954b1bc6305c1b783b2811b19bc43b88671d3221047dc87ed108605dc24689411766289c0468be89283222c33783b7088919be0bb887710ce19bc5568fc517d123861c58aac91630e141c58ac8915b05d40bd8ac88cdf03940bb887710ce3a644218fa51ef621043f6888b0a2622b45d9817b0e2a0e142dc83492a9619bc5f448ad9d32210c7bd8fad20e2045408388ad09da242a456ce9910863e9475f81770a262fa4845873507ce17e421c488b82ee2e8c43b8ae910cd04eead8813a90ef05dc5ee486782ee00bc5f5481390262e7a41ac8411dc23a845d343bb9d423dc41dd46b595da3ffc55d46a987162aa22d1c5a3174d18d61c48b9e8c670a8c58845d587120e145f9408d8e1605ec1c28347011a1d4220bc46722b2113c20b86348af3126c60044d38042008a19bd46514550716aa28ba482ef071447581768277149c24690e902b246fc36f83891a4a1e3c3c89003105e0f6c2bc90491f723afca8392d102760c620bbc1c5005e05dc269851302920cdc7cf8e990d36210c7bd8ebf21160f9c290861b0baa42821c1c69b25410cde19b83310705175628086b508790e0e1db954d067a12a41c18bf316320e14847829b22150e0e8df95b10712400c1c18b24866f312cad88c1f066e2c5a269c1c52b0205da1c1c7ff07750c4eabf886682ef0714017831306622e941988ba709a6175435483310a2605241c1949f1082210c426881b1ef63afc7d2890b0316422c54884eb07b60f9c2fc80a30ca624a450d8177015610e443384790c0a2e6c31993ba89a70cc45d281490a26) (ReplayFast.packedGroup 6 0x540178bd4838b0a9400a83b1038a434455643b1877e11a2152c015054a0efc0e284691fb22eca152c3b1076e3eb41d2818320e2071c0698115022607140ee910110863e941df82a5002a0b941f48beb0bf200545488be887d3387434686510be61c9c1b343b1877e0fa42228015076244147ec8c24888b0efc00a8ca71836311c6c487151f510fa61f4802f002a03ec28f82a50d9643921f4c3bf088a172c1d88015220a0fa22e5c343077e111400a8beb0d622e8a222c015194e306c7ff8ca4877f172c0e283bf217611122e5c445054a071484d850f0a4600543298be9220221044218845109a3dec7d29003100a2b445d9817b1fae16e40a3814307861c3c39a8fcf0ae625544a88269065e2c34039816f0966055c38687f90ac302248f344dd87521c8c0c19155136a0dbc5e980ff0492092c245c2eb05da4ab422f4445888a201c0e24445888a07147f88015192d11162458015088a53cc5564445802a255c2228bb28953433457b448b9fe20712222c72306fe0a640e28015054a0edc0c192d3174644040ac8845200605bc032844516ba2f4c1b7824b01fe0bb41a0845fa2aa268c2e68e4a888b1c8c0c191550532005414d8b0d134617346d34387802a11145d142a5854a0e1c0e283bf802a44044208ee10776020c5d94387854a0e1c0e28015155a43445f543bb802a2ab21c3c1c5054a42ec88088411dc200546d242a5802a0a941c38da30776071428780152a9604ec5f543bb876e0a940e380151b46374450482d0876300541d88bf6870f07141db8015054a071c2dd8da32202213440283871d860d7a1c3c3111b420f02152c1c5005e005400282a5077e4f241dd838706bd0efe00a82a5038a0efc880845f1082210c3f68f7b1f4a122c6568fd91899122e00a80e508d22ecc49c8be888d300545f5445f802a44044208ba320e202f40698be317d62fa45e6846923890fa66128b8318450efe15281c507760d0c00a86b117d50eee88283b1802a1ac462a4387802a2f8c880884d100a0054a44866e86bf00545d142a586be00545d181630dde50341d58f5b1d86141439081b301a6044c32585ab06560cbc17882a51ca10d7e0e2835f002a0c446d08ff086bf1c8c8cd8b39178e1bb40698b3a838b00545ee41c396aa2f5a0cdc2a91455059e192925681373b141af856a802b059c00a809b09b20edc963816d927e06f20b3c331005e268404d802f154d005604d80150336059c19883b703820edc9e4816d0761059e00a819b013600bc19883b72a9a0cf425480bf02cd05b6371861528e5059e5708c11166e0e1c1dd401faa8a2e8200ac33101361374017816d002a1d2c00f845f0e96071200fc0150e96175400f86c50d7a007c26b874b0baa143c7ff910111b6235c4f388431d123dec9a188490f8237a41f38dc1156d007e3738ab8802b070c1df83e90a1e005435f8c272ace3daa00ac6c509ae12449a283b70dc656ac2e5909f0916005400f8167135219048e8953709ea0dfc7f3814111050fa61f48ca9289e1454ab3888287d31b1426b9345076e1b8cad585cb213e122c461896f02aa3ab475041c3876e070c55383e90ac21bcc56045618d8a135c2489345076e1b8cad585cb067a427c04082010ac2122a1f4c6c509ae0edc2ea88e311ca1b8c2e5909f091505b6017816d077e0fa453043bf9eea1f720b6c09b077e05b22e5c4d70d82172c38345df890e2e0226ec3310db2026c0cd84dd0bbe1ad422fc45f0d7f3f1441a91008d7b425455f46b59fe21374319ca9f07122ac22efc09b0db2066c26e81c50bab1ad457744dd876e26d4371852f09ae124436283310e0e427c2e5848b002a007c0b389a90c8213741d695368ac30744a7288ce89173fb44ca86c8838b07147ba8b55183d117e86890cd070e309a0cdc6d90136066c1df83e98d8a135c88088431ef6122c8bc43bf867a4404426880507860e164b28aaa8337066c0b641c59eea30720cdc33114c105b6554809b805e05b404d819b038a4f3498790d70d7a109c1808740848f02ac69041c5866223ac873884f1442071451093cd0d7e091c5f88ba1070a0aa4adf863108ee3022123cffd187e3fdc15484df0ec9071664c8c1907d2310a0cdc02f02da026c0cd8247077e117c19888eb145215843629467028207122b0cc57195e309c1f4c2a902b20e04ad343bf8136091c017816d11d6117c0cd856106620fa41df946f23122e5a1f4c5d507d1117eb03845e8ac3581c22f8a2b0e9e287222fc5170dc6117c767849109b214c4362833d13a656e42b085a1034e48921dfc3852a1e1ff445083bf279e0aa45d045d5aa1e1ff4817947117410fa64cb8c5113320fa2123c09b11d60cc4017816d0136066c017816d14422e740178159048e4f04a38424782b230fc9e0902e8337066c12388eb06625184514878b1749091e475824689d3004c75242478336091c362946702820cc42748fff174220245d644e9866228d2123c6c3033713a4372955f06621b14a338141067a18cc3b78c39163d026e017809b048e17540cd85df0662222a2efc0bf0337066c5e845d5848e026c2ea909506622e945c18b968bab00bc04d82470ba90ff626b86c52ab5091e01783fd048d11161c48749077d0ff60fc8edc848f05b41db81c71f5a0ff45d283fd02da0edc0e38fad0136091c50d8fad2202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d96378816b14ea588457d475382d61bc4514474999022aba39cc61f007602dc6de416b8e9e05ac39c819701ca0edc5f6874928c11d3e17e81008e933b5c06f93ef037a35a20b5c73901ca00bc1db816a8e73040417d86f10e720bf44a78bb52b620cbc5d24739955e03946be946105f91c9e0a490468dff0edc1a046f18d6a0402373cb7b0869128e36b93db0df10bf6017814907861ff43ff8ebf2006438c2e5840702e10bee08086b517d9040602e801501f5017602e866f02021b9c55086e7005e0bec02e866f0da6584437242a58cba1bf2151cac1065e2a2202ec05d054a0bf4373802f05f6536415187ff295614f41bd8625094628c44fb908114950a9602e82fd2c2228ac15282fa8dcf4f2402e42fba4ea1b9c0808aab0dce19bc02e927505f62ec2373c05d24ea0bf45f344a3890a02dc25146e5910a287236ec3bd1db21be236ccda317810ec605883b08d9f15b469f46c3879e3592360c2610d9d1afe08391f089974474017449d8a261272193c4cb064d0276391809c8ae3009c2b846bd8e4a1f0a35cc10511951ad6928802e8cdf414401745cb8a26422a00ac6f50029160631e863b0c82036c2b544b7822e413a25ac4b5096d031606289ac8acb11b48cb44e988e6408a0edc48503b5139e17f8e1e88ab1b745f0444f88ce578a1ddc5151199017602e92c685530aa455540958306145c26a852b09220b940b183a5012a026c1d3c7250d710e1e3f88bec830b110c2b2409b81361bc42c0405da4ea0172080c38b005e53841de81410ffe519c419923a80bb01740c28101005e2ec48288be6820300bc02e8185076e040407281bd0a2e135430a8ba125821ffc1e1902f28dd0616017810105520612151c5bd05450b861978a768203040417081b714490b8602e8bb121022aaa080c101036e28a402e8101005e16f4151879f1b1e2244a6a90208203040402e81c5976a4204557410180ba040401785bd05461ffc6d883bc820300bc28a85bd02020a8c3ff879f112a0f0c3328735038a1cc2151c83324be535437f4101805e145c26a840f291a04040b2c32f1601040644a879f2a1501761db816501ca06f402e810117ca040426a802f25e60aa41db80e5054649ec44242a38c9a397463f8e5a82030a9401784d525e604045d08fff19121494273927f07e62e443c784db06de3362080cd0108c241c405e82a3078620043c4810085470a8c1978b0a854b0aa4017818589aa340423085172939059602e816d005e1354979818514da29740b28a74830b28940178d0108c20a941e18299030a109c93942a58a2e1354a4d41859a020a940c2842924e50a96152870b160e282a152c3371432180472c418586de0a5c182830728cd05960b2850882db135449f405d876e05b402e81bc82db05b40db830b005e3dd426a84850dae1c8c28b815925821ffc55588d1295606148158a8b154a21f41b7852508ca0fcc66a882e82db06dc85d816c838b1a6c8e490ae82db2e84391830b174a00bc54f817502aa36044958141030a1ce4a338b9b07ce1a6c2de846507e63b520b2c51709aa1194a4640958106532a017c2a5074e00540b680e5038a059426a87971b46025401794d902820e1c1708c24874f07140b282fd9a021b2ca81842727650b861708c5485f7060c38e84910a561b2c1b8906d1e264eca04ac16502da071438e80e50a2e135429583b70f2e54f429e8095053a02aca2e42eb85f60bf4a33416582da03940e284d5002a05943cb8da282cb005401782eb1b420594ad4816c85d700545f481c502da0394175816500ba00547ff8bea80bb060c28b84910e460ea483584e90a56145c24881830e46141c20e841f07524554afa84d50276451c011916f00ba3b44983835f8d9a528a175c2eb02ca05b407280150cde3762175c01502ca05b41548db885c307141df960484473ee4a86416d82da00545139611038905de175913682db0eec7ba8165805e0d7a041c301010504ee0a6875281070c0ca33402f802a00bc5ea81c50a2e135429580150106058cb08813b02ca060c838845517c6289c5f5854125e65454a8d8bcd00de18c46934165802a07140419611027605b45f18a2717d22ecca8782e0827700540e280832c22289c0b68be90a2a145c30a848317d61c2c09d83a5030641c405e81651f4a11a4a7480a3015617e421d8b5d0a021ec20b2c95712a637a45e68a270ffa203c40e81770786289c14c8c170c3e05920bbcbcd0c52113a0b2c68b0b6601bc854413b802a05b45f481c5010618545f5870b0a4e584451385150a2e2ecc09d817b2a1e543475e85cb11422d740519143107212c41114083802a2ab40b681c509aa00545f4866f02ee254c4ab808302ca2eca041d50f0f52020a0bbc01517d214544aa895117d605dc1d3466fa4ea071222ac6ef0e46115476843a7838a005449f8da3113a29ca0b2c7230a2e1354248852b074e059493983ed113d0e9e17283a70dde0cbc030832a830b121428b84910836131ca2c818512e6529c792461582c61bbc1d58f5b281a14149e281b28b97071400a816d17d21c2c77d84698a2a3dec7d287871f0505b600a802f17aa071426a8015076e172c2348beb02da3de22e5c469002a23847518aac88d300540e284d50f2e2f8c1df9611144e2024337444580de34821dfc14129b10ec62438ef4854b) (ReplayFast.packedGroup 6 0x5443638fe680cf019c0178015027206841259101108a0dcc5d085b701f60e5e2de90e286e71c5c1bd802f1eee0ba634d8daa8497019c00f8015175e092c1b980fa84971b2c53f41a18e2e0dec00a8e211e661a6c17d80fa8273019c0d08139172e095c395802f220221144198ba724321a6c3724139a202211480180150d6246fc09c8bb68343019c00f801517c22ebc5cf872d02734f2407d406780ce0684880884d100a211441986ad005e007c00a83b71fe20f0c14c8ba5172e1bfc12581390771092e1db81c108162a7a09cc1e3172e0dbc495802106fe1d2c12b83b7032e03fc1258139072e0bb40e387f7063636cc6ed87b71e9d01de00a86b501f60edc00f82e903c600bc03b83010606117c27a87090a0a1c847f38735098a17e40d9951d0522041c0d6445fa5a60bc6945884880ef090c17883031f7a0c6a03ac06500ee01d40b7903702a2401a18dc5b30e9e1b4437e42e986de1c8c09c81c11ac6473c6df41398e460dbc0c1824b25a6071c6df4067834244044229003005e44d40328f77106643c42d9869b1082412436b815925a242240a38143028221344028257002a0edc1e1829915b60d040f1824303de0c6c16b8139061e1f8c3ed836f0fa224c4033900f055d019e88088431ef6143c07980671d2e06420d0c01f03422e7a125c7230752060c96984dc83431ab400f8015076e3dd437f8aa9175e00841d4836f17a6060c39183b901fe092412592d3192a0bb422f84dd038e0ba40d0805324f91ab63b2802f0eda143c8808841108621144268fb91f4a20cc40283c30d5a2e9c36986fd174a16cc14c94e922ea17e433186290d122e82356c02f2202213440283c3053221148018833108241247f881e30dae425484481591eee43c489a85a302821a6c2d9806506de1ab23b6c01f173e007c017926117c2149c31a8fff214a3fdcaa286dd138e27243fd87ff09ca1c4c38881432092136c41984b50ade1bf23b2c3b7002a0d023b1d101108a20cc0178ec1017d1d4e59186fc8e9f4f8c2e685810ec51d262c091ee8e7f079c2e685928e67007c55440c1818251ea393d43f15511bc6477802e8dcb2e9453f8b4e81c7036c06980e313851b563bb8a1a8d7f16640fa94990c6d1aae1c08bae8cd721ac584453b9d0a0bc439e809c8a530a7451144cb803e2f820e1cbe1128a070c5ef44b1a8ee288a24fc70b2359127664185ba877316ec59c919b178e2f4c67d81c687670b0405b93ea855312c436a870d0ed90a8e0a681a58a3a441a0b5cb3923362f1c5e980d30dda092c32540dd83060ea496984dd06810176174902d0342058432080dc803f017400a801f08ae03ea080c01d0bc5007e0b581010cde040400f8aa082d7017400a80fb02d6437c34d82fa803f0a8c9e5802f00ba005407d866f003e06942de90e30a122eaa0d2c01f0cde06945d842a3834a017400a80fb005e1b4c0b5851b0cde0bec34d82a9003e29142de82a32056438c29e887f0a120dec75f86251b5628fc2e585010765007e02e801501f605240d2816b03ba0dcc29e82a3003d0dce17d869b14fd0aa602e801501f600bc17d869b0cde05240d286d302d6221403781710f221e543ba8f7b1d7e1e244448e830b961bf41bd83e708060ffcae38ba103ba476c051946f02050a8e01786d320563b64a5541a582d6017400a80fb0a36163430d84830f2e48541bd84c505f61aac34d837f214214042828d39086a06cc02086be82030404154817b02d60a8c02e8015034a001484788811ef61a6c3fe8f2b2956589a080c2a9002a0694080805d000a44acad88a83065e2e82154c02f034a040415182a902d6146c00a8c1300ba00140a482fb0d363cac2de83011b510aa60b5805d002a001456390bb21be56345d042a395620406b108100834b05ac7d981a500ba0054080816b01f6446cad8912b05450696080816b22365604550410182020dcc15481a502f6017400a80fb02d6146c1db909b037a127c24e9129182634c20d2c2a9034a017400a80fb2b62286a154c1a500ba005407d816b0e2e00bc4f48f5b145a1b5c874869b29921b9452241a5834a0ee402e801501f605ac265905d21360dfc154938e8997017400a80fb2b6222ac5d041a5877251bc02e801501f605ac38b851b076e0bec34d8f2b0e7e0dec0d2853d0156352c18084310ded127e38b851b2136516c29486750e7e1a6c44043b982d61c5c28d943b0a7a0a7424f83b906fe40f43af84c32bc219d4ac8449f80ba005407d87fd1ef60524741437386e628ac19b853d00ba005407d80ab0292523a1b9c10106e6066c3a7437382d6017400a80fb1c421a6c1b9939314950dce0a489a7105a1dd494942fb8a261c9c017410182d61d3c080853d066e0a7414f89e5115e28940e1c3a912cd04063a781010a2605ac017853b06e60524823869b1e56066e0cd8be682d705ac17d838b204e01740b581c305f50bf6352849e85f70bf402e801501f600bc17d816b155e4f2c0db866f179e2ed47d68ba5071246fc0ac878f07e625da17ec05d002a03ec17d84cb14520bf4197894e8997017400a80fb05f61ccc0b542fb82d6017400a84cb01f505ae08086f102d60beca4b902685f70bec33587530de226fc557466b82d61bc4080866b174905ae0b586f1290a05d4378810128d230da0b5c7650de205ac51486f10e91)) (q (ReplayFast.packedGroup 6 0x143c034806727920cbc7e680fb06fe05248718eeb203e0864270419b833600a400f83b700d20704017812f03de51140d08a230f3a2f6a0f7c19b005e0edc00f8069038204bc0aa817500ce1ebc19784b0833701a4399415f95de19bc56240c7a88a1aa457740698052031c1b9806906f61c5c6d54069818e440442288330052019c034837306f607740b1808d0e8207bc14c819b01c63fc41bf81ad0366032c08380cf1db6507414681e9060a057a0cdc02f03361b4c337832f0dfa51bc5d885bf13f907be40380c7802a031c014871706f607bc07d82e905f507be063802906f61c5c0e2c6cb1b55031e033801f00d25344014806703ba007c22a801507821ff47bd80c701f6423c5d740c780520dec36580778c4a1d02034c0290c3a019c0b1802f03ba0dec0349101108a0dcc419891700ee1b4c37e85b3018e0b040e2837f035a06cc08a80cb020e1a2c3278292838b00bc880884510661b4c37e88431d7e21047dc850f002a4574384906d01f605242e58157880e407a063c02f00d24404422883300ee1b4c37e866f00520dec30e8373122e210c7bd88411f72143c03381dd02c6007c00a83b7038e06b41bf8eeb22ba0a64276870920da03ec0a4818d203e028c0798219115227f203bc02906f618740348373122e4404426880510863dec28780672136058c00f8015076e01dc7f88fd70b72423c1e1802112be0dfc0a080a301f60a640d681b3027e37bc93b81c70196033c06340778052019c0ee909b176d01a6014806703ba426c00f845500d219bc5d7406980520dec30e8653003e0054625817b077a1fec3fe87ed1ef6423c07d906d0e120d1c1a4824500d20b0405b829280d300a400a80fb0d960dec3958257003e0edc0e38ddd1bbe15cc304869310ca21e4357402980ce01dc0ab8029005e01a45f690bb038900a6033816302ae007c1db802900ee07bc7f8837f070e1bbc3b0875d1d86141439081c70366547408980d3020e192c2d582a906560bcc14641ef80ce00a40ab801f076e0ee41b790711f5a071c069864d26be39fa0abc01f076e00a403b9101109a201401780670786055c0e0840b02f30cbc1c2415780ce058c03b8ff106fe440400a86b501f6007c1db802910863e94287815702f21bbc3ae8ec309ea1c242808505038e1cd40d985f9022a041c21d4179805e01dc880884d100a0f0c0148845106621047dc806702f219bc5f39489065e2c420bccbb1176e1b4c152917482af0ee4172836f030641c47d6905b06c20d74a6581c70e12092407180cf1f1241cc34d813f095a0c3c063c045004500a60ab80c7005207120abc02f00ee143c033801f076e031c0e0840b065e129453b40298052054e85d8066818f019c014801f076e2b4416b4069a94a2aba014c06700ee01a49a28015003e0edc88088431d7e3dec017850f06223fc41c3834305ca0dbc0f78e5f01f6073c92a814905f61a7c48585cb02a6055c80f82e302f20f6c01490ce80d3007c03b9101109a2014422883310863e947bd8841005e143c03383c31fe20a641bf81df063205ec8f691211f4a1c3c39a85f9014642041a186530fda148c12b83b7156225844ae81632786031c37e85b30d1247a40e3806925c10c660ef80150d6a03ec033801f076e4d140f78bb683bf00bc880884d100a0f0c14c88451066210c7d288411f721b4c37885b30df901de03b806703be0c64840801f1552019c00f802f076e50341d581631eb63b0c2828721038e06cc06981130c96167c5ed832f0cd50c6600f90bb175d077e03b8067003e077c16dcbaf0cde2f820efc3b706de37840e381c1065e41c4a2581131ca101de0ef80770686019c00f83b721022aa416bc6ef281a0eac0b18f5b19363b0c32094e30a0a071c06d8cb70366041c0f580cb28650aa60b183ab0dde4d9a0efc0770cde132a03bc01f002a077c00f807700ce4d141db8baf03df0dbc4bf816309220b941b7818320e23eb41d28361038e044ca65905b1fa21c94071811501a6033c065810d020e0fa4839861904ee04fc04d830f0046128402341df81f61ad45ef4077805e007c1db807703821c9a03bc01f00ce2b445d7406780ce19bc017801503be44048828843174e3dec84780fb00ee2e940d0851f18422e8203bc01500ce077c88088431ef6423c07d802f220a01dc6f88ba080ef00bc03381df16fa1a8c88088431f4a143c38787351ef63f5c0a1817b032200ac42290031066441449689291082148c12b8653018e1bf403b816f0966055c38685611061031e34e8fa505521cd203bc06703be4414880884d100a0f0c287817b10863dec0c880f31436019432980a305321c3c42087ed1f4a1cd42fc93c316fa1a6c7eb8141108a20cc7f8837f21022a7c3378ba7004224ac12b85b304322bfc15781e308be1f4418781ef0efa01dc0428049018d077e00f81df173e1cac033802f0dae0564ad8902f07021b743fd87ff209220cc8018319063a43c416d913483bf019c00f8b9f005e007c1db86d702b2581481783810282050c0a387fb0ffe1b74824883320061a6c18c831d25a243c489a82d703de084402585b300ca13740f1830f04860a0c13782b9038e330c6638dbb1a6e372426d81df010e0f748b144dd803e00bc47f84a71685117e0f182bb04850dce00a869b0d9632fc07d424b82b256141de4139898a) (q (ReplayFast.packedGroup 6 0x1f2245c4091ced11ee2c582811bcd0446088807c88bf100c73b44558afe4092226c1271bc1112610f933a8877167c11c85388817426473843e9820e37821e1c1251bc10f0608c8de0877b101473443b98502085a1adc35b1c4908063808200876b39a42028e708717494c4dd8d8680a3167402881f4870f114c7644385881234721c0c20915f90dce42f8e7c86cf17d4a8e436380e627f21a3d5231ced0b862aa85630c4d04be618812f15850b6e00a82e105b505e6617806f08e616f40bc4337a7660f9c23981648327144c82c882d104e1e9444a819309da511a0b2c06f1022400c0b24145891a172c0a284ee863b561c6ee42d184ae0b4218dc0352b110c6628b84d525790bee23d841b298241aa176c4671ae50ba67b4914e85c7338c72842e187222ea216dc15502ea005444184df1d561b4c5e042d782ea55545cf42a5a7fe398214ec39329510a6e5398a750fca292a142d3ab2a19092e28c828505063582122c44d0c62482c4c784b9104222948ca41ef8b8233da0efc06f00e627fa0e1cbbf0c622ee20d0c14102924f9c00d419b81463c1a0bcd5191f2905968af8f9482bf0af41b592a882af06e496340c78dbe031a0a9c015178504e68938c2e818f18c41f984e280d343d496088a280cf00545df402f802a2f02014c0151779007e551801580ce005403480c71fe2491c8a5837f01f6050428f801f0e2e1b2c9de401f805e019c0639101109a20141e183b7003e065c0e0812f21a200a419b40c7827201a438b80c70dde019c0aa8175238e3dca09cc069003e0edc0338197038205540ba8029005e00540978f73071650dc5c58a6901560a746ff905501f6050428f83710d964764a9a8d34818f007c530806680d300bc033801f076e065c59e4067818e4404426880500ce01a401483c315160a6c17040678272031c880884d100a019c03480291fe20dfc6d88a8b06e252aca658967155504e60639101109a20140338069005200bc7f8837f1b622a2ca5588d115562a7c55786d721123ddc3b181410d364f1c28e8fe9095a130c1f58748818f01a4399406780d2019c3198ff080cf01a41db83b5003e070406380670baa0dc46eb406980d204e40a9815702be426c09c815302ae057c880884d100a0f0c37588430a1e00a4a95921b00520edc1be82991ef605942dc80a31c6d057e7f89101109a2014a55815f06e605e44738ba082f353240afcff12202213440283c3053a1b54a5588431f4a3dec287817902be239a0bccb9714022e920afc029076e0df4880802f108a400c41988410a4643c489a8487224a102466a4157805204e45a89105169e055c1978afc82af143c252802e82a704e40a986eb1fe2055c1978b010cde2c420abc8770b45054e09c802916a219bc5b04139a20221344028845005e060c0a994ab1fe20f0c1bf81570e462b448aa92d302be259c09c415f80420a7414c8d7f1742066c512413982ae1c8c01781531fe20dfc0c18ad125a64554880884d100a0f0c010829d05321bac42290031066005409c8a1b15fe2e9403a86b51346057c07d413982ae1c8c01781531fe20dfc0c18ad125a64554880884d100a0f0c01082990dd6211480188331082206c9a280151eee46fc87891350d3603ec2d980650922268c28e8de90272141c582916f082a4c420abc15322022134402802f07860a647f8837f0306211441988431f4a21047dc850f0052007c1db815703ba0b948388fad038e032c08a80d302f20cbc6bf417987d24ad42fc83670e121cd45f686d30e9a443437e4157a20200bc7f8837f108a210c75f850f268a00a400a81790e3a0dc41b1921f1b6e03ec0a485cb02ae438a0bcd101109a2014a558179174e2e840ef8ba482f344044268805005e0f0c14e82991fe252ac42290031066210c7d288410a1e148c84a90f1121e28ac5f685b323d217e439a84e52249054e0c19101108a400c4198029005e054c1d4872315a24b4c5a790f1226a201c03285b3053208644d18afc82bf0c6c37482ed1ea1054e1a19101109a2014422883310863e942878029005e2d8436986b10dfa2d3c0ee8b5f078653a40ef866316b501a600f815300d2057c5cf8029005e05e41e187ff065e20cc8018fa31611057e00f8baf1286251c01786d70d5640bc25386dd0ffe2f7c34d883328d653245ed406982a61d2c9a28029003e00540c1872315a22e7c0348bdf03860dc4a268ee31872487c0a48db701f501a600f815315a22e7c010806903060ea4391915525a64d1401480150d6a03ec248815f0532547ca2685290a3a141c90f841d083e122c04e419b83064554419900321e201d42d989a282bf005435a80fb092200bc36b87230306007c1e18c391ace128c3fd87ff02821a6c40d9003226a14748358fe90a0e2f24261841507e610242248fea82a7054c00f82da82a700a400f83b70306054c1d282e520e23eb40e381070196044c92e8a8d02be05e6197951e82bf352c17f8d411c1a1f841358e5882a70d0c017801f173e2f8431a824a80d300a45464067803e057a014c19b005e00a400a80671e6e491c07d851f00d206840a98c21176101a600a819b00ce491c07d8f3721a200a49e48bb680cf066c880884d100a0f0c0f78029034201a40bc806683df01a40f78aa10cde2ac20f7c015003e00a4017819b06e60dec0469101108a) (ReplayFast.packedGroup 6 0x1447288e7d00a601fc68e81f71616199432c8e71087639fa0fbc07f1a3a39f4728844d00a2014c57e829703ee39c4214804d1cd107de226831480ff014472880531cfa113400a807f00b207da103c0ed263107de3558e7e80ff39f4728844d00a62bf400a8e17051e191c3d987b510b21f4ca678e7f0b3e3c342c18e69080a39c41c38d7901da0aaa02cc6590ba9014e02c85d880a3394473e865303ee1bd40288e770d221a242cb856d041e20fc2e28d7910b621643e3805309b635140278e392bba355a029c84b1a3901467288e7d002a113402c8afd040e347435786791ce2102c14b803900a235e4029807e881739c47288e7d062b17dc0288d78840f016422686530baa39fc33c8e7101f20ad43ea87b70c8e101470b8e69062a3bf202cccdf19b6081c1068e171a3a00e4382870100fe015402c41f78ca6394473e840b1cee1a443448597041e07dc26d804f1aae09a457e82931a8a23c46bc44db9ca2083c73e80151c2e099c57e828f1a8a35e4200cf0511a507de2058691090e194c2058e770d2239441078d1d0096118473e8cd919ba00542aa8d5701e609a45038a03056a143c20087d50a6e1da442084db03ed155634885551ced14a673e8e511c2e099c57e82970852548a205ce511cfa0054205844d0a52347435786791ce201446bc8e7d1ca211343198afd0bee0a5a357ce7d1ca2113457e8653002a1a3473f95391af204442fb8039052d14a622686530baa39fc33c8e7101f20ad43ea87b70c8e18cc70b444d84ae09a41338d5726ea385a205ce51040e083470b8d1d0b0a102c70e85d6881711344e5423f9e0a212a105c2570175082627b95c2821f08fc73e8d57021e0824105840b1c2e084415e8ef1213210e2205c01504d62bf415e8b31165e11bc205420b8a520826087823f1aae39f4104820b1c2d084600a8b02841309ac57e82c1057e1582087ce7d1c4a08fc6ab810f0d5e082410880251c2e39dc2c28de10d8e039409581131ce235e404284931cfe09b471c82632ae11b561ea82d28d5f34741e186ae8d8f338c169410f847e355c73e810f04171abc1608ef125c9043e7128e170412082c68e8e770d0a19ec7388e7f092635e408786ae8d6b13d478843db89ea46a21c0c4f723c908fe11f838109c609c473e8e7f07b604240918d791ce2487c221865708ba2f2a1edc271059d0e0611f86af023639f47128e391a3a0f6c15e83811c2e27047788346870309841c043db9c4a005408d8d1d0d6a385c13f83da8d6b082458146b1802a31ba357c4ef0ac10f6e4e08ef11cee39a420383db1a3915860e38de0847f08fc4e0827f1cee0054357811b059234742b08b028d5f09fc7788e69138239dc3fa840700f2347211fcce31c4a385c00a8b030412082c68e823f1ced1ab62d5935b03fe004485d864e8d571614786467d89c64fe47984403880639942048d148807100c2028d188ca316ac2f9867d040a4d6c0ff95a10642004432790bb0e3e4c8c328469f8d3e39ca337c66f1cd91aa675a95050ebd1a7e70982611c651a669f78aae8cdf38c41308e108cd703bc6b7463583a21b8435982f30d31180e31a86028c7b42ec995463b8a6255da31bc64101b618f431d90431a0a32da21fc9b3087d18d607c80f31a9d18ce2cf85850bad168e2d18d1701e2339a304c03926f516be2d784c125e5180e67280f71a4517d62fa8ce501d2339a2fac0ed01e634a22eacf05299d08062d28705040116e62d283310bad16de1338e728b4f15dc98e86468b4703e40768d728b3b03e4779459b83aa3b14660459581da3bca22fc45f1cd1158e3b4884a896f19f425b83872a2a169c8cd4561840a158201bc0371c2e09fc2b18d1d023608c47788e69059e19f429645638aaa132a2b0c4071de239a22aac4292a4100de2718e390bc2098429c8d1d267a3894105933d1c4a165c2718e3904c217842b68f211af2014c69984531ce2198430288650f6e224c01880371b3d14e62b685710f761dcc20386051cd219842148e7084db09b42f9855a8a530b4c277c3d511f5138e2f98356889310c4a9144119de2548a1ffce690862355a1edc11b059d0e260e586550b2a17749978dfd0f7e214441b869d0c050616a918429071239c40c28d78871301047a5435784e248e218bc0e5010108fe11f811b010107ce0868de0823b03a498b404f9cfa39dc214804f023a095c7b09618823b15b4728866308923894107859703e238e403ec2751ec1013e7348e7d1cee394466c8cdd1cfe01f47128317041e072c2ca85dd07b615b433186cf07fe2184432877310b220f441d885d0fb207cc0fa86370db61c442e282ad0712013c8fa915c80fb047401c8057043e01f218bc257118a586218ac3052ac50abe18387c50ae63a02088c053022107c62f08ee70005014633280f11e060abc7849314809b385c0198e7d1ca2099c2bb85b30946389410388930f661eec42c87730f8a39fc026828f04822bf2026c46100ca336466e80931a8a35e4026933100a207c42cd8411101a20bc18b83151cc20d5c72f44a380ae08b425143bd88620ef226fc5ab0be6114c99581952176194226ec7c5299e1b3c2ba85731c4a39dc7348e810b4a08840228f4d0d8a478a265c4091ce112ce0898de08963095c11781ec887719e421d44a7822a3782000d33500023a4a251c035023a)))) (q (q (ReplayFast.packedGroup 6 0x13e1358d56806f00545818e7f000639f466f8cdb006e194c32a8e770b4a4dcc2bd832700b100de0018e170002005473e8037042e3d641ab8d5704d62d4c02783c305a5013e1608080806f337c66d85a50c724dcc1938d1d0652018403387050d0a3d341da40019cfa000c0008653006e013c72886631cee088411b404f806e00043298e7d0006086c11b8e770cc239c4671821b21320b4a01bc0010ca638e473e80031c2e098401b8e51051e198c73b822b002a2d4c57e82131a3a4d9419a85d8806f385c00086531cfa000c0278205044e089473b8d1d0caa198473f8e7100d60b0c01b8d57022235e422981d280d7385c001804f044a347471c8e7d04c2089c73b85e1002a2d4c29c829480b30ca4030404f99c638e473e8e1704c20004329801516a60a5405b82d28003000c027821d009e08140358e7d1c72178400a80031c2e09842bb81f11ca2000402c8e7e80030ab43ea87d10f6e1f1c00040598452081468e8059066606546bc407f840a0054116867900fe3472100c7d50f6e4c9a0f8c205044a169c68e404f80d638e400a8e7d0006087c0f88e512c320804149823f03b235e44ef804f0f8e39dc3e882ad0562086407292331a3908fe0f880031cfa38e4035821f1ca258641008293002a39fc0278e770ada08fc15687d310a21f1211fce510432347400183c10c11013e001821f009e08da100cef115fa39a411f937519a239dc2a882191a3a0cb49b1404f83e25864728821f1c72005473e800304820a4c10081d91af2277c3e387d1056203c40768e711a3a19e402742419ca239f42f08ef11cd215d412081d91af2277c77387ce84833bc47348e7d0d124dd411fc7671aad08de2c29024843f39f471c80031c2e09840f88e51051e2bf410982151a3a56dc73b41f199c601ae00a800303e2081411b821b0442087c72896191a3a2d4c02c82931af208fc03586911ce203e41f48a50847f1a24033423783e239f471c85e1002a000c70b826116a60a541478227044a39dc29c8d1c83e307c400a961916a60a4c05b85608403337c66d86890b4a16142dc82010bad081e73b93491a3907c600a800303e216ac0fe95a1046d07c60f88e3900ce005473e82071aae098c5a982c10ac108de190894906ba2ea2103c9c104fe1a1c09182ca83e339f471c85e1002a000c70b826116a60a3c0f885ab267a081c0fe8d1d2176169c10b95a1064219ec4a48c2e83e3005471c8e7d1c2e09845a9828f052a15dc2f0800303e21812103ce17267a34742d382170cf6007481241f19cfe39f4130886110ca1f1c3db8f3f1af23cf473b85f70ae234720e5c1d90d5a04c42409328839311e499441858b46072c68441218c7a0652087c5ab0d5a3d7a082c5ab2a11001e0039370809b095c1284003809a0ce400140359d96010401a9522809b00547128e7d000608140268e77021e394433181051aae09a45a98297046a005468e80f3056a158c3ea4105809a39dc73e810f1ca2198c00a8e25000608140c28105039209d40f986b901ca04846bc41c99cfa3944331856d0b2e38e4b0c81f0820b06140268e771cfa043c7288663002a389400182051c2e099c2008d79020a15820c2c04d1cee39f40878e510cc615b400a8e250006081468e82430096061413a81f312ea03940908d7922d21a2473f89ab0d6231d42ee86bf071213c46fe41859cfa394433180152c3208fa087c0030476000c68e822f021d04765a982bb00cd043e0878d57009a39dc00a8e7d0006081470b826b2aa22d4c3dd82950ee604442048d791ce204743678e7e821f013473b80151cfa000c087811b046200d47658e171c7209845a982bb006e39fc32a8066821f39dc712810f0caa00dc73f410f80ce081415d80371cfe17740c240599ca2005473e8e392c321784103404d802a12dc7288e7d009a355c134800316a608dc14b404d896e394473e800300b2194c32c86651cfe39c411b84291cd2167c72880151cfa000c1028e1704ce07245a987b5051e1f4c1c38d79055603b40268d1c80b308dc73e8e251ca2136c6bc8015040a385c1338b53051e01641208d1c80b315dc1338015004e01647798e7f01f239c433c810e89b7005410284db1c2e08e468e87c901da38e415987d50ed2533c03e8e7e89b7005413382ad0faa1f4c3b48851262a4cc225bc23d00050446aa887b90ef609ac0138110887735dc12e8d6c862b3c54a6741f790ae3c620f9c09304ea1fd20e5c66b1c8d047625b932a8223021407380ac821f167c1c34053802a287a028c01514a1000e0878e7d1c4a394402880531cee198c00181cb007207dc18a8d5703e604740888d7883e739441078d571cfa198c73880f7262e28140f98d78862b394473b820f00a239f400181cb009e0c5473841f7821e389402880531cee000c7288e7d039600e412b961904d207b490b8d56839739441078e7d0cc6005470b826715fa0a5c15687d50bee1da44698d78800739441078e7d0cc6241c00a8b31120634740fb843b15fa016473f80031aae0a4c07985f3262e35e42049523265639c42c8951520863e42001c20f15fa012c73e8663120a15b42cb81cb04ea0c1c71c87411d0217840018b470b5237f221dce511cfa095cb0c82690817355c90b8cd083ef347473e856d1ca2198c00a8e170a52099c03fc0270b3a39c2029c10f1c4a) (ReplayFast.packedGroup 6 0x129c02940039a3a000c73b84cb000607dc73b40039af2081472880331a3a00540018e7f009208840138e710cbe2efa013c0010856385c0138e5101da00546ab8dfb010a3c743e98779015901267288d791cfe000468e80ed0092005466f8cdb1c4a05fc2cc8e7103ea095c06485ed00c23f8a001ce511a3a35e40768049040a00cc00a80010006389411080ef1ce203c492981312606293a078ce171ca203b400a8e391b0e4c64155854b040103be0008e51002a03bc88b92530882355c6fd821481df385c728801523e6361c21482ab1cd2563c3ea40038b3e00042f3857f1ca234746bc80ed0092081466f8cdb000601fc07781d501f215ac4e887190a42061a077c59f0002179c72880151c7203bc12b8d8713a2074407840ef83ea153498c40039ca2167c00085e70afe34740768049040a00cc00a85d101de075407c89d10a4210ac213800301b6200c46040f9802a000412b827b04ee07d41558d571c2e1524a1a87d481df394410280c9800210ac090403399c600ca030c521006d016607780e7040500ce0e98d1d002a000472880610ca6043c07c82130432385c73b89bb0b4a19cc33f8d571cfe39c401980591af2041471c8d530bca4d2c98940598ce619fc22c89bb0b16194c00a8049010a110c064877d0fa20ac46a980590bad03e608780611ca2074c68e800103e235e407c811103b254cc347811513f107c603086531ca2347400a80ed03e239fc15987d10efa07fc73b94f92a4507fe02480010cfe39c422180c9080a02141ff41f1800219d4339848b1ce1043e03081d31a3a00041158e77021e07c4347410f845639dc00086750995018672881d31a3a00040ff8e7704320ce403080bd03b2044473f865d167e043c50280f981e603e4101cd57085639c2087c1b51506022e0aa914c80c30ce47288d1d03fe39dc10c81d3000235e407680611cfe1974a918a050892109c09840619ca203b40248219002a16ac0878e390116080c72880150002162c4dd86491aae01842208206842b0214103c77f1e39080e6c38e171e8a15c20ffc1d3000208ac22a41f7800207c6213952283a7338c19c8e251a3a00540008e51041a074c73f8599039239c40fb8e770cba17540f885892a4507de728820d00960054000857f03ee07c6000842b00c3018400041d39c4a0ce40e98d1d1ca200040e58e770b2e07c4265820d0096005400081f783ea03cc2158d5683eb1ef40fa41f184ae45a46c384f31aa5074e68e8e51041a00540008d7901da074c73b857f039639fca6781c910b239c43e882ab0856018671b80611bf5074e7288d1d01da083400a800111a621643e882ab0716095c2088dfa83971aec00041c981f205fa0cace510002095c8b483bd1aa505fe32f83148243005471c8d5303ed044619183d680f7100c03d410584ee53fa07bc5ed04ee162c2ad40f59ada097c6b5406b80d63392078c58b0ad61adc791407b9cd6345c2038e6280d7341c12f8cfe80af01ac02b807a81d7096c6a740e982ba05fa03fc3e307ca16d2035c06b1a5101ee6b780eb1c8d00de2f6803710bd01ae6a380f11a9d018613b85ed0ab5016613b857f0bda07542e785c70dc207b42b586b300121af4a0f405781ee03a46b940378e3a061a01acd2b1a9a126c6aa40338c0634246a380f51c8d00466e28d3480073e048ad4001800600cc10e8003000200cc77b8035006e16ac0ec810f26b61e040ff807d03960044327839920e201ea01bc003000200cc01a80371af20cb49aa40379cfa000c00080331dee394473f8659002a00dc12b82751aae03a415887d310a20aba01bcef71ca200544d88ef11af239a420585750cb209a407487c51e120ac201acef71ca2005401a85ab03b2043c3c0807d0bea072c50f40359dee394400a8e7d1cfe19645df8e7d1dee394473f8659002a1a24a99844d1af22d4c13a8d5701d20ac43ea87d30ed221444e284dd1a3900ce01983390066385c73e80351ca2099c000801500062d4c14b809300b216ac32780371ebe048459c897e806f081473e8e5104ce15dc00a865300fe1a4426f8d79006e024c32785ab00ae080c85d81c880b300d400a8e7d1ca239fc32c8bbf1cfa00d47288e7f0cb200cc1028e1704ce00540018689045a347479686468067385c73e80351ca2099c000800300662bf414b80591ca2099c2bb806b1cfe196458540599cfa39442bb826700d639fc32c801500b100de0308d1c806700dc73e8e170aee3944133806b1cfe177432c8213042a347473b93650b4a0cd47a68e69006624ca01bce171cfa15dc728826700d600545a98037052d01ae00a85ab03b2043c6bc934d0ca634741098061804e165201bce7d1ca2099c2bb80151cfe196401b8b3100b31a2434695330852128c6bc8e691a3a03b465940379ca2084c10a8206806b385c0008003006e00d42d58059056e0b1421f8f5e80b339f4000803509c6355c00185ab044a34741138e77040a01847af8121022235e201ac003044e39dc0008e7d1cfe177432a803503e20b0c02c40358006089c73b8e7d1cfe19542ee82050002018401a931f1aad00d673f8655002a09c401a921f0212048c6bc8e7108ba110c62e4061802a0b1c15d8035009e2d4a01bc0030002005401b933d03b20414271810f1a3a35e41608d57057e194407389fe806f338c01b4059806a)) (q (ReplayFast.packedGroup 6 0xda402c406194ea016eaf289f680b3052428982fd13ea3524524401d800a01648b38467003a006c96381b900b62b9c4de8afb102221c40fb83751539016e96381b915ea0da40e4401d88ce01bc1f9801d0f3e207c7a084eb02f6112c05e805b06d2459c5638ae71599016e0dc82e680b30edc90a87970906135400d814900b601bc1f3801d0f3e062c05180ab0872187c315401d829243e2002c5190a56007402c80050b5e11dc20d92f30a8e34042ab84bd0982130c76681a9034640f439d8100800b005400281bd258e03ec0a48061000a06f496380fb003a016428c809512f2005405d81791499025604a8050800b001402941798b7a005452b86d323ee1422002c015000a2f0209cc0150271025e0a4851302e22454787878e800b005402c801d012e426c0028bb908e600544de88150eea49fc5cc4097802a0074037809708e602ec07d813986f653645a981410542091a05dc47300de005428980bb06e20dec6148b5302430a8410940bb88e600544de8ae7101e3dec7a0817b06e230d204bc01d00b2001604a80fb002a01bc1b88c2f02f600541bd94d916a6050405581711fa6001204ac1490a2601bc00a83710271016600e85190f2e186c2419215098213542ab8059083624448968ecd1bd6010406a82830175016600e84830f2e135428c801501f6560430d814900b220b43d28f41031605ec0518c2908720f9c51e805b87e601bc2338fa080b3186c2e589a707ce0e0a00ec519003a005402c8ed708ee106c97985471a02130426181bd01f63b348cd80d706fa092c10383e7234e016c5298c730db211cc0378d0c80b705242e58829105a3b4c3ba87a51e8205ec0bc8a3c80b3005402c81bd258e03ec0a4805b00c3294c62f819915a9016e02d82012bca295202dc14924a231840cc8ad680b300545e0801d002a016402d806124a2020c07d406194aa30cc63a8c6108e605ec4de880f102a3dec3ba8f4124fe03ec30a8c0480b7005400e8519217601840de92c70a8a03ec261919926a60dfc813805b15a9018600e87232176016400a85190a56466c0c18b39178e130c26486d10dda141c05e8541070e1054230809d05d603ec246805b18be300c29283f322b2056425d405ba4a2295463089831809016600a801d0a3248542418797037a3404261919b01f60df402d8c791862317c0bd870f0a4a016202dc0fb004f2f0cb098ba8803b1464295805b0b5e11dc97985471a0212f426081bd1d9a035c04b84c70bde009c00e855d0bc61ca41b7848880b700545e28061004e005402d8bc124a203ec04a820300a202145264095977e2b9c5dc4085844612fa030c02701b600540308c7718fa295c63d8c6324a216f48a080fb089e301c1af809515b10186013801500b61c2c0308a5318e6317c23986311dbe211a030c0db223a03ec68092c708c206f41b7835f012a2d4c3858061145e048402840618e1602ac234879110de07dc93f8ba080b7295463c8c7515ce3182013c0150906340407d805b004e31f463d96131869009e00a84831a0203ec293806128a60214680802680b700542418d0101f648540de879706de016c5a9821d04422f0210eca55180a01bc10e405b86de13142619071074a0b94197832b0eae016c16593470d1d03be56480ef15c9089638a834880c3120c28c806084431bd410fd25101f5009ea2986f501f6009c44c882b202908760ac80ab04330524ada818a842f05040a4906518d908567a081492b69084e0558784840f10d414584368407005451e4201802a27aa0fbc5bd0ce103264568201093e223c0fb849f112e428c44c87a30776032456e4201953228541228b7883ff29249fd89f483ef27cc9d58a4683e305240f841f592e610e20f8c2db17890016002819080b31234289814900b2063c145879b0f3e1fe4413841503a748bc2e54165a7660f9c0e98c7d204211cc0b241d388e64ecc1f381d3180a0cdc93541d3a04205960b2879e800b062c2898004817302e41f741cb829256d481041c995564fec5d8419594e627cc6a48a468327070c5e2417f88ae2b5a002c3bf0009051603789f28243031c526411197de031c614410f82921454b0f41058e162c840a0814920ca2eea07cc1492bd1016602c908281e31b5c85b40ef8a2246da064c63108da19b2042cc69029214642418c790a2a0df4618861f02f6016481040618a260524293837d1866187c38a817b031e01663cf87a5104e0512025d11d178501260a48192804f1444a23402588ce2b72001c46718bd00060018001004e00cc25982d2800334740128e710916012c73f8d1d0006009c01982cd00020a1c02c8d56804b34740018d790092009c01980150002009403082d5077227fa012cd1d000600042158d57004a35e402480270066012c73f806105aa095c1398e391e7e3bfc9784061a132000a02cc0010afe09cc1408e39204a0d6c70b404b804e072a024c0590001009e0138e771a3a07dc2654027847a000e0018e510066347400a80271cee08645814027800600042bf90251a3a3944712820d0066005458180038066000c07285608007000c0138e71070a39da001c22b004e39c400182051ca200cc68e80151c4a012c0e48e7f032a2d4c02480f91c710126025801500020aac0fa87d50fa215242a687b70f8e4c9c9e88e170512355a013c0030066) (q (ReplayFast.packedGroup 6 0xdd41b491ab0e6e0184ac340a9800a2f7c00281bf07920f4c1b48515175e01bc3298c410f3e1e84801878924fe02a4230846728f6040e4db868d18ca1d8430b860d12de410a054c0ab01fa02f4a958b9e812f0dd41b48005012e2d7c0548b8d14262dcc5c2949f24a22df4421884500363dec40890030a3a40840a088b281530dd41b48005015228445078a1529420412054c51506ea0da400281030a4611d474a8841108621147bd8811028a248c48f8b7502f61c3c3e691ed2042242c2fc85fb0146029405481430036147499f806f07ce300420684af07ea1dc43fc414582063a54422925100361474077410386ea00145c39141065a2d9a077c47300de20cc408900301dd040667591ed02021e7a04bc3d1020600141b4809714da29145318121a20214540bd870f10863dec7d281910e6a030613486c2812f2f940608be30a2a02ac024949f0036210c422851d012d030628a800506d23114620879b0f3e3b84801927f17423b0c6328aeb0182453a088ce9510863dec7d2887482070da408181210a2a1804088810302730014511412186d200145338a71149244040bd88431ef6242c0824111a202210c7d291b70e62291c087c6a5020b37c400d410385421b0a080c811200646aa077d1ab09d103260028bde818f00145ee40979ef620448018c0d031613b40a090ca812b53ec8804085802a2e62030d2b30d51012e680801a803f05d4174401d8e1e05ec3fc4005803a001449f84d909864a0c0db81bb090a340400a80fb003e40f41bf90271545007e00a8371250606ec49f84d9036e07c400f401d800a24fc26c84851a02007407d893f09b24a0c0db81bb002a115c56a401d803a001449f84d9090a340410f401d800a24fc26c92830376007400a8c78803b00142428d01127e136407d84c1097a4a0c0db81bb0a32007402585af0836108476b86430c8a3b3418581071bf210dc8ef8fe10b120034005836f1fda0624263404b800a4a0c0dd81b7127e13642428d0101f6007402884c314820df402580b70106417c03080fb0d4e095c07285bd08ca3a1c6ad85d9040a078c15c8e191caa4c6c3da87d3002a0aaa041c01518c1018600a8c7480a3005456b404b86fa0b047778efd0e71007600a804b18f9001628c800509b24af428c800509b215140de801d002a213c28c84d90a822ffcaaf808300a2288452a8203145e01660ac80f880a3020c037805102f601640ac82151775016628c84d90a822ffc5cc4051aabe2ea200ec01d000a0cc4873851909b2150423092f3002a014402c8a4d14ae4a341018a2f0c620fcc38a838f00c1016600a8d990a7a146426c854108c20a840558059042e111202cc51909b2150423090e70662366429e805902b202ac150801525e61b7c03781390206086462c8c2b0f0618c438a838f2b750166150801517de01bc10981390a262ff2028c4d925e623ac0288059010901860ac86df0eaa228c452881910424b3200ec519000a13642a0846125e623ac00a801d00c2293452b80510e16031c1988a2e80c3005428c84d90a82118497988eb00c202540418c6c812b136497985190a8211844758061010a0cc400a870b012a044404b8c59018e2ff204bc0152ac61b140a08164812b00541b7810516a5021600a88eb0106319a030c01500b20cc40308c0700de05640e58219186a02ac4234061829200543858b2116a60dbc087811080b30524246801518ee3174293806f07e60cc45d081590dbe45ea00ec0150a3213642a0846125e623ac63a8c6118fa18c400e808318d5007600a8a5500de0fcc04b4005803a001428c847707a2151a00ec061144e001418c8061000a0074948801b02920da44568f410f3e400c02c8add02aa3e5202cc369115a3d043cd8ee106ea144c02c940f15e205145648a9908ce0482030c005063200141bb8005003a018400d929124a2115c4fa406186ee006c04283d1242a144c1b4837524a2321c2398060810b006c0a492910a320f4490a941b24a20dd429e80ab03161e6c3cf8ee11022021423689bc810b313cafd8af2803b00141bb801d000a02146468c8b14b61c2c04a8d01258e120c0dc8c8515ba05d4647828506d20dd45ba4095803a021452d806f000a006c0a480bb15ba06e404a40bb82ea055410a4085803a00140428d01258e120c0dc80bb14e629c44f9828506d2291a05dd2c7037202ec1b48375115a032457c8b9507763d9ca0740c981922bc41428c4c81772bdc6558cb102ea05542b24085803a001428c801b0a2602145398a71017606e490a85470a8a29ac23084c5202e47ec523888f06ea46dc50a40bb80360da40ca4085800a006c00e8059003605241b48375010a02566c8930b22da50a2042c3b7037218ac4568f410f361e94770889b281e2bc40778af680b348540dc8369115a3d043cd8ee1281e2ab200ec00506ee001400e805914be29741b48a3f2c264fec00d815713d9016600e80050632146400d8059242a151c23083690a2602141ba8060810b052428982fd2c2630f2030cc870a7a30ec150806f0425016600d83b7037201bc02c80ab0a8501660a4818b04321e7c0aa8827202a2b7a00ec005003a016468092c7090606e41b48a2b03fe01841428a1c80c327a404289f080b3001400e801b0292016490a836905361b4c9218d8d14d9016600d81b900c2) (ReplayFast.packedGroup 6 0x25a44b5809d16a60d04286817b293e210c7bd81910146211480188330e1e48ac2fc8b7d0d360dbc0f182b9052201d40b281890b660d9c9958752810f148c286949f108206544218f7b204205ec0c8802b108a400c41987ed20922df4351869d0e1e48ac188818106fe0734753834905b2178404380f1a1e244d46fb80f0832b0f7c247801c83031bd4a5080fb02f62df434d8061000a06540e3949f10863dec2868197030206b20cbc8b910910656286817b293e210c422900310661c3c91585f916fa1a6c37a8061013a2d4c1b790f1226a16cc03281650681062628681790366060626284d115361d720bcc50505e105967bd81910146078c15c8243052205949698959098a0d9c0d941658a0a0604424864f23c10516ac9902082235014890409d802a02740308bc281b301bc2bc8f94813b018400a8bc100c2095c1be8165013a0364088814507521c8c0c192d3000a32540429101108a400c41987230752060c87891350b6601944d18340828b001409c8523002a070455a910110822114419900321e244d42439125081232f2088c00500c2036409c809d136a095c1be801515a2237c92880fb074e52dc180814481b302740b2806104ae0df400a8005038e036408885bb002a2ad4802820082233eb455140d984ae0df41a18015032e44040bc884128fe3b849a9914e813b0594030825706fa42ec0888189093a16ec8cd8b39178e1cf4376810701a6027432582f90bce03620c4c0050272005456994bb1569044685d8343002a00140e385bb02f22b4c088820082f3440442290031066210c7bd884120923b8428a801502ea0eec8bc8191117e22ec5178147014e05543b5914e82cb00540308005177904e60cb957282231454088412d8a2a3ae4a4f40c98d361a94151801a812f14740378471235501861ba806116be025c1b4812d019204e4880884502ca2dd45479251036a062400d4165827244044218fa51ef62104291851502f61c3c8f6890b0e6a006c0b285f901461454661801d082a121c2b4416586ea06d4545413986ea0da40028b8716e22a54b0981b523623fbc908801a819326d41ba817501924404866884306fe3dec485801b121a04e2096c37500c22d7c04b8369025a05e488088431ef63e940b2892512422dd454c8b6b02f64084890890b02821a6c0d2801a82cb0dd41b4816516a106268d88ec31fde4b045b1416586ea2d7c928801b2202210c7bd8b7d20421a6c0a08165121a00840d28b6a82f3018406441659be22a5a096c061032e0dd4002832d27e903261ba8a8c818318049154061818203241e8806107462aba030c37506d204b403083cf06060c0417f816481930f44064924700364304096c37506d201841e7812c82af561c6fa412d86060c0417f8d3b07b210cca9a40c7a39a2e92060c097018e04b41e883c506d20304164837500c20c0c18082ff02ae059669d83d9003610c412c4157936a254c09c40c181820f141648dd106ea0da403082ff27ed03064da9251003604841b483c9036a030446e8139890e036e06d8cb6825b04b41b48bb3012a2f8a096c3cf02ae0484928801b293e21141b4812d027246c47618fef25822e5a0abc12124a2006c1b483c9036a030409c412da93e211480188431ef614540ba8155229a064405e80a3297a04b209ccdf1158d0306a4f88431f4a3dec928801b0a2a05d48bc81910282030439a87310e121a6c3ae810389863fa2063c097018e00145ee80a902f60014829801b078a121c4da80db01fb251465b40db8a3a185c1f586cd19da4a2c7ee40c78152031c28a800501b6028c8f687a5113646dc5ed40db82f6414c00d836901b634dc07e83c7256e09a412d8df504f2372207ec37506d201846d640db8e1e0dd41b483d30792036c30091ad11321e8c8f690210282051403080fd0c4e179c390875e81fb396412d8e3e81b700145ed40a9800a0da45d7409786ea02a45af8515000a025c5088a15094a480204bc37501522d7c28a809706d2001406d8b8716ea44040bd870f10863dec7d2890b23da408489087350036028c0a0869b0bf21474256912d07ce37045bc40dba4a2006c07e83c506ea0da408180db02ca075c0ea92e1122503f61ba9251003603f488088431ef614741b48005079206fc08180db0272244c0ab41398206036c28e8b7d20421a6c0a08fe9095a130c26283eb0eba32dc282919d036503f61ba80051236247403783d102ca549c67c83c724460c6ca8d952c8153025c0548139144e0da41e280fc82cb14740abccb70d9a0facb1240fd8a1e040c06d80fd116e292465b861724a2129400d89fd0d9a0fac39f40fd8a1e040c06d817b01fa232452e8cb708c614dc4218f7b031e242c0a0801b028b14747ab40fd8a1e040c06d949f16fa1c3ca5088430d36006c7bd8fa50a3a47b48108735028209ac13184ad1c0a0fac65b40a981520f4428780ab06d211c42be806f0f5a210c422884d1ef62044801878d0322062c07e84ed02ea052405e801b0362147456591ab1f11040e320862f185902a604b800517ba02a40028bdf06d200145d78005015647b43cd879f1dc2400c93f810306fe0e841d1936f1575040e00280ab23da1e7c801927f028a11842338103058a549a081c103065a19046054145815647b43d2889b0f3e400c408870f00de012400d851d0a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x18412b837d0592121c286910110863e94a7485f910823ee4346862922ea2eca0a8c0d9000a05441b481c100c20dbc1b48b532202210c7bd8ebf0a1a3e94a7485f9024202fc087860b06aa0d4c0ea921f06d2121c0d28de90a3a23b456740d9802a05cc1b480d9039905ce06c8115810e01445db40d9802a05cc0d680d9022a00141b481c71f5a0dbc5a99101021e21141a788332006378c74f81c9098a0f844b589dd135d0456385850d293e48ac42088450bf220cc7dc81ad06d201840d991750c5204545cc90f10b66121c34341c986fe0da41b78b53021e3a7c0ea85f1098a04ec8a341159f5a41c408a81130d1906ce0d6836902e62f020d6c0871752021c1ba817300c20cb428691011082210c7dc8fa529d22ecc8199175035a56cc5b141ad8c520dfc2fc9101108a20cc0ca83d30d1216cc8788b9682e706b406c4151810e0cec5d440d982a2036405f83690e163e243528bc081b305cc0a8808700c203640438375003606c63858e991f12210c3528f7b16ea4b9c235417382a2018428681b101f505460d9808700c2001419d81c701b202fc1b78b530a1a3a644218fa529d2561c1a78e9f02a2495206cc005038e1434329897d12f630ac1be8a3d197e052488082570d422104421884510363dec75f8fa52006187c7a0818b0b9653a40b980a307ce10e423c8c2901b24b6c20b41b380c202fc28681b19d32210c7d294e90bf23afc7bd81218292172c0c583e72c29021e00a8051010e06c45e24087802a06c4a4f88411f7243d45cc81b1010e0484197850d178212947a340878a1a21ec0d8949f10823ee487a8331010e4904ab38bfc836304840d8837500a22d820d8c12106760dd4286832d29fa4e245b44197978a550c5d3412184ae0d0c090837c832b095c255410f8a1a4404ac3891880c300140308bdf021e0144002806117c1043e0308189032a018408780050a2a0da46228aeb07223524441886d00360504ab18ca0832b0da40308005175e0dd40878061000a145454691b7111e4eac5544189800a00a2087c00500c200a4030800517b60184054837500c22a34002833b00c2043c385800502f6323c511410f893e223c7dc90f517ba2e7c8cf839f1791030600a8c7c80c301840a9806117ca01840288bed00c20da45da8061018243cc55740c180a20cec0308369021e32c40608c56821f0da45da871506ea2d7c02895d7220221047dc810517d228a48b9839f1cb904169c48ba480c301840ca8066810f0524920406180c20cc40828189002a1c2c043836906ea06cc0878f88831300540c48195865a01820c4c34306fa041403081890a1a527c4218fa529d221047dc870b000a06540e38bc10da645cc8ee86591ba209bc141827d1b9234dc3608dba832b1434a4f88431f4a53a42fd85ff0bf221047dc884510223dec5be870b062203940cb869d22e618b43f6850d0a4606540bd924116ca0d2c0a181cf0a9d065e28e80b71bf20cbc62f88f9166504160288105002a31dc1b48c5106ea04845c84105802a01440d881c9020a07341b48196839b01445e24105839a0da462a92510209073663d92511be231b20e4c37506de30d20d8c1b1066201820d8c05103620dd4a4f88431ef63e949ea8b951be205e20d8cc7b018337c40c44061802a0144060806103920dd41b4819717620dd41b481b116a1065e2868c5116ee180488088431ef63e9439a8731032e42ba0e4c05100c207220d2c1751d66210c7bd8f41034a45e20e4cbc500ce021e04381b116a506960a081a1aac602fa0cbc69b034103060288061032e03041b48bb081830dd41b4850d034a1c2c0d981c901822d8a0e4c6df201d06ce5ba81b1a2023adc24f41a586d22feca5d8c54832f01842868051032e2fbc5d081b1180d065e030805100ce14340cb81a503630dbc5a9860129ba53a20d2c6df201e30c20cbd4bb18f501d62df920480c301440308075012a2e8203ad49f1082210c7dc8fa521ea4f545f3406180c22e641ba8b4e80c30144030949f10823ee4aea406186ea527c4208fb921ea2f12028c01500a20cec030405180a20cc403a4051800a01445de40f188c62b3a028c19700ea0694028910110863dec07841a5832e01d40d6949f10823b840d881a52ada0dfc94280bf249e2ad20d8d49f10863e947bd850d0dc60d0c8108fcf0d92050434d84f52afa05e20cbc19700ea02740d6c3012ac506965f7924f1855065e03a86e30602466c5f790890292558c6154189a202210c7bd8178830321cc01180cb038e3d8a0bcc165017d01d603a8bc082cb05ec48540f182ea45e448581412ac631aa04ec17b2202210c7bd8f41177501d600a80050dea01845de80150dea01845e1801500ea1bd4030809d293e21148018b5306de00140e080f102f206040b281551e8e430c02941658a1a05920c0c36f065e2d648668ab482f314340028139156a0cbc0b2c4a514f903c6a4f8845200620cc4218fa51ef621043f690490a1a148c1888b59075a32ec5d4870f02f62df40ca902123da00740e6870d0d3a1a8c0a18147011203c203ac0750dea018404e8b53010f0dbc5d440758dea0184043807507562e6203ac0870dea528407d850d293e210c7bd8b7d0d3601d40b182a9065e05940bc81b282cb0764a064075a93e2114801881116fa1bd40308075012e28ba03ac6f500c2) (ReplayFast.packedGroup 6 0x41cc09f802303d204bc02386cd0942026a044d10110863afc00a8bc1202a2f0a017c1a1005602248808845106600545cc802f28d62efa044c0e3005600740c180bf0342014429983a502c641c47d682e52996032c067810d020e034c1b08709011241cc09f818103d20fb4023408980a203ec044910110823ee400a81c30e9a12e492a402b817e007419881a10392005407189370055022600a8c770c9a064c73f402b89ae1b1424881830a6202849f389b90a3a04ec0c5907302020fec31d401d834200545d4801d01121c5c0158179017e068402881d7038a03ea044c1a10a660224056c1c7011b01446f0408982f2068401580bf002a2f0c88088431f4a143c38794b301461cd42fc834100a23ce200ec01d005605e405f81a100a214cc1d780ad0c3a063c0e38089253e03ec3658173011a1c6438d81af05de33820c7c0bf034205e401580ad00a2027a056d101108a20cc00a81cd18ee301ca358c7a803b068401580bf00a200740d99389032d022688088431d7e3dec0bd8cbf031a172c34d80a307ce476a015c1790342143c00a832f031d00760bd910110863e9442082570a1e14cc29180ad0ca6054c38794b324824484015873519b237842b9801d0e1a071c044860501ca0c4a056d10110863e947bd88410fda095c28785330a4600545e194b3248244840158cd91bc200040a1801d038e02240728125015a0b7c0cd41cd802a4e245cc41c9802a4da400a9089173106ce00a81c8817f076429d80be83171b14248851d1372040435e853e817f02fc0ec81a100a205c400a8b99005e44044229003106621042918cd9224905c61d281b2817f07640e680511f6a02fa090c015249e2eea05fc1a1017e44044229003002a1bcc1989563067a05040b88073162902fe05f801503420cc40a481212112301a090c1a1039a014419e910110863e9475f8f7b0a1e14cc00a812129d22f0a090c149031600545a985f904d204840e38dca83b305e40e6801503422d4c028850f0a66378488081c710863dec0ec82c703e206440bd8ba883e33944051826906e638da0ecc50f002a063e58184a5178105e60d08015175244044218f7b0a1e05ec0bc9567031d075e88088452006073e00a91bf173107360d080670342014429980011bc2071c093846f1ce10726602938918f906ce0c1805122ed06c6028855303d618649d141ad8fbe1da43f441a580ca00ca081c05101fe3e4417b82f50205068602883390a6600cc6f081b5010106768f6870f0e6a028c780419b82f647b4387873503360d2a0cac0c916d5021e2998086803b145400e41938ca6064a0c4c0051ced034603f83f8800f0344003417380a241b20b7c0511fa10596002858c82a30014484413980a23cca097c051061d04b60028f2a822b014466f410f8ed6499a082c3dd09690406264819c81b301443a8409f8582027a01dc2c1007503161b687d6813b00147284087813a021c1968ba102b20cec880833917c62114585883320062b6c0b7409d810e143c19680d9018a0cb419c833b0139036614c8051124d027688088452006143c02880d9013a44d206ccba329022bfa062cba714560ce4a5a8b10813b0194000408780a20b8a030d5d100a30014030805106ee00a2030c01500a20ddc1b88ba900c2021c88088431ef605e402886cb06ee53245e24087810e44049c4884500a20ddc5e08b990abe0cbc581408780a20ddc198808680c301441bb8371175201441bb806700a20ddc030910110863dec0bc851f18422f02043c17b0a1e44049c488431ef605940c790d917f90186028837706e22ea4287817b2202210c7bd818f21b20272028c061000a2f7c028808700c22fb2043c015010d02a68a490f4810f021c0308bc300c20da45da80610209021e030832d17850186043800500a22f84062808701b201841b4812c80c3045406c808700c20dd454680a90a2a0da4385800517ba288c96c810f188202ac00d879b0f4a14747dc889b22ea1cd403781010c5217e40ca846107a61a3208ac11506d20364043812d80a200146e7870b000a04b46238ac50da650f2096c00517ba4514453954f155104561b48087000a2ebc04380d900a2038c19681b506d200145ee8b9f128a22d490980c9206d043eb098bdc814b05ec28a838f0e1643d44508f7b0fde3e948f6822510d21cd40528b6c81b30cec062c189010f005402880d9010e03141b480f106de00145a98175021e31ec09c812d14ad043e02880c506d2021c06c80f10a1a0692078c01515b103160438114812f00545a94087802a025c1b7836916a603c406c8005037e1c2c043850d0a4604bc6619101021e3e24420884306a23b847dc8f7b1f4a3754a7481cf0d2615cc2fe8151142e05d41dd9179229e0b740c887f9117e294c0a181470fc6029c8ba80c50831054604b836901b22a8a097c50d2202210c7bd81a513d602ac0c581410292068204bc087012e06b45d44097810e03640788ba904ae1c2c19d81b1003644047c48843108a3dec4089003012e0eec50e4097812e27a2078c70b01b21434030800502a204bc1b7836916a607046618cc9198a527c4218fa529d217e4ac381d506a60d5430584871bda3afc7bd83690a46048407d851d1bd2141c20a883102ea03c2097c15101b2021c0028173035a070409741ad86ea2d420b9c08702a2)) (q (ReplayFast.packedGroup 6 0x2e5c5d99419176104361e692148217228c10795ce814b13bc05240ff81fe311a081d0f50e8a228a07fd423188903f61c782a4814b0cb402893ff005e040c07f82570362194c07e8baf17be288c5cf80a517c103f601080fc820700bc03240ff805e03fc03280c70d8504066e6810117b903fe0178065018e0b8a06dd05f1551035e22d845d07ee3d7a017d53d005d031e51182a717b5017e3a08307052d00be02f802f03720dac1cd88fb07ad017e19d832d005e017c12a801b06d60af40dd8e09018e2fb45579359204d031e06380d7223a2ab206bc155204e40fc1c98ba2818f031c560920315f1031e0aa903f17d5017e196833b00be00bc06392750035031e02f80db005e27541ea849900c7120c30f8519033d017e06d89d50672035c00d805f125e05248138e031509017e4ea802f0672035c00d80db07aa0f341b580c700da052428c80810bb2018c42a805f19dd035e1ea83cd005e0dac26a8d0124e6035c071c427133d031e0a480c721921e3c7708a2b23fa286a063c0c713e1018e1798efd0e3e018c1ae40db805e27541e6919909861e5c4ea83cd23321bb4261836b0e461d7c01783d525e63b24325835d0bce2a4a02fc1fd03f63ca42d6930b00be3b42063c9f713ea20944f9406384ee09d421e402f86760cb40318b9f0672018c584802f00c61b7c0548bdc817f07a4a9740a982b21e9a017c063005e2f82031c01d00c501fe085910080c700bc031833b005e0ce403f850f017212945564063865a018a04fcaf5158252d44fb407f865a24bc270406395520b5c5f0402f805e040c054402f873a466437486ed09861c8c85d802f06d6532c7c9833927d202a405f82bd07ae018c06380d700fe215404f8b4080ff043408c8127052e01fc30940d7860a0c1c179905b1fcd02fe0df89d4815300bc7c9800f17b900be1b5839d29961c8c071801b017e03fc77180db04920bdc179875f23321b4401786370c3e0a5c05485b3001e415c5ef40a98d2210a42c9402f817e060c1ce91990e461d7c0718b390dda1b440af836b01fe2b4419c82f305ea026c96980db1dc6006c64f838701ae007401788e910aa41e45a1402f9f261c8c1ce836b285e174c01780a8820316fc5ed40e3820602fa06dc3d50b7502fe85d80be81b337cc1ea8e56817f0ce403180d9037e0ce406380bf01b62e84a168a7881b7036c0ac8aeb13e22a0c858910081b752ec540941913dd02fe0df8339017e2e84a1680da81bb0a9c50d40bf817e0ce436b80b916120d3451140d986720e7403191990da2036406e8abb17424bd453c40dd955652ec55440d981b202e45cf40db81722c6206cc339073a1c8c9f480bf06720af406380b9161216fc72b9171041a389a063cf930bb102fe05c8bda80c70afc028839d0e46005c9f4919927f2532c04d83d709a2133437686e90b0206fc30781eb052e041c08c8062817301442878533034a0282054d4cb1f3502860aa87991d65027e2878eb3108a20cc5868aff28d62c2a04ac43524a610da044c38d17490196299801d00ca03940574023890e01444b6861f1dde008c0f186911c3a3d32032c08900ca2ed2044d10110823b840328089065a031a044c0b900cb0194196801d0a1e14cc252833902f9021619c8a8680cb00740078065010a0cec0448a47132626445648487219a0dfc06d4089810a0cec0448be9003a14cc0288de1006606fc0928119065a355c04f81f11f8e2da2044c01d06762ab2042c33b17660cec042801d065a02243e584a881130074299833902fa440442290032861021600e850f15ee2bc4880809510862a647bd8fa5033a0cb454285351579019619d801d00ca32c457c8c551f8e0cb4612406586760074287832d00bb3acc420805d275645fc5fb405d959202a455e4047836232da007c051001e14cc00e80e50c21003e00d800f065a493c50d400f808e0cec00d9247001e017400d832d17260192023c0470676021400d9247065a006c927801d15822af4a0581492ade2afa042c33b01120cb450b80851741026e0288e4e810b285c0428ba28113006c196801d0141019600e809a808f011c044801b017e28741648e99108a400c4218f7b10823b840ba814902aa453c0c68169017a028c0328b88817f00744f4801d001e2b2c19d8b93159102be0df808c8113022405f80af0676006c0238e9910863afc06c8c4f202a313206cc01b01b23a64422839718a5036600d8e9910863afc80a8bb2817f006c023801d1d322114801808902920cec564956f24ce2b2c8888ab28173007455740afa182262a050c1491279026e0a49089157d02260238bb7008e2ec4023833b17660216369900e80bb007455640478a16006a017c623231a02e2015c0511ce1008e26b86c501b1007600e802303ba44044229003034200ac9e481cf01f500ae00e8023034207e409081dd0109008e00e81a100a214cc0118ee3005600bc0e3805c805f14cc01181a1003a00ac64a955f017e1c8c56880dc8057007401181a10a6602bc05f801d02d6008e29981a1015a00bc0d0802b003a0d0c05f805100460b0412b865301ca4404422900310662104824801517322f040ac86d71eee43c49339135035a1f541588e508047038c015801d030602fc0d080510a620e940b190711f5a0b94a6580cb019e0434083905b06c213f4392808901f6) (q (ReplayFast.packedGroup 6 0x276132829300e9025e14a909100eb00545a9833b012e01d429e801527ea2d4a04bc01d15190226058841f1a71021e00e802880ef32e46674075865a025a036d5871bc901a669e8f531c01017e778830c809f39f40278e1680bb36ec6fa826b1a6d01660ba91c12509011e93a8164805f198472440178672005c479802f002e0de415e8625016e017a017c02f00ca2c24023802f00ca005c15e8051065a0cec5d78be1173e2f7445a809c808f00bc0328017057a016447e8b43120201745b58009016601440f4804680bb0cb40be4059805e01945ef833b005e01945ee805d002e0af40288059074606d4196802f00ca5674034896f12e202fc5b54069822200844a2819480bb005c0288059036a0cb40178065057a26144c38b6b03d202cc14688632a5d0166017806500a20cb45d782a5173e0e345544047a5ee361200bc339002e011c1968afe808f0ce402c8017008e146c02e833b00da01d426a94d92ac2050403b838f24da01a4542407795120e34936407580ba05ec91e801a80db01640238717025a04e434d90e90035017601780171601011e02c8017008e017419d80750036135428b806d169201a45a6406d800a03f419d8b4b00da051203ac15901f22d3487b903880bb011c02c80172522056419d805d150e2a1407c8145003601b60a094670d36044202ec059008e0e34813801b258e0f5400b91cd0f56400c3d487ef1ef60014933814128ce0c1c7488b0e808f0c4402c8017005e2cac0238b2d02b20cec594903f0036135428b92c1114624ec8a24047867600bc00b8059252229ec4fe815b11ee23d4594903f003649cc96383e7079a0f5402e8047164d01760ad841280b3005c02c833916110166017806500b20de4715800e80b30ce402e801700b20cb419d8b1b163227ec5d09101001e211428f80ee80b3005c017833b00da401402c8b3e80db27f4501801d2716278202ec017005e019419c832d0676280c59f8b1900b345045a04017805e005c1bc80590142005c02c833b065a0814017807700ba01b4043807517ee2e8404480ff157902261c88089237101d6043805d002e016403b806d067600bc052809f15e231340dc838f00e9027e00b805900ee017403680a5010e081401782a701c60cec564838f0bb223a42ed809e814b0e4c8fe8089a04e1eac00d900321b65362043c05d06760cb4102808717420a9c2df85d901b1021e02c807700ba01b40178e8f28322ec41c78aab037201d696c88e919e9017603b801700b2017419d832d040a00bc03a8a4714d628dc1c7808913e655842bd88e900e617040434089814a28da03ac02f002e0cb402c8077018e286c196833b0da601741028159014a02240dc95611aa211842bd88e900ea170c0398cb508ee2962063c02f143901de00b805900ba0cec1968205005e031c0368077195a309462a80dd15f203fe0dc95610af623a40f740dd82b23ab48e64077802e016402e8077065a2e9a03bc02f002e0de4196805900ba031c06e806d00ee038e0dc88e919f101de03691350f1e3b848e6877511122bd42df807681bb01b46288bfb0b7e44d43ba888900ef47fc34d8076818f017419d832d040a29cc51d8a6f02b249a42df80a513ee06e4ab08d5108c215ec4748073196a11dc52f40a5a70249b47c2814129b2006a050c2bf0c3a0544710871b1c69027e68f83cb1a1d021e96c8d1e80bb0cec196820513164a3c09683cb027d016619d832d002e0de40178059057e1874710869b060e1b2c93b926f0036003c049864f0d1216cc02e8087134e3afc43f809f21d2306a04fc6d30df5021e8748c1e80bb549406d405986760cb400b8379005e031c04f8087014201640818b9e80b30cec196802f003a143c02e86d300b102860508a6514c601d451940a1803a43cc044408782161b4c04380ff00da007428780a101b9021e08580a5010e290a04fc01706f2031c19d832d01c601b4080801d0a1e028404f4101994e307ca0b8ca281c729a40718a72818f0cec102898b0e2e565c97683cb0272003c0638100821731545fb8c4d148e311c23a801d0a1e53b45644059a06a01645d040e394de49a497a40dd80b22b1a052ca43149628b492589e880b316fc87d8e94802f029400b83d5000a378200bc33b065a016400b80a5005e03745da8bed01c6308c0ac810b195648540dc8af71d5a47f2085c06d071e0a9c08583cd11d2342a085c8e919e1038e5f6820527f6040c55f81b92a4d037653a8a3914e229242e19204813b0e3c87a8159240a042c721408993ce27cc03a89f080b30cb400b80a5005e0164044817b0a2a001403689150282052400d94671a0249cc18380e2811322d400283d703722e5c0368bb71d1e2a8202cca1d116a00141eb81b900b228dc51d886d13cd016600280891c86037402c801a81130e3c5154017865a02940178017176a4a445578089145205548fc94010f55005e0529291000a00bc04e8017036204840868cb6824307440ea861f051d02760908127079a02740bd8515252214ac10289e50276006c24884d5284201b448a814128ce04fe183904c813b001404e8e4301ba409c00d40dd800a334c295820509aa5084711820d11d2344a04ec38d1742037404e4127a522001496383d700360dfc81381270277584c92c806d0395049e4f889e713e616fc9444121943a) (ReplayFast.packedGroup 6 0x120c5e784671af501260728698804f03944758483000a3404024802701f653d407280df00de0bb456e80ab02aa0862013c0e5004e012690a80170379009e2418d0111d601fc07d4025802a009c07188eb144e009c47580d9004e038c76b88eb090600140128c5f00de119c0558d4f0402345a012c0e31dae23ac241800500964a4406f94f50a26052400f80251ae5009e2418d011dae23ac02380fb0292042c01380492522043c03fc6a500fd043e5e78199155d01260858027015623ac2418d0101f6011c0248bc2804f23ac3cb84831a0203ec07184c30a32011c00b84512336009a085c8eb0f2e120c68080fb01c6130c28c80470216114452a919b0d4a4e4c51e410b8292144c76b8f912522042c4fa93ef003d042e352939320be27a2083c1bd2429038e0238519223240c42418d01002a23ac07d810302fe1a9480a905f272620b40718775237d040e47580150a3244645e040e9839e04c2071cab521762b0a06cc0171781033e32c8e8a81972154108409b8a5e0c7c1928fbd08fa0442043c01501b101fe0a489a71d76260203ac00103963942032c0511cfd01863658efc80ab014466d4045867200d201cc06100c9008e09f80748017002c0b481cd00463bf2010c0510e8d002e243800b058e065c01080391c0e26ec104403980160b1c0cb848725ca1a04028845f1ce1008600582c7032e0b2424381d1099e13440b0815d02c6038c0fd858b0c1a084c3408677021e16c403f80210681002e005848703a201140da80e9026604d402a8038808b58840434039890e002c01c81d1008a06ac0cb82130411015602a810a808b121c09980b1008900e601f8039026101160748d4280770144b0c400b819600ec0af81eb001601140288113086638da022c0cb0076057c0f5800b0866056c005803b085a10cc0af858b090e07e402881370d02079201dc00b0a3a00ec0838efd25c900ee005851d1dfa121c01d80510872042434681a1063900ee06580cf03a207340228102801706440e0800b042608540b48203016e140420e8051013a547404d81770352052c01d81ee842b06440e0800b0426121c0cb81810872161408486908427162c0c0815e8383032c067848703a2134c0858045087201440e0868102260796734852d1bb5070624381d1019e042c06584d3008a073421c8051019607ac71b41918196033c0e881e50205056e02882c71c6d051e0288e36821f140427a803f008a10da081c4d3060a0bcc89b40a7838204ca045c0670206143c007832d1742005c109817502b6285c4eb89d91d6643340458841108621148248f7b1066400c8bc81910282051c0539563195a0e34087421380ce040c00e8aaa841f095c129420d84ae2e3a103c2571e4d02ce12b80b281ff095c07f405f84ae017a034c25700d101d65ab807480c7018c03a42038bbe01d2011c02300e9005e00b807482e3095c0b8420184ae0c6a0ffc2571b8507f612b90b2806f095c01b41f984ae4daa0fbd29b00e907d612b82e083e3095c8c2412984ae04a20f7c3b300e90446088807483db095c24441eb84ae1f82003c257000d00ee01d807483d3095c71641e384ae38a20ecc2570fe9061e12b81868033095c00c41d784ae3f8a0e9c25726ed073e12b94fe839b3bbc03a41cb84ae379a0e4d1db00e9071e12b8d10838b095c66041c384ae54120dfc257243d06ce12b885e8363095c77641af84ae481a0d6c25726f1069612b92b28343095c8b4419f84ae3ba20cec25723e1066e12b8f60832f095c778419584ae3b1a0c7c28100e9062e0f180748303095c0f6417d84ae0b2a0bcc257059905ce12b82ce82d7095c1264169858201d20b2c2bb00e9057e30f807482b30a5c03a4151851a01d20a2c2570c4d050e15c8074827f189403a413b9d7e074a05bc0b700e9040e5ed89e3144a005c03a80ab13c600146ab831b2c45031603994de806b005c2738017060e014400487410fc200d41798307018900d600b83051de20c1c6f7805100ea040c004803f0e82507c00d803507aa2fe201acdc71b2e00d412d8d93093638ba081c01709cd02a66cb803504d23674733849b1cf501964f1833b17b90186032832d13c6040c369806102762aec19c80a9150104ee09d810313c6204a09dc9e317bd04169fd817502aa1b4c2938393053a45fc90e87eb24da1394389871110fa050c40c86f90dfa15bc0824021804218d209cc02125bd04a6010859a824f00844ad412180421b9a088c0210c25043601083fc821700844b940cd80421b82064c021019902e60109010810b0084762407f804215aa032c01d0206021405c806500a2278c88088452006069489a406580421434385832d002e01d41db88d711b22354032800f0686124428e903300fe48d47c486290bf218040648ba10592121c34584a514f217242e68ec505f60e5455b4085865a040c287810b094a0212085d101108a400c50b815521da0ce458e410393c62f8419680b9220200744228ac1106643c42e183391511040668b865b1a3103fe2ac94ac81fb10f4091843481f3046c09440ef9c2616dc72440e3804207d206ec0171c1601d206ccb3518b6119463740c78dee031c12d8d5f19d23562063ce411b2a126c71d40bf9aba386c12f8e3c816700846e186270ace179c4ad40a58c3a01d2050c28f1c0201d204fc4f5254d)))) (q (q (ReplayFast.packedGroup 6 0x39d20c7c051199505fe0288e1682ef014470740a180a202820b5c05119ad059e028836082cb0144735416380a2391a0b0c0511a9d057e0288ce482bb014469a415b80a238420acc0511a11055e0288d7482a701446b5415180a20d920a7c05106b9052e0288d06827f014473b40d980a23892041c0511af1018e133805a80bf0144b0c8016806701440418017006658640e980628067020c02f80d900a2005c0778033023608c403c40d980a2017c00b8299035a079c162807480bf0144041805f002d020e27780170366014400b80d91c6d00c60288de100020f54041400180a200c46c38051027e04f401880012506047c974413f80a204f401882d11b0d04f602880310c3654fa09cc41b29ad020e06a8030800301440418000826f0144974403180a204fc09b8e3900a21cac6cf805b1c2e15dc303803103c104de028813f06121d0209ac0510001030e02880c2826701440618016825f0144019407d80a2018c03e9618825b0144728412780a2354a090c00313b5047602892ea814f0684053411180a237ea087c051087635ba062c0050006022c087833b0189043e02880030dea1764977410b80a233ca083c0510e81040e0cd868a81fb0144a9f40f580a23f7a078c0511a39013e028804e81df01446c140eb80a2018a06fc41d01f901e603c81fc81bb04ac0ab40cb81d6063a059c5190a8d027e2f68144812b06fc04a409b884e3402031c0631ca100be04d8665005d026e73586631c8d025e00b811d1605020e08d92e88103047c0ab406380c601be0288d5680c709a402dc0511cf9015e0e881d5014100f62328082804b1c740e2401986121c1a008c1970871001600892910092009400c8045000a00f402b4005804a00640228011002e00141ea867d1fbd015e4f18025003201140088017000a01a201ec0a30006005c002803d1ca6006c19c85d901de37fc2ed4045807e037a012c519002200140128013013a015c77e80470879009628c8011002e00141e583d500c61514a0d81a50672130c04b875d032e0f6a00cc019090a14640088017000a00941e583d50cfa506c7ef83390102001468e82f3068a01ba012c0190022009400b8485000a07ccb0c40258aa6004400b80050142083c049819f27f1006628c8011002e00144058547097a130c1ea83cd1f221d74282809f0d6a16440d880a08023005c00280030a32011409681f5002206ec1ea83cd01660cb42c4858b2946009440584c31f221d74280843700320bbca5c812e804b005c2158dfa8023000c00b8045025a146400285452836151c25e84c30856026c2c580250ec206940084025802e14bc1e5805b0049011628c8003002e01242c380b3258e151c21581c70a321514261833928364a0c0018017000a40f40f18f2f008902ce00b9597079a03fc10381388137051410387210eb501260018ae30092026c00b833f02e5026e571804900061fca024c4d9009202cc04d8ae3067a020438183312b46032a059c3070091026e00186e309b2005c913809b25fa02ca04dcf930092001418380dc80932b8c19e89d30006136402491d11f163c342a992f30c95012607a89d30006001439187210206136427a85411d9e1c84391850509fa03d44e9812d01e2000c002852f0eb20f3404d81070091026e1e6852f0afe07b4333809b12c61682024c049075a16140b341078a5e069c02485a10b0a049a081d5370d761aac02440f593a6000c11e80f509ea1b5476740f59e5e425a037c06f06c503c60789291002a24da078c4d90676005457192f3117a26748b388de81d708cc0bc40e39c6203ac72340df802e0ce40c04045808a009206cc4f31b0d03560288d868183198432d8e788177125c09e8f1280ff03d469440738b16010c0c040638ec21d7c261885280bf013c0e9953e80b706fc1ac804a80af005c26a85170672017a025c1bf03863d0c0b54049a08a0282023c1bf002d009e0268016804b38dc0a840139a7a0562006c4f5049d000e00a800311d6120c009800d14a6012c06c89f3017601cc19c8a06801b000c0098483002a0034012911d0096287a012c013001a00540018047118e295406c89f5020a0cb451c40138a32446402380151786040c00688eb24ea447407d400d802a000c012851911d6004c0068a73223231ea009c003004a14640238a7522320302006c01500060094241800d14ae012c06c805a801b009428c88eb22320034078817520a649d407d400d8a3240c2001d215004e011c06c81530026120c680800d0092015c14c802711d6036400a80fb015601bc0a4807f00063482009c049004e0364072800502ca020400940579d9a13043cb404980c6120c006800501ca015c1008184801b0034024816500c71e5c01284d500c50126013848301b200340af804901a9004e0098d1c81ab004c0028d1c80934634334401381ca00540ef400d804e01240d19275001a23ac00280e5033a004c0a780ab01f605246954049804e068c00680e51b6900362418d01004e0354241841b0c7e039428c8049001a037c0ec81f10082048424a906b0d2e1a5409740df883614642418005221210dc0f58efd24e219dc2d7404988361464241804881b306e490a402781ca146424180270836036400b87971a02130476693f1009103660728106809306748ef4027808e009c02480e501be) (q (ReplayFast.packedGroup 6 0x172004c02f007e00242c4800707da12c4018402f805e00fc004800b0862162400381ff084603fc1038145084e0fb42f4803d008e340c03b81bf0176013404d8016809b032422e4047800e013409a8047034a10240c84047801a51b40899297008e01ec0248057802a0242026c00700d606640c082330202003201ec0090016109c2c481ff007e10c4003804d1a0600f2026d563026a003403d80478b7a062201fc0090b12001c0058423084e027c0629321092200dc295852f006e035c00b816a8013002c21885891dfa0fc4004842703d600f600381bf006201ac20481ff296202fa017c00b004f01d4003400b800e1a0c34080ac800f017c0038431004e002c09a4029802a011a005c00700be10ac013800d00a2002c2cf80ab00cd002e0288027000e002c26c9450801724fc005402780e2001a005c00700be014c0058185011e0764061400b800e10ac02f400780be009c01f800703e6067402d80cd000e014c08780ed0259001e02d805f0196002c00680a1005e167c05a80b1009a160ca98842f01c2016c01780a10b3e180402b810d0d8a001c067803d02c60a7c014404d81960132067c0b92125002e065800b009903360ac825d0295032e24380ca80bf017c07540c58a3604d202fc14700be03a406280cb00bd0316066805f018a04c40d0868e819b017c0e781310cfe032e2428134815700ac32f806480bf014c02f80aa818f14840128020815702ac0af40c5884e19fc0e940af9b5e042a056c13f01e2102401540a98026074a053c1130119028605086650cae068a050c0cf02c501c603881d281333b9477e4005800a032a01ec005007902460028192810b001449a407d800a24da034c00502f9012e00281bc808f001462d4043800a2a8a00cc0051789002e00c860d0862004c005850509f613fc27b8187028d006600980eb00260064050842903361a3200cc429002601f434640138016010c02080910032004c0cb40198086010400c801b0159010e00c800b00060e0424384fb09fe13dc077804b030602ba00cc00b0862183406284fb09fe141427b8187026d004e163820a801700640058055022a3c4a005c0190016030c00982c70085002e00c8589084e004c034800300860b1c005804729f208e42e48147026202640944047800a0b1c05381468087000c0234019802601a400c822f01d50066034804e8027001403481970032121c213817d0025006600c819700d2045402780551e2500660cb8069026e01a435a80430d02162427e84f909ea17ac0ea81eb0366002404280190d6a1a04039807b0b8604fa00cc0cd1a5a0064ab18d2d23c6427a021c197008501a62178431015201a41d880c7032e03cc08f819501e9031e034843108520b1c06385910b06040c05040f3832a0282063c43100d210bc1d880a908520b1c34885c9025200ea034c06903e610c4063803a81b700145dc40c780d20316117819680d310c4020806908620104056cecb01f902a602a8425085e0454283407b802a01ea04ac183074a0b940b34093802a00a2043c5bd08ca0592040c32f00e501ee0028bc080f3001400a8ba880a700140294023890a146c04a802280eb00141684073800a0842038c67f0099019e0b18159080a069a031c07101e1017e09680f300dd01360d580f1080a00aa023c0050159011600281e4807300145cc4033800a05e2014c0051785006e08f808c802f0014043400f800a00a2000c00503a20754000400d80ce0016039806305e600cc00285010a06011c0a8400580e6018c022807b002e00142c5800d13b6049c03a400d8036121c19c800500e600cc031804505e6005c0cb80f7001a10da002c045002e03ac026800500e6018c022807b0036005c1618197007210f428e800e809b01cc0198063008a0bcc0e2814f037601ec00b805f13b6013421e405f80e600cc031804505e607140dd801b002e121c21b804d8672065a022c063002e017c049804d0aa6011201cc0390035017e00d801700f2020402f807989e6018e277806280e7278c00d40638266009c00b40438186009a00dc08d07aa006c00b8111011a0f5400d8017004e494c02140358a42045401a40438036005c27780d4806b00c402a8036804f04b4031817e80370cec00b833901b6006c03c80c501e1006e06d80170672065cb07801b025e00d401381cd032e027403981c7018d009e06d80170672065cb07812f006a04840b9801b002e065c0f380a900864c340c08553004d079e01a80170b1e50440c08009004d073600b833902e604be00180db802e0ce4097858b01b504be00b84ef007607cc0754027804e027206dc1f9025d0016002839d006501ee01982f30e3a07349e485211ff61a6c00d800f01b50146028807a805f014401741e580a225fa03fc05100fd015e028805681c7014407140c180a203020c2c051030901ae028806a83c7014434f41e180a219ba006c051001901d6028807483bf01440f441d380a20d1a054c0510151072602881c882030144080406980a201a20e6c0512549072e02881f6838b014438f41c380a2205a04ec051013907060288e148027014400941bf80a24b3a0ddc05120b506e60288ccc836b01443a141b180a235320d6c0511ae106ae0288e688353014471741a780a239120d2c0511cdd068e0288e4c8333014468d419180a2) (ReplayFast.packedGroup 5 0x34c02940238232014a010c1070002029200bc01500f9004e00a80428023172c1f3814902f640840c6809301460722004c0010395001e02b808a8003000400385212b221c7400481df007500260088007822a001c929800900090046000852100220272004c00900020352003c0010a42015401b81468003004c00380690046004c0008521027a0834ac886830055004e002823b00650046106959080030004008800300e90046000805308ce11cc238852117b6186c0098eb1005100060038461000202240088017033e008401381c301820032010c4610002022400b80c70a42018421c80df06ad005e0088461000200c400b82310042047c0368061020d0086018852100a21ad40308020802f00c40cb80f900a1004623080010112005c01882331382004200bc521004a5642000c6210002001c2308521005e02e401a811f0212151c09c8016806b00bc2308ea9000e00d423d803c805f00fc0178503004e118467e8061006900be01780552b9900fe29081b4805f001c00684650015009e08d8004804708c4002401b8292144c94280590f52028c09d4009846a26ea003c169011a0494002c00903a6001c002823d00d10016002801b000d002e00a80da800b00240788005004605dc0058027080a06fa013c023000a002c01f80f1009a054c0738053009e001a005c03f01e20134002802302a6039c029800b000e010401785ed000a008c0c781b90012002c028804703ad008e013800b0012001c011804100a1008e02e802f004e17b4005800903ae008c09a405d807e03c4026800500fe039c029825f001206a40038405037e013e0958dd2809b00bc0039321007e002c00280750226374a01fc00b000e00fc0728074807f001c029804d01e200240d8840502c100be0788009000a016c01f802f080a111a017c0050016001c0178074804f002c013404d8256057201fc1b104d605da005c0050016013a002c009000e00fc00286830d020142002c06f000e03c401f804d000a0024003805100ea045c0d6840702ad013607880e7009a001c029800900ba0142026c03f000a001a01fc009007e001c028804d00ea017609580ae809b00fc0548006807f03bc02d804d000e1614119806904da00fc342806f01b201940158493014e020a01fc03f000d0136003821b1dee01a402680dd000e00240d78050809b001c10d8009006606bc3418050808304ac0204047818a00da020d283026900fe119803280130024003801300e9002600380130012001c006803f0082048c08f81350132011c2c1842503b5011e02d81c109c6078433081e2807f0024027803d826a05b477e402f8256))) (q (ReplayFast.packedGroup 4 0x740008005012600ac011860100b61194000811d0242038a00cc021004a004400780150086002c60a802f0a26052400c80bd003d00660078003001a0054008804302aa0064042801b01264f3403d86d3020a1e4c04080388037003c0018149002a00440218175003222348008079007200a41bf85190836006a014c2e502de071406b4025801e012403d80090126004c0ba802120a603ea010c00f001600bc68040138022004a00ec01d001d0046008800f0052007601880b28023004419e8073062e018a008c07b003a004400a91410071007601b800e80230cc4008851500f60054007801d182a0524b0990150d4a01e4411882d1d7e209c0b88fad15a202547dc877510fe225401480190e1245d489e920d0e5e1b4c3148097001a17e49c6904a803b01ec007851709aa0cbc00bc40f00e5004603d8015002e003c049909b03ba006403c87150da600f419780730022305436594d9029a008400685bf1f7e419c43e888706fe3ee47aa84bf227a002c00e802501a1004600a80190da6000428990770d3600840068fbf10fe3dec75f8010807b003c00a81410292536460a401d8062003e007801d008900ee10f807a806f000c006403581ca012a019c0b700a500c62428052805f11fc029402b824a014a014c1b700a5009e0a18052804b) (q (ReplayFast.packedGroup 2 0xd400784731bda11dc00540018002003c00280090126012401d4001801e0014024807b0002146426a8003004e005a001c00f000a012403d8003001a00642328001006600c400a816302c2021c2ec820503160aac016815a800b003c00c8003001a119401884410c9a001c7454001801e000c00680310032) (ReplayFast.packedGroup 0 0xf006e000400991670022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34885 : (runProg 6 (evenMask 217) (s34885,get4 s34885 0) p34885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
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
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34885 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,Z4793,Z986,Z986⟩,⟨(R u36 Z1847 36),Z5668,(R u36 Z1847 36),(R u36 Z1847 36)⟩,⟨Z2749,(R Z7414 u30 30),Z2749,Z2749⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3860,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1134,Z5203,Z1134,Z1134⟩,⟨Z2085,Z5840,Z2085,Z2085⟩,⟨Z2879,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R Z378 u16 16),Z4296,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R Z5329 u23 23) u87 87),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2325 109),Z6788,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u109 Z659 109),Z4530,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z5496,Z1573,Z1573⟩,⟨(R u113 Z2550 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R (R Z4820 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u109 Z1931 109),Z5704,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u102 Z2777 102),Z7507,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨Z1217,(R (R Z5224 u23 23) u87 87),Z1217,Z1217⟩,⟨Z2195,Z5863,Z2195,Z2195⟩,Z2952⟩,⟨⟨Z394,Z4358,Z394,Z394⟩,⟨(R u92 Z1388 92),Z5363,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z751,Z4566,Z751,Z751⟩,⟨Z1605,(R (R Z5528 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u113 Z2603 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1035 92),Z4853,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1996,Z5740,Z1996,Z1996⟩,⟨Z2821,(R (R Z7632 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z309,Z4012,Z309,Z309⟩,⟨Z1243,Z5257,Z1243,Z1243⟩,⟨(R u107 Z2228 107),(R Z6272 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2986⟩,⟨⟨Z459,(R (R Z4400 u23 23) u87 87),Z459,Z459⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5409,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R Z2482 u128 128),Z6959,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4692,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5548 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u36 Z2647 36),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u36 Z2647 36),(R u36 Z2647 36)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,Z4893,Z1102,Z1102⟩,⟨Z2049,Z5772,Z2049,Z2049⟩,⟨Z2852,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R Z351 u87 87),Z4232,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1279 u26 26),Z5298,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2301 45),(R (R Z6669 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z4419 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1515,(R (R Z5430 u23 23) u87 87),Z1515,Z1515⟩,⟨(R u113 Z2514 113),(R (R Z7052 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z908 u26 26),Z4768,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5580 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2688 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z4798,Z992,Z992⟩,⟨(R u36 Z1856 36),Z5687,(R u36 Z1856 36),(R u36 Z1856 36)⟩,⟨(R Z2760 u38 38),Z7429,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3864,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1140,Z5207,Z1140,Z1140⟩,⟨Z2095,Z5849,Z2095,Z2095⟩,⟨(R Z2888 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z382,Z4304,Z382,Z382⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R Z5335 u23 23) u87 87),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨Z2329,(R Z6820 u30 30),Z2329,Z2329⟩,Z3105⟩,⟨⟨(R Z665 u78 78),Z4537,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1579,Z5501,Z1579,Z1579⟩,⟨(R u113 Z2554 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1023 92),(R (R Z4824 u23 23) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u102 Z1982 102),Z5710,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2787,(R Z7569 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z258 14),Z3886,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1221,(R (R Z5230 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,Z2963⟩,⟨⟨Z398,(R (R Z4373 u23 23) u87 87),Z398,Z398⟩,⟨(R u92 Z1395 92),Z5370,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6892 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3153⟩,⟨⟨Z758,Z4572,Z758,Z758⟩,⟨Z1614,(R (R Z5532 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u113 Z2613 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,Z4857,Z1076,Z1076⟩,⟨Z2017,Z5745,Z2017,Z2017⟩,⟨(R Z2835 u87 87),(R Z7655 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z323 u23 23),Z4042,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1247,Z5265,Z1247,Z1247⟩,⟨(R u107 Z2233 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R (R Z4404 u23 23) u87 87),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R Z1490 u30 30),Z5415,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2490 49),Z6978,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4703,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1654,(R (R Z5567 u23 23) u87 87),Z1654,Z1654⟩,⟨Z2661,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2661,Z2661⟩,Z3519⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z3817,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨Z1111,Z4897,Z1111,Z1111⟩,⟨Z2057,Z5776,Z2057,Z2057⟩,⟨(R Z2862 u64 64),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z356,Z4244,Z356,Z356⟩,⟨(R u90 Z1284 90),Z5302,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u45 Z2309 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4474,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u90 Z1546 90),Z5451,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u113 Z2518 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩,⟨⟨(R u90 Z926 90),Z4773,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1756 u38 38),(R (R Z5584 u23 23) u87 87),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2712 113),(R Z7383 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z999,Z4808,Z999,Z999⟩,⟨(R (R u36 Z1862 36) u44 44),Z5693,(R (R u36 Z1862 36) u44 44),(R (R u36 Z1862 36) u44 44)⟩,⟨(R u102 Z2768 102),(R Z7455 u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1144,Z5215,Z1144,Z1144⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5855,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u128 128),(R (R Z7852 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z386,Z4321,Z386,Z386⟩,⟨Z1360,(R (R Z5339 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u45 Z2335 45),(R (R Z6828 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4542,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1588,Z5505,Z1588,Z1588⟩,⟨(R u113 Z2558 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,Z4842,Z1027,Z1027⟩,⟨(R u102 Z1988 102),Z5714,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2795,(R Z7599 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u102 Z277 102),(R (R Z3995 u23 23) u87 87),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1225 u23 23),(R (R Z5234 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u43 Z2217 43),Z5872,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2973⟩,⟨⟨Z402,(R (R Z4379 u23 23) u87 87),Z402,Z402⟩,⟨(R u92 (R u90 Z1443 90) 92),Z5378,(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z775,Z4584,Z775,Z775⟩,⟨Z1621,(R (R Z5538 u23 23) u87 87),Z1621,Z1621⟩,⟨Z2626,(R Z7295 u16 16),Z2626,Z2626⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1091 u87 87),Z4864,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2022,Z5749,Z2022,Z2022⟩,⟨(R Z2839 u87 87),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z333,(R (R Z4198 u23 23) u87 87),Z333,Z333⟩,⟨(R Z1251 u87 87),Z5271,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2240 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2999⟩,⟨⟨Z512,(R (R Z4409 u23 23) u87 87),Z512,Z512⟩,⟨Z1497,(R (R Z5420 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u113 Z2506 113),(R Z7004 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1663 92),(R (R Z5572 u23 23) u87 87),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R Z2675 u100 100),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2675 u100 100),(R Z2675 u100 100)⟩,Z3545⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3828,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1124,Z4901,Z1124,Z1124⟩,⟨(R u36 Z2067 36),Z5782,(R u36 Z2067 36),(R u36 Z2067 36)⟩,⟨(R Z2866 u64 64),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z363,(R (R Z4260 u23 23) u87 87),Z363,Z363⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5307,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u109 Z2314 109),(R Z6767 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4496,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1552 90),Z5459,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u49 Z2526 49),(R Z7138 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩,⟨⟨(R Z957 u23 23),Z4780,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1781 u100 100),Z5657,(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2719 113),(R Z7389 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1008,Z4812,Z1008,Z1008⟩,⟨(R Z1913 u38 38),Z5697,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2773,(R (R Z7478 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1201,Z5219,Z1201,Z1201⟩,⟨Z2155,Z5859,Z2155,Z2155⟩,Z2942⟩,⟨⟨Z390,Z4348,Z390,Z390⟩,⟨(R Z1383 u28 28),Z5358,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6851 u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z746 u16 16),Z4551,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1599,(R (R Z5522 u23 23) u87 87),Z1599,Z1599⟩,⟨(R u49 Z2588 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,Z4847,Z1031,Z1031⟩,⟨(R u102 Z1992 102),Z5734,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R Z2810 u23 23),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u102 Z292 102),Z4008,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1239,Z5252,Z1239,Z1239⟩,⟨(R u43 Z2224 43),(R (R Z6100 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u1 Z414 1),(R (R Z4384 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1450 90) 92),Z5404,(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z6933,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5544 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨Z2639,(R Z7305 u16 16),Z2639,Z2639⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,Z4885,Z1096,Z1096⟩,⟨Z2043,Z5768,Z2043,Z2043⟩,⟨Z2844,(R (R Z7684 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z347 u87 87),Z4207,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1266,Z5276,Z1266,Z1266⟩,⟨(R u107 Z2274 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),(R (R Z4414 u23 23) u87 87),(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨Z1506,(R (R Z5426 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u113 Z2510 113),(R (R Z7021 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3252⟩,⟨⟨(R Z904 u26 26),Z4719,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1678,(R (R Z5576 u23 23) u87 87),Z1678,Z1678⟩,⟨(R Z2679 u100 100),(R (R Z7363 u16 16) u30 30),(R Z2679 u100 100),(R Z2679 u100 100)⟩,Z3551⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3845,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1130,Z5196,Z1130,Z1130⟩,⟨(R u102 Z2078 102),Z5786,(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2872,(R Z7791 u30 30),Z2872,Z2872⟩⟩,⟨⟨Z372,Z4292,Z372,Z372⟩,⟨(R u90 Z1338 90),Z5311,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2320 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4512,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1560,Z5491,Z1560,Z1560⟩,⟨(R u49 Z2530 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3373⟩,⟨⟨Z970,(R (R Z4785 u23 23) u87 87),Z970,Z970⟩,⟨(R u107 Z1828 107),Z5661,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2734,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2734,Z2734⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z988 u87 87),Z4794,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u36 Z1849 36),Z5669,(R u36 Z1849 36),(R u36 Z1849 36)⟩,⟨(R Z2755 u38 38),Z7419,(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3861,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1135,Z5204,Z1135,Z1135⟩,⟨(R u102 Z2089 102),Z5841,(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2882,(R (R Z7826 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z379 u16 16),Z4298,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R (R Z5330 u23 23) u87 87),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2326 109),Z6794,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u109 Z660 109),Z4532,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,Z5498,Z1575,Z1575⟩,⟨(R u113 Z2551 113),(R Z7173 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1020 92),(R (R Z4821 u23 23) u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u102 Z1975 102),Z5705,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2779 102),(R Z7531 u30 30),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1218,(R (R Z5225 u23 23) u87 87),Z1218,Z1218⟩,⟨Z2201,Z5865,Z2201,Z2201⟩,Z2957⟩,⟨⟨Z395,Z4359,Z395,Z395⟩,⟨(R u92 Z1391 92),Z5367,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6873 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z752,Z4567,Z752,Z752⟩,⟨Z1608,(R (R Z5529 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u113 Z2604 113),Z7276,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1038,Z4854,Z1038,Z1038⟩,⟨Z2006,Z5742,Z2006,Z2006⟩,⟨Z2827,(R Z7652 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z315,Z4030,Z315,Z315⟩,⟨Z1244,Z5258,Z1244,Z1244⟩,⟨(R u107 Z2229 107),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z4401 u23 23) u87 87),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1466,Z5410,Z1466,Z1466⟩,⟨Z2483,(R Z6962 u30 30),Z2483,Z2483⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z827 u78 78),Z4696,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5549 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u36 Z2648 36),(R Z7320 u16 16),(R u36 Z2648 36),(R u36 Z2648 36)⟩,Z3505⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨Z1105,Z4894,Z1105,Z1105⟩,⟨(R u36 Z2054 36),Z5773,(R u36 Z2054 36),(R u36 Z2054 36)⟩,⟨Z2853,(R Z7776 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R Z352 u87 87),Z4234,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1280,Z5299,Z1280,Z1280⟩,⟨(R u45 Z2306 45),(R (R Z6705 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z4420 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1516,Z5443,Z1516,Z1516⟩,⟨(R u113 Z2515 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3263⟩,⟨⟨(R u90 Z920 90),Z4769,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5581 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2693 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z4799 u23 23) u87 87),Z993,Z993⟩,⟨(R (R u36 Z1858 36) u44 44),Z5688,(R (R u36 Z1858 36) u44 44),(R (R u36 Z1858 36) u44 44)⟩,⟨Z2762,Z7430,Z2762,Z2762⟩⟩,⟨⟨(R u1 Z206 1),Z3866,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1141,(R (R Z5208 u23 23) u87 87),Z1141,Z1141⟩,⟨(R Z2100 u100 100),Z5850,(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨Z2889,(R (R Z7841 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z383,Z4308,Z383,Z383⟩,⟨(R u90 Z1352 90),(R (R Z5336 u23 23) u87 87),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u45 Z2330 45),Z6821,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4538,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1582,Z5502,Z1582,Z1582⟩,⟨(R u113 Z2555 113),(R Z7182 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1024 92),(R (R Z4825 u23 23) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u102 Z1985 102),Z5711,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2789,Z7574,Z2789,Z2789⟩⟩,⟨⟨(R u14 Z261 14),Z3962,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1222 u23 23),(R (R Z5231 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2205,Z5869,Z2205,Z2205⟩,(R Z2968 u26 26)⟩,⟨⟨Z399,(R (R Z4374 u23 23) u87 87),Z399,Z399⟩,⟨Z1412,Z5371,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6908 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3158⟩,⟨⟨Z772,Z4575,Z772,Z772⟩,⟨Z1617,(R (R Z5535 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u113 Z2614 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,Z4858,Z1077,Z1077⟩,⟨Z2018,Z5746,Z2018,Z2018⟩,⟨(R Z2836 u87 87),(R Z7656 u30 30),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z328,Z4044,Z328,Z328⟩,⟨(R Z1248 u87 87),Z5266,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u107 Z2234 107),(R Z6314 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u90 Z495 90),(R (R Z4405 u23 23) u87 87),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1491 u30 30),Z5416,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2491 49),(R (R Z6981 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 Z1656 92),(R (R Z5568 u23 23) u87 87),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2665,(R (R Z7334 u16 16) u30 30),Z2665,Z2665⟩,Z3521⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3818,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1114,Z4898,Z1114,Z1114⟩,⟨Z2058,Z5777,Z2058,Z2058⟩,⟨Z2863,(R Z7782 u30 30),Z2863,Z2863⟩⟩,⟨⟨Z357,Z4246,Z357,Z357⟩,⟨(R u90 Z1286 90),Z5303,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2310 45),(R Z6748 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4476,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1547,Z5452,Z1547,Z1547⟩,⟨(R u113 Z2521 113),(R Z7073 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3323⟩,⟨⟨(R u90 Z927 90),Z4774,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u102 Z1774 102),(R (R Z5585 u23 23) u87 87),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2713 113),(R Z7384 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,Z4809,Z1001,Z1001⟩,⟨(R (R u36 Z1863 36) u44 44),Z5694,(R (R u36 Z1863 36) u44 44),(R (R u36 Z1863 36) u44 44)⟩,⟨(R u102 Z2770 102),(R Z7456 u30 30),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1145,Z5216,Z1145,Z1145⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5856,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z387,Z4326,Z387,Z387⟩,⟨Z1371,Z5352,Z1371,Z1371⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6848 u30 30),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z4544,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1591,Z5506,Z1591,Z1591⟩,⟨Z2574,(R Z7218 u30 30),Z2574,Z2574⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1028,Z4844,Z1028,Z1028⟩,⟨(R u102 Z1989 102),Z5715,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨Z2801,(R Z7600 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z285,(R (R Z3996 u23 23) u87 87),Z285,Z285⟩,⟨(R Z1226 u23 23),Z5247,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u43 Z2218 43),Z5997,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z403,(R (R Z4380 u23 23) u87 87),Z403,Z403⟩,⟨(R u92 Z1444 92),Z5379,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2435,(R Z6920 u16 16),Z2435,Z2435⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z776,Z4588,Z776,Z776⟩,⟨(R Z1622 u87 87),(R (R Z5539 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨Z2628,(R (R Z7298 u16 16) u30 30),Z2628,Z2628⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1093,Z4865,Z1093,Z1093⟩,⟨Z2032,Z5750,Z2032,Z2032⟩,⟨Z2840,(R (R Z7672 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z335,(R (R Z4200 u23 23) u87 87),Z335,Z335⟩,⟨(R Z1252 u87 87),Z5273,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2241 107),(R Z6570 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R (R Z4410 u23 23) u87 87),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1500,(R (R Z5421 u23 23) u87 87),Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R Z7005 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4712,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1665,(R (R Z5573 u23 23) u87 87),Z1665,Z1665⟩,⟨Z2676,(R (R Z7344 u16 16) u30 30),Z2676,Z2676⟩,Z3546⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z3829,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1125,Z4902,Z1125,Z1125⟩,⟨(R u36 Z2068 36),Z5783,(R u36 Z2068 36),(R u36 Z2068 36)⟩,⟨Z2867,(R Z7787 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z365,Z4268,Z365,Z365⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5308,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u109 Z2315 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3047⟩,⟨⟨Z618,Z4500,Z618,Z618⟩,⟨Z1554,Z5460,Z1554,Z1554⟩,⟨(R u49 Z2527 49),(R Z7139 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩,⟨⟨(R Z958 u23 23),Z4781,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u43 (R u36 Z1789 36) 43),Z5658,(R u43 (R u36 Z1789 36) 43),(R u43 (R u36 Z1789 36) 43)⟩,⟨(R u113 Z2720 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1016,(R (R Z4814 u23 23) u87 87),Z1016,Z1016⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5699,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u102 Z2774 102),(R (R Z7482 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1212,Z5220,Z1212,Z1212⟩,⟨Z2175,Z5860,Z2175,Z2175⟩,Z2946⟩,⟨⟨Z391,Z4350,Z391,Z391⟩,⟨(R Z1384 u28 28),Z5360,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2358 109),(R Z6853 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z747 u16 16),Z4552,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1601,(R (R Z5525 u23 23) u87 87),Z1601,Z1601⟩,⟨(R u49 Z2590 49),(R Z7260 u30 30),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1032 92),Z4848,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u102 Z1993 102),Z5736,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2815,(R (R Z7617 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R Z294 u78 78),Z4009,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1240,Z5253,Z1240,Z1240⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z6261 u16 16),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z2983⟩,⟨⟨(R u1 Z423 1),(R (R Z4396 u23 23) u87 87),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1452 90) 92),Z5405,(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6934,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3193⟩,⟨⟨Z823,Z4688,Z823,Z823⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5545 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u36 Z2640 36),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u36 Z2640 36),(R u36 Z2640 36)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,Z4886,Z1098,Z1098⟩,⟨Z2044,Z5769,Z2044,Z2044⟩,⟨Z2846,(R (R Z7686 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z348,Z4208,Z348,Z348⟩,⟨Z1267,Z5292,Z1267,Z1267⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R (R Z6598 u30 30) u64 64) u128 128),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u43 Z3015 43)⟩,⟨⟨(R u43 Z531 43),(R (R Z4416 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1507,(R (R Z5427 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u113 Z2511 113),(R (R Z7026 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z905 u26 26),Z4720,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5577 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2680 u100 100),(R (R Z7365 u16 16) u30 30),(R Z2680 u100 100),(R Z2680 u100 100)⟩,Z3553⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3854,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1131,Z5197,Z1131,Z1131⟩,⟨(R u102 Z2079 102),Z5787,(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2873,(R Z7792 u30 30),Z2873,Z2873⟩⟩,⟨⟨(R Z374 u16 16),Z4293,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1339 90),Z5312,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 Z2321 109),Z6779,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3076 u28 28) u44 44)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4513,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u90 Z1563 90),Z5493,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2531 49),(R (R Z7162 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3378⟩,⟨⟨(R Z983 u87 87),Z4787,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1830 107),Z5662,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2736,Z7399,Z2736,Z2736⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,Z4795,Z989,Z989⟩,⟨(R u36 Z1850 36),Z5670,(R u36 Z1850 36),(R u36 Z1850 36)⟩,⟨(R Z2757 u38 38),(R (R Z7422 u64 64) u128 128),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3862,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1136,Z5205,Z1136,Z1136⟩,⟨(R u102 Z2090 102),Z5847,(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨Z2885,(R (R Z7831 u64 64) u128 128),Z2885,Z2885⟩⟩,⟨⟨Z380,Z4299,Z380,Z380⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z5333 u23 23) u87 87),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2327 109),Z6801,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u109 Z663 109),Z4534,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z5499,Z1576,Z1576⟩,⟨(R u113 Z2552 113),(R Z7175 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1021,(R (R Z4822 u23 23) u87 87),Z1021,Z1021⟩,⟨(R u102 Z1976 102),Z5706,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u102 Z2780 102),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨(R u14 Z249 14),Z3884,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1219,(R (R Z5228 u23 23) u87 87),Z1219,Z1219⟩,⟨Z2202,Z5866,Z2202,Z2202⟩,Z2958⟩,⟨⟨Z396,Z4360,Z396,Z396⟩,⟨(R u92 Z1392 92),Z5368,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z755,Z4568,Z755,Z755⟩,⟨Z1610,(R (R Z5530 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u113 Z2605 113),Z7278,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,Z4855,Z1042,Z1042⟩,⟨Z2009,Z5743,Z2009,Z2009⟩,⟨Z2830,(R Z7653 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z318,Z4036,Z318,Z318⟩,⟨Z1245,Z5263,Z1245,Z1245⟩,⟨(R u107 Z2230 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u14 Z466 14),(R (R Z4402 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1477,Z5411,Z1477,Z1477⟩,⟨(R Z2484 u128 128),Z6967,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z828 u76 76),Z4700,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u92 Z1652 92),(R (R Z5550 u23 23) u87 87),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2650,(R (R Z7323 u16 16) u30 30),Z2650,Z2650⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1107,Z4895,Z1107,Z1107⟩,⟨(R u36 Z2055 36),Z5774,(R u36 Z2055 36),(R u36 Z2055 36)⟩,⟨Z2856,(R Z7777 u30 30),Z2856,Z2856⟩⟩,⟨⟨Z353,Z4236,Z353,Z353⟩,⟨(R u90 Z1281 90),Z5300,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u45 Z2307 45),(R Z6722 u30 30),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z558 107),Z4470,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1517,Z5447,Z1517,Z1517⟩,⟨(R u113 Z2516 113),(R Z7063 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3317⟩,⟨⟨(R u90 Z923 90),(R (R Z4770 u23 23) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5582 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2694 49),(R Z7379 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3652,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,Z4801,Z995,Z995⟩,⟨(R (R u36 Z1859 36) u44 44),Z5689,(R (R u36 Z1859 36) u44 44),(R (R u36 Z1859 36) u44 44)⟩,⟨(R u102 Z2763 102),(R (R Z7433 u64 64) u128 128),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5210,Z1142,Z1142⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5851,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2890 u128 128),(R (R Z7847 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z384,(R (R Z4314 u23 23) u87 87),Z384,Z384⟩,⟨(R u90 Z1353 90),(R (R Z5337 u23 23) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2332 45),Z6823,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4539,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1584,Z5503,Z1584,Z1584⟩,⟨(R u113 Z2556 113),(R Z7183 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z4838,Z1025,Z1025⟩,⟨(R u102 Z1986 102),Z5712,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨Z2792,(R (R Z7577 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z3993 u23 23) u87 87),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1223 u23 23),(R (R Z5232 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2206,Z5870,Z2206,Z2206⟩,(R Z2970 u26 26)⟩,⟨⟨Z400,(R (R Z4375 u23 23) u87 87),Z400,Z400⟩,⟨(R u92 (R u90 Z1440 90) 92),Z5372,(R u92 (R u90 Z1440 90) 92),(R u92 (R u90 Z1440 90) 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3163⟩,⟨⟨Z773,Z4576,Z773,Z773⟩,⟨(R Z1619 u87 87),(R (R Z5536 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2616 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1089 u87 87),Z4861,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2020,Z5747,Z2020,Z2020⟩,⟨(R Z2837 u87 87),(R Z7657 u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z330,Z4048,Z330,Z330⟩,⟨(R Z1249 u87 87),Z5267,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2238 107),(R Z6316 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u90 Z505 90),(R (R Z4407 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1492,Z5417,Z1492,Z1492⟩,⟨(R u49 Z2495 49),(R Z7002 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4705,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u92 Z1657 92),(R (R Z5569 u23 23) u87 87),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2667,(R Z7338 u16 16),Z2667,Z2667⟩,Z3524⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3825,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1122,Z4899,Z1122,Z1122⟩,⟨Z2059,Z5778,Z2059,Z2059⟩,⟨(R Z2864 u64 64),(R Z7783 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z359,Z4248,Z359,Z359⟩,⟨(R u90 Z1287 90),Z5305,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2311 45),Z6761,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4492,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1549,Z5453,Z1549,Z1549⟩,⟨(R u49 Z2523 49),(R Z7098 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3324⟩,⟨⟨Z932,Z4777,Z932,Z932⟩,⟨(R u102 Z1775 102),(R (R Z5586 u23 23) u87 87),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2714 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3660,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4810,Z1002,Z1002⟩,⟨Z1890,Z5695,Z1890,Z1890⟩,⟨Z2771,(R Z7457 u30 30),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1146,Z5217,Z1146,Z1146⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5857,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z388,Z4328,Z388,Z388⟩,⟨Z1374,Z5353,Z1374,Z1374⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6849 u30 30),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4548,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R Z1593 u23 23),Z5507,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u49 Z2576 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1029 92),Z4845,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u102 Z1990 102),Z5716,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨Z2804,(R Z7601 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u102 Z286 102),Z4004,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1227,Z5248,Z1227,Z1227⟩,⟨(R u43 Z2222 43),Z6009,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2978⟩,⟨⟨Z404,(R (R Z4381 u23 23) u87 87),Z404,Z404⟩,⟨(R u92 Z1446 92),Z5381,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6923 u16 16) u30 30),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z811,Z4676,Z811,Z811⟩,⟨(R Z1623 u87 87),(R (R Z5540 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2633,(R Z7300 u16 16),Z2633,Z2633⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1094 u87 87),Z4866,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2035,Z5751,Z2035,Z2035⟩,⟨Z2841,(R (R Z7677 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z341,Z4205,Z341,Z341⟩,⟨Z1253,Z5274,Z1253,Z1253⟩,⟨(R u107 Z2269 107),(R Z6577 u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z4411 u23 23) u87 87),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1501,(R (R Z5424 u23 23) u87 87),Z1501,Z1501⟩,⟨(R u113 Z2508 113),(R Z7007 u30 30),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4716,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 Z1668 92),(R (R Z5574 u23 23) u87 87),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R Z2677 u100 100),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2677 u100 100),(R Z2677 u100 100)⟩,Z3547⟩⟩,⟨⟨⟨Z173,Z3830,Z173,Z173⟩,⟨Z1127,Z4903,Z1127,Z1127⟩,⟨Z2069,Z5784,Z2069,Z2069⟩,⟨Z2869,(R Z7788 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z366,Z4270,Z366,Z366⟩,⟨(R u92 (R u90 Z1336 90) 92),Z5309,(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u109 Z2316 109),(R Z6771 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3052⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4504,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u90 Z1556 90),Z5461,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2528 49),(R Z7140 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3339⟩,⟨⟨(R Z959 u23 23),Z4782,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u43 (R u36 Z1793 36) 43),Z5659,(R u43 (R u36 Z1793 36) 43),(R u43 (R u36 Z1793 36) 43)⟩,⟨(R u113 Z2725 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1017 92),(R (R Z4815 u23 23) u87 87),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5700,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2775,(R (R Z7487 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1215,Z5221,Z1215,Z1215⟩,⟨(R Z2177 u44 44),Z5861,(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z2947⟩,⟨⟨Z392,Z4352,Z392,Z392⟩,⟨(R Z1385 u28 28),Z5361,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z748 u16 16),Z4562,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1602,(R (R Z5526 u23 23) u87 87),Z1602,Z1602⟩,⟨(R u49 Z2591 49),(R Z7261 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1033 92),Z4849,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u102 Z1994 102),Z5737,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨Z2818,(R (R Z7626 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z300,Z4010,Z300,Z300⟩,⟨Z1241,Z5255,Z1241,Z1241⟩,⟨(R u107 Z2226 107),(R Z6269 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2984⟩,⟨⟨(R u65 Z437 65),(R (R Z4397 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1454 90) 92),Z5406,(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨Z2476,(R Z6937 u30 30),Z2476,Z2476⟩,Z3204⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4689,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5546 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u36 Z2645 36),(R Z7308 u16 16),(R u36 Z2645 36),(R u36 Z2645 36)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,Z4887,Z1099,Z1099⟩,⟨Z2046,Z5770,Z2046,Z2046⟩,⟨Z2847,(R (R Z7687 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R Z349 u87 87),Z4210,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1275 u26 26),Z5295,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 Z2299 45),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u107 Z551 107),(R (R Z4417 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1513,(R (R Z5428 u23 23) u87 87),Z1513,Z1513⟩,⟨(R u113 Z2512 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z906,Z4724,Z906,Z906⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5578 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3555⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3858,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1132,Z5198,Z1132,Z1132⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨Z2876,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R Z375 u16 16),Z4294,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1340 90),(R (R Z5313 u23 23) u87 87),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2323 109),Z6781,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R u45 Z634 45),Z4515,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1569 u78 78),Z5494,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2532 49),Z7165,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3382⟩,⟨⟨(R Z984 u87 87),Z4788,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1833 u100 100),Z5666,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨Z2743,Z7406,Z2743,Z2743⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z990,Z4796,Z990,Z990⟩,⟨(R u36 Z1853 36),Z5671,(R u36 Z1853 36),(R u36 Z1853 36)⟩,⟨(R Z2759 u38 38),(R Z7425 u30 30),(R Z2759 u38 38),(R Z2759 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1137,Z5206,Z1137,Z1137⟩,⟨(R u102 Z2091 102),Z5848,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z2887 u128 128),(R (R Z7836 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z381,Z4300,Z381,Z381⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R Z5334 u23 23) u87 87),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2328 109),(R Z6809 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u109 Z664 109),Z4536,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z5500,Z1578,Z1578⟩,⟨(R u113 Z2553 113),(R Z7176 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1022,(R (R Z4823 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u102 Z1981 102),Z5707,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2782,(R (R Z7560 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u14 Z255 14),Z3885,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1220,(R (R Z5229 u23 23) u87 87),Z1220,Z1220⟩,⟨Z2203,Z5867,Z2203,Z2203⟩,Z2960⟩,⟨⟨Z397,Z4368,Z397,Z397⟩,⟨(R u92 Z1394 92),Z5369,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3151 109)⟩,⟨⟨Z756,Z4570,Z756,Z756⟩,⟨Z1611,(R (R Z5531 u23 23) u87 87),Z1611,Z1611⟩,⟨(R u113 Z2612 113),Z7285,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3460⟩⟩,⟨⟨⟨Z87,Z3761,Z87,Z87⟩,⟨(R Z1065 u23 23),Z4856,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2012,Z5744,Z2012,Z2012⟩,⟨Z2834,(R Z7654 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R Z321 u23 23),Z4041,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1246,Z5264,Z1246,Z1246⟩,⟨(R u107 Z2232 107),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2989⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4403 u23 23) u87 87),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R Z1489 u30 30),Z5413,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R Z2485 u128 128),(R Z6973 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3209⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4701,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1653,(R (R Z5566 u23 23) u87 87),Z1653,Z1653⟩,⟨Z2659,(R Z7328 u16 16),Z2659,Z2659⟩,Z3517⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3816,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1108,Z4896,Z1108,Z1108⟩,⟨(R u36 Z2056 36),Z5775,(R u36 Z2056 36),(R u36 Z2056 36)⟩,⟨(R Z2861 u64 64),(R Z7778 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z354,Z4240,Z354,Z354⟩,⟨(R u90 Z1283 90),Z5301,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u45 Z2308 45),(R Z6739 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z559 u76 76),Z4472,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1518,Z5449,Z1518,Z1518⟩,⟨(R u113 Z2517 113),(R Z7065 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3318⟩,⟨⟨(R u90 Z924 90),Z4772,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1731,(R (R Z5583 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2708 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3653,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,Z4802,Z996,Z996⟩,⟨(R (R u36 Z1861 36) u44 44),Z5692,(R (R u36 Z1861 36) u44 44),(R (R u36 Z1861 36) u44 44)⟩,⟨Z2764,(R Z7454 u30 30),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z5211,Z1143,Z1143⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5854,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2891 u128 128),(R (R Z7848 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z385,(R (R Z4316 u23 23) u87 87),Z385,Z385⟩,⟨(R u90 Z1358 90),(R (R Z5338 u23 23) u87 87),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6824,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4540,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1585,Z5504,Z1585,Z1585⟩,⟨(R u113 Z2557 113),(R Z7185 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1026 92),Z4839,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u102 Z1987 102),Z5713,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨Z2793,(R Z7598 u30 30),Z2793,Z2793⟩⟩,⟨⟨Z276,(R (R Z3994 u23 23) u87 87),Z276,Z276⟩,⟨(R Z1224 u23 23),(R (R Z5233 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u43 Z2216 43),Z5871,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2971 u26 26)⟩,⟨⟨Z401,(R (R Z4376 u23 23) u87 87),Z401,Z401⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5377,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z774,Z4580,Z774,Z774⟩,⟨(R Z1620 u87 87),(R (R Z5537 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2617 113),(R Z7294 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1090 u87 87),Z4863,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2021,Z5748,Z2021,Z2021⟩,⟨(R Z2838 u87 87),(R Z7658 u30 30),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z331,Z4190,Z331,Z331⟩,⟨(R Z1250 u87 87),Z5270,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2239 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2993⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4408 u23 23) u87 87),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1494,(R (R Z5419 u23 23) u87 87),Z1494,Z1494⟩,⟨(R u49 Z2505 49),(R Z7003 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4707,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u92 Z1662 92),(R (R Z5570 u23 23) u87 87),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨Z2672,(R Z7339 u16 16),Z2672,Z2672⟩,Z3525⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z3827,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1123,Z4900,Z1123,Z1123⟩,⟨(R u36 Z2066 36),Z5779,(R u36 Z2066 36),(R u36 Z2066 36)⟩,⟨(R Z2865 u64 64),(R Z7784 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z360,Z4252,Z360,Z360⟩,⟨Z1306,Z5306,Z1306,Z1306⟩,⟨(R u45 Z2312 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4494,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u90 Z1550 90),Z5458,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u49 Z2524 49),(R Z7109 u30 30),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨Z936,Z4779,Z936,Z936⟩,⟨(R u102 Z1776 102),Z5653,(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2718 113),(R Z7388 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1005,Z4811,Z1005,Z1005⟩,⟨(R u45 Z1904 45),Z5696,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u102 Z2772 102),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z231 65),Z3877,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1147,Z5218,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5858,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z389,Z4346,Z389,Z389⟩,⟨Z1377,Z5357,Z1377,Z1377⟩,⟨(R u109 Z2356 109),(R Z6850 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z724,Z4549,Z724,Z724⟩,⟨(R Z1598 u23 23),(R (R Z5521 u23 23) u87 87),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u49 Z2579 49),(R Z7229 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1030 92),Z4846,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u102 Z1991 102),Z5732,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R Z2809 u23 23),(R Z7603 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u102 Z289 102),Z4006,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1238,Z5251,Z1238,Z1238⟩,⟨(R u43 Z2223 43),(R (R Z6025 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2979 90)⟩,⟨⟨Z405,(R (R Z4382 u23 23) u87 87),Z405,Z405⟩,⟨(R u92 Z1448 92),Z5403,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,(R Z3183 u30 30)⟩,⟨⟨Z812,Z4680,Z812,Z812⟩,⟨Z1625,(R (R Z5541 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u36 Z2634 36),(R Z7303 u16 16),(R u36 Z2634 36),(R u36 Z2634 36)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,Z4867,Z1095,Z1095⟩,⟨Z2041,Z5752,Z2041,Z2041⟩,⟨Z2843,(R (R Z7681 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z344,Z4206,Z344,Z344⟩,⟨Z1254,Z5275,Z1254,Z1254⟩,⟨(R u107 Z2271 107),(R Z6580 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R (R Z4412 u23 23) u87 87),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1503,(R (R Z5425 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u113 Z2509 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3248⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4717,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1675 u128 128),(R (R Z5575 u23 23) u87 87),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R Z2678 u100 100),(R (R Z7362 u16 16) u30 30),(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3550⟩⟩,⟨⟨⟨Z179,Z3842,Z179,Z179⟩,⟨Z1128,(R (R Z5194 u23 23) u87 87),Z1128,Z1128⟩,⟨(R u102 Z2077 102),Z5785,(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2870,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z369,Z4272,Z369,Z369⟩,⟨(R u92 (R u90 Z1337 90) 92),Z5310,(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u109 Z2317 109),(R Z6774 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4508,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u90 Z1558 90),Z5463,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2529 49),(R Z7141 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3372⟩,⟨⟨Z960,Z4783,Z960,Z960⟩,⟨(R u107 Z1827 107),Z5660,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R (R Z4816 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5701,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u102 Z2776 102),(R Z7492 u30 30),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1216,(R (R Z5223 u23 23) u87 87),Z1216,Z1216⟩,⟨(R Z2178 u44 44),Z5862,(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z2949⟩,⟨⟨Z393,Z4357,Z393,Z393⟩,⟨(R u92 Z1387 92),Z5362,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2361 109),Z6858,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z749 u16 16),Z4565,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1604,(R (R Z5527 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u113 Z2602 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,Z4852,Z1034,Z1034⟩,⟨(R u102 Z1995 102),Z5739,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨Z2819,(R (R Z7629 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z302,Z4011,Z302,Z302⟩,⟨Z1242,Z5256,Z1242,Z1242⟩,⟨(R u107 Z2227 107),(R Z6270 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u90 Z2985 90)⟩,⟨⟨Z455,(R (R Z4399 u23 23) u87 87),Z455,Z455⟩,⟨(R u92 Z1457 92),Z5408,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨Z2479,Z6942,Z2479,Z2479⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4691,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5547 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2646,(R (R Z7311 u16 16) u30 30),Z2646,Z2646⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1101,Z4888,Z1101,Z1101⟩,⟨Z2048,Z5771,Z2048,Z2048⟩,⟨Z2850,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R Z350 u87 87),Z4214,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1278 u26 26),Z5296,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 Z2300 45),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z554 107),(R (R Z4418 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1514,(R (R Z5429 u23 23) u87 87),Z1514,Z1514⟩,⟨(R u113 Z2513 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z907 u26 26),Z4732,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5579 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2687 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3557⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3859,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1133,Z5202,Z1133,Z1133⟩,⟨Z2084,Z5839,Z2084,Z2084⟩,⟨Z2878,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z377 u16 16),Z4295,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R Z5328 u23 23) u87 87),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2324 109),(R Z6784 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R u109 Z657 109),Z4516,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,Z5495,Z1572,Z1572⟩,⟨(R u113 Z2549 113),(R (R Z7166 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3388⟩,⟨⟨(R Z985 u87 87),Z4789,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u36 Z1840 36),Z5667,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2745,Z7411,Z2745,Z2745⟩,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34885 ok34885)
