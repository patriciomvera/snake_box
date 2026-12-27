import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s23918 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483584058) (lf 90117) (lf 90117)) (node (lf 11289668611578869858322) (lf 828737104602660872) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510223433) (lf 8560090982201348735014) (lf 6510223433) (lf 6510223433)) (lf 132507057660081)) (node (node (lf 11476787339) (lf 7527091320773662916632) (lf 11476787339) (lf 11476787339)) (node (lf 4362543129) (lf 6272631650169745866760) (lf 4362543129) (lf 4362543129)) (node (lf 14564368537) (lf 8707709980683172020280) (lf 14564368537) (lf 14564368537)) (lf 141303956185273)) (node (node (lf 101715094462601) (lf 927853678659469358) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222010417) (lf 9003056017858387312648) (lf 35738222010417) (lf 35738222010417)) (lf 1925315) (lf 3522833)) (node (node (lf 3825606693) (lf 112163071557696) (lf 3825606693) (lf 3825606693)) (node (lf 128107132035209) (lf 882802294725836848) (lf 128107132035209) (lf 128107132035209)) (lf 16846282987) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 1135017070347386952) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443220147) (lf 127557510103144) (lf 16443220147) (lf 16443220147)) (node (lf 1080987069898653896) (lf 7010555475006696325162) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16846315699)) (node (node (lf 5436219407) (lf 9150503878454858579992) (lf 5436219407) (lf 5436219407)) (node (lf 34638710399019) (lf 9002758780282980319240) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 8707800054874742849596) (lf 2056403) (lf 2056403)) (lf 1135045111048913082)) (node (node (lf 10805764239) (lf 16643981358) (lf 10805764239) (lf 10805764239)) (node (lf 9445602264933595480224) (lf 1153018271159943182) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15906709733) (lf 3457321)) (node (node (lf 102815948431499) (lf 8855392028460266979400) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493458500) (lf 1071957877122252856) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 139104396091565) (lf 3342703))) (node (node (node (lf 13221666949) (lf 1080980471888609364) (lf 13221666949) (lf 13221666949)) (node (lf 1098981675118133396) (lf 140751649833016) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9003002017000365523092) (lf 6936804530807277813808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114405)) (node (node (lf 1243039678253408260) (lf 9298239960631389061144) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1423205656265465914) (lf 6789203534629336137736) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1810645) (lf 8707908152260916215888) (lf 1810645) (lf 1810645)) (lf 9445872510601273245884)) (node (node (lf 15101075617) (lf 9298077847537477845046) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 765702107344224292) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 3440961)) (node (node (lf 12684992677) (lf 9150666036628746534988) (lf 12684992677) (lf 12684992677)) (node (lf 100948774286038799349235726) (lf 1062977066146562152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131957436268774) (lf 3219847))) (node (node (node (lf 4899151881) (lf 16107724912) (lf 4899151881) (lf 4899151881)) (node (lf 105015642841255) (lf 738678308946083848) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023575) (lf 1153029268558086192) (lf 2023575) (lf 2023575)) (lf 13872496543863466164312)) (node (node (lf 10268893319) (lf 1117024660526923888) (lf 10268893319) (lf 10268893319)) (node (lf 1548461) (lf 8707709954294892953608) (lf 1548461) (lf 1548461)) (lf 1153045214430691488) (lf 9482761497348356702400)) (node (node (lf 127005875298439) (lf 9150503897146556252218) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877768) (lf 936839992696242214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835899593) (lf 3539277)) (node (node (lf 401455) (lf 131955623329876) (lf 401455) (lf 401455)) (node (lf 44535523156041) (lf 1153012775078117412) (lf 44535523156041) (lf 44535523156041)) (lf 13577312605488242360368) (lf 1409187)))) (node (node (node (node (lf 1138821) (lf 954870336271843392) (lf 1138821) (lf 1138821)) (node (lf 12550856883) (lf 936823495659749384) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573325) (lf 8707691956389057855526) (lf 123709085573325) (lf 123709085573325)) (lf 141303419117745)) (node (node (lf 1679499) (lf 100065759117336) (lf 1679499) (lf 1679499)) (node (lf 12953526455) (lf 7674584199774221926408) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 8707800052675719594040) (lf 16711885001) (lf 16711885001)) (lf 9445854497302812360888)) (node (node (lf 119309428007049) (lf 954876376337989678) (lf 119309428007049) (lf 119309428007049)) (node (lf 1441187618913452080) (lf 738678309348737038) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 8929278100447367282850) (lf 3326229)) (node (node (lf 7046897701) (lf 9150539929242110165056) (lf 7046897701) (lf 7046897701)) (node (lf 8560226109437932765320) (lf 1071953479075741744) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15772246187) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1008918477656555596) (lf 4630585349) (lf 4630585349)) (node (lf 12685090981) (lf 950356289404665892) (lf 12685090981) (lf 12685090981)) (node (lf 1990867) (lf 1153019372550635562) (lf 1990867) (lf 1990867)) (lf 68727329300565)) (node (node (lf 1225023082331226120) (lf 9298086838244058185752) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 34638576115755) (lf 7674611221371986198536) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321749) (lf 8781713131959281877052) (lf 6510321749) (lf 6510321749)) (lf 68726792364093)) (node (node (lf 10738647182) (lf 9150422830154240180278) (lf 10738647182) (lf 10738647182)) (node (lf 1630403) (lf 1153035863346249742) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3244331)) (node (node (lf 1053936882281627786) (lf 9298239987019668127816) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14027432139) (lf 936852087324147772) (lf 14027432139) (lf 14027432139)) (lf 9298240007368016167116) (lf 3178869))) (node (node (node (lf 9597689991) (lf 14228414548) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 1071972723750453328) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 8560118009296671146032) (lf 581655) (lf 581655)) (lf 16443547861)) (node (node (lf 14295408787) (lf 138548666662936) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 6936804508817045258248) (lf 12953559227) (lf 12953559227)) (node (lf 794719) (lf 1153051260938453072) (lf 794719) (lf 794719)) (lf 141304224686305)) (node (node (lf 352291) (lf 8855392018564662329398) (lf 352291) (lf 352291)) (node (lf 13490512007) (lf 882795697656070180) (lf 13490512007) (lf 13490512007)) (lf 15503777959) (lf 3547567)) (node (node (lf 26941189349391) (lf 136353133035596) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405666967755) (lf 1071986464424575084) (lf 131405666967755) (lf 131405666967755)) (lf 1974385) (lf 3506557))) (node (node (node (lf 83572078723204) (lf 16912769148) (lf 83572078723204) (lf 83572078723204)) (node (lf 135801968418983) (lf 801728703729385480) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385289) (lf 9002947953457562779696) (lf 5973385289) (lf 5973385289)) (lf 13872496542763149099064)) (node (node (lf 1237127) (lf 954863182198259758) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 8560145008904202862600) (lf 1564735) (lf 1564735)) (lf 942187) (lf 3285391)) (node (node (lf 1035927981061849222) (lf 116560715481146) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 1098969579281874982) (lf 110514274869385) (lf 110514274869385)) (lf 1080992019110461640) (lf 3490127)) (node (node (lf 7583703087) (lf 9150666047623862812768) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 8560118002699601379364) (lf 53331750412361) (lf 53331750412361)) (lf 132507192107185) (lf 1597486)))) (node (node (node (node (lf 1138823) (lf 1135014321366990912) (lf 1138823) (lf 1138823)) (node (lf 16308986035) (lf 140751649439752) (lf 16308986035) (lf 16308986035)) (node (lf 132506252353743) (lf 8707709970787567370278) (lf 132506252353743) (lf 132506252353743)) (lf 9445818464107209818288)) (node (node (lf 1171471) (lf 105563317338136) (lf 1171471) (lf 1171471)) (node (lf 136902151184567) (lf 1153011673687425032) (lf 136902151184567) (lf 136902151184567)) (node (lf 761931) (lf 1153052358839484472) (lf 761931) (lf 761931)) (lf 9445854496202495295672)) (node (node (lf 7969822190145161576584) (lf 1135023662652096558) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115691389089) (lf 801728704132038670) (lf 106115691389089) (lf 106115691389089)) (lf 7047258181) (lf 3490073)) (node (node (lf 7046832137) (lf 9150666030031676768320) (lf 7046832137) (lf 7046832137)) (node (lf 1663051) (lf 855781796473192498) (lf 1663051) (lf 1663051)) (lf 13429788193594314408036) (lf 3178861))) (node (node (node (lf 1122437) (lf 1117004870861127756) (lf 1122437) (lf 1122437)) (node (lf 16443187365) (lf 950360688256548912) (lf 16443187365) (lf 16443187365)) (node (lf 64327135043605) (lf 1153024870108856362) (lf 64327135043605) (lf 64327135043605)) (lf 13724936103172250566740)) (node (node (lf 3422724115) (lf 9150539907251877609496) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 6936768480020026228744) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 1153055657642852412) (lf 8389369941) (lf 8389369941)) (lf 141304224768245)) (node (node (lf 1319065) (lf 7822284278442500816950) (lf 1319065) (lf 1319065)) (node (lf 97926681079912863791333380) (lf 140748226986004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443547813) (lf 3359031)) (node (node (lf 130304007577771) (lf 8265069198701746569292) (lf 130304007577771) (lf 130304007577771)) (node (lf 14832771277) (lf 1071961175657136190) (lf 14832771277) (lf 14832771277)) (lf 9298240007367613317292) (lf 3375481))) (node (node (node (lf 10134610055) (lf 1135030264486920288) (lf 10134610055) (lf 10134610055)) (node (lf 105015777091763) (lf 720654014831771656) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777863) (lf 7674692308155511570480) (lf 1777863) (lf 1777863)) (lf 16712130803)) (node (node (lf 14295441557) (lf 12483657786) (lf 14295441557) (lf 14295441557)) (node (lf 16980091067) (lf 8560117987306438590472) (lf 16980091067) (lf 16980091067)) (node (lf 12986944728738600517712) (lf 1153051262549065832) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956250817)) (node (node (lf 1400995) (lf 9298167919530025418806) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 1071946882005975076) (lf 1646665) (lf 1646665)) (lf 8121098345) (lf 3293509)) (node (node (lf 61026184060943) (lf 9298167932724164952142) (lf 61026184060943) (lf 61026184060943)) (node (lf 131405666967695) (lf 6494001601647080685604) (lf 131405666967695) (lf 131405666967695)) (lf 62129856913489) (lf 954870333587488792))) (node (node (node (lf 109961364447366) (lf 900803493190025240) (lf 109961364447366) (lf 109961364447366)) (node (lf 9076653868811560468630) (lf 882793497022201864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120967257) (lf 1153049059767681072) (lf 8120967257) (lf 8120967257)) (lf 141303956300009)) (node (node (lf 31337759285257) (lf 954868679756480558) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576148527) (lf 9002893888271801679880) (lf 34638576148527) (lf 34638576148527)) (lf 1990885) (lf 3514795)) (node (node (lf 2617548809) (lf 9298276008120105762874) (lf 2617548809) (lf 2617548809)) (node (lf 119311039013061) (lf 828755800662409258) (lf 119311039013061) (lf 119311039013061)) (lf 1925227) (lf 3473749)) (node (node (lf 7583834161) (lf 136355548954736) (lf 7583834161) (lf 7583834161)) (node (lf 7583965263) (lf 1153024869706203172) (lf 7583965263) (lf 7583965263)) (lf 141303419363537) (lf 1008913531129298998)))) (node (node (node (node (lf 1204363) (lf 927851487487967304) (lf 1204363) (lf 1204363)) (node (lf 12416606373) (lf 116009618112550) (lf 12416606373) (lf 12416606373)) (node (lf 132506252353737) (lf 9002866883166711824422) (lf 132506252353737) (lf 132506252353737)) (lf 16577896691)) (node (node (lf 13892706439) (lf 9150485864056349065240) (lf 13892706439) (lf 13892706439)) (node (lf 16711622809) (lf 6936723444023752441864) (lf 16711622809) (lf 16711622809)) (node (lf 1810643) (lf 8560172059089269456956) (lf 1810643) (lf 1810643)) (lf 16980599019)) (node (node (lf 1810593) (lf 1135030259721961518) (lf 1810593) (lf 1810593)) (node (lf 141300197695665) (lf 1071944681774759950) (lf 141300197695665) (lf 141300197695665)) (lf 7315693605) (lf 3260709)) (node (node (lf 10994520702000933650442) (lf 8855355999663247949896) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893197963) (lf 855785095008075832) (lf 13893197963) (lf 13893197963)) (lf 132507057873069) (lf 3342701))) (node (node (node (lf 1220741) (lf 13691805772) (lf 1220741) (lf 1220741)) (node (lf 846777896962130068) (lf 1098994319367241776) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 134704470204565) (lf 8560226092389193351210) (lf 134704470204565) (lf 134704470204565)) (lf 16443662549)) (node (node (lf 1220629) (lf 9150593950447406153752) (lf 1220629) (lf 1220629)) (node (lf 1126003273486450858) (lf 8560081958509419560968) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16980386013) (lf 8781587032269226901566) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345131196)) (node (node (lf 15100813465) (lf 9298059833138968330294) (lf 15100813465) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 8707709960891962720276) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3277117)) (node (node (lf 11879686309) (lf 116561923440716) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 1044949473497514064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13503521126143666995246) (lf 3473785))) (node (node (node (lf 13356032135) (lf 1117024662070427760) (lf 13356032135) (lf 13356032135)) (node (lf 105015777091735) (lf 7674485120582419595272) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023635) (lf 8781505959779352690736) (lf 2023635) (lf 2023635)) (lf 16577781943)) (node (node (lf 1237015) (lf 1117005968829251662) (lf 1237015) (lf 1237015)) (node (lf 16980123837) (lf 1153022668803866632) (lf 16980123837) (lf 16980123837)) (lf 141302345441489) (lf 1157563659344281792)) (node (node (lf 11611185285) (lf 136351656640566) (lf 11611185285) (lf 11611185285)) (node (lf 57729259970569) (lf 801732003874881574) (lf 57729259970569) (lf 57729259970569)) (lf 136905372803303) (lf 3424585)) (node (node (lf 61026049810447) (lf 138552290541646) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074416656526) (lf 7010510435711887654948) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 62129722695729) (lf 1135014318682636312))) (node (node (node (lf 5033517067) (lf 1116976278525034520) (lf 5033517067) (lf 5033517067)) (node (lf 66524816023607) (lf 1071944681372106760) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901657) (lf 1153055656837546032) (lf 8120901657) (lf 8120901657)) (lf 141303956283577)) (node (node (lf 84628054252196339615170568) (lf 12885426222) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565935583414) (lf 8781587002582412951560) (lf 105565935583414) (lf 105565935583414)) (lf 1990887) (lf 3408145)) (node (node (lf 7046832167) (lf 7600977398250670227520) (lf 7046832167) (lf 7046832167)) (node (lf 119310502109321) (lf 140748898172970) (lf 119310502109321) (lf 119310502109321)) (lf 16040960235) (lf 3359067)) (node (node (lf 131954281685164) (lf 950349690455752712) (lf 131954281685164) (lf 131954281685164)) (node (lf 62128917192781) (lf 6789194543922755797030) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721) (lf 13087719478))))) (node (node (node (node (node (lf 155659) (lf 13087752250) (lf 155659) (lf 155659)) (node (lf 11289920815357227327522) (lf 950362884595482632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7583965257) (lf 7010591501604692099110) (lf 7583965257) (lf 7583965257)) (lf 141303419314385)) (node (node (lf 13624270987) (lf 7822239225953552613400) (lf 13624270987) (lf 13624270987)) (node (lf 8120705081) (lf 6493992579054663139336) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 1153024871048380472) (lf 15101272265) (lf 15101272265)) (lf 141303956054201)) (node (node (lf 101715094446217) (lf 1008918473160097838) (lf 101715094446217) (lf 101715094446217)) (node (lf 1441187619047702584) (lf 1153049057083326472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925283) (lf 3178773)) (node (node (lf 3288637449) (lf 8265069192104676802624) (lf 3288637449) (lf 3288637449)) (node (lf 128107668906121) (lf 936845490254381104) (lf 128107668906121) (lf 128107668906121)) (lf 16040943819) (lf 3440993))) (node (node (node (lf 1089541) (lf 13423108168) (lf 1089541) (lf 1089541)) (node (lf 12013838485) (lf 129756533358700) (lf 12013838485) (lf 12013838485)) (node (lf 696403) (lf 7674638261661448142890) (lf 696403) (lf 696403)) (lf 9224480056519836713138)) (node (node (lf 5436219401) (lf 9298077831044803428376) (lf 5436219401) (lf 5436219401)) (node (lf 33539064487979) (lf 1153012773199069192) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 1153035866433257532) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 12819112087) (lf 16912449582) (lf 12819112087) (lf 12819112087)) (node (lf 9445602263833815416992) (lf 1153022669206519822) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16443580645) (lf 3522857)) (node (node (lf 129205167038635) (lf 9150539933640156676168) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124497688531386436) (lf 140749837697080) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 132507057627309) (lf 3457393))) (node (node (node (lf 13221798021) (lf 1117009266760155220) (lf 13221798021) (lf 13221798021)) (node (lf 1098981675520786580) (lf 1062965523153518652) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 974937) (lf 7010591507102250238000) (lf 974937) (lf 974937)) (lf 16712114389)) (node (node (lf 10268876947) (lf 131951596797976) (lf 10268876947) (lf 10268876947)) (node (lf 1423205656265465914) (lf 7674647250169005228040) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16980353229) (lf 8781695128555888640080) (lf 16980353229) (lf 16980353229)) (lf 141304224751857)) (node (node (lf 123708011454617) (lf 112162400469046) (lf 123708011454617) (lf 123708011454617)) (node (lf 5302198343) (lf 792723705108496420) (lf 5302198343) (lf 5302198343)) (lf 16577847527) (lf 3473729)) (node (node (lf 15906218149) (lf 9298239989218691383372) (lf 15906218149) (lf 15906218149)) (node (lf 100949364644900102929465358) (lf 1071984265401319528) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 131957436268750) (lf 3391869))) (node (node (node (lf 598025) (lf 1135043458626453624) (lf 598025) (lf 598025)) (node (lf 105015642841239) (lf 747685508200841224) (lf 105015642841239) (lf 105015642841239)) (node (lf 1108004269683425430) (lf 8560226095687728234544) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 13872496543863466164280)) (node (node (lf 12282175639) (lf 16107536496) (lf 12282175639) (lf 12282175639)) (node (lf 16980091053) (lf 1153024867827154952) (lf 16980091053) (lf 16980091053)) (lf 1153045214430625952) (lf 3162371)) (node (node (lf 100066766635142) (lf 9298077849736501100602) (lf 100066766635142) (lf 100066766635142)) (node (lf 99135754527527676485861384) (lf 1044926383753330726) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905372803273) (lf 3359055)) (node (node (lf 7583703087) (lf 9298276022413756923988) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 6789194542823244169252) (lf 53331750412365) (lf 53331750412365)) (lf 13577312604388730732592) (lf 1597612)))) (node (node (node (node (lf 1204357) (lf 1008913531800387648) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 1044951121154342920) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 1153022670817132582) (lf 132505178595533) (lf 132505178595533)) (lf 9445818464107210014928)) (node (node (lf 1417349) (lf 9150422813661565763608) (lf 1417349) (lf 1417349)) (node (lf 12416639129) (lf 8560027915313891016712) (lf 12416639129) (lf 12416639129)) (node (lf 14564270233) (lf 9002947957855609290808) (lf 14564270233) (lf 14564270233)) (lf 9445854497302812229816)) (node (node (lf 6789122479188201341064) (lf 1117005965339246638) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691421881) (lf 747685508603494414) (lf 106115691421881) (lf 106115691421881)) (lf 1876069) (lf 3408153)) (node (node (lf 7046733833) (lf 9298113881832055013440) (lf 7046733833) (lf 7046733833)) (node (lf 8560262138234951729288) (lf 1098975076840013872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224444023324234301610) (lf 3539297))) (node (node (node (lf 2483200005) (lf 1008918479804039244) (lf 2483200005) (lf 2483200005)) (node (lf 12685090965) (lf 1044951123033391140) (lf 12685090965) (lf 12685090965)) (node (lf 1728659) (lf 7674674290458467172394) (lf 1728659) (lf 1728659)) (lf 13724936103172250681444)) (node (node (lf 149538950479886) (lf 113259898847256) (lf 149538950479886) (lf 149538950479886)) (node (lf 105015911276715) (lf 8560054936911655288840) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 9003074060844199149628) (lf 6510321741) (lf 6510321741)) (lf 14020088513050675347548)) (node (node (lf 12751995030) (lf 9297996782744185028662) (lf 12751995030) (lf 12751995030)) (node (lf 1663171) (lf 747685509006147604) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3326251)) (node (node (lf 1053944578863022218) (lf 131954818023496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13758980293) (lf 1044938478381236284) (lf 13758980293) (lf 13758980293)) (lf 8855504637150434525356) (lf 3228021))) (node (node (node (lf 10134560903) (lf 14228676692) (lf 10134560903) (lf 10134560903)) (node (lf 93696104730989123407855638) (lf 140751447679056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 974871) (lf 8707691961886615994416) (lf 974871) (lf 974871)) (lf 9298276040563618513108)) (node (node (lf 10268876933) (lf 1409070) (lf 10268876933) (lf 10268876933)) (node (lf 106115557187757) (lf 7010591485112017682440) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 1153052360450097232) (lf 778319) (lf 778319)) (lf 141304224686273)) (node (node (lf 417827) (lf 9298113876334496874550) (lf 417827) (lf 417827)) (node (lf 15503843527) (lf 936838893184614436) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266164902) (lf 3178821)) (node (node (lf 61026184060971) (lf 138552156323916) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912858300559) (lf 140753327358060) (lf 114912858300559) (lf 114912858300559)) (lf 62129856946281) (lf 3539325))) (node (node (node (lf 900803497552822404) (lf 16913031292) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135802505322663) (lf 828750301493657608) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1153035865627951152) (lf 8120901717) (lf 8120901717)) (lf 141303956300021)) (node (node (lf 1499287) (lf 12214255662) (lf 1499287) (lf 1499287)) (node (lf 35738356244535) (lf 1153025967338799112) (lf 35738356244535) (lf 35738356244535)) (lf 106994141370981130044981282) (lf 3326211)) (node (node (lf 1035927981061849222) (lf 9150593969139103825978) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035271) (lf 140748629737510) (lf 128107132035271) (lf 128107132035271)) (lf 1117020816129425608) (lf 3375445)) (node (node (lf 532529) (lf 131956428636256) (lf 532529) (lf 532529)) (node (lf 5436465225) (lf 1153022670682914852) (lf 5436465225) (lf 5436465225)) (lf 141303419363561) (lf 878307492667850806)))) (node (node (node (node (lf 1204359) (lf 12886237248) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 950360685974847502) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 1153024869840420902) (lf 123709085556937) (lf 123709085556937)) (lf 9445818464106941382832)) (node (node (lf 3154239499) (lf 7822320290746845429784) (lf 3154239499) (lf 3154239499)) (node (lf 136901614297241) (lf 6494001586253917896712) (lf 136901614297241) (lf 136901614297241)) (node (lf 1007709) (lf 1153055657374416952) (lf 1007709) (lf 1007709)) (lf 2056315)) (node (node (lf 7969822190145161560200) (lf 14227767342) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197744825) (lf 846764700405825550) (lf 141300197744825) (lf 141300197744825)) (lf 7047258149) (lf 3522841)) (node (node (lf 7046897673) (lf 131954281152576) (lf 7046897673) (lf 7046897673)) (node (lf 5302231115) (lf 1044932980823097394) (lf 5302231115) (lf 5302231115)) (lf 13429734148749317144652) (lf 3195245))) (node (node (node (lf 10000343173) (lf 1135019267223158860) (lf 10000343173) (lf 10000343173)) (node (lf 16443187349) (lf 950367285326413872) (lf 16443187349) (lf 16443187349)) (node (lf 102762974726248130400632900) (lf 1153025969620500522) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028083)) (node (node (lf 10134659219) (lf 9298113859841822457880) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 7010555456314998652936) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8389369933) (lf 7674728344649111994430) (lf 8389369933) (lf 8389369933)) (lf 141304224768237)) (node (node (lf 1581217) (lf 9150449851752004452406) (lf 1581217) (lf 1581217)) (node (lf 97926681115941660810297348) (lf 7674638249566820237332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15369543845) (lf 3424567)) (node (node (lf 11611234469) (lf 8855365009061525962828) (lf 11611234469) (lf 11611234469)) (node (lf 15906513101) (lf 140750240350270) (lf 15906513101) (lf 15906513101)) (lf 1957999) (lf 3408249))) (node (node (node (lf 11208351879) (lf 15033720928) (lf 11208351879) (lf 11208351879)) (node (lf 101717107957927) (lf 6051171642093026263048) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 8707709976285125509168) (lf 2023641) (lf 2023641)) (lf 16712130791)) (node (node (lf 1220741) (lf 12886310976) (lf 1220741) (lf 1220741)) (node (lf 139100906021037) (lf 8707691939896383438856) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401457348696) (lf 1153052362060709992) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141303956119745)) (node (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 140748495519780) (lf 40136939708425) (lf 40136939708425)) (lf 7584161865) (lf 3342661)) (node (node (lf 25841409253391) (lf 123159127523406) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 6567788577942053109796) (lf 131405532717199) (lf 131405532717199)) (lf 62129856913457) (lf 1008913529116033048))) (node (node (node (lf 109961364447364) (lf 918817891967942680) (lf 109961364447364) (lf 109961364447364)) (node (lf 1515577) (lf 936836692550746120) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 8781713125362212110384) (lf 6510288921) (lf 6510288921)) (lf 141303956299961)) (node (node (lf 10330428896601853558792) (lf 1008911876090232878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953575611) (lf 1153029265873731592) (lf 12953575611) (lf 12953575611)) (lf 1876163) (lf 3547567)) (node (node (lf 7046750245) (lf 136351925076026) (lf 7046750245) (lf 7046750245)) (node (lf 128107132035269) (lf 846770199171924010) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939) (lf 3490133)) (node (node (lf 132504104607917) (lf 138554572243056) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 8560226089090658467876) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363505) (lf 1116992774085738550)))) (node (node (node (node (lf 1335435) (lf 954873085252239432) (lf 1335435) (lf 1335435)) (node (lf 12416606357) (lf 116010289201200) (lf 12416606357) (lf 12416606357)) (node (lf 1008921229322191048) (lf 8560226090190170095654) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846332147)) (node (node (lf 113259295359110) (lf 109961363914776) (lf 113259295359110) (lf 113259295359110)) (node (lf 1116998273120780440) (lf 7674593206973476683784) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810635) (lf 8707746011679214305340) (lf 1810635) (lf 1810635)) (lf 16980598971)) (node (node (lf 1548437) (lf 15033172014) (lf 1548437) (lf 1548437)) (node (lf 141300197630113) (lf 140748226936846) (lf 141300197630113) (lf 141300197630113)) (lf 7852564549) (lf 3309861)) (node (node (lf 10994736881380318601250) (lf 112163608428616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8634004080183119200394) (lf 936849888300892216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127639725) (lf 3162479))) (node (node (node (lf 1351813) (lf 13826023502) (lf 1351813) (lf 1351813)) (node (lf 1098981675520901284) (lf 140751649767472) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9003002018649834406084) (lf 1153035865225297962) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028069)) (node (node (lf 1243006692703223812) (lf 9298167903037351002136) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548349) (lf 8707655911099364409352) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 1153035866567475262) (lf 1843421) (lf 1843421)) (lf 9445872513900345000124)) (node (node (lf 15101075617) (lf 109963377180726) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 1153024868632461332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 3350935)) (node (node (lf 130304007577765) (lf 8855446073854818779212) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 1062963872007028816) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 1135039058432458864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135802505339063) (lf 8559928836122088685576) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728663) (lf 1153025970023153712) (lf 1728663) (lf 1728663)) (lf 1117028513516142774)) (node (node (lf 3691192343) (lf 13825835086) (lf 3691192343) (lf 3691192343)) (node (lf 12953559213) (lf 7231970428395444469768) (lf 12953559213) (lf 12953559213)) (lf 141302345375905) (lf 1157563659344150720)) (node (node (lf 15369347237) (lf 138550679928886) (lf 15369347237) (lf 15369347237)) (node (lf 57729796874249) (lf 828753601639153702) (lf 57729796874249) (lf 57729796874249)) (lf 132506789404873) (lf 3457353)) (node (node (lf 61026049777679) (lf 9150593983432754987092) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071971074416623758) (lf 7674593222366639472676) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129722499121) (lf 10939990040))) (node (node (node (lf 1171595) (lf 10200924184) (lf 1171595) (lf 1171595)) (node (lf 3825655833) (lf 1098966279136378888) (lf 3825655833) (lf 3825655833)) (node (lf 15101272277) (lf 1153024870645727282) (lf 15101272277) (lf 15101272277)) (lf 136905641238713)) (node (node (lf 10330573028832560988168) (lf 954873077803057198) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 9002947931467330224136) (lf 1581121) (lf 1581121)) (lf 1892547) (lf 3440913)) (node (node (lf 3825524745) (lf 8265060184905422045248) (lf 3825524745) (lf 3825524745)) (node (lf 128106595131529) (lf 801737501433020464) (lf 128106595131529) (lf 128106595131529)) (lf 16846266603) (lf 3473755)) (node (node (lf 16107700401) (lf 950356287525617672) (lf 16107700401) (lf 16107700401)) (node (lf 6510223437) (lf 7010555472807673069606) (lf 6510223437) (lf 6510223437)) (lf 132507057856689) (lf 864793393975787578))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827140743299136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11289920813158002606098) (lf 936823494854443016) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7584096337) (lf 7674674288259443916838) (lf 7584096337) (lf 7584096337)) (lf 141303419314353)) (node (node (lf 13624500363) (lf 9150404799263056248856) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023577) (lf 6789140484234552836104) (lf 66524816023577) (lf 66524816023577)) (node (lf 16711950553) (lf 1153025970560024632) (lf 16711950553) (lf 16711950553)) (lf 136904835801273)) (node (node (lf 101715631349897) (lf 1080976068271767598) (lf 101715631349897) (lf 101715631349897)) (node (lf 1441187619047702576) (lf 1153051256106614792) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1990851) (lf 3227925)) (node (node (lf 7046832165) (lf 113262583201856) (lf 7046832165) (lf 7046832165)) (node (lf 8560262142083443769540) (lf 1044931881311469616) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040943787) (lf 3473761))) (node (node (node (lf 1409359877) (lf 13423370312) (lf 1409359877) (lf 1409359877)) (node (lf 16443138213) (lf 130856044986478) (lf 16443138213) (lf 16443138213)) (node (lf 1745107) (lf 1153018273038991402) (lf 1745107) (lf 1745107)) (lf 2007157)) (node (node (lf 149536802717704) (lf 112160387203096) (lf 149536802717704) (lf 149536802717704)) (node (lf 33539064422427) (lf 6789167505832317108232) (lf 33539064422427) (lf 33539064422427)) (node (lf 137453719142602) (lf 8707908141265799938108) (lf 137453719142602) (lf 137453719142602)) (lf 68727732019261)) (node (node (lf 12819112079) (lf 7527109351664846848054) (lf 12819112079) (lf 12819112079)) (node (lf 565315) (lf 8707709957593427836942) (lf 565315) (lf 565315)) (lf 15638241477) (lf 3162411)) (node (node (lf 837764100167843978) (lf 116561655005256) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124504285802504266) (lf 855787294031331388) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 139104127590573) (lf 3482023))) (node (node (node (lf 1105927) (lf 1117009268907638868) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 140751649865788) (lf 1499191) (lf 1499191)) (node (lf 729111) (lf 7231952435987167510576) (lf 729111) (lf 729111)) (lf 16980549861)) (node (node (lf 10268876947) (lf 9298275989428408090648) (lf 10268876947) (lf 10268876947)) (node (lf 173731159187514) (lf 8560090965708674318344) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810637) (lf 1153049061915164752) (lf 1810637) (lf 1810637)) (lf 141304224751841)) (node (node (lf 303139) (lf 113261912113206) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 828752502127525924) (lf 13893181639) (lf 13893181639)) (lf 16040911015) (lf 3506497)) (node (node (lf 8707709976289488486564) (lf 131955086458956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 1099005863165591656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 131957436235982) (lf 3416479))) (node (node (node (lf 4899151881) (lf 16644333688) (lf 4899151881) (lf 4899151881)) (node (lf 135802505322675) (lf 765699906710355976) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777753) (lf 8707800048277673082928) (lf 1777753) (lf 1777753)) (lf 13872496543863466033208)) (node (node (lf 1237139) (lf 16644407416) (lf 1237139) (lf 1237139)) (node (lf 2072765) (lf 7231979435594699227144) (lf 2072765) (lf 2072765)) (lf 1153045214162190496) (lf 3187075)) (node (node (lf 126456052375714) (lf 112162668904506) (lf 126456052375714) (lf 126456052375714)) (node (lf 114912455614661) (lf 1062940782262845478) (lf 114912455614661) (lf 114912455614661)) (lf 9150666052579048063176) (lf 3408207)) (node (node (lf 4362477615) (lf 136353669906516) (lf 4362477615) (lf 4362477615)) (node (lf 62127843434573) (lf 8560081973902582349860) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107241) (lf 107215269134382)))) (node (node (node (node (lf 1335429) (lf 1080971125838446656) (lf 1335429) (lf 1335429)) (node (lf 16308953267) (lf 1062965519663857672) (lf 16308953267) (lf 16308953267)) (node (lf 123709085573321) (lf 7010609516003201613862) (lf 123709085573321) (lf 123709085573321)) (lf 9445818464107210014896)) (node (node (lf 1679533) (lf 102264782405656) (lf 1679533) (lf 1679533)) (node (lf 16711622839) (lf 8707601867903835865096) (lf 16711622839) (lf 16711622839)) (node (lf 16711884953) (lf 1153049060304551992) (lf 16711884953) (lf 16711884953)) (lf 9187586568371679461560)) (node (node (lf 7969714099905612644488) (lf 1008922871206674478) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197744829) (lf 765699907113009166) (lf 141300197744829) (lf 141300197744829)) (lf 7315726437) (lf 3424537)) (node (node (lf 3825606665) (lf 116561118134336) (lf 3825606665) (lf 3825606665)) (node (lf 8560262142083443769480) (lf 140749300826160) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1941613) (lf 3162467))) (node (node (node (lf 4630683653) (lf 1080976073842098252) (lf 4630683653) (lf 4630683653)) (node (lf 16443220153) (lf 140751649669156) (lf 16443220153) (lf 16443220153)) (node (lf 1744981) (lf 1153022671085568042) (lf 1744981) (lf 1744981)) (lf 13724918087124272316500)) (node (node (lf 1225023082331226120) (lf 8265096191712208519192) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 138001528610995) (lf 1153014972222357512) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389402717) (lf 1153051259596275772) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675216444)) (node (node (lf 12751995022) (lf 102266795671606) (lf 12751995022) (lf 12751995022)) (node (lf 1613893) (lf 792721505279934484) (lf 1613893) (lf 1613893)) (lf 15906676901) (lf 3162419)) (node (node (lf 97318390292645) (lf 136352864600136) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906480331) (lf 1062952876890751036) (lf 15906480331) (lf 15906480331)) (lf 9298240007368015970476) (lf 3277173))) (node (node (node (lf 11208302727) (lf 1080987068958376032) (lf 11208302727) (lf 11208302727)) (node (lf 93696104703966975552176150) (lf 140751650029648) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038938879508502) (lf 8781478938181588418608) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2023543)) (node (node (lf 1253525) (lf 12215222326) (lf 1253525) (lf 1253525)) (node (lf 12953559227) (lf 7231952413996934955016) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1153055658985029712) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 1351843) (lf 116560447045686) (lf 1351843) (lf 1351843)) (node (lf 13893165191) (lf 1044925284241702948) (lf 13893165191) (lf 13893165191)) (lf 1908841) (lf 3227973)) (node (node (lf 26941189316623) (lf 9150539936938691559502) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405666967751) (lf 140753461575790) (lf 131405666967751) (lf 131405666967751)) (lf 62129856946257) (lf 3383707))) (node (node (node (lf 109960357789828) (lf 1116987275789402136) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651925142) (lf 846764700003172360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973385241) (lf 8707908134668730171440) (lf 5973385241) (lf 5973385241)) (lf 136905775554793)) (node (node (lf 12282159239) (lf 954865381221548078) (lf 12282159239) (lf 12282159239)) (node (lf 35738356244527) (lf 7674728314962298044424) (lf 35738356244527) (lf 35738356244527)) (lf 1892581) (lf 3350935)) (node (node (lf 3288653861) (lf 123157785346106) (lf 3288653861) (lf 3288653861)) (node (lf 114912455614601) (lf 792727003643379754) (lf 114912455614601) (lf 114912455614601)) (lf 1117024664621465800) (lf 3391829)) (node (node (lf 7583834161) (lf 136354475212896) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192783) (lf 8560136017098110894116) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074449) (lf 900827140072210486)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 950356288330924052) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579145) (lf 8560145025396877279270) (lf 132505178579145) (lf 132505178579145)) (lf 9445818463007429755056)) (node (node (lf 5301985295) (lf 8265042148516679974936) (lf 5301985295) (lf 5301985295)) (node (lf 12953526425) (lf 6567788562548890320904) (lf 12953526425) (lf 12953526425)) (node (lf 1007691) (lf 1153025970828460092) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 1319061) (lf 1080987063388209198) (lf 1319061) (lf 1319061)) (node (lf 141300197744817) (lf 936836692953399310) (lf 141300197744817) (lf 141300197744817)) (lf 7852630117) (lf 3178789)) (node (node (lf 10920940896786848202760) (lf 136352327729216) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 13893214411) (lf 140749435043890) (lf 13893214411) (lf 13893214411)) (lf 13429788191944845590604) (lf 3244397))) (node (node (node (lf 11074084997) (lf 1135019269370642508) (lf 11074084997) (lf 11074084997)) (node (lf 16443220133) (lf 950373882396278832) (lf 16443220133) (lf 16443220133)) (node (lf 102762089264516544363790356) (lf 7674728333653995716650) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712114419)) (node (node (lf 12013707411) (lf 116558433779736) (lf 12013707411) (lf 12013707411)) (node (lf 1126004373065261234) (lf 7231916385199915925512) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15101305045) (lf 8560172060188781084734) (lf 15101305045) (lf 15101305045)) (lf 141304224768189)) (node (node (lf 1843361) (lf 105565330604086) (lf 1843361) (lf 1843361)) (node (lf 97926681115943859833552900) (lf 1153018271562596372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7449944167) (lf 3178813)) (node (node (lf 130303739125925) (lf 9298086866831360507980) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480325) (lf 936856485370658884) (lf 15906480325) (lf 15906480325)) (lf 62129856700463) (lf 3424633))) (node (node (node (lf 13355835527) (lf 15033983072) (lf 13355835527) (lf 13355835527)) (node (lf 101717107957911) (lf 6124958618387998687240) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 1153024870511509552) (lf 1777815) (lf 1777815)) (lf 16712130743)) (node (node (lf 1745045) (lf 13423181896) (lf 1745045) (lf 1745045)) (node (lf 16980091067) (lf 8781478916191355863048) (lf 16980091067) (lf 16980091067)) (node (lf 1585320401457348688) (lf 1153052362329145452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303419248833)) (node (node (lf 1351717) (lf 9298239977124063477814) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 765703206855852070) (lf 57729796874309) (lf 57729796874309)) (lf 8121032777) (lf 3375433)) (node (node (lf 61026049810471) (lf 9150666037728258162766) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071971074416656582) (lf 6789149506826970382372) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129856716849) (lf 1116999920173121560))) (node (node (node (lf 2885804043) (lf 927825091356901400) (lf 2885804043) (lf 2885804043)) (node (lf 4362543159) (lf 1044923083607834632) (lf 4362543159) (lf 4362543159)) (node (lf 8120901705) (lf 1153051258790969392) (lf 8120901705) (lf 8120901705)) (lf 136905775456441)) (node (node (lf 10330573011789929414664) (lf 1080969471201902638) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953575607) (lf 8560226073697495678984) (lf 12953575607) (lf 12953575607)) (lf 1876131) (lf 3383707)) (node (node (lf 3825606695) (lf 138550948364346) (lf 3825606695) (lf 3825606695)) (node (lf 114912455598217) (lf 855777398426681386) (lf 114912455598217) (lf 114912455598217)) (lf 7315742763) (lf 3539285)) (node (node (lf 12886352044) (lf 138555109113976) (lf 12886352044) (lf 12886352044)) (node (lf 62127843418185) (lf 8707908128071660404772) (lf 62127843418185) (lf 62127843418185)) (lf 132507191877809) (lf 1116999922186387510)))) (node (node (node (node (lf 1597579) (lf 1008916280780783688) (lf 1597579) (lf 1597579)) (node (lf 16443187379) (lf 116010826072120) (lf 16443187379) (lf 16443187379)) (node (lf 1080978823360118984) (lf 1153049059096592422) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16443662515)) (node (node (lf 3288457225) (lf 8265060162915189489688) (lf 3288457225) (lf 3288457225)) (node (lf 1531963) (lf 8560036922513145774088) (lf 1531963) (lf 1531963)) (node (lf 2056413) (lf 1153029269363392572) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 1810581) (lf 1117024657037197358) (lf 1810581) (lf 1810581)) (node (lf 7121298999747529801888) (lf 6789194530728616263694) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 7852564517) (lf 3326245)) (node (node (lf 10994736874783047434250) (lf 113263120072776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1679437) (lf 1044936279357980728) (lf 1679437) (lf 1679437)) (lf 132507057823917) (lf 3211631))) (node (node (node (lf 1613957) (lf 1008922877850550356) (lf 1613957) (lf 1613957)) (node (lf 1098981675520901268) (lf 950373882530496562) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 8117540287063797563540) (lf 6789203556619568693296) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104933028053)) (node (node (lf 10182981044251920580612) (lf 123155503644696) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 9002803816279254106120) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832804045) (lf 1153035866970128452) (lf 14832804045) (lf 14832804045)) (lf 9445872513899808129212)) (node (node (lf 12953329817) (lf 7600977392753112088630) (lf 12953329817) (lf 12953329817)) (node (lf 8412670170696942895236) (lf 1153035863748902932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 3375425)) (node (node (lf 12685025453) (lf 9298167931624653324364) (lf 12685025453) (lf 12685025453)) (node (lf 61028331806735) (lf 1071971071261786192) (lf 61028331806735) (lf 61028331806735)) (lf 132507192058063) (lf 3539321))) (node (node (node (lf 1122313) (lf 1135039060579942512) (lf 1122313) (lf 1122313)) (node (lf 101717107859607) (lf 6789068426640514777096) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023623) (lf 7674728336952530599984) (lf 2023623) (lf 2023623)) (lf 2039929)) (node (node (lf 10268893331) (lf 14228488276) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472877) (lf 7674692286165279014920) (lf 139101174472877) (lf 139101174472877)) (lf 1153045214430691536) (lf 1157563658807279808)) (node (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 846768000148668454) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 136904835915977) (lf 3391821)) (node (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 8560036937906308562980) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 62129454063665) (lf 13087473688))) (node (node (node (lf 1400971) (lf 7084369463003828371480) (lf 1400971) (lf 1400971)) (node (lf 8120639543) (lf 140748226887688) (lf 8120639543) (lf 8120639543)) (node (lf 14564368585) (lf 1153025970157371442) (lf 14564368585) (lf 14564368585)) (lf 136905641107641)) (node (node (lf 10330573028832560971784) (lf 1117002666804314158) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356260921) (lf 1153035862943596552) (lf 35738356260921) (lf 35738356260921)) (lf 1892515) (lf 3457297)) (node (node (lf 7046897703) (lf 9150503900445091135552) (lf 7046897703) (lf 7046897703)) (node (lf 128107668971721) (lf 828759099197292592) (lf 128107668971721) (lf 128107668971721)) (lf 15906726091) (lf 3318163)) (node (node (lf 131954281685164) (lf 828737103797354504) (lf 131954281685164) (lf 131954281685164)) (node (lf 7583965261) (lf 8560081975002093977638) (lf 7583965261) (lf 7583965261)) (lf 141303419347153) (lf 1008913531397734458))))) (node (node (node (node (node (lf 1106053) (lf 918841539252813888) (lf 1106053) (lf 1106053)) (node (lf 11289920815357025861650) (lf 950373879711924232) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 114912858317001) (lf 8560118003799113007142) (lf 114912858317001) (lf 114912858317001)) (lf 132506789224625)) (node (node (lf 1417355) (lf 9297978751853001097240) (lf 1417355) (lf 1417355)) (node (lf 8120639513) (lf 6936714436824497684488) (lf 8120639513) (lf 8120639513)) (node (lf 15101272217) (lf 1153029269094957112) (lf 15101272217) (lf 15101272217)) (lf 9445854497302812360920)) (node (node (lf 119307817394313) (lf 13690830894) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047669808) (lf 1153055654153191432) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1990819) (lf 3277077)) (node (node (lf 3825508361) (lf 8265096213702441074752) (lf 3825508361) (lf 3825508361)) (node (lf 7969930299079227113608) (lf 1062946279820984368) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846250155) (lf 3490145))) (node (node (node (lf 2483101701) (lf 927853686511222860) (lf 2483101701) (lf 2483101701)) (node (lf 16443138197) (lf 17181597856) (lf 16443138197) (lf 16443138197)) (node (lf 1728707) (lf 8560090984400371990570) (lf 1728707) (lf 1728707)) (lf 68727597867093)) (node (node (lf 149538950201352) (lf 9150512885654113337368) (lf 149538950201352) (lf 149538950201352)) (node (lf 67624059232299) (lf 7231889363602151653384) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 1153049060572987452) (lf 1810525) (lf 1810525)) (lf 68727329366077)) (node (node (lf 12819030159) (lf 7822257256844736544822) (lf 12819030159) (lf 12819030159)) (node (lf 1614019) (lf 1153024868229808142) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3195179)) (node (node (lf 1053944578930204834) (lf 123158724870216) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12249124504285802504260) (lf 882808891795603516) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 139104127393965) (lf 3506545))) (node (node (node (lf 1006706695) (lf 1135023667417153620) (lf 1006706695) (lf 1006706695)) (node (lf 34638441930803) (lf 140751649931332) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 7674674293757002055728) (lf 974919) (lf 974919)) (lf 16980549845)) (node (node (lf 1220755) (lf 136349643374616) (lf 1220755) (lf 1220755)) (node (lf 173731159212093) (lf 1153019370268934152) (lf 173731159212093) (lf 173731159212093)) (node (lf 2072797) (lf 8781713142954398154832) (lf 2072797) (lf 2072797)) (lf 141304224751809)) (node (node (lf 319523) (lf 8265096208204882935862) (lf 319523) (lf 319523)) (node (lf 15503794375) (lf 846766900637040676) (lf 15503794375) (lf 15503794375)) (lf 16577781927) (lf 3522881)) (node (node (lf 26941189349415) (lf 9298276018015710412876) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300615) (lf 140753058922600) (lf 114912858300615) (lf 114912858300615)) (lf 131407344877774) (lf 3441021))) (node (node (node (lf 110511187370119) (lf 16644595832) (lf 110511187370119) (lf 110511187370119)) (node (lf 100617327796375) (lf 792721504474628104) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 8781587024572645507120) (lf 6510288981) (lf 6510288981)) (lf 13872496543862660726840)) (node (node (lf 12282159251) (lf 16912842876) (lf 12282159251) (lf 12282159251)) (node (lf 16980091053) (lf 7674701293364533772296) (lf 16980091053) (lf 16980091053)) (lf 876645) (lf 3252619)) (node (node (lf 126455045701766) (lf 9298113878533520130106) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147973) (lf 1071947981517602854) (lf 128106595147973) (lf 128106595147973)) (lf 1117024664621465828) (lf 3440975)) (node (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465229) (lf 1153018272636338212) (lf 5436465229) (lf 5436465229)) (lf 141303419363565) (lf 1335342)))) (node (node (node (node (lf 1597573) (lf 1116999922857476160) (lf 1597573) (lf 1597573)) (node (lf 12550824083) (lf 1098994316682887176) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 8560136018197622521894) (lf 132505178595529) (lf 132505178595529)) (lf 8892402629997261095088)) (node (node (lf 112161729888388) (lf 9150449835259330035736) (lf 112161729888388) (lf 112161729888388)) (node (lf 106115288719513) (lf 9002749773083725561864) (lf 106115288719513) (lf 106115288719513)) (node (lf 9150593986187708924056) (lf 1153051259327840312) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 9445854497302006923448)) (node (node (lf 7969822190145161576596) (lf 1117009263874179118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691389105) (lf 792721504877281294) (lf 106115691389105) (lf 106115691389105)) (lf 7852597349) (lf 3473689)) (node (node (lf 7046897713) (lf 123158187999296) (lf 7046897713) (lf 7046897713)) (node (lf 8560262142083443753096) (lf 846774597218435122) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727060930637) (lf 3178857))) (node (node (node (lf 4630814725) (lf 1117004868713644108) (lf 4630814725) (lf 4630814725)) (node (lf 12416491669) (lf 140751649685542) (lf 12416491669) (lf 12416491669)) (node (lf 64327672045589) (lf 8707709972986590625834) (lf 64327672045589) (lf 64327672045589)) (lf 13724936101522781798484)) (node (node (lf 149538950479880) (lf 8855392002071987912728) (lf 149538950479880) (lf 149538950479880)) (node (lf 138001528610987) (lf 6789194527430081380360) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820749) (lf 1153052359107919932) (lf 6241820749) (lf 6241820749)) (lf 14020088513050138345532)) (node (node (lf 12751913102) (lf 7527136373262611120182) (lf 12751913102) (lf 12751913102)) (node (lf 46734412161093) (lf 1044923084413141012) (lf 46734412161093) (lf 46734412161093)) (lf 16443547845) (lf 3227955)) (node (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (node (lf 14027432133) (lf 140750106132540) (lf 14027432133) (lf 14027432133)) (lf 9298226494919463764140) (lf 3252619))) (node (node (node (lf 13355786375) (lf 1117015865977405536) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 140753059340392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1153022671488221232) (lf 1777875) (lf 1777875)) (lf 8121147447)) (node (node (lf 14295441557) (lf 864793394579767354) (lf 14295441557) (lf 14295441557)) (node (lf 1548475) (lf 7674674271766769500168) (lf 1548475) (lf 1548475)) (node (lf 12986944728738600517712) (lf 8781713156148537688168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956250849)) (node (node (lf 1368227) (lf 9150593966940080570422) (lf 1368227) (lf 1368227)) (node (lf 15503777927) (lf 1062939682751217700) (lf 15503777927) (lf 15503777927)) (lf 66528037642313) (lf 3260741)) (node (node (lf 61026184060967) (lf 116562057658446) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 140753864228980) (lf 114912858267791) (lf 114912858267791)) (lf 62129856946225) (lf 878307490654584856))) (node (node (node (lf 900803497552822404) (lf 11543969816) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076626847213796245654) (lf 855771899257929736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 8781695110963702595632) (lf 6510288969) (lf 6510288969)) (lf 136905775554745)) (node (node (lf 1253401) (lf 12482723886) (lf 1253401) (lf 1253401)) (node (lf 35738356211759) (lf 8560172030501967134728) (lf 35738356211759) (lf 35738356211759)) (lf 1925349) (lf 3482023)) (node (node (lf 3825524773) (lf 131953878499386) (lf 3825524773) (lf 3825524773)) (node (lf 128106595147913) (lf 801734202898137130) (lf 128106595147913) (lf 128106595147913)) (lf 1117024664621449416) (lf 3424597)) (node (node (lf 925745) (lf 138553498501216) (lf 925745) (lf 925745)) (node (lf 6510223439) (lf 8707709969688055742500) (lf 6510223439) (lf 6510223439)) (lf 132507192074417) (lf 1008906383028650038)))) (node (node (node (node (lf 1597575) (lf 918844288233209928) (lf 1597575) (lf 1597575)) (node (lf 12685090995) (lf 116009483894820) (lf 12685090995) (lf 12685090995)) (node (lf 132506252353741) (lf 8707718977986822127654) (lf 132506252353741) (lf 132506252353741)) (lf 7852679219)) (node (node (lf 13892706443) (lf 8855337958876459368472) (lf 13892706443) (lf 13892706443)) (node (lf 16711688377) (lf 6789149491433807593480) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608356753915930) (lf 7674728343549600366652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980599027)) (node (node (lf 1548449) (lf 1117015860944044078) (lf 1548449) (lf 1548449)) (node (lf 141300197728433) (lf 1044923084010487822) (lf 141300197728433) (lf 141300197728433)) (lf 7315693637) (lf 3227941)) (node (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 846777895753318456) (lf 15772278987) (lf 15772278987)) (lf 13429788193594314358860) (lf 3260781))) (node (node (node (lf 13221568645) (lf 13691543628) (lf 13221568645) (lf 13221568645)) (node (lf 16443023509) (lf 1044951123838697520) (lf 16443023509) (lf 16443023509)) (node (lf 102762974726248130400632852) (lf 8560172049193664806954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549875)) (node (node (lf 945853788350218387) (lf 8855446045267516456984) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1126004373065261226) (lf 7674638242969750470664) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 15101305037) (lf 8560226103384309628990) (lf 15101305037) (lf 15101305037)) (lf 141304224719085)) (node (node (lf 12953329817) (lf 8855337975369133785142) (lf 12953329817) (lf 12953329817)) (node (lf 117111747322053) (lf 1153022669609173012) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 3244349)) (node (node (lf 15906218155) (lf 113263388508236) (lf 15906218155) (lf 15906218155)) (node (lf 15906611405) (lf 140750643003460) (lf 15906611405) (lf 15906611405)) (lf 13503521126143666995278) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1117024659922944112) (lf 11208417415) (lf 11208417415)) (node (lf 105015777091751) (lf 6789041405042750504968) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728711) (lf 7674701315354766327856) (lf 1728711) (lf 1728711)) (lf 16577880247)) (node (node (lf 14295408773) (lf 13691617356) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 9002839845076273135624) (lf 1581245) (lf 1581245)) (node (lf 1585320401457315920) (lf 1153055660864077932) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1157563659344281824)) (node (node (lf 1315106069256880132) (lf 131953610063926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535120437257) (lf 792724804620124198) (lf 44535120437257) (lf 44535120437257)) (lf 108807751488355205487820872) (lf 3408201)) (node (node (lf 34637770743823) (lf 136353267253326) (lf 34637770743823) (lf 34637770743823)) (node (lf 936862535504150670) (lf 6936723459416915230756) (lf 936862535504150670) (lf 936862535504150670)) (lf 62129722695761) (lf 1134996726496591896))) (node (node (node (lf 2885902347) (lf 954846689523777560) (lf 2885902347) (lf 2885902347)) (node (lf 35737953558553) (lf 1062937482117349384) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 1153052358302613552) (lf 5973286937) (lf 5973286937)) (lf 141303956283625)) (node (node (lf 10330573028832560988180) (lf 1135012667535654958) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12819325111) (lf 8707800026287440527368) (lf 12819325111) (lf 12819325111)) (lf 1925351) (lf 3375377)) (node (node (lf 3288653833) (lf 109964048269376) (lf 3288653833) (lf 3288653833)) (node (lf 128107668906181) (lf 1044928582776586282) (lf 128107668906181) (lf 128107668906181)) (lf 7449960491) (lf 3359063)) (node (node (lf 16107577516) (lf 116009215262728) (lf 16107577516) (lf 16107577516)) (node (lf 5436448841) (lf 1153049058962374692) (lf 5436448841) (lf 5436448841)) (lf 141303419347177) (lf 12215148598)))) (node (node (node (node (lf 1597587) (lf 1117002671837872200) (lf 1597587) (lf 1597587)) (node (lf 12685041829) (lf 116012436684880) (lf 12685041829) (lf 12685041829)) (node (lf 1080987069898670284) (lf 6789194546121779052586) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16577880243)) (node (node (lf 5435940873) (lf 8855355973274968883224) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399027) (lf 8707610875103090622472) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 8560226102284798001212) (lf 1728715) (lf 1728715)) (lf 16846250171)) (node (node (lf 120958896832660) (lf 16107044910) (lf 120958896832660) (lf 120958896832660)) (node (lf 9445602264933595545760) (lf 7010555459613533536270) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 6778560549) (lf 3424553)) (node (node (lf 10994736881380117200906) (lf 8265096218100487585864) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162629) (lf 1062950677867495480) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1080980469741125716) (lf 11074183301) (lf 11074183301)) (node (lf 1098979476094877844) (lf 950373882933149752) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 9003002018649834406036) (lf 1153019372953288752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16980582645)) (node (node (lf 1243039678052057092) (lf 9150666008041444212760) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 173727132655674) (lf 1153018270757289992) (lf 173727132655674) (lf 173727132655674)) (node (lf 16980353237) (lf 1153055658179723332) (lf 16980353237) (lf 16980353237)) (lf 9335178535360133824700)) (node (node (lf 15100813465) (lf 9150503894947532996662) (lf 15100813465) (lf 15100813465)) (node (lf 8412670172895966150788) (lf 747687708834709540) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257863) (lf 3408193)) (node (node (lf 15906250925) (lf 123158993305676) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465414) (lf 140751448309840) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1080995317913796814) (lf 3187075))) (node (node (node (lf 204809) (lf 16107462768) (lf 204809) (lf 204809)) (node (lf 135802102669479) (lf 7674512142180183867400) (lf 135802102669479) (lf 135802102669479)) (node (lf 1630359) (lf 8560172052492199690288) (lf 1630359) (lf 1630359)) (lf 66528306077753)) (node (node (lf 1253527) (lf 15033794656) (lf 1253527) (lf 1253527)) (node (lf 16980123837) (lf 8560136001704948105224) (lf 16980123837) (lf 16980123837)) (lf 1013430876934635680) (lf 1157561459784024256)) (node (node (lf 3691372583) (lf 109963645616186) (lf 3691372583) (lf 3691372583)) (node (lf 99135164195684672269221896) (lf 882796797167697958) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388489) (lf 3457357)) (node (node (lf 4362477615) (lf 9150666041026793046100) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 8707610890496253411364) (lf 1712209) (lf 1712209)) (lf 13577312605488510795824) (lf 123158389948512))) (node (node (node (lf 1663115) (lf 7379517368183718068248) (lf 1663115) (lf 1663115)) (node (lf 66524279136281) (lf 6125057697579801018376) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711885013) (lf 7674692312553558081592) (lf 16711885013) (lf 16711885013)) (lf 141303956185305)) (node (node (lf 88520954929289) (lf 13422362670) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356260913) (lf 8707908112678497615880) (lf 35738356260913) (lf 35738356260913)) (lf 1990891) (lf 3490065)) (node (node (lf 7046750217) (lf 9298077853035035983936) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013001) (lf 846773497706807344) (lf 119311039013001) (lf 119311039013001)) (lf 15906726059) (lf 3375457)) (node (node (lf 1466419) (lf 950360685572194312) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1153018272770555942) (lf 62128917192777) (lf 62128917192777)) (lf 141303419347121) (lf 1080966176089964602))))))
set_option maxRecDepth 524288 in
private def p23918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46c52f466d8ae61642285c5c90b51099e23e846282d315040a780231512051450381570a16146428e851f15ee2bec576861d064e14242cc85670ad219b4689826700ae05a2348c05902d11a260208d06867f1a242298690866b354439242498a7617ac2e04203828e092410142358c3a2bea114c7af0e6d05762c384a482b31ebc3ca40bd822e29ca022c327076a0cfa01fc3250a3610c419a4023846a2bec05e8acf02ba011401f8a5f046a2bec0218aed086208a456e8023001202f4567815904322b0c0a580b1017e1c0c372872d040e0a8c3cc8aa8843f1efc396420581f606d63798712808b2bf411a8afb017a2b3c022815d8c2e0572022c0bd159e01140aec219158501161148add0d82297c05e8acf029602c402286e50e5a081c102829d053e0914573831305f1011611a8afb04522b740ae8af70d4e14543608a5f0f221ea4317842d08622bb41938533067e0e74022415d8d82297c05e8acf04522b7411a8afb029a14b40ae81b504322aa43938ac302920a8c30b80b1040e087c39787af0e511b0605e822f159d1ae635c849d0d811b9e193833e8b2f1e5c3748739058d011611a8afb04522b7457b86a70a2a011455b85950b2e15c42e485d919c22bd429d85c0885f14ec2b342478e9e1e7c3d640bd808a2adc1148add060208d457d803b048e06cc0e18aa90e4e2bdc0a486a7017a297c1118ac30546087c6a682c0817b08a456e803b048e070c11a8afb15ee1a9c0ad851503662aa42ba81490e4e282450280bd085a10c42178aed064e0cfc1ce85950f221b94392821f033a0a94153807900ea125c3bc86f50dee029a05ec045156e08a456e803b048e070c11a8afb15ee1a9c0ad851503662aa42ba81490e4e063c0ba8af5153634e42c887910f2a1b9437387250e0a1eac0ce86310002000c14380bc9a73150411a8afb04522b7457b86a70a2a15d40a4814d0b92159c32e86310f521b94392819d1a6b01d46998a58848f011455b814d048d08a60228ab7029a08a4567803b0382091e0ae8527031e2bd211acd47046a06cc1234d3380a6059a694c16302ca004427b81aa9a33059415fc54115e9091e11a8531008a2adc0a6815d046e08c4112800914be2b3c561830102961e6415f87350dca091c3968a9b0492353a3ccc14d053a069211ac531029a34e43938aa90292011455b823515ba1e6410f872504621b94567873506020afa3cccaa905463512393caa9008a2adc68c81c90e4e014c52c47279552011455b814d1a32072c0b3854515f11bb637687988dc715d40cd462d8b92170219ec5a9058715ec2be84a4843f066c2ba81c315ed08063e08726808b06e40a68d391a66297c2988afb037234fc693852707120cf46948acf15ea197c28584ed1a622aa41618aed005a0c940a6816502ce01140298a5900ea080410f8ae704c22b0c0588617000a18b469a86e2840309146998a5f0a622bec0dc8d3f1a4e149c1c4833d1a522b3c57a865f0a160b0c1008ae704c23552698c14d048e057427684ef1a610b0e0dc814d0292052c5548ac3048e057427684ef02ca08240d34247800e00240b384f70351087e15082a91a822b0a100cd3314be06e46938aed04022bec218851b1a522b3c0a6803b02ba149c2968af515ee197c12382c315ba087c6aacac30c2e353c3168d538e5a34d63df87a88587297c218851b159e0bf435386310f561b9c39b82c2848f13b469f814d1a6908066998a5f037234a45678225046a2b0c56e80b1053e091c17e82010e5a35463728735057d15fe2bf81a89a9f02c41004d4d9a6e1cd26a5c14d02b9352629881b9029a34e26a3c23515b935161128ac29a870c9c021853306750cf6216843115da0c9c0218533067934fe69f8a9a9a83087c56e4d3f837234a469e8af502fa2b3a69ec1b91a7705342938d398076057269bc7bf0e4934d612281649a6704545394d3182ce00440d44d2f88fa34b6260843e9a571ebc3a64d29829a349c5768d290012008c01f8a5f043208c41148ac315f62b740a580b10c2e10c405f87030dca1cb4103829d054606945544d299a4e2bb40a6815d045e0864118822909de142c2968a5f15862bec56e8af7016210c40a586170d4e18bc3d486e50e5a081c14e82a3034e2aa2693c14d008614cc0ae4d258f2a348e3d787169a43146401581569a3f16140d44d1d8e4a1efc3c845b1896a11ec26f45ad8b5a13bc2d8487d84fa0a1c43e475b860e1bc63da87b70e811bbe3dc87bb0dde1bc43ad871106c2112407c4d1b8f4a1d6a68cca9b156e071c554456f8c0615b62b784ed0ad9345e0bc816d1515345624286cf09c1344e1bb836708c5344651984629a1f0aac10a84ff035534362c381a89a1734142df4d0985720e3e34f869d0a110e261c784510711341e19384390a5e0cfa682c5830b021292681c397094a16041ee4d018916044267fc78119fb1f143b64cfb8f8a1e0267cc393074133de1cc83dc8ed31bc43b44cf58d361afa679c395077133c65498aaf02fa2ae22e2c5850355170e2e284f70b85044e0d485870b121292085c11308aa042a677c5750b2133b629a85770b7533ae072812e99d3166c2d2850899cf11e413f866499cb132423384a909a5338e25583fb09a9338657c8af70b9e2ada66fc4c9080a11cc26b4cdd895613241fd8cdb88e6133a66cc07f0949) (q (ReplayFast.packedGroup 6 0x361e260842501aa361a6dfc34508c536f61b7846284db0bdc075826c8f5f10c451c4413896e104c26f47ad83de17823a6c59302b305643a64751868633e41af87510eb91e1e29385688eaf1d5c1ae470d89921eb43c387830f121edc3dd870d08f20a1c03285550f5d134e26484d29b7709f432786649b7312dc20483b89b6f02e46a24db58d321a5c28447598f6e1d626d3cd5701e5366625c8d988f5f369c07d472f8f5e1cba6d9c6c10ccd34d632a863f1a6936c632a82930d1d36460318d909b5f09f46d6c64f0ccd34e62408d388eab1d8c3aa4435884610d26d5c4b9090e04e42704da980c62afa6d3c44b0ccd36466c880ad0eb21edc37d4da586860d826d1c7630ded356e23f8d5a9a73191c69c4d1f82a2347a6d0c16d16f9367e02f80fa9b3b064c5484d9b9a361c3a3b9c7890ee51c063a4870099c303cc6aa86fa8ec71f343b142d18d360b4431f86ba8aff1a6c1688ce081fb05442bf40f381fa11140794d998d9235ea6cbc7310e7936566aa87409ab710946ad4d93888a110c127443b884a10ea348c4250d2136462aa847500c60d0c1f583608f471e943d14d5b8c7a356a69cc425097e34e2678cbfd032633c26c6c76f0e7d351e23c8d8c9a5f34bc33240d781ae351a6c7c0eb025d35f621284c11af90a26144831e9b1b03dc16086649ad335a43304d8b8902043a6c4c4230c4e10da6c3c647087d361615e83029acf121c071828b1acd34be67e87b295f310946974a0588460cbc21947318f9a1cc2186c4bb01be121c095812909c20c341898af9023d1dde2608a04889b1f343bb844c9b07297c1834d8185aa0ad2696c4251a5935fe2128d7d819e120421f4d7b8832120c26e47478e921d1a6bcc0cd1ae935de0f283069aeb131c172811e9ae7018407d4d71852a042a6b7c6cd097213826b6c4750a9e199a267c46f07fe133a6b5c429094935a622383609acf03340874d65889203d26b1c06101e93586237840109a1357e2308d5d85e604aa6adc4bf087d1cce3db87329ab303dc6abc7831aab1edc3864d518b1e335a6a7c6530ca214226a6c4bb1a89351e06480208f57131c34d82d50d7518ae31587370f5e1eaa6a2c425087d10ee19b843a9a83109421d4d3f8f121e1a69cc0cf087d34d6146868a80e70b9435d407180e2001c0394d1984ee0c1a31ac6350c821422689c1e7060d341e10482b299f71a5415e86ac99c3082415a4afb891a043a57cc11100f601243d44af785ea1f0a576c13f0976047a396c46d08461cb254dcce50606297e3c387890e89296606e80e100411b4e24286d2941319540758209051a09b2503c0cd023d2816067811e919f0bdc3e1c0eb02551b4e0a086d28f5b11cc26947a98196030c0104799868a0e323bec7250d591dbe3e287c28da712ec36984e08edb0d8c3abc76d0ea31f143ab47398f6e1dba39ac42308ce10dc67f8ce48e5b10dc07b876d0f8a1c2a388c4850e211c9e06f810e8e4b33ec3e147178c6618ec284471189721b1427046c18f0e1e243dd4691897a0cdc21e4549850a11e407d431b8a92151c2314317829e152434842fd8a0613dc026816685831eec15fc7890e2108d610f8714845314842b342218a4216aa10bc0390041046e10b8acf00462a2408d8181156d02f605e8adc83fb001c047411b8236085c5678023151205bc0c48a9b046a2bd20d3c2290e2d055e24484628237046c10b8acf02a6008c544816f0312346454d411b84122b9c08d8add057e069a08dc217159e008c544816f1536062457a854105fa055c08d8af7058217ec290856909120884345831703f90bf60a9861f04d21b0215fca7306362bf20d3c217159e0bf40ab8153119e0a845548023151205bc0d38a9b09ee0afa160c5fb0a4215042b3411b80462a240ab8217159e054c0a2816f153615040de8a59057e2aa42ba807503ae067439487af0e2e348408d42bf834a00440b3423582a609842a0816482d315dc0ec80750339055e3968a9b02ae014c0b441bd8a8234ca0b4c217159e054c0118a8903120afc0b341578e5a2a6c0d78aa914b2055c0eb81d902d22b9a0abc1af155201d40ab416995f215143934157842e2b3c0118a89037a2b743968a9b02ae06bc5548153028a062457a85410e4e2b9c17e82a103321ca439287af0f7e1c5c39a8169058200bc0df8aed15ee0c9c29286a7046a1422396c217159e008c0b78a8880a3014423145718f3e1ce20abc217159e008c544815702de2a6a289c07503a606720abc217159e008c54481bd15ba06fc57b85190ae213dc0d78aa9028a144c0ab80010e4e2b9c17e82a1066a067a393c15304c20592289c1bd15ba15c40118a89028a1c543df87250e4e067c14e85128e4f13dc0a98d348a2715c40118a89028a067c1508ae704c21b920b4c217159e008c544814502ae144c0b78af502d22a6a389c08103511c1669b87148e071df43a843b7828a055a1d6c3ad076e129237ac17315350eae1d584a48de706bc03e81a48dd30c3c0fd466d8b9619b210bc6e90436297c10b8add043a2bec0118a89028a147401581570e2e1ebc3ca8afd0dea17242f985ff0de51bd63748afd063207ea379caf915ee1a9c3364333864a10c419946e9956e008c544816d1536094c0a981851a311b960a984f709fe1b060b58013042900660a98011003205ac27c82148237) (ReplayFast.packedGroup 6 0x101444f4ebf82660b7c1904ebd895612f275dc4ab07f212f275cc099012e008275bc09d16353ad6239840100c2081c6ab8de09b6f1e0c66e4d478ef635546db469188fa10ec34886250172351a759c4ad09793ac623c80f6858311e41604db788f2339c6db80f69a8f193c6a347138e2604b2757c49d056d0c461888b8c9d5b0c6c0b54ceb99d604bc755c45f01d20f5c754c39900413a9e23e86909d4b15f41cd4ea388fa0e320e6c1cd16cd3a8601c803d08793a7e34a86ac9d3b01ec04d4e9b859a0c8274ccb7b16fe0a8c5b64dd78952375a74bc2f110f13a560998e929c1b12a42338e0c9d27131c16f811e9d230f4420f4e0d87f63832747c39307853a362d086bc9bab03a46ea4e8b939e16d44894e69896e39a2744c58f0d5d3a1e2c786950d5d1396241841909c93a161978bb69d070b3408f4e8189621cb273fc64f1cd514fe238853e80830104373453f88d611e44564437895e10da1b5c37d06d6118a29ec53f0a7a118a73ec4a9086d39ee1fa876c858f22c423989da834f069c1634d599ab2337273cc0db01ed39de6ab84d2886b0cbc21a4e758cca39ce36084bc9ce3193c4444e6f8c9e254a686c2b51a1a0aca67cc32f19f139b620884e281fb06dc07e41a383461422735c46b1a5f189c2588d2e9a8f036c6a34e69882e138a733c48309c1399620284d49cc739341c24cf38b3e33ca730c4c30b3e0ee272fc6270cc9397624485630709396e004806a800b1d4c0024e598102008272bc54d03ba178a72ac1e9015913ae275874a9b3f0a1c6cf4e5380fa06a2728c04d1b85393e26382d09c9b00dc3734e4b86561292724c5310c951f363e686c119c9391e03180ac9c8b078455f4e438f161c040564e41895212f271fc6271bdd0b06030854f058138f6143855103de017c0ca4e3b843a0ad271cc2bf01f538de02f80ae9c6b017c6e24e3380be1ed2718c3b71c5f1d4c38e4e2d98c210c459a4e2b8a560cea714c097025133e62578cf90ebe10ca713c0490135389669f84d28223038c0884e23868a0f52710c49507491bae1c986ea9c3f00f419c43bf86860efa70eca17143205cc51047a78952119c1f9832f0f4d375e6eb84369c3715546d74e19898a047a6edc69b1bb533ce2058cf29c2f14cc3734e1597722d840b98b4a9c27037c0884e0f819a383a708c345083d383e14c810a8edb0cbc257876d086934be69784369c1b356425e4e0b807a0cea704c0990251381e03d808e9bd3103c6f44e05883212ec24184de9acb1d641af436386c60d842188d649c070e9424a86aa9c0308cc116811e9bdb11dc3128441065a0d8c6f6835e9bff112407d4dfd8c7e0cfa6fdc44b0cc937e622e868e841b195c10686229bef33640474d8788f6361a3d0c47b0f4137d61048dcd0e270ad4159869f0e2537ce15884a4858337841608dac9be313e4325420b81ce082a6f7cde10582339a6f6c4490cbe03ea6f5c44906bd36de3128db687a734141e9839a9b5b09fc6d64de9868a0f5a6f3c47d1b0d379617286be9bc702240104de181b609fc07d4d6986860f023cfc54f1ad103b6076879e9bbf121436784dc9bbb121436284dc9bb70b5435f4cff99fe10ca6ecc4351baf33f43c084d28ebf1d7c3b847a7886a33f43c084bc8eaf12bc197875708691da63b487a69bab03940104dd38b1e177a6e8c473040d371e22a81288417082c05b4d918a5e0cea6c0c39507a935862428d298976137a1a9c64f08da108c31384b119ce1ec43d9844d19fa0d4c2194d2181ca02da68bc54502d5343e2208d430485338e08d8023047521f6292833a86bb0d7433047cd8c4e339a3e2c0fb1aaa1f121aec44706b91f163c182068f831a6c6c043bf87260efa3dfc6550d191ede1a283848f6b09ec6e347a5809e118a3d0c4b509b91e7e073802089931324671479b87d63642377c4770ddd044e0a881128e6b12a439a430d827a0c323c9c1531a1d1e262648d608cdb054469445138a1a19b20a3c1470a251d26141887c8dc705dc68b44d782921b8a0a2c1451a41081e26484d68297052c103419d829206720ccc1490331067e0a4819e833705240cd4331864a0cc21e0c4cb078110de21184368867108c21944d5899213521e2c4cb07890efe26583be8787132c1e147238e921c8a37fc7890dfd1e363e087928ebf1e943af46fd8f4a1bf2390c7a50e411c7e3db871e8ef71edc3da475d8f8a1d72375c7cd0dd51cee39d87a08ea71cec3a947078f3e1c1a275c7bf09d51de63df879a89d71e3427544978ef6125a375c779092d00163758004899f132426744d188e612f626484d0887711f425e843a9b9f04c406f812a99cf193c6734db1891a36c26b3c13f1acd00fe016803e82d305240b4471382a21c4a699c14f1a6534360a88d0c8b8b05442e246238852188a05bc42b016d05ae0a7816a834b05440d24167829e059a0b2c14f02c9058e0a7816288831094220443d884a10f21cdc32b07350ce6193833886770c9c19d41ab82a206aa0d4c15103512a260118a889587046c561421582a60852209c4830825373617b8d8e95ef04cc57b41bd829e06f2698c1ad1a61372e01087a901ba043221fc47f0982109406a843e9b930fe42c78cc8887f190c21f4dc781b6336e23984c901f6355c66d4dc588e63394102c2050f15370e01880689b83148c32584f90acd))) (q (ReplayFast.packedGroup 6 0x3e0c7054f9d89da196a6c8c61f0cb535360b1816500ae0c6a248c47b1a9a364479543a7810a06aa1d1c3a309220e9a7cdc45308aa09ba43ec37310f936262358d889f33172436b4f97879612927cac4f70b513ade53e8eb717193e4e36a8f9183e60c8a30dc61b0d413e3e02480689f1b22d4197889a89ff13bc27f864a9f1700c47c4c1af1eed3dfe297803d0dcd1cce7bf873284c7099413184629f0f13041188f709f0b06fc2d64f838a5214ac2204f7f89e213fc2d4499f88d611d44cf4f7987c63af27bbc07d011d06860d082b69ee32be47b847338a52192a125c27f0c9e1dec3998ce7049618940ff823c9d2713042524e8d8dfa029224ac781092a1d741d04e0d898211026acc7831aaa017c6f04d0f80c224e24d4c4c71d19230646089931343033409880df02520a546b8872712ab0124018848b00d925261728d0e9183264c6ac89eb1342252446080d512a926864a488c11f05252616b88c1129204cc08f84c112ab22bc75a89a0929304cc57b8949098224de16b811e91832bdc46080b90f4e225c7068936918311c42558af702663a4c4aa89a919fe189c75a88c093532bdc0998e9312aa26a43e6889692ab10b423884ab1eee189c4aa4d5993d63dfc7bc8f83017211c406a88af04fe036c6ac4f8395ee03544a44f799efe3de43128af715f222bc7be89489eff3dfc7c080b91186383613f80db1c193e0657b8956816702cc0954f7f9ef2189c57b81331d2625544608f7d89563dee1fd8e32816704b403d80b29ef311c425584d30f061dec57b895719ce230a708c38b1c220e227b4c4ab07e63da26b8c13d019a35c27bbc94919fe24da7bac04d00d933fe1f9832f19fe12f26f6c0611bd93dce19684409ee3350c2204f6f87f63af27b6c14d04713dae3c18d551b3d3da61ac83a69a1f131c06a86471a1d3d9e1838f658e861bf40554e8f8b6a36343b485de9c430ff42da8d8d0ed2374a6c6c5b51d1d2e666c683048f33120c2068798972f2e5c5d64493892638825cbccad09b6328221ec4bb08f610f25b8cb99172e0a845b84f638652109c2314f559b7212046c88f549ec3037405b4f5f82a6053c13746b5898e1ad408f4c8799262cdc2188c869ebb0e341c38f5b8a4a1b9a7abc049006201b2334cdb9098212047ab46639d1e1da42f044438cc6110c3344f5987ea153c3b6461d848608e430e82149eaf3d542978ea10675281e1678a069eab033c69642179aea031c10b4f5389820b3c7a8c0d5023d3d3e241840d09bd3d363128d45897611ec06a8d449e9712bc21a40b381d202cc0104eff829e3bfa6cfc4791b3d39ee2348e7a9bdf11e46f7476d88d21db23abc4690ead3bb60c48eec858f14fc1634dad88f236b26f0c4791bc13d0616c8f40845314ec1144ec781be3b1a796c2f70afd1bce0a886f2826f037c09b4f2b88f63cb2754c13f1e55050e24381429bbb12e46ee43d987b60f641a68ea8899f04c408f43ff899e0ffc1e9c7850f46178a09bc1371ab9099e21282668107129404183d28e4f04c43934f49848608e430e864a9e8f0c9c7a2c4c1087b035421e4ee787263b9a743c2bd1d0d3d0e3668ec29e831b1c79fc63f0d713b5636883229b73130476a4d41864e0cac6dc44b588f612d46a04cc38d421292660c0d51ae92ff66608c630b9e330a5eec5c107b92f4643085b50fd11b8e5e88bfd0dc62f740c18a9c9db7017c66d4e5d9db60712413c4c70656109c40cc69b0949205e1ef8e5d1cc2205c1f183f31031205e41383e9102d3986193832b1cc13b562408ed49e7b168417186b897fb2f4455c8be502e22ff272ec3270652397279dc47f1e73130421e4f37891a109c194865501c6118a79ac0fd05713cce0dd86b89e63201c19788089e5f20e4412832f10953ac61428eb09ba70ff46e947b7881e1eda796c4b508793cae25d8ef09e5300f4022c52b00893c9e2f985c28b17054c0a882b881fb01f407e42358b1614220a5c23502953b3601d8ecc9e4b13bc6a54f238a820592790c61702953c7e2a0825702c93c762938f1b806a352a78cc38100d93c5e2a0816a8e0b1c141db4f158a823c4e026816a833b15d40ce4f11809a01a238ec71d0dda1642787cd1d02d13c362a281648a27165c2894f0b80a6058a784c5730b2533b61de8cec9dff150477f4f07809a059a782c04d02c53c0e0268f018a82059a77fc167002e142277ec04d1df715140b341d783ae01d40ce4ef983e61b5a77bc5f10b8539062338e409deb17242e14ef38a8a34ca778c48709c13bbe246868e9ddb06140c58aae9dd734942c94ee986ea350a773c34307d20f021e1c5b507da0f0a772c5790b513b8e23f84bf0c7a35022dec5bd06960f52770c13f1c093b7e23783e909793ace2378eb29dbb11bc1034edb80fa06aa101c61704053b6601b852506f60cea76bcbc9171217645e14ed5819e10f2769ced317d22f740bd8a8a9da73b4c0b7818715393b4e5688171180d3b463d18784980314ac29786b897a32f440c28179032229fa5e8cbd1031605cc5494bd197a22a0a562ca7516c605c45a64a95958a062c0b98a94958b30040b88ac49d9f090c05a8214845317941144ecd8a5a352a619c2a318653b2e0578ec98e021e2a763c1370255050e0a18d6e9d8b39cc3334bd182fe2f426d9c4710aa236cc2694ec3896a11ec2704ec187f6) (q (ReplayFast.packedGroup 6 0x3f4e09d84bb20f112de25b8fd2a0fb0bcc099831ea04b40943e4507b8daa39a283cc11f0167034c0594f3f8b421b0c79f46c5857a0bb418142d18d8a12e41685077826a233a83ac4850d8a414a839c05902cd41c62429053897604d42704e25895a11cc712905294b304f4835808b010e2962837c4871a5141b606f906b819a2bee14c8afaa0d30bdc6e74d3585f2373a35ec0eb1d0d13a624286c51a69139e07080671a010fa606d827f01ed0b4e34d82d30d790666237834307d1052e3208521067d000e0cc819b0002000c27384e902960eda11ac4270852127c2508234848f146c123489380be018c44941d78aea075a318c39f06ae0cc205dc0030175091e2188333048e18c2833c25302c90dae303836b0ad90c5e22a825d062d2dce5ba8ba5053e0aa45b94b75853e0a8c5ba419f8aea067a832c3831b790c5e18b816b00ae118a692cd25076d41461bd9050839b41945c481cd1631419683281d183a2076c5ab5065961e073c585506380220024036506180220024034505f8a320edc38a8d370aea051a82ec5cf1e11416e2e68f08a0b3097c78a505782120e0c03850558d0a0df42b6505384ee361273cc2771cf14146292856a9ae711dc6b94fa580c23e92827c6d51cd90e861d083c08ecb012474e43a18eca1d741d04a71873a10b41978e1f14e141363648e6ca09735f41168776a09305c40c18bfea08f41147088420a08b12242428420a0870e5c1ee48f583d607bc47a50418ba6176466a503f89563b1281ec1c50d7e33d434c81aa9d8b11c4762503b899240ae76480aaa05340a481543a1865e0e82059c115016540e60828068a06f02040d54445809201ac004809a86c311142248360926f04cc49b503581be35c416b80cd025200c470c8e069d4311f475049378982035449b503385be3cd2818c479050a1992144c2f5051140be6e784cf06161c9a816ce07025140ae5a18b45031e2d32814d029030a06045ce5029970a06245be501b898e1a6c16a86bc9e7f0b8c79f46eb899612ac3754f8d9f1a229276fc4011dbd3fae1778d129e9704d47024eab897605042704e87826a04aa724c359066136161758d849c8f033474a4d0d9c9208f2044c089011a34326c6c1eb1c8d267e1f28d8c87570eac80d46e588e2267a2c4c4691e950e9e2c483a68033098415580190dca06aa6a3c27f1a8d0d8e23b836286a7036c1a9469184fe1a42072c0e51d5538fe2358e3e8ea30f843a8463d89663a1a21dc63d08752af63538abc9bf311446fc45539fd61e2a1ffc55307fd409e13a8306a04b34fc73a5023895a12a44f1502180be408220ac46708291ed603287b4a04309ec07d501f88e639d2803c54f200d40762a1865aa037131c06a86471f06376a7e7c2e91f9d39f673a8ce512cd392e2138e4a9c93392411c44158c4a39f21dcc59f082a0ee27b6c1531ed940662028206a02f1c1c3a747c5880201843e2501580e215b437143ab8d36191c262842501aa0eac2204db3850e36ca809c0c704151e7e030879e9bdb03546f64c238542308a203c6270cc10e561ca84071c453b7e03080ac9ad714241c78d6a9acb102c6c04c1b85ca191c06a8f830d71084e10980b687d30fa46b28ede97e72bd45f98171183540461a58462a01f14f42b3500d851603340854daf8aa236ba805c52b0dcd40265a9816d16d540168028ba2a00f01741b05005971a0c045d75003858a15c43cb50018c062e32712ce250e893ffe76885e09ffb054c0a882b29b4b30043734d9b86860f841af43c58b6a0f1207cc0f91b3636927fdc7bb1a7e3f72028c05500a13c9631c820c886b0fd421a4e5f88d6397a1aec62706b9386e23a8e1a9b7711ac3138dba835300ec03e81b31e4a06a27fcc4b119f7189c67d4ff783ca02b27fac401015d3fce4df808d11bd3fc60f28283060d3fbe2c788e29fdb0ebc7954feb8e8e0c127f4c4b7082e137a7f3c51f076d3f9625d8fe3859e047a7f0ccd907353f7e05c8e6a877f0f841df4fdd88e239d27edc0b91b1312c46c44fd983d60c227ebc4b119f53f5615e869517321ab27e9c40909bd3b762008edc9acb35943c14e75895a134a3b4c4ad08e239d21e2c5e10ed20f126fdc4451bf53f465c68a7d03062d4a1aec3f506b93f3e14181eb060d3f361978fcc86bb12bc197854f06b93efe1c98fbe940f12ec09f8a069f9b11ac2578432942728fc51880a114253dde0d98f7686bb11d41ae491982be24627e5c6450c6e14227ddc345081a120c3cc83850a5e3eec35f4fc985ca1af27e3c483081a13721aec4330ee233f468d87b306b91d6e3ad86649f8b0adc7e1c58907353f060f280aa9f7f0f9c1e04fbd87ee02ba701c75d0ede380a747c3fd03d23a3a3abc58d074510d6257854f086a1d5c67e84470f6635b2731c0d5092312ec23d8ea109211e6620683450906398c3cc4fbb8a5614841c24fb98e820c1a7dbc08701d91d860da87609f6b136c1c64fb3812202aa48ac5a11bb507b632782790cc9077e0ef81ed12293d2612185291e913ec624f83dc9f5f13cc27d85669f2b13b47ca4cc38a0a14041958cc297bb13ec194850106562f727d6c4f509fa159a7d5c3dd0be20f5a7d4c62713b9385e0218e169f4f018453e4fa580e229f27d1c14105be1b341914fa1870215b2767cecf04753e7e27784f10d413e0e260844115f2) (ReplayFast.packedGroup 6 0xf7c850846508aa114c228844f204e36ac16f8e950252024401c83b31d3a232c2e1801b1c221ae400b80530d3218947008fcb1f46152c0ee854d0152198447088d906860f12054c7b90dfa02a4030886ea17b04d481388cb05de079485e90b581b642d285ecdab10dd42ee32788e4a173049459050b7888a23326cac3071b2a35ca85ac06108ee09dc7dccfb901f5412e47288cd10de0b04471444591ce11146b3caf711a5111682580eb026a1af409482e91ace232c0f2902706a212e4437806106c2238c364904d088a29f2825c4e911c9384625283a91bed083631b820c85130b64144472781d604d4094448180ba3842147c4c1019e35f424081311c021c9a088c28f022140b624386d51d5511fe23f8d2ca04f235470190271dc23aa481a906d0db1409e3f187e10619408606f8c34a02f139c74e4e0391aa40842418e030976399c7a784df11b6234c0f885c911963bdc0fc90171711408670288e29c07235420988d7090635bc25d8f4b09be0f7c47388e30da6239457b886f119a193c13f89371c06237280bc5b511c5358e23b8d629c9b14bc7264ffb8caa118a679c3810841130e2618cf29fcb2d8c0c48b3e9f9f2abc54b816d1509144601485109f772b5455281d914ad1d4619787509f6b2cfc0c28b629ed7060c59f4f5384ae3c327a6c0db1ae53c8606f813102523d5c0864eb188e61ab274dc1331d35382e785812c9bdf103c7114de1a05a00e408f4d85865e2bba6acc13b119d34be05c8e7899b3355c73c423f8c361a84310823e90fb0ebc43e4bb187ae171a57cc5251c15281e231825f1d591f2e14e8214866700b419947bb80960404034479b81623c82378c431176d1b1601e833b15f21b9a110c5fb04411a1e01b8e2a8b5b117434345aba02e0302226c35100d5110e2d685ab098e1a6466c443383d6409a169c5a105a50d0622188a5050a10cc4e5890703ca11344df81350d8a233c4a182ef1b0e0d0418346c5889a26fc09a890703ca110c45284331396131c142896505da1b144cd8361138a41344db80950f350d8603082850806153c18387410eb235541b08d728d8b241c2638d991e9e27142e189b70b6a2e845c486e91761113622188a50866272c17d86c51dba33944cd8de71371110e2199099139510ce2198443137110ce2268433114a199624080cf20961c9a226c13108662292221c433114a11ac3138443137e33943c087830ede1dec7eb81ed12ca41a44a14443886622943518487019a281c226872688671a8c32e82fb050a11e43dd89b90c4e12c43788965089a3f5c33287c90f8e26fc15f87730ef6108c2198dfb0886266c1ac85488f770bec3e5813501de1a8c32e82fb0f76108c2d88ec313361b64208860900c23d346f7894301d604a4483844503ca299a3ddc2fb0f951bc64c086f1114a1eec09a87cb937e1b147ee47bb8de2229423c82851ea6233c4dc89430c4e193c6738d2f0f7602e469f8fe51fba26fa378c2cf026241a45038777128626fc4dc864f04f23fec72f46c59ab2250c4c0878b0e021d1c14280eb0de204bc04881eb00be0292332c9c90cca1b144a146659392260467284a9050a11c433280b900be369a332c78b0e8e1e0c3bd89c913020a14332844b1ed51bc617490b5060d19960758e5f0cca272c31282e51e5a090c4b28fcf007604bc03d808f120e06e40f282ed18851b1667287831aaa11c4356c0db204111364b289cb0d5a11344df46ad84e60af4258869519ca2a6c3c082eb0ede250c356828d0c4e2722226c2730d8a22943788943051a2724313844d1fad1bc62368d850e82355473c80b9097604d408f82e111ad1b161398299051627244a1846b0c4e361437881ec889b1f2c3a386c5120d108e2418f4b0db2414a1a0c7411aaa0a1406d8341090635cc4cd434181b6193c3a08d550ef61cf414282d5137211ac211869b097236b40f6854d0c4a1eac36489c51ada266c7dd89b709963ac46f0844d017201741a08fb51ae9351e06d8d46a16b0794483506f827e41ba859c47d00e142c6018806aa15f01841f580a69d9337542314d018e021d1c18380ad04e601746804d8d9d923632856c1e5060940be26080cf090240ba855c1292153005c00e809a841b1a5c1064c1b898e191c06a844105ca306c1da86b88b4f130c2d382d29baf189c6eb50a79b2a03ca852c6cd09c5428e0f580aca14304ec6b7509f86a20cbc1fb8e1f176933e623a862719f1427629e856889ab40ac26a509b865e366a7fac0611fe942660988d78a12f04c48365035827e35e22c1c0d51a590e6e2c1839a9f7335547dc4fd985023f62807c6d91d511bfe37f87449b7f12246df4fd3859a0bcc7e94e49827a40d25edc527201d14462888e4882ab05545ed817f17e505560aa818b17e530d60988128955330d41ac8aa8a12b14842d44e09995e30c40ea8c1295f703740628afa81c303847044da79b4e134a3d6c5510f59395e16c86c71e820cfc191858d1cad006e00a801b01353f7e3278fde9c0712bc2c78e5f0c4e380c3d9509381be04a21e2c095078942460f588d2a11f3cc4402508d81c21e92845cfe1094919a61d783750cd20ce2504c2f71411055e2b485670caa055a844cc8317e205bc609508781723a52842c02f210738c419850818342008283fc4c30b4e376a019c10300663e3a83cc1cf0b75)))) (q (q (ReplayFast.packedGroup 6 0x1d8c71248178f161c0405346b5902e209c6eb86b510d520c600e801710611ad60788803095a1ad441c88770fba3dec3fc48e989120e2a42ec061213521160f2884185de3462418c2f3013604b240bc0f110051fb61748dce8fa3017c85146b5803a005c10ac09b1b9903c6078821510cd108e313883c880f2c2c58681d516310fb63e886270fb10f06425862710d50ee6420862710b90b7e3138820842b0f041dc829d1076109c00e801715ee04cc43b83ed042a026c09484551e8e330c262886b0ff221543ee88391096193c13f83e30c4e1da210ac3b905be1b2c00e813315ee140414e81ab003e141410a8de087db0ee400b86d520a6115447443c18772007400b809b0a0213ec2df8133107604b42038861012a16d458c43b98772205c09a83ed10a90ee63fc83b910c203c440a83c10fda0fb417582790fbe1d046aa8855090612ec09a905310ee392c21187dd0d6a11e469747df83e20c1a3aac1f1097f09e418343ed87721fb41e0881510760fb423883ef040e1e2c43081f1097d0fb63ee87ed102a0a141dc8861102a1fb4238883b07da081c3c587470fd20bb468943b98fda0f0440a883b0eaa0ee423883ef040e1e2c0f584be87731f7441d881507821fb43aa83b908e20fbc10387810ede0a74213886b198612b467d84c110950ee61428471064e0cac26383b906823de43c587470fd20bb46bb47558eaa0f0420c88548eab0f04770885488330c9c0078329002e120c20c8d9a897f037c6e7813102520ba40488d008883035425f83270c8e11021e0c8250fbe0f0440a87550fdb03c4433476784ee35ca3aac861026a205c48788250ff21f740f882eb06c10f0640a8e0d0fda12ec14e85010a0a0f0436486a11c950f0625d829d084e0f044d08cc287830f0475487dc878311dc25d80f1107604d440b905309c63b0c22a83df025202441e088310eaa21121e0c3430ece0f041c988388ecf0a143b38d551e9a1fe23f6ce0d102a03c440f8135102e1fb413c84bb026a0a742138cc30d9236ac5d18e031c023cf2706c8250fbf1f7c706883b08de3de43bf87631dce02543f44e0d902a03c46eb83411061375e04687e295eb035470647df95ea20ac04687de95eb03c441d839d07c2106c427800f09f613cc00b856b00da15540318af49b3701a41c34cff8c4e20225d2c47b1e8d2e462338cfe81e320ec0788d9b1bae395a5bacba516ea2e42730c43f1079395e40a87dd10aa10fc42583ef09522bdc71987f89c4b1dfc7bc4de1975e2de41518b9490ef037c43b4dd781be375c09e906a90ef007400b88769baf03c440a4d9b81e234d63698814986b1b3c43040f181e21f7417d829d1e6e34d240bc0eb2155129e21f8840833307c443040f18a0a0a7428088170d461a8415e883b1c96129c25d84c1098a215442588391c4a1fe43b684891bae20947978a9b0f4e03c40cc4817864e0ca44358c3508da41d442a8ce50f061e2c6aa87471b36218436188171bc2158c244838b0eda01743fc80db04ee03ea6f0c82501de003c00b806100d61f8c57e808d0835366e6cd8dd785da1fa26cdc1f11b170a041834c35864e212c771886a91c321543fc80eb11c11d56030875491c3195447049a1882e3982487c1391217037c85549099cbe189c3d9876f1fad23ee2388dd691d3050474e812891c312147b14877813630d23b6c65501d63d8a385c4a108c5198681584bc8b3f246c176896c89cb0b341594415930a16d447c43a18e761caa17ac6550dbd0b062878359066506b60d68f1a81f304cc17a88eb07420b04256840701f2247c490840520da38cc43d42c18582246a203c2c112360e842568471080e0bd44758405097a10543c1440781f2247a1d0c93701f2247c160891b1226248c2028467074239043c18d5512420bd44758e951af202e41f4887a87430b0448d84051c820a5c31f87850f46395a16cc6c705b21982160c2c1090635bc491893701f2247c2cf8695080e0e8417a88eb1226241c23584b10c4e163c35587c7082b1dec6d742c1858223fa203c08d11950b0616083a18da62482160c7e90fce0b04186887a85830bd447580f90582247a185c4690a9e101a07cc415027603e425d904e81f3105436a813b01f204a422a8eaa81f3105436a813b01f20f7c25d84e281f321dc04884150daa40b4185827302763b0c73484e505ea1b4c25d9053023e0e8423280b9120e1c2c470876d11d223ec48480db0aaa03e23b6c8ff0aaa1db247eca6514d20a8c53646198c323e7432548e191fa243c48584690ea921de20a813b0daa39a425d905308aa21c416b8de083fb01ec0fe8e9c90e30b6c7c9475586860cbc1c98d9b0eaa0f021d0c87110e621dc43a84af07260d0c1d0470b80be018c4384415826610522cfc2f311dd10564d0841481a303446c5441585ae238420a891b10f60bd44758923124224dc3e68912882b238448d8e9501721b2c17a88eb124221ec238827f01b603dc3858d5519fa1e0c66e8907126e167c20a891291c3238448d4415882a1ae2470d06d126e244c17a88eb10f6036c02f827b1b8923661898ea88cc30a5c19144459e1604a2054c2771fd5006e4738445003604d481a90270d9241d4825401b91ce42dc83a84b9217a234c0a090a108aa006c73480a88037428422a84b9003602a616f8de0803742ec25c84e30812) (q (ReplayFast.packedGroup 6 0x68c15b50339456255a45bc401116d34be29c907887b30f541ec42e385c634ba45cc50d117133b62e88cec862f116c18b46238d3a188a318c0290c6121f601e887c8887021c2214f35859e3cd2216c42d213d29c61a88a709aff0d447d2479f88061e7a334c0370cd133e634d903299db0764676436183e20d820aac05d02a90f861f08cf881a335fc11680d0a09707944774f258d3a3c9281dc92305da25d281ac20f1a41368e6b48da3215d09b6104826ca023196480843cf879e118a6b4c3931ad13cae194832b1e5540ae02f8a6a9ad30f846b44fbf8ec63efa07dc05f050203ea6cbc655051a1a326c9cd971b251ed61f987b4a0130f5c07846ff8dfe0c1a697c6451a5d3f967bc892d05da23aa7bcc2ef1ef13f363128fd49f3b057c601493d87f60fbc49e4f9392a6057c48d47b78ac612243db4f9182be3e1e5188d4d17f131a67bd826e8a7f10c463442118d361944108853e9b0310246c04f7b88c60c6c8394f7985d623ba292c5250ad13d8e0178d249e9b0ea41d884a49e7b04145d7477d8efa39d21e1c09507851abe0f3858f0d5d38a6714809900411ab60f28479050a0bbc18387411aaa1ab2670c743060d1bfe37f80a4878b3384053434386860f1279bc2dd1f210f160f483c49dd711c4775484b85da42b22a9c5531cc92126425884900411b0636081ec8e7b0bbc0af827508661cf43a287311a7e364c2694f318a4e14c43464f2b87ba03c278dc07115b136ce6cf844b1b653c2603080ae85131b1c1444eeba032297c3ef4ee7897604d4271455383e2154a770cd3f203d3b5e25c90a49d9b05cc54b413993b216d4491410d890e04e406f810c9d83050483d4ea395c62fc40c58ca69b4f11cc6d34e9b8c9e3b12749c69b05710f56194832b07aa03c2747c20f056916b622885ac9bfb0a5c6fe4a05895e28122dec4a30b7a36d2744d00917191a2e6a7868a9d070fd419783a2897b11c425e4e698a7a15aa6f8c4ed1be1390e7218fe516b5390e7218b9d02de2d32721c17302fa2d12624c4051c86337a5f4c4052056337a5c7c4050bc52dd618d8f0696e7025c67b4b6f96ea2dcc5c782a116dd188e108862297cb2fa40c3818d17c92fa6624818317d1395e26f84e3090a1b62126c79b02fe0932716c0df0262043240bc8171c8137fe21886aa8497355412580b907d12f5e2e685d5170d2e66141828104ea2212041c083025d2c3e2638dda85930bcc164831e86bf11dc3ac8d551bfe0d7a45cc5cb1e1118ce31980a101462942319ca67013e2c3a29fc6330c45096612c8462858f0b1c29f846708da22e25c7cb73171d0aa664a8c7b055230c254ccbd715311c9639286aa8d5f2e643574bd7981e062c5eb4d258a3234942c94e2b8a323bac0a24a2b85de247a505c4f71a6515be1c0856e93f327e40c28183141527e64fc81911455345e1308d16876f14741db4e258e521cbc3cd4a038d4e280a710c035207138362fe85a89c0704146e14de1806e402a6efc35100e1366e12b8f049b1b00c40268f189aef18241ea4d418bde07ea69ac44f094934be0ad823a9a3333c44c04d1389da13bc2e04999880210144cc4d01884a3a4a502c469140933ee12c825b0e1533c61a089c8855f0abc2524cc38976399a61ac06115e5301e07884110976377a5eec6271f992bbe0308aee8fcb02440974199833220340f487e4834f069c1db4bd58bf63e12123c02d048d0c5e23083168f8b11dc3e24af183d22bc21f4c47907d121c60a0887097230bcc74d42cd859a41f2318c5170c6125266f389488a3712ac5c844199dc21062070c13101c10cce28d833297a312e48264b1997ba03c2586c1c31d9902160428fc296173504078479f88ea1e7a125c0db049510d6235843495e30254710466387ca198a54ec0951d1d2a0e2138cc2934303547c3490f8ca61504777490b971a2e8c0ba8b6a91c30fec81d48b79b1a1e2243bc4c509821b9a41dc3f70806164a418c0f905f10ed601e8f29076a3a8c71541c9839201d40ce47fd8f221e5469b8d23033a00041db47eb97d205fc5ea47619c5a31e235ac6b50ec233c40c7818d15391d8635a8a9717f2064460346b58d6a1d840bb817915a11d8635a8aaf02fe312235ac17502fa05ec55c45bf88b604a2265cec1116e0ff444e44239dae108c2e785d31781108e5c385cb17090d4e5e68bbf0b9a2f2a0cdc1cb0aee0a8c0cd4215884621420e6c4831d5503c60788803039a1ad442a41cd803a005c10a87fd10ee1d8432e883108aa04d40e684bb20a63d1c36c8e83017221ac3fc87dd0c9e09fc735884a839b073441d876110ee20c409a84550ffa132c7f4865d064e1414279801720a610647a386d5100a192c40487cf10221fac79890b10c4e0d4c57841cd906204d422a84fb002e16fc82984bb09be18242f890a902d607343f445bf8ec21ff417d883b026a197428084fb0b7e1b645e88bcc896b3cac11984b4906304d485542df85be206a3fec32b084e12e440c47618d6a215409a87fd0d6a219c41d871110620fc4470886b12161f7413b80db0976392c349890f0576047c3f180b9087e02344258839095e11b41c9858f1cf21d841d2490f83e20c2439f87410ede35546b98825082620e42598e889063121461a90528ffb219c69a86b5101604cc35a80f110621ff2237c18f03122a0a1dfc46f077e) (ReplayFast.packedGroup 6 0x5cc609411397e2062c571802905fa02260d78e52808f00a469e804680df31ec01f861709d5011e6568caf005200140238ae317e214642b9839d148a01bc618808902262c9c0b4872b21121bb482b905b0b26328c2e48159870202c47d080710cea4232089c51900923d5c058835106f6328c64e80bba0b600bc0ac8330811306f46c68b27194605a468e905a80df29140d7807d098a044a023cbf1195e011c618806f004e14640de8704808f011c037c1711825011e03e8029035e00140d28f23030e320c12b8253011100a60148b0d017500a60378ca718aa00a40fe81c907aa01bc62a8ca7005202ec01a814d008e01ec0248021039e012401a8a4500da3e3c24580dd20f63ab20e4c06f017600a40028ca7073a0ebc0e48c5503fb3bf40e7c1791825072664e8cad194e315465781c91826073c29a85730bb222e43c887790b71072601a8cad18aa0134036806906a2143445c818f0f2a320c695810306ed01be01480bb00de3c72012c381004902ee5f88c55039202ea0fac35100d9072662a8bf103ea0722023c047194507d67818028839305b4609402980522b8c62a81fd07660012014cae318aa07f40148ae318aa00140e48191194d072662a8cad039232bc2f6853b0762291404e8b2707a2342a0e4c3af193a145c1ce905d0f221e5469b8d2b02ee14446098ca70a8234ec0d98c3103920e9a037c08d000900962f681f4800b00140128b0d17e100965228025037e01bc018808f0442329c0c490611e7a320a110c5fb0a42110a012cb0d00de2fc462a80bb00622914012836f070606040b68c83182641643dd8462804b00c40b6802481770614653406f961a3a8c03781bf148a2f5411084c7058501be014803b03863154571808f00f62252014cbf1062e2b8a002c0bb000a00c40378029037235240478d271962418c8308c9d06a203bc0668b3b08620ccc01685aa805300c46568a4517e200a4653818902e6320c60980bf8f763944026810905163ab2014c4cd17e202fc65185191db23274017839f00520d4484140299db232741cf80311f1230c42ba80291eae17242f78b270b263c3c65740bf8062291405f8ca7031205cc160425f84be118a05fc60719e501be0028cad0176133462a806f017e328c2db8ca702f2063c6098c83009a38845d745b78bb600c476c8f1d193a06cc28b839f186215d42c987910f2a34dc69581c9164e3d5c7c78351019a0dde198802d167502fe0188a451eee30c405f8ca702f2063c160cc1319060134133c7bb00da0db41bf8a06817f15d41c080b10842106c7ab804d0b9217b41dd8b27182632bc0e483a11a5d01be62a8005148a2fc40c0818502da320c6538c13009a3c5482c825d20ca00c4145806e816300c478c404781422c9a014c3fb133100967ba8c12800b2b8c133803b004a06e469e8ca702fe064c6a48d271a96304c6418cb1193a13b46988219045e0c940148d33186231ec59d8b27029201d405882c1008e0012012c26715c631540c8818d194e320c293822f043208c459d8c7b19621b1401280b1193a10c405f80630e121d4c199426795c602ec5f88267062f060c62a4267995a1334133831719450d9e29a85b6862f2fc45718a451d4605c40c386071826320c20f84210a82415418b83450f0e118a133cbf115c629141ef8715193a00f47518171030e2be41bb83671826320c7ae8541062e099c3c3c25f1a991c565f8851915c6009c71886308e0b2c9c3828168874f34cc59342cd809201b20fac53b0f0d02ee05d8ea909760b346bd807115c60e9c479907d03e90e9e05d8ea909760e9c1668d7b00e22b8c38a88f398aa29140c18177031a06445f88c131906329c79185410a4e097412f856b090a3dea44ac09d164d1c5675484bb1af601c40d781b915c62fc47518171030e304c6418f231e3e341a166c2cd03ee315483e9090859b0b3462a8ea90e2601c4571819102ee06346538c13190615b41468f228e27120c82942cd9d5207ec36981cd00e215b40dc8ea283fb028c65140bb874e02ec57b82f7059a23cc46981e103fa3152166c2f715ee07ac62a81f503fb06bc68341df86a2106a05dc1df074e02ec1798133059a2e4409b812d03e62254389821b1fc6126c75781fd00f6347c6f740bb931e02ec84b8a45112a12246a68c9481770e9c14e909f03d631540fa80ef019a2cec0d781b9037e30c45f88cad028a00ac38a87191a6e1c1c05d819e992b3e4c60943a7a1520e9a44ac89500e2017c57143a7874e31548518af703d6078447943a7874e426c2cf8c94a137428c57b898e992b32540928bae8de700c47c743a7a156246c8108b27074e426c65185f5195e076437943a7964e02544e98b271bd2103c1d38ca31862027c0e98ae31ca2304a44ac071112a2b8a855c1df215304d45d750a3a14642a20efd0a3131e077c0fd8c54a1530be48508c948de71bcc61850a593a616d448d50a382662eba850c96d12a60bc448d509f97320a6c641509b80e2027c571489580c6225283ec141175d05761d3815c8d43320c5f89089030e3bf457145878b0e1a826b1c06108ee1d646aa8d62a09b05dc5f04deb871e41326b1cdeb1ac53b560f98ed48ccf193c13c8666a0f703141054c0d9c16303283cc2791dd510d61428434a0e707c40f2891e87e3193c13c875a86870fc42a78342a09b))) (q (q (ReplayFast.packedGroup 6 0xd430e4a07857e08dc79949998b96319a4c1c15309ea0534283864b047525e602f81ef189124ce2008d62921f0bc44464909853608f2479c2f7057e37d244cc9591efa2722397c0b91ee50936397824c8ffb3a5c44247bd857e3b3a30ec2bf0c391ee60478b9681cb1b1407247b58d8a33aa3bec2bf19c51d4e14087b48ea314643fe473f8d8e37f2390c2bf1a0d1c560478aec84830afc120423d857e08f2121c2bf048508ee15f823a84730afc11c46af857e3db2216c4b30d5d092e15f824a86bf0e7421640d181a23432172c0ef1afd0b8615f8f4885af07a45c742cf9e16058c074812e857f0b9406842bb86be1e0a068c2bf011e1c8416780d105c22342068c2d701be0aec09880d085771cfc15d82e111ca237423886270e291cfe84b82d785c20b5c469886f08e639d43c587470576212c465472387de25e2390c2e111bd1c5636788e68e27054472c812e8de312b43be46cf895a409474f461b8e461ef20cac27d1c36155403187b90e42065225bc3ef0cc1034626080d08963063c0ba8b62882f11a420b410d83d636a2047c08f20e20432209c173154508ae59886f1179d043616b808f1d52043411543039ac61bec116c0611f790436181822d021a023c829813508f6120c70f8f8d176d08b6172808f045a04d4761422d850a023c20984b1011e04d43508ba314fa08b40308bcf0c4e2692258c9af026a3e92209c08f0e2504360478ea90ea604d4086808f05c21d4453e423f80c22ada08bc4b10e29043609a84130d41023e11f82e5059e0434837808f11e60b94167823f021a023c07880cd1211043608682e1022e1cfc350423f8d9e2262047c2d7021a12ec243813f0db212dc170906b019a0a6422d845f08c200c40478df700f633dc2c0861b047e3c7434648f3883a0d4409f88f292130b8416b86d9027e41bc086906b15f60a6422d804b097600c47088de3029a140c11f48f385c2409a350c6a1002e42c244cc13509760b5c08682e5059e1b645418e050d42121c0668f208d4342c43508007002a0124192489588f20a147fc89090f92112c71c481984f624ba3dac0ef0e9209ec4994787890e04fc709474b94ce2e140c58b42821b0b5c086822a8ddf100c2a780610dde35b2384c64f1cbd07e6140902a821b1c2435182fb021a1b64086874b026a0b840fc8e0f0ea70b84437475180c2409a0fcd02705f607c403081f88e97043417088e28e7f0d44813471781d63d7c714812883f307e4533425984b609622f3c5e707a9105e2578750821b0b8408686d511a5043608686cf06070b8447242bf85c2239a086c135021a04d470282bb0e120b8416783031cc621bc14288dd11a224247fc844b0f920afc6b990268607105c2d886e905d221bc14283030e7e1dbc46e8ff911a11c5625989b88e130b8400d422b85c2234a086c487021a08ac70946e9897604d4743845509bd16de25d81351b8e137a2b5ca5b14aa05cc529454780be018c44c452d86a215aa0fbc1bb03ed144625587b4898b131437442919e0e151c0268f011e0a0a442db851084bf097412f41c38a5a070c2d7468b8ad21224345470587ce0fec4c1468b8e2e1a2a374cc9f15ba0d6464b46c586520cac80446a18022396a2fdc4c71031171e1fe89be82af149c0ab8f228b73041472841578a823c0402c81568b6f36c4487816a87430e8467641a5834a2dfa2d5c351084114de02587a48a63415c292c7bb0a7906b633a86850f7636f40d6415780ae055a288c68f091201c2275c0531d3913162628c9906b62b6a262c35506ae2b7a221c28d067d0f4654c83d102e605fc54343d197da2b7c0b88c0e876310041f589b0874f341417e410789fe37c42e340ff820e03fc231439583c223d21bbc527085d0cee21f8e16864b375409443179baa04ba17ec1191fc200fa160cd2b066506960d28b1284cf00d4788422187f6337402f8eca83fb1de40ea85ba839f11b425780610ea1072675481cd00e106b60368071091a42320d2c09d14d90526026803104cd044e1a8841c80df04145d6404786a20cea01fc119094900a601887ba800b001401f8029037e17a40fb4005807e00a40028cad00de329c286839d035a30c40a4857502262fc40dc8d491a4e32c464e8325034a2b8c77e8c130a6e011a0d2cd27193a05fc0c985111826320c3a58f53045e086410f8b3b18f60aa43cd411383162b8c77e81a480df00fc014806f182614ec2f78cad1a7a2fc40d68c310aea1a840b88ae3039e2c9c0a38729039200bc0894159a0ae05620e7c0310bde3e3c3748ec703f5072664e837b0a4906b62c2808880df00fc29d80290bde2914786816700b2015c6898156807f00fc5868bf100de329c0d2818b15c600140c48c83009a00c4728903902063862037c06f007e00a42fd81f68227348c7f3406f807e06fc014404782fa320c117821900de2cea01fccaf195a15cc0148005073a011c65385350b9622e43c887951a6e1de4695811303922b8c0e78c13007e30c470481690b762c9c1dd8764807f06b42988533196232740be803f190608bc59d41cf806a2914698804d186205a45938d331f1e01b478280e309160c6a0e4c113195e00141ce88b90f2a34ac2888c9d005206e46934113995e00141ce88b90f2234dc5f8818b15c6044c6188169164e012474e83951ead044e5f88113034b) (ReplayFast.packedGroup 6 0xdb40a585a91dca3e3c821424b98163c1456c41f3826604ec705845a83c704f407c88bd10aa214c52c413d811a078c09e8ca683c704f407c9097119104f664c813c83a30fec0f4858f1ba62e0c16b8b870a9a3e54805904700ba3c4c0e886b2839309ec0f1815f188e41147c3413d85b604ec07c81331daa425c046843f095a22d43ee84cb114a21ec4618467193e3af42c7890f03d22a7444687810f0a22ac34a876f0f461aac16b8dd30c4a15342d9833f027a0c54705815f063104f631290970116153443d81e90fba1f6c0af83ff113612241a2868d16622dcc2308193064a11140e4406584f601940af8071152e19b47868f0b1f7504de13d805f1e3503e649b80f913da03e409b895305b604cc09e88bd13de036c13f8e6f13ba397c3d88731049d04f609d82f30d760b2207cc0f912b204dc16380f920461fc446340f9827a256c09e80f9050e1b5a09ec0f9011a0c4c0998137058e0b6c09d84d3027a1e0c174824a81f304dc4448137119202340998137058e0b6c09d86cb03e60c7407c827d02be07845988bf908aa1112365c2fb099631ea09ec13b027a1aee77c831c827b04ec13e8ba2826f04f409d8d71026e033481080df009229120d5c58f0e4a3aea0aec15d035502d612180b504751ace2028e5489cb139422f812e89cb33dc18b4291852227fc6a6445b84f6296a20ec0711d423e3a20bcbf7191a061c5814321950e427218ccc03182a303460c81890d4e2f640dd8c16852b05f45ab413b852e04ec16d8133098e0a5436585a11c021ae2188cc3f0546309214ac2db0276022c74a829504660c8418c86b9037e3afc17480f903c20c4218cc13b1d2a08bc11982db098e021c18c86b320790c8674a8233098e392c61986ba862712ac25489b8861f227c457889700c615546c242cb9182271209dc297027507267c78a92827704ec187808d15ee0a5449b8313026623244e589e713de017c25d904f1e96276420b89ae827704ec16d830f03e6023414a845b083a13941658af700be254c47586d503923912165c13b05b60c3c0f9808d052a116c20e81330e962bdc16580f906411d2e17482f106430c8436a891a89cb2bdc272441d95ee24dc13984e5083a256436bcfdd0f061dec6aa8d9f0896397c4a6441d883a2262272c88909ca21ec165c15f0e96078416544e585e221ea22dcaf7052a24dc099845b09761b5427081c9023e115411781291e16139222dc88d12da116c4948f7d12c1116e496841d8f9a3df44dc4313994e23220cac15f03c20652187c29705b604ec099830f0976047c541808b045e236425d813315ee3122187c295083a02341878f81117e27a47be89c0861f0a5420e83130266116c1878a5301f1116e099812d0122231c4bc89ec862704cc0458295083a2bdc09d8313063204b40488f8f08b61b5c0f7805f12f22acc4a782f1122d1b5e44287fd0e9621e222dc96b12f2222a20ec08d02660b6c09d8c2108b612ec08f8a830116031c46c84bb026630cc77384e11986115420e812910d238a222dcc21011a0bec4e1808d1842022c2a88295126e2bdc13981ef0dae316402f845b080a0ff44de4c59910e22ec45984cb09523a6a610c13315ee0b6c09d8c210976047c541808b11b208bc624cc3309c2330c22a812b02520c3c7859014986708bc0998313063204b40598f8f029e3eb437148d991b2373a610cc21011a24dc17d8c331f0223044dc805f1c7d30ce610808d052a022c2a8805f03de1b5c22d84050b8d3086046829505f6312457b808d052a24dc265811704e615447388ec51179116e0998c21061e04b40958f8f08aa116c22f846115fa2c0c20f8faf1f5a025c7644c2198d631c47d08abe938723044e1424f92a642847c9824e85970c4c1654c0f986631f2599c09112f10c461888c5a963f337c6ab8db2954711cc3f8ce771d611d2e0f0815f0e950b2e1658bfe8e972fec3368f0d1e16308462c81d9163d186e30d8e3c859719b47868f0b184a31dc0ec8b20836f1d2c6078a6103222d3209dc13b036e0b2c1898e952036089c67c42cb836e04ec34d82cb1c7506de09d869b05962c3c3d58313036e0ada3e9c22f1ee114fe62e853f16651e965958179165d139655187f12092413209dc7d30596356409b82f302763ff46af8d5d08aa116c3698fd30976139408f8eab09e613ec007822f0daa159c3d244e582820b2c25d811f061e06bc10d84e495471fc4548816d15451fc655f904917cd1f4e14b8af705e60b3c0998d5d026e327449b8c9f011613cc28287f10fa6213c3f482150c96057c3dd805f15411e966a686e30f761e940344ca792b63df44e54c9d994e04cc6ae80d9011a09cc49b805f193a37144dc4ca7826e1f7464fc1330116357422f845b08aa357c16582f31ffa021c7644c9d89560fec76d4c9988e6325e73a8c958f0635547584c7b895a39cc63d47a7935a27943d389c898f736bc624c8c1113d303e3a58185030629d25f6c5271dfd2f565368a7b0d4e29da16ccffd210107de31f8f41052e090c0fb82d8972f3ffc2694b918c9e0c2a598c1e11f212c4e15f8e8e95f70bdc7fe4af989f61404576c5c107a92b7e36f8cca95bb0fbc04a81e10cc12916522810a95b732ec1508c3a9533054c0a6823a950f19c46de4a5b85e23e7252ac6cb1e6d294e0f18b8c948b043c245806d0016)) (q (ReplayFast.packedGroup 6 0x30e26382cb11a603dc00d87e30fc221bc09882892042037c26788dd0122030c06584a908ce38a446d81eb096d0b2e07b8e4910dd0b26175875485231904798824281ef03dc47980f71ace0a4400d81eb0502017c18387410e8a355469f80f319ca132476e80b911ba235c75388d485230a4446842978172369a148c2ed119504ce66c8ce481ef03dc09988cc84f7385c7bf82428267006c0998f7d11ad04ce09988e511a609dc00d847304f6325c473427b8036036c3e288d5087609ea099c8d304ee036c00d813304f738d446e41338982006c75a88d508fa1a446a38db7068103de07b88cd026624dc46e4133803633943e6878311ce355484383e881ef233406d813311ca24dc46e829704f6006c67287831aaa1e043b7875d08e603dc5d180b90d8e1b4470c88e711ae006c25688e31fde0fe41d184931bfd06ae26082bf1ea1050615f8bae827f131c3ab8cf48223119c25481aa819f0afc70c401b91be0b24148801b059602e46c487711a36033c09f88d30282409c25d811111c640b4760904f10de235c42e88da8223237c164829100360b2c05c8d8919fa1ecc3b88d1b0c4e033c09f88d30282409c2018b910f3e0c2c466886f088e121c80381108597237c09f88d3028212ec047811e8593237c09f88d30da62392067c8df027e234c0a090270da611a423a847711ba033c436413f827e2394164909710dd0b2646f801b0592234415e80ef11be023c09a902706a201843508a6c8593237c3f087e30976023c09a9077204e047c46680b301b609dc17481eb1b2904fe09f82850592234446f82910976006c047813520ee047c7ef88cc8593237c14884bb0036023c7fc81350f921dcc7ed811e827f197417d88df00361a8c4378487027e403c38a8fe90196381c81042bb80c23b7420082ba85230a4446e40cf827e033c81382c906a21242148c291026a409a148c351026a0a42164cfed0b610a462d880d5087a0ebc24841e383ba078c0f94289819e133a13ec05904bd068e0a881a2849f2c0c0b88c1c83ef07dc6318c6d0b9a31ba0fbc1f70bae174463941f7933231920f9cbfd0baa176c66741e38ba61774663415582aa2fcc37a8a8883a32df40c88a6a828727b466e89c88277128429e8db481f3098411d4065826603e403282dd02761b1c18f82f305120c8c52a863f1e8207dc39f8a99140e16942cd87bd09f2141434540f9827601940f184c701f2050c4f68fa31ade3b5c3668e67089e114c22a836b00e2151c56c8b03031206e45484143828627b207cc065098e078c09d8a5503e603e47d18d6f1dae050c3668f431cce113c229845506d602340388e1f03a20c3a07cc2fb011a03e20f9c065098e04ec72381f31f4635bc76b86cd1cce113c229845506d601c42a881b9082d07ce03281e31c8e2bdc2a88953117a3e4c30d8dac83c7019474a80b90116078c0468af7010e04ec52a824f03e627c4433886503d20c940488be9118e40bc3d484e70f4d07ce57b80651d2a078c127808d099a04ec52a82fb03e60b2a127c7e90fce20c405941f3811a019474a80cd15ee10142a881f3111239c4452827d207d07ce66f87850f461e0c38f84050f5a25e40ed8e3c83c7209c64f41d1850e40aa032caf700c907360458fb68393189409b413d8f0635543bd8137850e37ec6cf40f9918226ea032c0650da603e44ac813b00ca21c416d8141097603e4046811f011604dc09e80b912ae24dc0e489391a1e25047ac894a839324ec4a1835d129904f609d806510e2050425d80f9011a255c7a7895b128623ac5788944826f1b4c09b87f50fe60c34442413792ae04dc0e4887f126e221c440835d110504de25d81411e9e04f444440f980ca04dc36989f50276019443884bb05b6022c09b81cd0282047c05c864f04fe03e40e889af0dde27ca0e8c2db028212ec08f813b10e2120c7a784df1dee03c443489f3124602cc0f4813903c507360a081cd039223220e6c4bb1e9e04f4464413785b601940a084bb023e023409d88710da6074407781cd026e1a8449b8e1f01f226b44e489f110ca219c49089e500c202cc0f4832f062a2ad209bc1cd0976023409d88710da605047a78136839b0b6c0a084bb023e02e409d88710c9e09fc73581cd126e269437789e0839b0b6c0a084bb023e193c13f808d027621c40e684831e9e137c77b80b91cd607cc127893713c1093e49b89cf15e2244a0f9c0f1136e271441b8907016607a42da81e3862a31320e8c0650116023409d88710da605040e881e30392231a0f1c4bb1e9e04f445388bf10f22bc445041d185b601940a084bb023e022c0468087027621c40f181c9113622943ed87dd118607441ae8dd5064a38a406488b483c7050425d808d027621c47a7813d03a32294461887b15e222aa0e4d021059a1e1a09ed017204104de4e489d713e22bc449040f981de050409d8cc3026d0196032895300ca256c16d813300ca04ec07c8ed512ae023409e81e3080a12b426887850f461e2c38087810ede23ac4a1892d03d2163c34a85e30d561534312843f01160cfc0e883150391078e17981c9966604b209ed0971111019609e89ef0266022c16d813b01f23b5404681e3027a21544f5891b137e327c2c7896d03e627ac4df83fd123603bc13d81c900be057c18a824f00ca269a127c489052230146048a97083e) (ReplayFast.packedGroup 6 0xb6400d4327864e006a213c91500350b4e169801a85c70b8c00d44199cba006a20bc5a70035102e81e801a855f0abc00d44098b36006a0ddc1bb003506e60dc801a837f06fc00d408b8116006a0d8c1b1003506be0d7801a87ff166400d43ed8b4a006a1f4c59d0035056e0ad801a87ab054c0a680cd053208e21e0c2bf023d0ee617784be87670c7434643a388a2117c22e8c68823b0474252413b8b0a0a22007c00f0275068e00781a2839b003c0e6438f801e13921b5c00f1d710b6600782d886bb003c389432b801e1c5a194c00f1d910c960078324862f003c18b4327801e37aa191c00f1c510c7e00785bc863b003c6a74319801e3f2a18ac00f1ba90c3e0078d6a8167003c0594217801e085a076c00f01d90c360078dca8617003c6da42fb801e18d2173c00f0f51035e00780d685bf003c1c742dd801e3422157c00f19d10a2600785088043003c0104215882e08540c4818b15b108566ce8bea838b0d442b441c194661ebc50a41998b42006a0b5c9a90035023616a808c81ef19e436d40f18a0613d426f84e107663832061c1c50035023634d858a810f021c00d406ba0fe006a00fc4bb011e04d408f401781221f42007c01705ba003c19380df05b6007c41a88111b723d1c2608ba50fb211f442880c3050a337441087c50f06112c3bd87591aaa37b4818401f801e2e9442a800f064e36e400f87dc80cb0af4367401f803e0b740078fdd0f161c043a38f4708fa115416e82850fd2079418382e9025e024476f8824803f12b40078f4708fa0c9c6dc80df05ba201438687ce803b037c36d40178882003e078819900ca3aa4007801709763f1c03584f309f6023407b8565003a05ac00f8215055e01840e08b030512218a157c06501e2066425d8fc7003a03dc16f881e838305ac10a808d003e100c03081c0842b01940cc8ea9003a03dc1f687d4838305ac078819900ca3aa4007801709763f1c035808d011e007428084f315fa2b8c20486a70b522c120b5c19900ca13cc07b8505003a192c09a8bce811b03c40cc84111dce01960cc80f100ca023420885e6811b019400d84f3003a140404685a880cb019417d801d01ee1b640cc801b01e210441ea85f30bd603c40cc841109e62c2c3cc808f003a0cac21384fb002e12ec83781350dd21a8408f8a8320ee0abc0b581c5045e1ad2032c01d00ca037c408406581be019407b8cff101d01960cc80650382085458585a30035070603281c1042b037c40341c1833203c4280832909f617046c0406589e60e74032819901ee03c406f81c11f5e1e620e0c0f7101e2024402835d101901960cc80650daa2052032c1c101e20664208839d0a0a03dc279801d0c960c9c2808cbf199a0e7c66b85af00ca423a0e0c41903330b6c41c819905ba037c00e80f70db60f0416d80f7003a1414279864b01e20c9c65f81c1199a103c79741c187f607020ccc50109f6170406f81c1042a0664795809107aa0f7c26a42dd81ee219a10ac01d095212b442341c19bae03dc00e80df107a213c10a880b0a0a13cc325882b05ba1fa40f281c105ce1b6c0788327197e0e7c1978ccd081e20720e0c0f7003a037c28284f30c960c2c0e08c78861703dc36d42e781ee007406f850509e6192c36d8cd685bb20ac07b884f003a085442880df0a0a13cc3258501109a16a43708d50851300742a782de803f007407b83b910b1007600d808d00360b9c03284c701e20c2c16e813517a2047c05c82892132218407b8867104a03dc007801f003a005c67887dd086a2122144c4f309f603dc2b28807101a4264144430ba132209c00d80650fd2205407b8867100603dc163885505da0c4c269878b05e71d1c7f842dd81e236642068af88513003c00b806b01ee0c9c4078809100a1f3c2a7832f15dd03de1448855180e03da144c2f301be03dc16e828901e20cac1948825102a01842008eb30f161c041858fab01223fdc3f4430b81ee0b7441284010512018484b800f002e01ac078832715e62bf4205843f1e5d0bce07b82f3212e003c00b82dd00d60a24193886b1dc61b0c7978c3510490bce0788327098621aa16ec0f1064e1eda166cf3f003503de07b8289a12e1f7207bc2890976121406f81350eda137c1ef87e901ee2c64048881501561bf43a182cc85970d5457442898036037c144884d05ba066416542dd87f6023441642cb8512129c144884d1c821e2c3a3828901be203416587e910821db44ab42898036037c046819910aa0a2423690190f161c042548405212e0c9c007801705ba16cc5cb854d05e602b404886c500d2411a179c855080a0a2423684a905ba16cc5cb854d20321e2c380832700ba411c7d986c485bb2154144846d20321e2c38084051f663caa144ce610036023416e8289087e26e216ec327001e007c00e80171dc62122144c289087e211a144c47320321e143d1878b0e02101416580df064e163c21f880903e22e3c2ef854d0b663cac04880ad09020a2216dc08d00350b5e15e884a8597006c04682ca859b21043fc42cb8a0213ec8228aec8513206c41e8cdf0f161c047fa41c18c0217a41ea41b38366070415940f78332037e032801a818721441fd883480370afc07b801b0596234c06188e710de04c481087770122237406f87350172386446b81eb11c1037e313909711c9032e23886c11fb9))))) (q (q (q (ReplayFast.packedGroup 6 0x30bc0e580df0b660afc0a68585009200d40368f8f11ea1d946f7849b018a133a29cc3df0f7101be15f85390cbe2b8432882bf00de1bca328c2bf0a722fbc640818902de194232fc2bf17de197c15f818b1949197e15f853917de06f40b88c108a730afc592853918a6197c345c09d15c1197e15f853918a62c9432f866d8142328232fc2bf0a72314c5f7865f02da304232fc2bf0a72314c5f78d8d0aef06146524539857e2fbc521865f15c214e465085770cda30446c68149194a0624640466d857e290c0b78173190205646524577857e18246564539857e2c940d78c2f02d21cac39d81d90aee197c57083bd19da329432985c90b763c0c29c8c108cbf017415f8b2517de2b8404f8ca1035e30bc0b487291a46062c652887d086e326a329c0df03f5194660881bd1949124603d84908c830afc5d543ad857e0eb22f4c94b04ee262a2b5c17f02e615ac0e98a8082fb05f43204445888a17a2320ced30c823b34542464183161faa31ac5431b211616018807b0b090e861d081688b53176c5c643a98b52334c66885cf18e10e6e1d4839a8b53410463a85cb0bb231da281c4f50a0616a42e84207a03606c4103463380fa00fc7a68fc2823f021c06b811e8c47188c1444621952a2f4a165c2cb15ce32cc1ac8cb685970b2c572835b19690b2e1ab82ca8c371c144bd417d9da606240be4601a0220a222f4cad11dda2a122cfc59f131d179e1b5832488d311a463a8c770b9a31aa138c0ed04e1177602c80571ff635322e9c0cd0d5d17460a68151018517067e284a48b7b0dac6f4420d841a0aba2d7c06300be226a1d6c4c70d7d0b0e08c82c3075a0bf22d3ca9f02e62bfa2d2c17f167d168e3038609067d16861fd80af0dfa1e14264459d97ee2f840bf8a9082fb05f40c98a7e8b372f7c5fa817f1519166615f8c308b0f0afc62a44fb851601ec27d810b0b0b01240104569884a0b6c70b45659406283a2a3c0870041142648c895088df064c23745058a6e01a2280c0b3003d13ee0188039021513ce0c58a2c89cf11cc66c901e89c7021475280c289c309dc6c144af8b121d7c741446b9fba297c1dc4465a14e0c1a21acd8708690ece54c83b2856318841584437805e3f9a1e9c14f07a504ee0a8813a88230afc35c430387ee0c0a1d3c119074d0c9e7fe832687c30bfc635435f810a37ca116c49d0571073e0f5805f157d023e11684bb026a34547a589ad011e08b427280df039e3d2c191c9a5003e02e43138d8908d633f439c87b30f8e07b47eb895f20ee24ea047c22d011e1b247a589ae845b007c066822d09ca023c36480df039e12ec09a8d151e960b6c3508323118a271c27989e28647007c06386c905b60d7c364801f007212ec09a8d15010e0c8a1afc0b901220d7c41987d707ee0f121afc091007202e41b5835f07ee0f14464435f914626d41f583c4845b139404786c901be073c00f8039017212ec09a8d1505b608b41af86271b121dd467e81b50f66112404380c708220f841924411930609cc6fd8d730fb50f86048803901720dac67883f707c20f14455435f845a139404780df1e96007c09a80cd0d4210dc00f80c7007212ec09a8d1505b610442db836b06be20ba21bc087003e03343648039017212ec09a8d1505b60c8c04884fb1a310c8e094832501d60a6c4c1422d810e007c01c84bb026a34547a582db045a0c8c21b8f5513c910de25d81351a2a231a191c22d003e00e425d81351a2a3d2c16d80ef09ca210c18a8325018e024419184e6845b037c0e7801f017204d416d8449086e06ac142806101e61c3c37e89b903d608b2224c0cd003d10de09a81ab11690f1603082850789023e09a8ec3011e12ec7a58ef10d42224c53e408f8a02037c0e78505026a12ec27084550252024427183df003e02e47a582db086e023c1a044379b121dc437e8fc111fd023e25d81351de23d2c44d8f4b097604d4736899d095e138422a81290122119400f80b9011e0a144d781990d72189421b872d0ed611247df45058a0204d416d801f00723d2c761833901be073c74282db0681140616d801f026a12ec2708455025202447a58ef10d4239b476180b91a2a139c2808f4b097604d468a89ac8a0313ec7d388a089f716243b587631ad2229c279c06114e1139e45889a31372368c4e641cf897604d468a899505b6260400f8039039e04d427380871026261418a8325018e0c8a273c4e71e960f844bb44e7826a06ac4c644e5826a06aa0e7c1cf026a265c3648ec31319073e7a58977132e04d416d86c91b562f444488985039e2602268c74917321d4c44742b18562161a265cae3160e1a9c58244c38c662e0c58a809d14e512fe1cf8f62896f2e0c5c3839f1701129e71783328927295c0508aae8923034c06380208903404c14d447784120a6a23aca6314ce05b453043d380f6014c010413b8a7604ea1e4c4710cbe0f4c75d439b87920e6a234c4690baa176c66a44699992173c665445b83022ae2223c01100b20ca2222cbe5088a062c5f1444583222f92220c3fb07fa27aa16ac0b70041081e34d82d5056d07de2f18ed1040d07ce81a820b05f1078e0fb81e30bb207ca21ec237044a348221dc2bf098e18fc67a4435983610fc36f41b38ca2194c18582af0d7d001615f8004803706cc00d41a38346006a0e6c1cd003506860d0801a85b3) (q (ReplayFast.packedGroup 6 0x5470186ae8f4f19ac00e474d8bd60dda318c517073e1d34318479f80f604a23ccc49d07810afe1c482bf00c91e1e2e486528eef1a6c20480fd21161b1410d8a1c884f0d6403243f3898e1eac21386de827f0fcc28d832f0c4a04fa3bacde700c91dce4d082408edb0a347af476b9b0637421a2c34500c91da66df80648ecf120c032475f8a2a1a9c801859083a7053c003801100a60c5a0cec1d303391d6e10782408eaf0a7420c40df81be35022f4c0df0bd1167e06f859e81ef037c07b44d181be1342240c0df090111de06f847683e7037c0f9443581be10d23aac0df12111d4e06f8818882b037c20a439581be0e523a5c0df1a311d2606f89348e7f037c4be473b81be24ba39cc0df12f51cd606f89848e5b037c4c6472581be24c2391c0df130d1c7e06f89888e2f037c4c5471581be25fa389c0df11211c3e06f87fa8db3037c36c46dd81be1b7236fc0df0dbd1c3606f88128e0b037c47b46f581be23c2377c0df13291ba606f89908dcb037c47c46e181be264a36dc0df131d1ab606f895c8cc3037c4c045a5958a062c2d2411f8982047a309c38900c90f561ea85c389ea0534283864b018916be30786b70c25138606f85c315bd11ae17b820905690ee67118064817b02f4573829f1585035e2938288815307941dc406580ca269c054808f1355019606b889b08d613844d6828508e601944af88ff03ca0bb418387451a7e3dbc2d744e188d6035c44d847300ca257c33089af057a138473a466181520b344d544e18f161d1c42588fe81af0a3c4d284a908ce134c3c0876f01ae425c4d640d788d60a3c4d2806512be3fe484c89ae80cb02a423589ab011e019406b89ac885b021c0458be90843024418b41b189c23742054c1b1127611ac05489a70892226c13b8823026a0b6c28080870116266c174832507fa07c40f3c0911ecd02a6054889b080a11ac0f8828f20420b6c4d283130122119c33040a988d606c449d8cdf0f161d1c05488fe8363037c35689a705b6266c1fc85c9085a1b7423589af03ce257c17b842103e231ac6e481b10e411ab60f3907712bd10b60f38f2d12bd079e21689af03ce269c23581f111fe0bb484c889b19be1e2c3a38d8a83cf112444d842d135e11ac83a80eb0d7a04d44d6812911fe0ba4142809103ce1f7c3a186fd01560ff42d7442d8d2a11ac15e88ff05da10b42d7c2db13350be606f82f88a9306fc5c644fb850a1d6a235c0df12ed035e504843f134e425c44d89a5127609dc06d85af1b890196032909911363cb449d86ad11fd033e81080e1099e025c1734065934e26bc03280cf1276106c47f40cf8d9203ac6e69069012e026406789a501ae084c1a0441b83ca11aa1f1c4a307590f8680981312042033427d43418116151a191c3e119750bfe06f84bb026a395a032c323134e2674191806505fe226c142901f0f161d1c18381e511fd0bfe06f899d06460194351865d0db6208c44d901f0f160fbc38082e905b6022c20d808704ce0c5c17f8fb2819f189c44d8285203e1e0c3bd8d551bf616bc2a44065851e1b940679069134e2694313806512bd033e4d3828f1276269432782790262189c73f876901720f8c06783408647139419143a388ae0e8a36bc0db0ecd1b5655e85308537037c14d46d3848219e411c416181be058414d461b81be186c1fd87228da30ba428044c581be265a1e1c2991ddd0e4e1c983c2857f0afc2624503857e140a08fc2bf023d159615f85648d9f0afc80245d1857e17421e8c2bf07a11b3615f8da48b830afc2e044cb857e132a271c2bf09c508b615f822c82d70afc0b542b7857e0ada0d9c2bf03651b2e15f8e98827f0afc09f46c9857e2bea363c2bf17a9068615f81a085b30afc16c4327857e0c9a362c2bf1d250aa615f82a88d870afc5b746c1857e23f2205c2bf08151afe15f8ffc8b170afc2c546bb857e2dc2267c2bf099d1ae615f8c0088330afc20c42dd857e0b72359c2bf174d1a8615f8bf08d230afc5a340c3857e030a345c2bf16750ad615f82b48cdb0afc628465f857e2d72328c2bf16fd15de15f8a6c8a730afc63f4531857e2ac215cc2bf05710ace15f82b285eb0afc62042c1857e2b22133c2bf194507ee15f8c1283970afc64141ad857e2b8a0d2c2bf164d03fe15f8ba8818b054c120406f857e0692036c2e71ec1009616d82bf03962c940378c5303f6031404e8ae100da32a40128ca5175a06b465685f101be290c20f83cd01fe05e460840ff8a8a099c78982f501fd07ee15f806d195201bc62981cb164a03145f7809d15c206b465685f105b610841c0857683970afc0368ca9035a031465685f105b63a420d6c539018b0afc0378c53194202845928bad024a0afc0378c531942028459280a315c2373c379406f81be0afc0368ca903f617cc656406d80da06e4037406d857e01b45928c530d160afc0378c5300da2c94062826700e230440bc8ca5070219b2062c06f03520afc0628c81021201bc01d87bb18a6290c61781ad194a05e45ba8c10835b0afc0628c8102062ce4084806f00761eec1188cab00da2c9452185270a6206b40b490511cd21ca464d83510581031615f8c53031e06340ba8ca515c23c0c608406d857e01bc0368ae1057e03140dc8c52818b0afc01d819102ee329460880531e2e404c1e9406d857e01bc0dc8c530352) (ReplayFast.packedGroup 6 0x9be13a896912da2a6c17788ee84cb1d0c37e80ae849b0a04177884502be364c0bf4185868e0e12096c2db12c901ae1a283da80a3006c20281f11ef206c200dc6e100a227ac00d9099118611cc096895700d625bc175817e80d7006c0c2824d00d61b84096895714564264461805113d6247c4e281e5088206c2126c63f0035061600d805113d61b7c1f984170c4a061426489c4830b04b44ab801b21320614461423789120d14032412d872a03ac02889eb0036426446184730dc210d416d831309a61e2c3a38701014b017c14080a5060e0244069c2e9025d006e4f9812d01a604c400d88c283e70d141ee401b83e6255c02889eb0dc2407c3c587470f0635543bd891f05ae25bc17b82091412006c12081c913e107ce02889eb0dc2407c3c58747108a247a096c0d501a602e409888c300a227ac4f9901f0f161d1c096896f13c21b8402889eb09ce255c50488fb13e104b637082d7123d034e16d81ab00a21b7437089eb062608dc12688c308e6134c3c18d55025a02e406980c71cf2255c075812906d620fc247885b11f6215a096c24d1186014436e8237035627ac18986e10782126c0f98129025a2c6c06c845f01d60ba41eb895707be09dc3b5809d19b507ce1e0849d0356014436e86e10132049c5d987c32065049e09381f30682170c247858b05f1093602886dd046e06ac6e780cd07aa03840f98340846f01444f5841f177e0fec1f789b2830b1b843c1878b0ef61d1c6738845123905fe13b80db00be07ac7dc40f180ca3d6c1c340a78cce09340f640518f5e1b840288135003e414c77390711d8602e422a876707be04a40308091014e0f1437c89df19fa162416d89c080a3217c00f80c702fe00e409a80f100a2021c1924051826a007c01c807b0b0a014402f89f681e3007c07882730a020ba406380b9026a1b8422a84d90ece04a4030858508ca29cc0f282db07ee2412078c0f1003e031c11b8039026a1b840c2845509b21d9c094806106d616143be8a6b07d60a144ea418581e2007c063817f007204d4077818520ee09fc13241858a0205fc17c81350976007c063803901d609bc39340f1803e031c0bf8039097604d424280f1030a140417c80eb0e4e0a34137c45b0f3e1614137805113ee088c50b81711431061609a80f1090a007c063817f00721b8483b895704ee0614132ca1d010e01420c2c01f026a12140638039045e1a04329808700a2288450b8185143503c62428711097603c432985d0846f18940bf801f007202e425d813509ca031c1198227046e1c44242826512ae03ac247845b04dd099637080db04ee28740438051107e3a0442d4051804201441924237803e089c11980c702fe04d407786d9072a08dc17487c10a021af40a887ff04fe1aea11bc01f007212ec09a86e1046e0f7c2db84df07a61d9c7cd8264846f021c11b885f062908de37080ef025202441e980ab04de1bf413f8ce082ff007c25d81350dc2114c23084590c9a137c743812907be024403d82db02fe189411b866b0db21ac42528f9709c6077405586fb0ef640c44f84265a16a255a0bfc03908c204a406383d30dc203bc13286550ce219cc4ab8a9904ee16145ce8b5b02fe29aa132c0c70db213f4132862289fb1184094827f0cae13f4283865a8caf0b6c01c836b05f21ddc587462384b6195c32c8a9905c601c22dec34507ad0f261fc83c88b4b01742d245a789820f02188c3110b0d085e04382168953119c25442ff811e0bfa2b6c03d0b4d123e32a876c818b0534062435186a2123a19cc35106710e361a8856c80cb0e340324385870a01921c3c38700c9103e207806486e70dcc032437586ea019219bc33700c90db61b6806486cb0d9403245638ac601922adc55b00c9157e2af80648abb1574032436f86de01921c1c38300c915862b0806486fb0df4032437b86f601921c0c38100c90dc61b8806486ff0dfc032437986f20192033c06700c911f623e806486930d240324347868e0192244c48900c9081680f847301b609dc102459d85b61d2a278c62315f9104e2ce824f849e062c20942139fa2180c0db40e781ce084a1b4c4571f610abe2ee8166816b118422a868d0d6e1a3a038c30b055e379201bc037019a00dc2638071020a0f02038c0371a7209ea01bc071098e0da41bc83750d0e1ec476c80371bce1b9c36686451bca128405a84f1053619cc28244f1806e3b643d8868706ea0de41b48de70dce1b3405a86451bca13d467d90611f1e0c5a05ac6450476090c6f284a109e2376c3de82631b2e02d425184f50dd216f43b28d8e8dd31b7c08a84de8d0f37846f3868684ff255c461827704fe1ba21adcaa906aa0d6c5534357987230dc1ab8aaa87130e2403287b90f761ecc55b47bb86aa0d6c55a47b9871201946318ab906ae317a311ccc506b232f22d3c3af0dcd109e1c48426881b1034032459b9686298404e8b0889230254055448b89160192237c5a70b35116e09483c100a6124218ec2fb063a188a222c44508de2f9422d8a8a8b532eec5de85cf170505965df85a9179503e60b2825701f10b2e16586128f6f23a403244a9895237623d9cc5d06b2318a1cdc6510aee0644320407f80fe0e6a1c5c38b00c91ec66a18de71c2d1ebe22488c28f5b08c43e947ab8aee29943608a7514f629dc2ba85d90ebd120e24180708f53))) (q (q (ReplayFast.packedGroup 6 0x11d4076c0ed02e205dc5a140ed80da3dac5ab40a180da05240d4816f01420e0c0c080ed16b506060a480a1070606a40c180ed8212377a050c1a9029203b40c081830d0215bc0508b43030e0e341bd8b81005e147c21b871b0e060cc407e84b6830f05243408b430ade17242fb85eb170e2e242b98187073a3b6425b418782923494715802f165a2e040818ddf06f502860a48181035203b40c186810ade05b45a58187003617dc2f58031169e2d442b98d2901423b645a48517073e416c3c887791a5e0eec0f5861a81430284584804903ea0dbc6b28764830f17542ed8b5104522d3a0c1c16f1b422d120c0c1a900da3a22076c1a900da3a240d4816f00da2d6c0a4868101da15bc5b040ed829206a40b7806d16b61a045ab80ed0bee08a400d85d516cd03b60a481a902de01b45ad8681167e28645ab815100622d9403e85db003617ac5b3857303020a6c076853d20a212fc5af41819432040c0808b2b0a7a00ac8288d25073e2d7a0b7c06d02de2d5c0c08b3e82df05d40b78b4282f301b4485410f80da052433f890a81bb037408741658ac61a040b2801a806b00d40bc8101009611320bcc0350a4e14f42968675053214dc226406d82923c0c0a485411a660524261806d072a180c75b406d829201b40bc81830986286c800815680db05242a0806d168606445be81871e0e299a0c9c03101c601a20c8c06d143605242a081bd1e463c1c0b384c304fa084c82a406d8292150403681831e0e130a0c1c1bd029101b60a4806d018601be2fc839480db01b40a481bd0a823c1c2cd8183030229aa036c1490a82419c0bc81491e3e06f42a0814f00da0ad43e082df0a4614842cd81eb03c21c140c186c680db05e40a48f1f037a166c037818300da29ba0bccf030293064c0f18191036e05e47da81c7006201340a780c300fa00842158efb0291071e07e81c6817f00c405f41c7832206dc0f181791f6a064c6cd819103c605e47da81d101f505e60bc816d169901b6028829f00d9064658681c706b2064c0c884231ea606a407d4191838e0d640c981910352366c07d419186b2078c0c9839b035208c43d5819117822f145c9841716ed071e0c981e306b22c34118829503f208bc3d281c702f22d645b285d9082e06a45aa4417854615d43af41c797822d8c5c981a916ee071c1518e2509ad0d6610c8192852b2da40bc8bc483f3197c0bc864083c7064c5c281e316ae05cc5a18b0d02e62d0c0d48b6d04622e2c2878651170e15d4353821916f61b2c30b875f058a154431541e39436064c0e881e304ae03ec0d481b7009a3bec07e8149829206d20f1c1d10ca2064c7828f0d036e2e2458681a904622e1c21186cb171615cc3af41d18326094c10c8f05036d064e0fc81d1170a2df40c981e314cd07460e8902883f307e42588b9d02f22d6a0fccb85052a2df20f1d02903c6074658681d083c740a401a804d00d207d42458a1b1e0a038c5ba41d1a05207e40c781d1006a05e45ad804d143a01a40fa848b03c607e40c7817916b63c1c0e841f9a0522e740c6817514ea2d8c0268167006a15140da804d144201a40fa837f03c70c6c0718f04836b078c0c2c60f003503ee36180d985660142036c06d141640da036c14f01b20134018807d004201b403440d996222dec04e8a688197158c00d40a58aba0612028c0a512da0d6424286ad01960144496813503f102961ac843f0d5a032c1f5840500360b3406c878b0e02029206cc0cb08e639f2052c0cb0d5a11cc0f58747036a03ec06c80a487d711cc0f582811ba21dac3c1878b05d2355438080fb0fa203643f2401783d60a042008edd0f8a1dac3c580d905d21c0400b812e83f30a040778655051a07e450e83cf8a6e370a0f8c08f0e4e03ac1e7865313f5014635681f1011e01420f8c359087e0fac00d81f112d2032c236805104ee007c05c8e791aaa1d0418388010da10fae00d82450e1e0fac4b682f90a010fae0658405192a37421e2c08b010e108426a435986b21ab201bc385006e01921acc0cb06b225b44008973070f0a1404781350a02006c16d808701160ba40f8874b064a1f7c1fe80911ec90d664b982db0e96032c2398f6f0f161d1c1428359019611cc7b7878b0e020fec2668051125a03ac174812f0122412c0554359a0960c1a137c47d0b05032e44680cb089225b2096c6050ca5032e44680cb025a0f84099c28b0ba504b602e84cd0d5a014409683fb20420a3c0488817124d032e266888d0d5a0144099826f125242644958fdd025a1e041478cfd124e03345ee80ca866f1824329426f82624032099d097111904b616d89248197122c71640a786b20e2a028c0a700a20a3c028896d0196259c6728dcf0f160ba43a384328197426402840a785b601444b680a7025a258420d80cb0c4e0a3c476412da12e0142053c96d09921e2c3a380510fda10ca028c88d00a225b402f820480a325d44b680a700a22232053c12d058a1cdc44682cd12da09dc06d84730f8a1dd44b48ce51b8a04cc3bf878312e61cc43bd864f014d04ce2338132825b09bc147888d12da014423980db04ee09bc26087c508fa04b421f80d50b063ce4312832d066e0e1c4b88961095a407c37883fb09290e1e4b680db04ee1f1423e8d4701961e0c2648962825b11f4260896d059a25cc6a38783099204b213fc2db008d) (ReplayFast.packedGroup 6 0x2763018ad880b32c8c04e8ad880af295c552816915a900ee02b845103262c340da8ef3035200ec786854504c205d42518581176100ee0c98b0d036a06a40438ef30a8a00ec02b844f0712053c0c38f5303de006c30a808f064a045408c823d1a0a0bec18c801c80af056c58681b5032606a478681b51df6016402b861303220b6c7798545057e0e240a781ef0036069c231870b093e05d41eb8f5304c2284c16e830100a20a8c0478182834f09ac13481868327053c02185690a6621dc58682db036a385c2a280d51ee218e4682828882eb184c0c882bf05960adc0ba41878566061c028419186b60d5a0c6c7b50bea0e3a0c4c5f31aed02ce0c481510165036602880d90551062608a80b302a603ea0bbc1df0c060e2a06cc17701b1061e30982cb057e0a8414f835b184d060e30d8a3c83031a0434183890b560e2a0bdc563081e08da029c0530c2505e60bc815d055105e6028815d02ef05dc607417182a6054435f8051055205c40bbc2a1053e30a20b8c15302a21afc0288c0f055105be64282a118590206040835f02b905ae0ef84f107ee0ec20b3c2d100a10596047840d00360ff407f41598b160c7208fc08f0035037626f80ff08061d9a002c681000902fe008844c80a7100c278404d8752183400d40338372056430285f3006601345a88bc3144a06240b9818b17422d9c05f8a788067021c0df81af0372056430486050be6014c01980dd16a22f0c51280bf02e62d9a029c0ff07de184c029806508be117422b8349068a3dec480809b0b4a2b142b58a6280a70cb4244847d13723dfc25480b90f320eb400e404d82b21814304808b010e20a4026805300be2274245816f0619013641481590c1203fc2f98605037206bc045808701ba013470e8165068a047c02483da82cb240c4d88765077a101a026c029009a3c14728825305ce0b52029c60901fe18140dc81af14ca27dc53a8a61074206240b98a5114d6298c0a78053023e13aa019c1590c1203fc1f786050b9206e40d781bf01ba00cc50b8b4f16822d3405f85730a6a22e459f81fd0f2100ce0dc81590c0a03740df80331782288c0b980bf16c90376721804d01b900ce2e485190ae6164c3ca8d230f221de469b81590c1203fc30281af02ca2ddc0b48145162e00cc597416587de0d9a0acc1b9004e289c5a98607178e06240b9818b17462dac05f8a7c8293115422f8384823f0d14036808b05b60d040a4811f01e201a408181010782118c26386730039052624584890901037604580690ba6033424580dd0681009e013803481770fdc2008738804f06fc5e58149028203fc0dc82db035e2d4c5bc8575017629f40138631021e2edc5e786890b4e3dfa05dc149003602ec58d86f30092373c06686650f3205ac09340bb979606bc5bc857503722d4c28c82db0292006c07f8159179a182c0b48ed90e562edc376883b017505662f78efd178e05cc5b5414981fe06fc1a98bcb0bae037c5e340bb8a320e7c05d40ff977e03fc5c181490ca503fe0a4816502b2358407f86dc82b305940a486d901ff05645a58171176a147c01780ff0d46069a0b2d073029300d40b281710292287c0188177009a39440b1816703ea122c0c9831a82ef056470a417182e203b40ac8177018604b45df4177837e00d20bac2a100a105c60ac803d02e205dc0ba81f482ef05640b88bb91696287c1bc81771c2a06240b18b7504ba2e6a0bbc15902eb013470a417182b22d2c5dc818b14e505be1a4806482cb18145df4159837200d20a4cbb914e6109c5da410f8a321a9c38e83b681db06bc01a40b18d360072050c615003501b625d876709bd00d60368035021e02840bb80a316c1028601a80ed016208bc0508148821f00d407680b1045e028408781498292014410c822d1fc5052605080b1006a03b410c86ca821f00d4076806d02ee043c5868b64821f01b40a4803501da02c41178b2b01422d5432f8231043221f45b48b5916be145435384310546185c3178d530f3502c601a806d016205dc0c68b5a816300d40368b5702f62df201ac0a1029205c400d817902b2030c293803502ca3e84058810f03de012c50d8321171905960ba8035029202840ac80c30a4e05c400d806d02ca10bc0b781810cee2e320bac03502b201b45b28b8702ea2e7a0c0c14902f205c405081590186149c00d81650a7607141bd842f0cba00d4036816f0ca22d5c5b68b7d17162e0425b85750a2a1a9c1238595165a1e44111821f0d96080c5bd416f8bb62d840ba8b9a806b02840ac80c302f205c400d8149006a1a043a68fa102cb16a45eb8b890bb62f2201ac0a102b2030c0bc81710036052401a83771f420d4a01ac15902f2052434280350702059201ac149014205640618179144e00d20acc171003607bc586816f02f200c40a4852102e2286c5be8159170606041c18b8d0d0214942b3418182e2100c00d417994ce0e540b8c0a100da17240bc8a6502e215dc5338a6302ea2c345358a770462086453d841714d105e60c181790062061c379818100d1061e0a480a10bee030c29380310ba217ac0c385630cfe19c42ac82350a6e07d20c3c1871af200720c3c1491a520e0c2438dde82f301b47448b0d0b9202840a08b79179605e41188219179e105c5ca41838292180c53e80b1009206060258128814301b405081a902e3)) (q (ReplayFast.packedGroup 6 0x17c0004189824a02ca03bc5c900ed006e0c4801a853b0a747f241598b9216aa089c5c9022501460ac805082ef05dc00d41818b9206020bdc17b00350b9e2e4841e806700cc00d426d84da0142058c0b100a10b7e2af801a85730ae4028413f827e014216ec3f300a10b662d7801a85ab172427042d388d601420aec29d02b90b4614e859e840f081c02842cd8b92140a165c5c100a10b062d1801a81cf039c02842b788ee014215ac5c908690ace02882d300350ab615b8050855710ec02841998332006a154d03500a10a7e3648050811b023402841a38346014214acb1300a106860d0805084ff0b64028427d9e4a01420abc5c902ad09c614e903a84230844028426b8d8a0142134c31f0035097e2e48d1284bb0a7481b42538b920cf2124cf3500a1091e14e861c846f172484a423594120142117c2cd003508b672780508453376c02842238756014210fc30f00a1085635f805084273f8c028420f9f56006a104c5c91f29080e2c580508403172439941fd8b923e120fcc5c91b8107d6796805083c715fc02841d79b9a01420eac29d0b89074634f8050838f1a7402841c58d3601420dec3ff003506de302801a834f180c00d419f8bfa006a0cec5f10035066e2f7801a832f17e400d4193855601420c6c2ad00a1060e104805082fb172436c41798b921b7a0bac29d05f1025e107805080230bdc02840098022002404b9093089905a606683d4829f1c84028414d8ab6006a06cc2b301b105162128f28821f233c0284079810e1304212827100f21964193817900a103e62e486dc813b030c1558418812715e4821403d807a0dcc1ba804701f200f41b9836506ea0dc4023809d008e00f41b8837506ca0dcc0498047007a0dd41b9844506ca0dc400d81ef021e023a049c0930c12111404789f9021f28dc514818b13f503e63718337082502763298609012708540478a4f09e62842047c25f1a9900f60478047021e0b6c0ef809d00fe03e401e809309ea0fa429780c301aa34b4120875b08aa0aac1b5812e81f302740878047012613bc1f48418813b01fc04e810f1afa182404780f902e20b6c0ef8047007a0354121847f09020dac0c640f9821e182404782db03be011c0a283cb078e0e64810803d00fe024c6ef84ed09ea14bc07c8325062a045402d824308fe12041a04145808e01fc0498d010a5e1ae47cf82ad01aa0902087c08f075e16aa06fc52b0125023e047809d8a5e024e01e827e811f351403fc03d05b60ce203cc655003901de00d83dd0752136c20f4075881e006a023c2db0676011a037c22d00a1011e02182db09ca385a021c2db1c2e14cc021804708fa160c31c88770f6215a40a6843d161a06e41a0808701d20d24194806f00ea0074026861117b501d66828543051101be16d8e170a66010c023847d0ad205342c1843d06820d24043832901d206e4586863913421ec443e8ee900de04bc02d87a704d64074026406f83720f4c35a40038daa2aea000c06f037201bc00081bf15a5000606f8aa500de02742e482c100062b5c542851d0d4e15d4677810f0f221d440008d37033e0a741508acb00ea2a5c0be81d50bde2b5203ac23b04c203e427c87bc8007000c06f8aa480af182400d4003811e2b4c03f8575029e2a1428c81690a5e000c394872b1a461bb40a28a5d08721a242b6839d159e164c82d85d715aa2b64568867709fe060a001c003029e023c569819700f21c6403b809100ea06740eb8057033e2a5c5658d17053a098400982270c3901e60478ad3029e2a140a2822714b901de52b82c100ee0a840ba8aca80ef15c40478ad3058201bc0ee89fd1402067c03b8079058a1a943548e8d092d000e0478ad3029e2a140cb82c115820a8c0018051033e0acc0498a5702eb04945354169811e2b4c5668169073e2b3c0378ad90c1202720b4c14f150a2b34017808f15a615d469285c90139053e0dc806e811f01bc04e85ff15b101fe0b4806f03722b4c0478ad1150a037c55282db15b2053c2e485cb0bae2b54567807f032618fc0ba419393fe061e2fd805082eb01bc16089ff053a0a841518acb15823c9c36f82f9079a1364131414f811e2b4428686a300de006c67786090f2a069c6918689028a297206fc1af00dd0276329806e811f023c56c867700de2b6430286de811f2b640ba808f003612e40378acf08061d9c26e86b715a6173406f8ad480df2abc0c9814f15aa061c567806f15a6173c04e801a80df2abc0c9818700de2b3a0c3c193029e2b5455785d50036061c2498193033606f47e7419b8326053c56a8ad3155e17540d48aa503262abc160814f15aa07ac0da8ad7044a2b040cd82a3066906d628a86a70b2e33ba0c9c193159e124c22286b5161a3bcc0da41a7959e2b4456683550c2506460c8861283271114586844515a2064c55781eb15a6176400d82c115b217c456a81a70a2614d4569850d0bb20b0435186a715ae06dc32e85570f1e34dc0e2822515810716160819b03522a920dbc01d15b1069e5698aaf0bb2006c56c85f115aa15cc29a81e10a1a0b6c0ef83bb0b761e743c6859115a60b043538ad7040208940d48ac103362a920c9c17515b1061e2fb8ad88307092456c414f955e053c2f6839482eb136c535414f829e2b3a0b4c6b715b1053e557814f0bca0e520a7caaf15a6176c00d85eb15b1) (ReplayFast.packedGroup 6 0x3bc17180fb008205d407581290de61b0403086128013001426381991f9210440a08799044e38045ca86cf054606bc5bc400580de047c002843f003a002c01382e5007a0022005c0050016047c03780ef001a005c0458087004a10fc14d802b057a0074260842502ba09c402f8aad15d60a8c1288ac6805701bc07784c1084a10746ef87a900d2013c18b847d04b10096012811f00de03bc002800d002e021c21f801d0016130421286af047200ac809834102ba0a0417c816f1bbe013c23e8262805701bc07780170116002c123801300d20be2012c2db023e005c002843f003a002c26081b91ee206a411281eb0621005e08f8005087e002c03780ef002e0094021803f21663d12012c11f000a10fc00e806f0016005c07782390306134459b8beb0056130410982a9010e00940928793164630b401f805d049605b482f8c4f037e323a01fc2f900dd009603780ef000a002c04380170d5e022c18b86f305f1005e16d806f01de047c154808b087e268414d82b701d60394008827d053e09041ae81d30c9201e2006c2db001600343458005002e2684350802b00de03bc0a084c100be07ac0d68587083a16e47c581bf034a07ec2cc905f0049005e037800d0502072a006c005087e00fa005c0d50009002623e8f44800b001418f806f01120c84002c00500de047c02f824d040a246a002c2db0012047c04f8005129e02c449f4005813e00340058004801b01bc077811f002a00343f7806905b601bc00b83eb02f624f2002c06f01de022c0438341000a1bcc0f5806f0502047c18b82e9060e1d147708952800b022c037805f0502000405081b9037e00142658a91142219f433d8d4d049d0016037805f036e1a0c33c80050bba1594506400580de017c002846f0d4e2a845808173151d0286037805f050200040f581cf13f619cc34186790d02111c00181bd0dc5002e0f5806f00be0a040778013001601a400080a101a2073c33c800281a301bc02f8281002603bc00580690002031c0dc8163000a0af41544005800a0f42050c01300de03bc0058069018e07ac02f81bf161a073c29886d3057a025a04fc0a1057a002408f809f046a27b204fc0a1057a08d416d809e8143002403780a101a2047c4f640a180de0284068d01f0f161d1c7ec806e81430b6c1468655022e01bc077811f050207ac17c81cb05ea377c0db848904da1a341688fcc8013047c05082db00de0344004808913710026037901f0f021dbc7fc800881a301bc068800900be2252068c11f13b902c6044806e814327bc16d865d013f027c1fd874a813f0fac037408987f60faa042c2db00de0c4c6d340599652099c0928322807f047c00e400980de0a1432e811f0012016400e809f05a6022416d808505a601bc077803f0536290204fc2db05a6047c156801d0112045409280a10396290413d8c2d16460b0c1d382fd191e324427f81d91926321c3538910811301bc077829b17450166037865d050a047c0588059013e0454154808b038e07440438341062a034407e82b1011206a4120864b020e148c02640d18cba071c03780e5014203440c6812f00920be2072c011029d028603780ef0535027e08f80b100de03bc5d1810f0535016603780ef013d002632e806f01de0164004809f93060a7c14d4009823e02c40e3806f01de002408a808b05520dac0eb809f031a0a6c068409f810e0c5a02cc20305a601bc142865d01de047c00e8009022a0aa4045836b024e01d41a287b501ca0f642de83990042055402c81b903363c3414d8c8d181605cc5f54059822a01bc077805907060a6c0508b0d05c10166174809f00b6016478f80a1076a184a0aac3d900de03bc010834d07ae127c19486190c6a1d52093c06f01de197403082d3050a377c03780ef05360002004c06f01de009c03a8fa7001200c419280990899027e6358abf18b6027c85c40a788ae284452380a7149d047606a803d1e71043608a85bf0239042e043832908560d0203fc41300ae0552037c07f0e2601bc03f9099098901be16d828f00fe01bc35181690cc21cb41fd8e410f061dec84b83e10dde36ec3a4407f85b601bc03f828f0626408404880cd064e22dc245407f85b601fc037810b114a232443d84c9045e0bb43c582f3118d042e03f810b023e232443d88890332131c11782290446079417788c70c4a0b1c1f8410b8022078c464407f85b6229403784ad07f613243c5874700fe1f6c0f5806f10f6231c7f880e185d20f1203fc06f09921e2c3a3807f00de12b415e823510f61cf4444407f83d60c2413a888910f60b5c11a406f823e22f484b832d019a04c4198810b09160a3c26784c702d20f8418d9021011601fc08681b9035e065403780e1036e08aa070d021051e122c26784c7066204c403f87991b9e05ac070812682d70b6c08f801d02d501be16d8f0b098e047c6f8821d1a4201bc1b581df066a0afc0c882bd0546142431043358a4614b2086c4cf098e0c6c08f801d0219065608f89db121a06544a3433192aa4082196c0cd064f38b48108049099e131c09887991b9e0a3c09390208643047c4f7431f85b61d2c11789ca863b0b6c483431b823e1b6a18cc2db0cc10c3e16d84ad09561c520e1c2db114906f616d81bd03850c36082829a8603377c034834907090bee63c85870d4e31d217cc28105ef)))) (q (q (ReplayFast.packedGroup 6 0x1fe2a7800080f30b6c45140758b6a0002037c5e1000101a60f4800080af05f4000404f81f20002026c1790001012e2f1800080930b6c4394047885a0002020c2db00821d2a021c2db1395010616d89cb00560b6c6ee83eb137d00fe16d844f08aa020a015c00105b610142e38135005500ee31680008057000416d840508060f7c03685c6801700042c1843f0c8e3e62002c47d1e710006005802b07f60004037805f08e60014117830f09a61e2c38080af0047078437240018046000400286ee800300ac03780010c4a04f4672403381ce0d02011c2db00de00ac23980010c4a0014011873f1372191c187813d09a5008e00286ef00de00ac26487831aaa1dec0e480008037032408a85e6801b0b6c7264003a0260daa000c11f0002001436d400180020014037830f001a018400184c10036369c39782ba8037000c00d827301aa090a001c01b00020034001806f000a11cc18784d30f06008c1398243017200ea011c2db00de018408f80050176008a00dc2db00020034001806f00c2047c00280bb061e011c57a801b0047336c15d80db00661cea00dc2db00de11cc0028001061e134c3c1800d0006011c57a801b023e02ec03080231aaa1d643c08cfd01de09cc26887530582144416d800500de1d4c030811f01761c941978a0506c6063c55a403b85b601bc0308d5508e6001449980f501e6036c3a98033865e1c9200dc03f0019000e00d800d001601bc030803f007600cc02b803d033e146c57a8002807f01bc0778dde806700cc01dc2db00de0034030811f000a02ec000830f02361df4011824104e60a5a019c2db00360004006800b00de018408f8005017611cc18784d30f0635543ac8057007a067c57a8003065e0d8c55a818f0575000e00080050e2e1bd40f0800280370b6c000800d001601bc030811f000a02ec0778ddf15fa00f4579832f15ea006c38b81970995006e037806101de377c581800515ea110c2aa871e802f0dac0eb400d80de11cc0028001061e134c3c18d550ef61314137872d001a1d2400b86ef0c4e04da00bc4890196365a006c2db000a01bc7be866080170b6c0028660800301bc000802b00be002a000c0d50001002e00080b9001a0212000c199098e08a41d6800b0036000400b81b90481005e16d86990d2e06642e887570f62005c01d803302ea00fc16f814d051100fe03780ef0292184c0188069009204ba019c3a3006500ee03780ef17da394401d40339f360e1407582df001d005e16d81990d321d5c2e8822f098e1eb40ad8269002e00ae002831a802f0b6c08f806f01de0b1c00283130dca2b7439a400183320eb434c86970822131c114822f00de03bc02b81a7033a17443ab8001053612040ad83410512058432c8016800306641d68699098e08a42088057033a069c0058697047a0004012c175016500060cc85d100de03bc04582e30512196400b8f1100be000200dc2db03320eb434c8697094210442638229023e01bc07780611bbe006c02b81df0ba21d5c0128001801a0002012c2db023e08bc263806f01de0a6c3d681cd02b60d44300401b85b601bc0778ddf00c2047c00280bb001606641d686990822131c1148023017a08ec3ab817504ae06dc03f401785b6047c0c2854b068e0d2c0ef400b80160036117800500de0a1c377400b80de017c16d800d000201bc0778ddf0016054c0cc83ad09420f8c208811f000a022c04381cd0de601a4027820f0c36004c121812f0352098c1bf8c8b191230ac0da853880270454192400d85b6002c0a981990822131c08f822f000a01bc077825104aa04bc0458087001a120410c836b0816186c02b811a801b002c12a8251025e054c8098584801706641d68697098e08a43e5808b002608bc03780ef090201a426882f68013189416e400580de03bc08f8005045e1a8c004829b03ea03ac00582e9025e0c7c04881eb11c20b42005c00904e6002c048806f00be07ac37f400b85b601bc077811f000a08bc004829b01d609cc0978251001a0b1c02f81eb1f720c1c22587451a7e002c037811f000a0c1c13283df0e8a34fc23280b903321a8c06283ad0482056c134831f09920f9c4e9400d85b603543238772801301bc140806f01de022c01f80690096002402480d280130b6c01f805d0012077408f8005045e01bc0778949058e0c1c2328fb90e8a02e42258d3f0372090c005c62509f6050a004c2db000a002c00481a9001a1ec40f581990d460bd46258c45183e145c2ba8cef0f221e5c69b8571058a0a841518c43187a04940ba8261163a051c5fc400d850201ba005c06f0502002400281990186045412186450c6e002c0d18087098e05740f58a308017045412180870332030c2e8806f01de022c117800b068201a42159013055213440ea800100c2053402682d90d6201d4319400b85b613dc263808b0332174404383150472252413d80c3023e08bc03780ef00260d3c3ab82b303ea064c09786f306d6020422784d1000228c40bb80a3147d002608f8005045e131c004821305ba089c076826a801300240028d7500de00d40ee82730172086c0d780fb05d2017c2324009800a35d401a82db018e002408f80050332015c07f800b02a6089c1a083e3001a00cc1a483fb07ce006c4e9400d80de03bc6ef82f880170b6c00481b700ae00140d78cc100de) (q (ReplayFast.packedGroup 6 0x196007809f01b6377c05d4057801e027c0ce80ed18cd014e032803d071500061c585ad000237e2024c00f014600c60ac80fe802f1034036400f8632003c0298ff3002e034c0188319095a03bc3c58747108a0c72018c0310262070a00bc053009200c418c86a3011604540f580e70056013c0b6819518d6005c0ce4053826a00c2024c031026a3fcc029802b06320fac18c82bd006204d405e84ad02aa0bb40244053826200c601883190d4607ac027816d171900c625d80dd063200f41ef8053016200c402b82bd022e007c05981eb05d23f543598651060a18a40dc87430d221bf4784908480af167418c80310976084c02980b108da02cc11a82e902fe034a029c47b023a16c2018c59d20da070a016c6a3009d009e049814b019100163518027005a001400e81eb01c50016018800513d900c6141802d8db60016016803100a6001425980a1097a1e043b780cb0d561a4c23887830ef61b940f682d311d5001625980a1006200b401386a3003a032c3128627000a189405084bd0f161d1c0f5818f189e0c1c64781bb05d202cc12140538966028401884bd0f021dbc01686a301961a5407c86ab0c4e189400e8005800a1bd2018c921005b00b408f8069014212cc06584c90f021e143ae87a3010a012c2d989d711c216841d280911ed20e440f9402d8196028425984bd0f0a1e8c03480e50095009e351802d0d46036c0b68026805b036c00080cb003a027c00284b304e600b4018805301de1e2c3a3830705d201ca029cfa913d900c6000816d18f100b636d80010196007404f800509921e0c3bd872d04e600b4088869305a61d2438486ee805b189c37740278002032c00e809f000a12cc2c382fb18d60af401e8159004e086c07e8310804f318463c8b350ec20ccc01687230e3e1d3c38381790181001606a8005026e3322006c91b096609cc0f580ef0f161d1c183800d05d2373c43d400d89660284077878b0e0207ac71b400182da00342918053046608c4018801d00ae18e426080270186001409d800080af003402980fa8063003402980fb001a014c25a887d00ae1e82002c159007a0012013c529025210940a6400d80a6015c10e8231001a036c013816d0622030c15c85290af60322013c1af157e31c40c58be6801b014c119821d00ae01dc006846100a601f4186829b004e112401881590cd2019c7a28169014d01f61458077001a096c06c817100621bcc03e831680ef014c08480772166120c094835106fe00ac6628cc901a202de0b68c6a80ef042424180f6801b05b40ca800d0202040c0828031043a01dc29b80a7816e151a03bc4991c01003601880530de61414119849908ae1094214849f025200343258301078205b40a7807680a7190c33c867b0466029c09e801f00a5029e053866f0cfa19e433d83c3079d029e3218231051a19e433d867d014e293c51681731e0a28ba053c13d014d014e02980ab82b202aa07ac5290191038e0b68c4e817705b455b40ab833a00f41a287b6804b0d140ce40098012010c12281eb004a05d40bd80b30e86007c37e885300f102a6263802b010e0f0401c8041808202aa03cc02b0116021c21080aa804b27b41228025003d010604883248013010c00780091242023413c891b03d600ac09a801f0a02021c01c82e903ce0c92004c00900f209dc0204079801201e422489ec80f3050c3a186fd0e82355400481eb005627b446381350dae059424889d680130bbc04681eb04f2193c05487410e861dec37e80f5213201e423c8387001213ea03cc02b117a04d40b284911155010e00781eb005612ac02182e905d601ce10a83c4808707ac01581b10332010684c88c6801f1674020800f03d600ac18e82ef0362425c0e140419fe6167483a8042801f010400781c308923fca007c0d30082003c0e1403383ae043c0c480990065003e03c8d390162119c071813303d600ac2ce848d0caa0a4c066863f1b2e0a4400784c7099a01cc1d6804d0b1a12343df854d030901e60208079212e1672020c0410b3a067c0d180bb00560faa0d1c15901a61224146863f15321efc2ae8561061608341d6419f8b3a034c2748042800311a4000407780020b6c03b415985b60564000411380020b6c089418185b60604000419d80020b6c173419b8726000206ec0dd000100de16d803680a7014c00040f185b603c20ccd0790001065e16a8000832b000416d82cc83270b6c1654191895e00020c7c3c90001063616d8ea4830b07dc0004183856a00020bec2db04f50446088800082f70b240004179963e00020bbcb8f0001045e16d811682df1054000415782ae00020b6c787000105ae852800081070b6c0414163868600020b0ce8b0001056e775800082ab154c0004139827200020a7c25f0001053600082db04a505261b08000828f0b6c11b800082873fac000414180020b6c104413d85b63dfa09bc2db1f0504a616d82010001049e16d81fd0001047e57880008237198c0004107933e000207dc1f9000103e631e800081eb35b400040f39cf60002077ce65000103b677a800081cb154400040db83de0002069c2db128503462ec80008197163c00040c985b6142c00040bd85b6227205dc2db137902c616d89b8815f0f9400040a387ea0002050c3f90001027e1fe80008113101400040858bbe0002040c4030001) (ReplayFast.packedGroup 6 0x9840028262804f008402680eb016604bc0b8809904160d02010c04d003a03ac06d802b003206745258c6b04ce00840cb816b009603bc3bf80ff024a2ca40d78c3b054e0a940ec806710e90086001802b04ce2934263812f15b601ec0ae401d800603ac015808d0066075c008812b033a0244103805880371d8c0284019a132000a004c07500a5001e206800a8007001c0018009003604d40ac800b0042006400e807500ed008600d81350012000c0ac806100c9006e0d580290006009c25d80dd0226007c05982e9007202e4004806900360084030809304e602740638655065500a60018027003e00e405c800900d202040278063011e1dc4043803f0dfa0102013c049000500260018081089204c40184003800603b403e800901b604d40b68b88804700bc25383b6801305b4001800901b606740114009811200a4013400586fe016a000c00500120002021c0050086000202cc0590001029614e8000801f168400740a387d60002050c3870001027e3b58000813b00142f4409388ca0002047c303001d02160ad800081071cf4000407d800a04e203bc3bf001d01ae0a4800080cf1bac00740638b12003a029c11b001d0146083800e809f0cbc007404b8956003a01fc0050fad00ee1408000806f0a14000402d84ee0002014c0af001d009e00289d080430014459401d800a22a200cc005117500361838000800f00144914003800205b400581eb081a006400e808b032a001c1a2800d00a6122c01380030041009e14d84d1189d0086000800b081a05b40f58019003a28ec003800d171a0464043819501160c54097801102ba0c4412882610d690036005840d00190066003800b081a02ac006c05d001e001400081eb0b4227ba003c16d010e06540058381068a008400380e901320c5c02d80131e3e009c0068018804f00041a2800b07020264074805b03d610340ab804f147500660ca83170186006411c4021811606540058345081a0df401380910026008418a831702160c942158d210a7a0464681861f028e035c04e40138072004a013c001001e00140f588e113dd003604981468017003c04f802d001e000404f81eb003e05b4635804f001e0004005801f006a04940f5809f02da315c51a809111c2022c04c800d09460e5c013829504fd009e0078001001600d409281eb013e05b462b866d04ba308a006c2d1030d002e045800f013e019c01385bd093600dc1cc84a3093e01ac2db8345001a0c5c041803f0d5e002c01480f0801b009c2de849b006e0f0424f85b7068a003201bc00f013e00b201ac07d001d0036091804d001a013a013c00f004e027c09880fe805b045407f40278002003c04f81eb1bbe018c05d401b800a0004459814913c5003624487690ce200da002c00d000a04d4000800f019607ac0b68b86801b00143518135024e00d2002c02d001e000406581eb000a04d42a48bca800b003c000803b0b66001402581590912067401281eb0036032c351800d07ba05b45c68c75147604840a0806d055e19547c98bfe801b003c0008005009606740ac8489004a07ac24f83cb02da0004007800501961a8c63a8b21004e003404781db17fd00ee007800103d6032c351816d18ea31dc0a085790075012e000800f013e07ac05b401b8002003c06586a3099a028402781eb003631ac0df8cc88037003c00080cb03d612cc07787850f4605dc2a684cd000a02ac02e85a0800305b4007801b0002195406d86e500961b6c224848520ea0bfc3938713098a1bcc02f811f03e21cd2025c00f0002036c04f80eb00361954266804b00a2013c0338a3b00d90146007870d098e033c1108712809705bc02b4023809e31aa000c0230001005e00780a109560f12000c00102ea0b3c00b40238dca057c3a4401780021b940ba874900d20bc45fd400180021b6c09a800f00021b6c00d843f0e5a008c26280cb09760f0405c8191002e1cd408f86e48047000400d81670db5000600780850b1a1334050801b0146029c0588f3b0e5a39043c587850e021e8c0288077014a00042a6802300950006027801b0912000402e836d033a024c04880230159029600784cd009e006c05084ab01ea051c19f8299051a1c4c719874880ef003c02884cd0142028c00d80b11e761cb472087810eba029c244870d010a163425584c707da10241d280250722087c2ae805300ba01da028c0b10036029c2448085014a02f40e283ed0812014205ec00f099a0284051801b01623cec39680a7010a013c59e8cbd0862333407a85790afa332c1dc816e8163028c0428f290a56051400d84c11ab60532053c08501be003c25584cd0f121e043ae80a30142006c79d872d027e0cbc02781591979028e00784ab016600443a480cd15461c4a042c00f0146021426286e5019601a40b68c748147133402780858556006a03bc0230b41006e377801b001e0014262800f0db612ac26380770e1a033c0bc87128037003c03b84490dde1c34389801f026a02e401c801700fe0184079872d010e006a03bc077026a021204ac76700a50216007808700ee007c01c86ef0e1a1cd4372816f064a058c04a80691c4e026c02a876702361534029407d813e03fa03bc735001e1b6c264877f0ec6066c372406f8a9a01ba012c159004901ce1f6863b075901b60ac87690339019e0b680db18d5))) (q (q (ReplayFast.packedGroup 4 0x240258043001e00dc04287f701c1003e001804312b2002600280090112028a004c0030012071400881a1011a131c019819300560674076816b1491002600280db005600ec02f826505a20032002c003001e007c059808720ea001400c8175011a004c04880171c4e026c02a80090a9a025403f88c6802f000c09a8087003e023400981c50116131c00585e708563e5a007c019117a001400c8889003221ec0258082800b000c00290750caa03ac00b801d001601b4215848f01b600ac045836b06d216cc010804b01de003c3c2805d0f4601bc05540218006022c075848f20ea1954005806d08560dac250849f021a00f477180db003222b431f816d0381005e00180eb000a123c83a80db00320ba400b88bc803b000c076800520ea0674075848f01b600ac00e8cb9002e05aa00ec00301d6001400e9075033a123c06d802b010e004c6ad802102d6058402580ef0f161d1c00682730c7e05f40b6853e8043036c0b68056803b000c83a819d024a00d2002c0050e4e021c048801d0eca026c02a80090a9a008403f809480430064463400981b6006443d8009115500760018005026a1c9c04c821700321f6a002c0db009a0074010800b004a0564013816d20262e34092800502a6054418840058006036c51d80eb098e021c1a0815d0622) (ReplayFast.packedGroup 3 0x361c4f24009800a00ac004800b014a036c006809f04e605d402380b30d5d00360028009001a00b44a9400d8006002400580a502ea036c007800d0e861bf403c80b30c7e0312005c003001e0714155824900060064046800f045a084426381c500e618fc03882ab0022022c0c180450366036c0ff80970016086c10c868302da021c1a08315069e118c6888181145228e450a8ddf0045004600c800501b600ac007812d0aba377c0ac823e8017000c0028019001e0aac204808d098e0714039863f0366022c01580b50766113c2448d3500da01840058ac3017e0632007c003001e00240008952801f000c00280db0056)) (q (ReplayFast.packedGroup 1 0x60018009000a04d404380db003e41d40038001002602a405080910dee248400d89d68003000c004800720ea000400a87f71d3a1c9a005c0030012) (ReplayFast.packedGroup 0 0x50012000c83a801f01b602e405982e90002023c035804f0015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23918 : (runProg 6 (evenMask 217) (s23918,get4 s23918 0) p23918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h22 h63 h64 h70 h78 h79 h84 h87 h90 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s23918 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4550 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1275 u26 26),Z5991,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u8 Z2067 8),Z7517,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2882⟩,⟨⟨(R u65 Z232 65),Z4994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 Z1430 20),Z6780,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u107 Z2272 107),Z7737,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3096⟩,⟨⟨Z599,(R Z5559 u87 87),Z599,Z599⟩,⟨Z1636,Z6876,Z1636,Z1636⟩,(R u113 Z2516 113),Z3399⟩,⟨⟨(R u20 Z1000 20),(R (R Z5767 u63 63) u127 127),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1882,(R Z7336 u16 16),Z1882,Z1882⟩,(R u113 Z2718 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1340 90),(R Z6274 u16 16),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2101 u72 72),Z7570,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u8 Z363 8),Z5033,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1468,Z6804,Z1468,Z1468⟩,⟨(R u109 Z2323 109),Z7783,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5585 u63 63) u87 87) u127 127),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1675,(R Z7117 u64 64),Z1675,Z1675⟩,(R u113 Z2549 113),Z3512⟩,⟨⟨Z1076,Z5803,Z1076,Z1076⟩,⟨(R Z1965 u6 6),(R Z7359 u16 16),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2775,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1358 90),(R Z6566 u64 64),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2206,Z7643,Z2206,Z2206⟩,(R u90 Z2987 90)⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5052,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1541 u22 22) u26 26),Z6829,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7833,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3210⟩,⟨⟨(R u78 Z819 78),Z5685,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,(R Z7294 u16 16),Z1784,Z1784⟩,(R u113 Z2605 113),Z3616⟩,⟨⟨(R u70 Z1138 70),Z5832,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z2018,(R Z7388 u16 16),Z2018,Z2018⟩,(R (R Z2835 u87 87) u127 127),Z3868⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z4720 u63 63) u127 127),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1397,(R Z6764 u16 16),Z1397,Z1397⟩,⟨(R u107 Z2240 107),(R Z7672 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 Z547 107),(R Z5503 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6852,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,(R Z2484 u111 111),Z3316⟩,⟨⟨Z982,Z5729,Z982,Z982⟩,⟨Z1862,(R Z7314 u16 16),Z1862,Z1862⟩,Z2668,Z3679⟩,⟨⟨(R u20 (R u8 Z1207 8) 20),(R (R Z5859 u63 63) u127 127),(R u20 (R u8 Z1207 8) 20),(R u20 (R u8 Z1207 8) 20)⟩,⟨Z2050,(R Z7410 u64 64),Z2050,Z2050⟩,(R Z2865 u64 64),(R (R (R Z4366 u22 22) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u90 Z1281 90),Z6007,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2077,Z7527,Z2077,Z2077⟩,Z2886⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R (R Z5001 u63 63) u127 127),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u90 Z1440 90),Z6787,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2276 107),Z7755,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3100⟩,⟨⟨Z611,(R Z5566 u87 87),Z611,Z611⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7053 u16 16),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,(R u113 Z2521 113),Z3420⟩,⟨⟨(R u20 Z1004 20),Z5776,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1886,(R Z7340 u16 16),Z1886,Z1886⟩,(R u113 Z2726 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4630,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1344 90),Z6302,(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7587 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2963⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5040,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1477,Z6812,Z1477,Z1477⟩,⟨(R u45 Z2330 45),Z7791,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3178⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u111 111),Z5660,(R (R u79 (R Z772 u77 77) 79) u111 111),(R (R u79 (R Z772 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7162 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2553 113),Z3521⟩,⟨⟨(R Z1091 u87 87),Z5812,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u70 Z1973 70),(R Z7364 u16 16),(R u70 Z1973 70),(R u70 Z1973 70)⟩,Z2781,Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4690 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,Z6662,Z1362,Z1362⟩,⟨(R u43 Z2223 43),Z7647,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u78 Z492 78),(R (R Z5056 u63 63) u127 127),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1546 90),Z6839,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7839 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3304⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5694,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1819 107),(R Z7300 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2617 113),Z3620⟩,⟨⟨Z1151,(R (R Z5836 u63 63) u127 127),Z1151,Z1151⟩,⟨Z2025,(R Z7392 u16 16),Z2025,Z2025⟩,Z2840,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4730 u63 63) u127 127),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1401,(R Z6768 u16 16),Z1401,Z1401⟩,⟨(R u43 Z2244 43),Z7676,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R Z5526 u87 87),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1572,Z6858,Z1572,Z1572⟩,(R u49 Z2499 49),Z3324⟩,⟨⟨(R Z986 u84 84),(R (R Z5742 u63 63) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1867,(R Z7318 u16 16),Z1867,Z1867⟩,(R Z2677 u84 84),Z3686⟩,⟨⟨(R u8 Z1211 8),Z5863,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2054,Z7448,Z2054,Z2054⟩,Z2870,(R (R (R Z4420 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4584,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1287 90),(R Z6026 u64 64),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2083,Z7535,Z2083,Z2083⟩,Z2890⟩,⟨⟨Z300,(R (R Z5020 u63 63) u127 127),Z300,Z300⟩,⟨Z1446,(R Z6792 u64 64),Z1446,Z1446⟩,⟨(R u45 Z2299 45),(R Z7767 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3104⟩,⟨⟨Z616,(R Z5575 u87 87),Z616,Z616⟩,⟨Z1657,(R Z7057 u16 16),Z1657,Z1657⟩,(R u49 Z2525 49),Z3437⟩,⟨⟨(R u20 Z1008 20),Z5783,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1890,(R Z7345 u16 16),Z1890,Z1890⟩,(R Z2756 u22 22),Z3810⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4640,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u90 Z1348 90),Z6454,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2175,(R Z7604 u64 64),Z2175,Z2175⟩,(R Z2972 u26 26)⟩,⟨⟨(R u1 Z414 1),Z5044,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1510,Z6820,Z1510,Z1510⟩,⟨(R u45 Z2335 45),(R Z7796 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3185⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z5666,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1754,(R (R Z7187 u16 16) u64 64),Z1754,Z1754⟩,(R u113 Z2557 113),Z3572⟩,⟨⟨Z1125,Z5818,Z1125,Z1125⟩,⟨(R u70 Z1984 70),(R Z7374 u16 16),(R u70 Z1984 70),(R u70 Z1984 70)⟩,Z2786,Z3858⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4704,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1387,(R Z6732 u16 16),Z1387,Z1387⟩,⟨(R u107 Z2228 107),Z7654,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u90 Z501 90),(R (R (R Z5463 u22 22) u63 63) u127 127),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1552 90),Z6843,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R Z2457 u16 16),(R Z7845 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3308⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5700,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1837,(R Z7304 u16 16),Z1837,Z1837⟩,(R u20 Z2646 20),Z3639⟩,⟨⟨Z1158,Z5845,Z1158,Z1158⟩,⟨Z2032,Z7399,Z2032,Z2032⟩,Z2846,Z4100⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(R Z4970 u87 87),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1412,(R Z6772 u16 16),Z1412,Z1412⟩,⟨(R u43 Z2248 43),(R Z7681 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3083⟩,⟨⟨Z579,(R Z5545 u87 87),Z579,Z579⟩,⟨Z1583,Z6867,Z1583,Z1583⟩,(R u113 Z2508 113),Z3337⟩,⟨⟨(R u20 Z992 20),Z5750,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1874,(R Z7322 u16 16),Z1874,Z1874⟩,Z2681,Z3712⟩,⟨⟨(R u8 Z1221 8),(R (R Z5870 u63 63) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2059 8),(R Z7460 u64 64),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2874,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1335 90),(R Z6238 u16 16),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2092,Z7544,Z2092,Z2092⟩,(R u113 Z2921 113)⟩,⟨⟨(R u79 Z344 79),Z5026,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1455 90),Z6797,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2314 109),Z7777,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z5579 u87 87),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨Z1669,(R Z7065 u16 16),Z1669,Z1669⟩,(R u49 Z2529 49),Z3493⟩,⟨⟨(R Z1063 u22 22),Z5792,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 Z1931 109),(R Z7354 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2764,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4648 u63 63) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z1354 90),Z6486,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2201,Z7618,Z2201,Z2201⟩,(R u90 Z2982 90)⟩,⟨⟨Z459,Z5048,Z459,Z459⟩,⟨(R Z1517 u77 77),Z6824,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u109 Z2358 109),Z7805,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3206⟩,⟨⟨(R u79 Z810 79),Z5678,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1779,Z7261,Z1779,Z1779⟩,(R u49 Z2588 49),Z3602⟩,⟨⟨(R u70 Z1133 70),(R (R Z5827 u63 63) u127 127),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1990,(R Z7383 u16 16),Z1990,Z1990⟩,(R Z2809 u63 63),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4712,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,Z6742,Z1392,Z1392⟩,⟨(R u107 Z2233 107),Z7664,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3045 107)⟩,⟨⟨Z512,(R Z5491 u22 22),Z512,Z512⟩,⟨(R u90 Z1558 90),(R Z6847 u64 64),(R u90 Z1558 90),(R u90 Z1558 90)⟩,Z2478,(R Z3312 u127 127)⟩,⟨⟨(R u90 Z926 90),(R (R Z5706 u63 63) u127 127),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1853,(R Z7309 u16 16),Z1853,Z1853⟩,Z2659,Z3654⟩,⟨⟨Z1164,(R (R Z5852 u63 63) u127 127),Z1164,Z1164⟩,⟨(R Z2046 u111 111),Z7403,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2853,Z4116⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4976 u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1420,(R Z6776 u16 16),Z1420,Z1420⟩,⟨(R u43 Z2252 43),(R Z7687 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3091⟩,⟨⟨Z589,(R (R (R Z5550 u63 63) u87 87) u127 127),Z589,Z589⟩,⟨(R (R Z1620 u87 87) u127 127),Z6871,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2512 113),Z3393⟩,⟨⟨(R u20 Z996 20),Z5761,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1878,(R (R Z7331 u16 16) u64 64),Z1878,Z1878⟩,(R u113 Z2708 113),Z3733⟩,⟨⟨(R (R Z1251 u72 72) u87 87),Z5970,(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2063,Z7502,Z2063,Z2063⟩,Z2878,(R (R Z4512 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4552 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1276 u26 26),Z5994,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2068 8),Z7523,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2883⟩,⟨⟨(R u65 Z233 65),Z4996,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1431 20),Z6781,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2273 107),(R Z7740 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3097⟩,⟨⟨Z605,(R Z5561 u87 87),Z605,Z605⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z6877 u64 64),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2517 113),Z3412⟩,⟨⟨(R u20 Z1001 20),Z5769,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1883,(R Z7337 u16 16),Z1883,Z1883⟩,(R u113 Z2719 113),Z3760⟩⟩,⟨⟨⟨Z35,(R (R Z4618 u63 63) u127 127),Z35,Z35⟩,⟨(R u90 Z1341 90),(R Z6278 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7572,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2942⟩,⟨⟨(R u8 Z372 8),Z5034,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1471,(R Z6805 u64 64),Z1471,Z1471⟩,⟨(R u109 Z2325 109),(R Z7786 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨(R u79 Z756 79),(R (R (R Z5586 u63 63) u87 87) u127 127),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1677,(R Z7136 u64 64),Z1677,Z1677⟩,(R u113 Z2550 113),Z3515⟩,⟨⟨Z1077,Z5804,Z1077,Z1077⟩,⟨(R Z1966 u6 6),(R (R Z7361 u16 16) u64 64),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2776,Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1359 90),Z6586,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u43 Z2213 43),Z7644,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u78 Z486 78),(R (R Z5053 u63 63) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R (R Z1542 u14 14) u26 26),Z6833,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2363 109),Z7834,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3301⟩,⟨⟨Z822,(R (R Z5686 u63 63) u127 127),Z822,Z822⟩,⟨(R u43 Z1789 43),(R Z7295 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2612 113),Z3617⟩,⟨⟨(R u70 Z1140 70),Z5833,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2020,(R Z7389 u16 16),Z2020,Z2020⟩,(R (R Z2837 u87 87) u127 127),Z3874⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z4724,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1398,(R Z6765 u16 16),Z1398,Z1398⟩,⟨(R (R u107 Z2241 107) u111 111),Z7673,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5505 u22 22) u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u90 Z1563 90),(R Z6855 u64 64),(R u90 Z1563 90),(R u90 Z1563 90)⟩,(R Z2485 u111 111),Z3317⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z5730,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1863,(R Z7315 u16 16),Z1863,Z1863⟩,Z2671,Z3680⟩,⟨⟨(R u20 Z1208 20),Z5860,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2051,Z7424,Z2051,Z2051⟩,(R Z2866 u64 64),(R (R (R Z4368 u22 22) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z1283 90),Z6010,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2078,(R Z7530 u64 64),Z2078,Z2078⟩,Z2887⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z5009,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1442 90),Z6788,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2277 107),Z7757,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3101⟩,⟨⟨Z612,(R Z5569 u87 87),Z612,Z612⟩,⟨Z1652,(R Z7054 u16 16),Z1652,Z1652⟩,Z2522,Z3433⟩,⟨⟨(R u20 Z1005 20),Z5777,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1887,(R Z7341 u16 16),Z1887,Z1887⟩,Z2731,Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1345 90),Z6330,(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7591,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R Z5041 u63 63) u127 127),(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1503,Z6813,Z1503,Z1503⟩,⟨(R u45 Z2331 45),Z7792,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u111 111),Z5661,(R (R u79 (R Z773 u77 77) 79) u111 111),(R (R u79 (R Z773 u77 77) 79) u111 111)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7174 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2554 113),Z3525⟩,⟨⟨(R Z1094 u87 87),(R (R Z5813 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u70 Z1976 70),(R Z7365 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,Z2783,Z3845⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4692 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1383,(R Z6669 u64 64),Z1383,Z1383⟩,⟨(R u43 Z2224 43),Z7648,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2993⟩,⟨⟨(R u78 Z496 78),(R (R (R (R Z5430 u22 22) u63 63) u87 87) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1547,Z6840,Z1547,Z1547⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7841 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3305⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5696,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1827 107),(R Z7301 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2626,Z3632⟩,⟨⟨Z1152,(R (R Z5837 u63 63) u127 127),Z1152,Z1152⟩,⟨Z2026,(R (R Z7394 u16 16) u64 64),Z2026,Z2026⟩,Z2841,Z3879⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4732 u63 63) u127 127),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1404,(R Z6769 u16 16),Z1404,Z1404⟩,⟨(R u43 Z2245 43),(R Z7677 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3079⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R (R Z5531 u63 63) u87 87) u127 127),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1573,(R Z6862 u64 64),Z1573,Z1573⟩,(R u49 Z2505 49),Z3327⟩,⟨⟨(R Z988 u87 87),Z5744,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1869,(R (R Z7319 u16 16) u64 64),Z1869,Z1869⟩,(R Z2678 u84 84),Z3707⟩,⟨⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5865 u63 63) u127 127),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R u8 Z2056 8),(R Z7452 u64 64),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2871,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4586 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1292,Z6130,Z1292,Z1292⟩,⟨Z2086,(R Z7538 u64 64),Z2086,Z2086⟩,Z2891⟩,⟨⟨(R u8 Z303 8),Z5023,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1449,Z6794,Z1449,Z1449⟩,⟨(R u45 Z2300 45),(R Z7768 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3105⟩,⟨⟨Z617,(R (R (R Z5576 u63 63) u87 87) u127 127),Z617,Z617⟩,⟨Z1658,(R Z7059 u16 16),Z1658,Z1658⟩,(R u49 Z2526 49),Z3439⟩,⟨⟨(R u20 Z1009 20),(R (R Z5785 u63 63) u127 127),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u45 Z1892 45),(R Z7348 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2757 u22 22),Z3811⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1349 90),Z6466,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2176,(R Z7611 u64 64),Z2176,Z2176⟩,Z2973⟩,⟨⟨(R u65 Z434 65),Z5045,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1513 u77 77),Z6821,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u45 Z2337 45),Z7797,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3186⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z5669,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,⟨Z1755,Z7232,Z1755,Z1755⟩,(R u113 Z2558 113),Z3575⟩,⟨⟨(R u70 Z1127 70),Z5819,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1985 70),(R (R Z7376 u16 16) u64 64),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2787,Z3859⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4706 u63 63) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,Z6733,Z1388,Z1388⟩,⟨(R u107 Z2229 107),Z7656,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (R Z5472 u22 22) u63 63) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1554,Z6844,Z1554,Z1554⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7847 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3309⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5701 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1841,(R (R Z7306 u16 16) u64 64),Z1841,Z1841⟩,(R u20 Z2647 20),Z3641⟩,⟨⟨Z1160,(R (R Z5846 u63 63) u127 127),Z1160,Z1160⟩,⟨Z2038,Z7400,Z2038,Z2038⟩,Z2847,Z4104⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R Z4971 u87 87),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1413,(R Z6773 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2249 43),Z7682,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3085⟩,⟨⟨(R Z586 u16 16),(R Z5546 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u79 Z1601 79),(R Z6868 u64 64),(R u79 Z1601 79),(R u79 Z1601 79)⟩,(R u113 Z2509 113),Z3339⟩,⟨⟨(R u20 Z993 20),(R (R Z5751 u63 63) u127 127),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1875,(R Z7323 u16 16),Z1875,Z1875⟩,(R u49 Z2682 49),Z3713⟩,⟨⟨Z1242,(R (R Z5871 u63 63) u127 127),Z1242,Z1242⟩,⟨Z2060,Z7474,Z2060,Z2060⟩,Z2875,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4600,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1336 90),(R Z6246 u16 16),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2097 u72 72),Z7552,(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5028 u63 63) u127 127),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1464 u84 84),Z6800,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u109 Z2315 109),Z7778,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1671,(R (R Z7067 u16 16) u64 64),Z1671,Z1671⟩,(R u49 Z2530 49),Z3495⟩,⟨⟨(R Z1064 u22 22),(R (R Z5795 u63 63) u127 127),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1939,(R Z7356 u16 16),Z1939,Z1939⟩,Z2769,Z3818⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4672 u63 63) u127 127),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z1355 90),(R Z6490 u64 64),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2202,(R Z7622 u64 64),Z2202,Z2202⟩,Z2983⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5049,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1519,Z6825,Z1519,Z1519⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7807 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3207⟩,⟨⟨(R u79 Z813 79),(R (R Z5679 u63 63) u127 127),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1780,(R Z7264 u64 64),Z1780,Z1780⟩,(R u113 Z2602 113),Z3613⟩,⟨⟨Z1134,Z5828,Z1134,Z1134⟩,⟨Z1996,(R Z7384 u16 16),Z1996,Z1996⟩,Z2810,Z3863⟩⟩,⟨⟨⟨Z139,Z4714,Z139,Z139⟩,⟨Z1393,Z6743,Z1393,Z1393⟩,⟨(R u107 Z2234 107),(R Z7666 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3047 u127 127)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u78 Z1559 78),Z6849,(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2481,(R Z3313 u127 127)⟩,⟨⟨(R u90 Z927 90),(R (R Z5707 u63 63) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1856,(R Z7310 u16 16),Z1856,Z1856⟩,Z2660,Z3656⟩,⟨⟨Z1167,Z5854,Z1167,Z1167⟩,⟨(R Z2047 u111 111),Z7405,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2856,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4978 u63 63) u87 87) u127 127),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u20 Z1421 20),(R Z6777 u16 16),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u107 Z2269 107),(R Z7704 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3093⟩,⟨⟨(R Z590 u16 16),(R Z5553 u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,Z6872,Z1625,Z1625⟩,(R u113 Z2513 113),Z3394⟩,⟨⟨(R u20 Z997 20),Z5763,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1879,(R Z7332 u16 16),Z1879,Z1879⟩,(R u113 Z2712 113),Z3738⟩,⟨⟨(R (R (R Z1252 u72 72) u84 84) u87 87),Z5982,(R (R (R Z1252 u72 72) u84 84) u87 87),(R (R (R Z1252 u72 72) u84 84) u87 87)⟩,⟨(R u8 Z2064 8),Z7504,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2879,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4556,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1278 u26 26),Z6005,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2069 8),Z7525,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2884⟩,⟨⟨(R u65 Z239 65),Z4999,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1432,Z6783,Z1432,Z1432⟩,⟨(R u107 Z2274 107),(R Z7747 u64 64),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3098⟩,⟨⟨Z608,(R Z5562 u87 87),Z608,Z608⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6880 u64 64),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u113 Z2518 113),Z3415⟩,⟨⟨(R u20 Z1002 20),(R (R Z5773 u63 63) u127 127),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1884,(R Z7338 u16 16),Z1884,Z1884⟩,(R u113 Z2720 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4620 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1342 90),(R Z6282 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7577 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2946⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R Z5035 u63 63) u127 127),(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1474,Z6808,Z1474,Z1474⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7787,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3167⟩,⟨⟨(R u79 Z758 79),Z5655,(R u79 Z758 79),(R u79 Z758 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7141,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2551 113),Z3517⟩,⟨⟨(R Z1089 u87 87),(R (R Z5806 u63 63) u127 127),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R Z1967 u6 6),(R Z7362 u16 16),(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2778,Z3830⟩⟩,⟨⟨⟨Z88,Z4684,Z88,Z88⟩,⟨Z1360,(R Z6598 u64 64),Z1360,Z1360⟩,⟨(R u43 Z2214 43),Z7645,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u90 Z488 90),Z5054,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z6834,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7836 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3302⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5692 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R Z7297 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2614 113),Z3618⟩,⟨⟨Z1143,(R (R Z5834 u63 63) u127 127),Z1143,Z1143⟩,⟨Z2021,(R Z7390 u16 16),Z2021,Z2021⟩,(R (R Z2838 u87 87) u127 127),Z3875⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4726 u63 63) u127 127),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1399,(R Z6766 u16 16),Z1399,Z1399⟩,⟨Z2242,Z7674,Z2242,Z2242⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R (R Z5507 u22 22) u63 63) u127 127),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6856,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R Z2486 u111 111),Z3318⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5731 u63 63) u127 127),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1864,(R Z7316 u16 16),Z1864,Z1864⟩,Z2675,Z3682⟩,⟨⟨(R u8 Z1209 8),(R (R Z5861 u63 63) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2052,Z7429,Z2052,Z2052⟩,Z2867,(R Z4384 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4576,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z1284 90),Z6014,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2080,Z7531,Z2080,Z2080⟩,Z2888⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(R (R Z5011 u63 63) u127 127),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u90 Z1443 90),Z6789,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2278 107),(R Z7762 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3102⟩,⟨⟨Z613,(R Z5572 u87 87),Z613,Z613⟩,⟨Z1655,(R Z7055 u16 16),Z1655,Z1655⟩,(R u49 Z2523 49),Z3434⟩,⟨⟨(R u20 Z1006 20),(R (R Z5778 u63 63) u127 127),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1888,(R (R Z7342 u16 16) u64 64),Z1888,Z1888⟩,Z2734,Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4636,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1346 90),(R Z6346 u64 64),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2155,(R Z7596 u64 64),Z2155,Z2155⟩,(R Z2970 u26 26)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z5042,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1505,(R Z6817 u64 64),Z1505,Z1505⟩,⟨(R u45 Z2332 45),(R Z7793 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R Z5662 u63 63) u127 127),(R (R u79 (R Z774 u77 77) 79) u111 111),(R (R u79 (R Z774 u77 77) 79) u111 111)⟩,⟨Z1731,(R Z7176 u16 16),Z1731,Z1731⟩,(R u113 Z2555 113),Z3553⟩,⟨⟨Z1122,(R (R Z5815 u63 63) u127 127),Z1122,Z1122⟩,⟨(R u70 Z1979 70),(R Z7366 u16 16),(R u70 Z1979 70),(R u70 Z1979 70)⟩,Z2784,Z3847⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1384,(R Z6670 u64 64),Z1384,Z1384⟩,⟨(R u43 Z2225 43),Z7649,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2999⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R (R Z5453 u22 22) u63 63) u127 127),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u78 Z1548 78),Z6841,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨Z2435,(R Z7842 u64 64),Z2435,Z2435⟩,Z3306⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5697 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1828 107),(R Z7302 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2628,Z3635⟩,⟨⟨Z1154,Z5840,Z1154,Z1154⟩,⟨Z2028,(R (R Z7396 u16 16) u64 64),Z2028,Z2028⟩,Z2843,Z3881⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4963 u22 22),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1409,(R Z6770 u16 16),Z1409,Z1409⟩,⟨(R u43 Z2246 43),Z7678,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3080⟩,⟨⟨(R u107 Z558 107),(R Z5536 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1574,Z6863,Z1574,Z1574⟩,(R u113 Z2506 113),Z3328⟩,⟨⟨(R u20 Z990 20),(R (R Z5746 u63 63) u127 127),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1870,(R Z7320 u16 16),Z1870,Z1870⟩,(R Z2679 u84 84),Z3708⟩,⟨⟨(R u20 Z1219 20),(R (R Z5867 u63 63) u127 127),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2057,Z7456,Z2057,Z2057⟩,Z2872,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4588 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1306,Z6186,Z1306,Z1306⟩,⟨Z2087,Z7541,Z2087,Z2087⟩,Z2892⟩,⟨⟨(R u8 Z310 8),Z5024,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1451 90),Z6795,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2309 45),(R Z7775 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R Z5577 u87 87),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1660,(R Z7062 u16 16),Z1660,Z1660⟩,(R u49 Z2527 49),Z3488⟩,⟨⟨(R u20 Z1014 20),(R (R Z5787 u63 63) u127 127),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u109 Z1918 109),(R (R Z7352 u16 16) u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2759 u22 22),Z3813⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1351 90),Z6470,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2177,Z7612,Z2177,Z2177⟩,(R u90 Z2976 90)⟩,⟨⟨(R u65 Z440 65),(R (R Z5046 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1515 u77 77),Z6822,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u109 Z2356 109),Z7798,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3188⟩,⟨⟨(R u79 (R u78 Z807 78) 79),(R (R Z5671 u63 63) u127 127),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1756,(R Z7237 u64 64),Z1756,Z1756⟩,(R u49 Z2576 49),Z3598⟩,⟨⟨Z1128,Z5821,Z1128,Z1128⟩,⟨(R u70 Z1988 70),(R Z7377 u16 16),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2797,Z3860⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4708 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,Z6734,Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R Z7659 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (R Z5480 u22 22) u63 63) u127 127),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u78 Z1555 78),Z6845,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7850 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3310⟩,⟨⟨Z883,Z5703,Z883,Z883⟩,⟨Z1849,(R Z7307 u16 16),Z1849,Z1849⟩,(R u20 Z2648 20),Z3652⟩,⟨⟨Z1161,Z5847,Z1161,Z1161⟩,⟨(R Z2043 u111 111),Z7401,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2850,Z4112⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4972 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 Z1418 20),(R Z6774 u16 16),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u43 Z2250 43),(R Z7684 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3087⟩,⟨⟨(R Z587 u16 16),(R Z5547 u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u79 Z1604 79),Z6869,(R u79 Z1604 79),(R u79 Z1604 79)⟩,(R u113 Z2510 113),Z3341⟩,⟨⟨(R u20 Z994 20),(R (R Z5752 u63 63) u127 127),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1876,(R Z7324 u16 16),Z1876,Z1876⟩,(R u49 Z2688 49),Z3715⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R Z5872 u63 63) u127 127),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z2061,Z7479,Z2061,Z2061⟩,Z2876,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4604,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1337 90),(R Z6254 u16 16),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2098 u72 72),(R Z7560 u64 64),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u8 Z359 8),Z5031,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1466,Z6801,Z1466,Z1466⟩,⟨(R u109 Z2316 109),(R Z7781 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5581 u87 87),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1672,Z7108,Z1672,Z1672⟩,(R u49 Z2531 49),Z3496⟩,⟨⟨(R Z1065 u22 22),(R (R Z5801 u63 63) u127 127),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1943,(R Z7357 u16 16),Z1943,Z1943⟩,Z2773,Z3820⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4676,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u90 Z1356 90),Z6510,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2203,Z7633,Z2203,Z2203⟩,Z2984⟩,⟨⟨(R Z483 u26 26),(R (R Z5050 u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1523,Z6827,Z1523,Z1523⟩,⟨(R u109 Z2360 109),(R Z7822 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3208⟩,⟨⟨(R u78 Z815 78),Z5680,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1781,(R Z7282 u64 64),Z1781,Z1781⟩,(R u113 Z2603 113),Z3614⟩,⟨⟨(R u70 Z1135 70),Z5830,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z2006,(R Z7385 u16 16),Z2006,Z2006⟩,Z2819,Z3864⟩⟩,⟨⟨⟨Z141,Z4716,Z141,Z141⟩,⟨Z1394,Z6754,Z1394,Z1394⟩,⟨(R u107 Z2238 107),Z7667,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3052⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5498 u22 22) u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1560,Z6850,Z1560,Z1560⟩,(R Z2482 u111 111),(R Z3314 u127 127)⟩,⟨⟨(R Z932 u84 84),(R (R Z5716 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1858,(R Z7311 u16 16),Z1858,Z1858⟩,Z2662,Z3672⟩,⟨⟨Z1201,(R (R Z5856 u63 63) u127 127),Z1201,Z1201⟩,⟨(R Z2048 u111 111),Z7406,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2859,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4992,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u20 Z1422 20),(R (R Z6778 u16 16) u64 64),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u107 Z2270 107),(R Z7711 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3094⟩,⟨⟨(R Z591 u16 16),(R Z5556 u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1626,(R Z6873 u64 64),Z1626,Z1626⟩,(R u113 Z2514 113),Z3395⟩,⟨⟨(R u20 Z998 20),Z5765,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1880,(R Z7333 u16 16),Z1880,Z1880⟩,(R u113 Z2713 113),Z3756⟩,⟨⟨(R (R Z1253 u72 72) u84 84),Z5989,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u8 Z2065 8),Z7507,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2880,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4560,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1279 u26 26),Z6006,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2076,Z7526,Z2076,Z2076⟩,Z2885⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z5000,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u20 Z1433 20),Z6784,(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨(R u107 Z2275 107),(R Z7753 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3099⟩,⟨⟨Z609,(R (R (R Z5565 u63 63) u87 87) u127 127),Z609,Z609⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6883 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2519 113),Z3417⟩,⟨⟨(R u20 Z1003 20),Z5774,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1885,(R Z7339 u16 16),Z1885,Z1885⟩,(R u113 Z2725 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4624,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1343 90),(R (R Z6290 u16 16) u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7583,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2958⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z5039,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1475,Z6811,Z1475,Z1475⟩,⟨Z2329,(R Z7790 u64 64),Z2329,Z2329⟩,Z3176⟩,⟨⟨(R u79 Z767 79),Z5657,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7144 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2552 113),Z3519⟩,⟨⟨(R Z1090 u87 87),(R (R Z5810 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1969 u6 6),(R Z7363 u16 16),(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2780,Z3831⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4688,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1361,(R Z6650 u64 64),Z1361,Z1361⟩,⟨(R u43 Z2222 43),Z7646,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5055 u63 63) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z6838 u64 64),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7837,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3303⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5693,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1818 107),(R Z7298 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2616 113),Z3619⟩,⟨⟨Z1149,Z5835,Z1149,Z1149⟩,⟨Z2023,(R (R Z7391 u16 16) u64 64),Z2023,Z2023⟩,(R (R Z2839 u87 87) u127 127),Z3876⟩⟩,⟨⟨⟨Z176,(R (R Z4728 u63 63) u127 127),Z176,Z176⟩,⟨Z1400,(R Z6767 u16 16),Z1400,Z1400⟩,⟨(R u43 Z2243 43),Z7675,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u78 Z1565 78),Z6857,(R u78 Z1565 78),(R u78 Z1565 78)⟩,(R u49 Z2491 49),Z3322⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z5741,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1866,(R Z7317 u16 16),Z1866,Z1866⟩,(R Z2676 u84 84),Z3683⟩,⟨⟨Z1210,(R (R Z5862 u63 63) u127 127),Z1210,Z1210⟩,⟨(R u8 Z2053 8),(R Z7433 u64 64),(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2868,(R (R (R Z4418 u63 63) u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4580,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z1286 90),Z6022,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2081,Z7534,Z2081,Z2081⟩,Z2889⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z5018,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1445,Z6791,Z1445,Z1445⟩,⟨Z2294,(R Z7765 u64 64),Z2294,Z2294⟩,Z3103⟩,⟨⟨Z614,(R Z5574 u87 87),Z614,Z614⟩,⟨Z1656,(R Z7056 u16 16),Z1656,Z1656⟩,(R u49 Z2524 49),Z3436⟩,⟨⟨(R u20 Z1007 20),(R (R Z5782 u63 63) u127 127),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1889,(R Z7344 u16 16),Z1889,Z1889⟩,Z2748,Z3793⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4638,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1347 90),(R Z6398 u64 64),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2174,Z7601,Z2174,Z2174⟩,(R Z2971 u26 26)⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z5043,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1507,Z6819,Z1507,Z1507⟩,⟨(R u45 Z2334 45),(R Z7795 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5664,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1742,(R Z7183 u16 16),Z1742,Z1742⟩,(R u113 Z2556 113),Z3557⟩,⟨⟨(R u70 Z1124 70),(R (R Z5816 u63 63) u127 127),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u70 Z1982 70),(R (R Z7369 u16 16) u64 64),(R u70 Z1982 70),(R u70 Z1982 70)⟩,Z2785,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4700,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1385,(R Z6686 u64 64),Z1385,Z1385⟩,⟨(R u107 Z2226 107),(R Z7651 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u78 Z498 78),(R Z5454 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z6842,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R Z2456 u64 64),Z7843,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3307⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5699,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1830 107),(R Z7303 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2645,Z3637⟩,⟨⟨Z1155,(R (R Z5842 u63 63) u127 127),Z1155,Z1155⟩,⟨Z2029,(R (R Z7397 u16 16) u64 64),Z2029,Z2029⟩,Z2844,Z4084⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z4965 u22 22) u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1410,(R Z6771 u16 16),Z1410,Z1410⟩,⟨(R u43 Z2247 43),Z7679,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3082⟩,⟨⟨Z565,(R (R (R Z5541 u63 63) u87 87) u127 127),Z565,Z565⟩,⟨Z1577,Z6864,Z1577,Z1577⟩,(R u113 Z2507 113),Z3335⟩,⟨⟨(R u20 Z991 20),(R (R Z5749 u63 63) u127 127),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1873,(R Z7321 u16 16),Z1873,Z1873⟩,(R Z2680 u84 84),Z3710⟩,⟨⟨(R u20 (R u8 Z1220 8) 20),(R (R Z5868 u63 63) u127 127),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R u8 Z2058 8),Z7457,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2873,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4592,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1334 90),(R Z6234 u16 16),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2089,Z7542,Z2089,Z2089⟩,(R u49 Z2902 49)⟩,⟨⟨(R u79 Z341 79),Z5025,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1452 90),Z6796,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2312 45),Z7776,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(R Z5578 u87 87),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨Z1666,(R Z7063 u16 16),Z1666,Z1666⟩,(R u49 Z2528 49),Z3491⟩,⟨⟨Z1042,(R (R Z5788 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z7353 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2760 u22 22),Z3814⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4646 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1353 90),Z6474,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,Z7613,Z2178,Z2178⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z455 u77 77),Z5047,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R Z1516 u77 77),Z6823,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u109 Z2357 109),Z7803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3195⟩,⟨⟨(R u79 Z809 79),Z5676,(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1768,(R Z7256 u64 64),Z1768,Z1768⟩,(R u49 Z2579 49),Z3601⟩,⟨⟨(R u70 Z1131 70),(R (R Z5822 u63 63) u127 127),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1989 70),(R (R Z7382 u16 16) u64 64),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R Z2808 u63 63),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4710,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1391,Z6738,Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z7661,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6846,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7851 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3311 u127 127)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5704 u63 63) u127 127),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1850,(R Z7308 u16 16),Z1850,Z1850⟩,Z2649,Z3653⟩,⟨⟨Z1162,(R (R Z5851 u63 63) u127 127),Z1162,Z1162⟩,⟨(R Z2044 u111 111),Z7402,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2852,Z4114⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4973 u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1419,(R Z6775 u16 16),Z1419,Z1419⟩,⟨(R u43 Z2251 43),(R Z7686 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3089⟩,⟨⟨(R Z588 u16 16),(R Z5549 u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u79 Z1610 79),Z6870,(R u79 Z1610 79),(R u79 Z1610 79)⟩,(R u113 Z2511 113),Z3392⟩,⟨⟨(R u20 Z995 20),(R (R Z5760 u63 63) u127 127),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1877,(R Z7327 u16 16),Z1877,Z1877⟩,(R u49 Z2694 49),Z3716⟩,⟨⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R Z5966 u16 16),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨(R u8 Z2062 8),(R Z7482 u64 64),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2877,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4612,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1338 90),(R Z6270 u16 16),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2099 u72 72),Z7568,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u8 Z360 8),Z5032,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1467,Z6802,Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z7782,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 (R Z720 u77 77) 78),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u78 (R Z720 u77 77) 78),(R u78 (R Z720 u77 77) 78)⟩,⟨Z1674,Z7110,Z1674,Z1674⟩,(R u49 Z2532 49),Z3510⟩,⟨⟨(R Z1067 u22 22),Z5802,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1955,(R Z7358 u16 16),Z1955,Z1955⟩,Z2774,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4678,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1357 90),Z6546,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2204,(R Z7642 u64 64),Z2204,Z2204⟩,(R u90 Z2985 90)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5051,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(R Z6828 u64 64),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2361 109),(R Z7832 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3209⟩,⟨⟨(R u78 Z816 78),Z5684,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1782,(R Z7293 u16 16),Z1782,Z1782⟩,(R u113 Z2604 113),Z3615⟩,⟨⟨(R u70 Z1137 70),(R (R Z5831 u63 63) u127 127),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2017,(R (R Z7387 u16 16) u64 64),Z2017,Z2017⟩,(R Z2834 u127 127),Z3866⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),(R (R Z4718 u63 63) u127 127),(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1395,Z6758,Z1395,Z1395⟩,⟨(R u107 Z2239 107),Z7668,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3067⟩,⟨⟨(R u107 (R u79 Z545 79) 107),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u78 Z1561 78),Z6851,(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R Z2483 u111 111),(R Z3315 u127 127)⟩,⟨⟨(R u20 Z941 20),(R (R Z5724 u63 63) u127 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1859,(R Z7313 u16 16),Z1859,Z1859⟩,Z2666,Z3675⟩,⟨⟨(R u20 Z1206 20),Z5857,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2049,Z7407,Z2049,Z2049⟩,(R Z2864 u64 64),(R Z4352 u22 22)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4993,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1423,Z6779,Z1423,Z1423⟩,⟨(R u107 Z2271 107),Z7735,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3095⟩,⟨⟨Z596,(R (R (R Z5558 u63 63) u87 87) u127 127),Z596,Z596⟩,⟨Z1627,Z6874,Z1627,Z1627⟩,(R u113 Z2515 113),Z3397⟩,⟨⟨(R u20 Z999 20),Z5766,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1881,(R Z7334 u16 16),Z1881,Z1881⟩,(R u113 Z2714 113),Z3758⟩,⟨⟨Z1254,Z5990,Z1254,Z1254⟩,⟨Z2066,(R Z7511 u64 64),Z2066,Z2066⟩,Z2881,Z4538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23918 ok23918)
