import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s25408 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 14178131155998) (lf 5639) (lf 5639)) (node (lf 84517) (lf 7048715393062942) (lf 84517) (lf 84517)) (node (lf 28105873039) (lf 22047377416) (lf 28105873039) (lf 28105873039)) (node (lf 29679185) (lf 8319478382252080) (lf 29679185) (lf 29679185))) (node (node (lf 22722974341) (lf 14596229081166) (lf 22722974341) (lf 22722974341)) (node (lf 14645746219) (lf 7049404466883628) (lf 14645746219) (lf 14645746219)) (node (lf 61017) (lf 6274931663331340) (lf 61017) (lf 61017)) (lf 64084188)) (node (node (lf 10884489743) (lf 13763242659856) (lf 10884489743) (lf 10884489743)) (node (lf 16655124874386) (lf 12806270252086) (lf 16655124874386) (lf 16655124874386)) (node (lf 113365) (lf 11429486808100) (lf 113365) (lf 113365)) (lf 208171)) (node (node (lf 6414433838244998) (lf 7895888303269912) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32317) (lf 28361959444) (lf 32317) (lf 32317)) (node (lf 15194165801) (lf 25544391716) (lf 15194165801) (lf 15194165801)) (lf 218023))) (node (node (node (lf 6836920372497540) (lf 12530072972332) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15828072088710) (lf 7471615056047134) (lf 15828072088710) (lf 15828072088710)) (node (lf 15187877449) (lf 7330462296989704) (lf 15187877449) (lf 15187877449)) (node (lf 32409244337) (lf 32798992446) (lf 32409244337) (lf 32409244337))) (node (node (lf 53287563) (lf 6554757911556112) (lf 53287563) (lf 53287563)) (node (lf 25412589221) (lf 8458016311513132) (lf 25412589221) (lf 25412589221)) (node (lf 16934037458070) (lf 7331287467587596) (lf 16934037458070) (lf 16934037458070)) (lf 203659)) (node (node (lf 23798817423) (lf 14588952197144) (lf 23798817423) (lf 23798817423)) (node (lf 10915272581735462) (lf 8458018190561338) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 124645) (lf 13491876431914) (lf 124645) (lf 124645)) (lf 217409)) (node (node (lf 14864921995400) (lf 16515252375580) (lf 14864921995400) (lf 14864921995400)) (node (lf 8036632260609156) (lf 14525085546532) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8742248285587656) (lf 8174891259944998) (lf 8742248285587656) (lf 8742248285587656)) (lf 13424763366416))) (node (node (node (lf 43330181) (lf 63014512) (lf 43330181) (lf 43330181)) (node (lf 31317118629) (lf 7473264323501086) (lf 31317118629) (lf 31317118629)) (node (lf 32401366729) (lf 19095624716) (lf 32401366729) (lf 32401366729)) (lf 65399539)) (node (node (lf 4830535838627795972) (lf 6555170228419600) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 8316454742348964) (lf 47749174) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 59093705) (lf 6626088460504078) (lf 59093705) (lf 59093705)) (lf 216337)) (node (node (lf 39660179) (lf 23125317656) (lf 39660179) (lf 39660179)) (node (lf 25685227187) (lf 7895482428857416) (lf 25685227187) (lf 25685227187)) (node (lf 27576901) (lf 60899432) (lf 27576901) (lf 27576901)) (lf 218445)) (node (node (lf 9998691925764108) (lf 17066889341980) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 31325523593) (lf 61974124) (lf 31325523593) (lf 31325523593)) (node (lf 16386972554410) (lf 8315629286219818) (lf 16386972554410) (lf 16386972554410)) (lf 14182424550424))) (node (node (node (lf 70153) (lf 15418170064954) (lf 70153) (lf 70153)) (node (lf 31590275755) (lf 7893828866436136) (lf 31590275755) (lf 31590275755)) (node (lf 109267) (lf 6625950753114124) (lf 109267) (lf 109267)) (lf 64868023)) (node (node (lf 27821153931) (lf 8456088408053776) (lf 27821153931) (lf 27821153931)) (node (lf 32392960657) (lf 33338486856) (lf 32392960657) (lf 32392960657)) (node (lf 113363) (lf 42018836) (lf 113363) (lf 113363)) (lf 215327)) (node (node (lf 28494080658) (lf 7471614250740760) (lf 28494080658) (lf 28494080658)) (node (lf 16021021) (lf 55382024) (lf 16021021) (lf 16021021)) (node (lf 118375) (lf 8174203796737060) (lf 118375) (lf 118375)) (lf 215393)) (node (node (lf 13078081645710) (lf 32241653788) (lf 13078081645710) (lf 13078081645710)) (node (lf 61707915) (lf 7327988395808776) (lf 61707915) (lf 61707915)) (node (lf 12885191691914318) (lf 23936918576) (lf 12885191691914318) (lf 12885191691914318)) (lf 42768412)))) (node (node (node (node (lf 75397) (lf 15415081746462) (lf 75397) (lf 75397)) (node (lf 11842341913732) (lf 8456090287101982) (lf 11842341913732) (lf 11842341913732)) (node (lf 32132404879) (lf 22315813896) (lf 32132404879) (lf 32132404879)) (node (lf 15195230801) (lf 25548061746) (lf 15195230801) (lf 15195230801))) (node (node (lf 27022144137) (lf 17070130262094) (lf 27022144137) (lf 27022144137)) (node (lf 14642600485) (lf 8738254339730476) (lf 14642600485) (lf 14642600485)) (node (lf 60951) (lf 6908250365648908) (lf 60951) (lf 60951)) (lf 32811104444)) (node (node (lf 10884489737) (lf 14175560046608) (lf 10884489737) (lf 10884489737)) (node (lf 13388309) (lf 7472855227863094) (lf 13388309) (lf 13388309)) (node (lf 115297) (lf 43073572) (lf 115297) (lf 115297)) (lf 214325)) (node (node (lf 19253271211028) (lf 11566088993820) (lf 19253271211028) (lf 19253271211028)) (node (lf 101059) (lf 16246155302932) (lf 101059) (lf 101059)) (node (lf 6489412817325690920) (lf 32792176676) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 214393))) (node (node (node (lf 18092549) (lf 13770112929836) (lf 18092549) (lf 18092549)) (node (lf 6587436581) (lf 7049677465744414) (lf 6587436581) (lf 6587436581)) (node (lf 15187877393) (lf 27952979976) (lf 15187877393) (lf 15187877393)) (node (lf 32408707761) (lf 32811051116) (lf 32408707761) (lf 32408707761))) (node (node (lf 44906123) (lf 11564209944592) (lf 44906123) (lf 44906123)) (node (lf 31855040141) (lf 16515789264940) (lf 31855040141) (lf 31855040141)) (node (lf 31765077) (lf 8597924872222732) (lf 31765077) (lf 31765077)) (lf 198921)) (node (node (lf 23794621065) (lf 6555171302161432) (lf 23794621065) (lf 23794621065)) (node (lf 25683650199) (lf 8458430507424826) (lf 25683650199) (lf 25683650199)) (node (lf 124647) (lf 16790411339818) (lf 124647) (lf 124647)) (lf 200005)) (node (node (lf 15481371) (lf 48788508) (lf 15481371) (lf 15481371)) (node (lf 54366919) (lf 55397414) (lf 54366919) (lf 54366919)) (node (lf 8742248285573288) (lf 31182082086) (lf 8742248285573288) (lf 8742248285573288)) (lf 15419373043728))) (node (node (node (lf 10228231) (lf 13770115551286) (lf 10228231) (lf 10228231)) (node (lf 23800924809) (lf 8740314044999710) (lf 23800924809) (lf 23800924809)) (node (lf 32401366673) (lf 11428944694284) (lf 32401366673) (lf 32401366673)) (lf 64342741)) (node (node (lf 11839114384516) (lf 8736601314180112) (lf 11839114384516) (lf 11839114384516)) (node (lf 8316454742345868) (lf 32260022326) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 56988313) (lf 25270188046) (lf 56988313) (lf 56988313)) (lf 213273)) (node (node (lf 47003283) (lf 11840171038744) (lf 47003283) (lf 47003283)) (node (lf 25416263323) (lf 8742243827507272) (lf 25416263323) (lf 25416263323)) (node (lf 28625445) (lf 13494292351036) (lf 28625445) (lf 28625445)) (lf 221519)) (node (node (lf 10069198377858062) (lf 15418152481820) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 31329723081) (lf 16795921606716) (lf 31329723081) (lf 31329723081)) (node (lf 12814822679300140) (lf 31183130666) (lf 12814822679300140) (lf 12814822679300140)) (lf 17064347627544))) (node (node (node (lf 9808654857) (lf 17068651507770) (lf 9808654857) (lf 9808654857)) (node (lf 16103487915146) (lf 16515252394024) (lf 16103487915146) (lf 16103487915146)) (node (lf 109141) (lf 8385169370662924) (lf 109141) (lf 109141)) (lf 33485089513)) (node (node (lf 10877042234502) (lf 37787664) (lf 10877042234502) (lf 10877042234502)) (node (lf 32258742416) (lf 65073228) (lf 32258742416) (lf 32258742416)) (node (lf 108187) (lf 22855832596) (lf 108187) (lf 108187)) (lf 198949)) (node (node (lf 77335) (lf 7260782894543896) (lf 77335) (lf 77335)) (node (lf 49641133) (lf 28361955340) (lf 49641133) (lf 49641133)) (node (lf 62771943) (lf 7330053738222628) (lf 62771943) (lf 62771943)) (lf 221537)) (node (node (lf 30241272465) (lf 16520352668700) (lf 30241272465) (lf 30241272465)) (node (lf 14651005453) (lf 19899885576) (lf 14651005453) (lf 14651005453)) (node (lf 63299279) (lf 31184703536) (lf 63299279) (lf 63299279)) (lf 28496930844)))) (node (node (node (node (lf 75399) (lf 17064349200414) (lf 75399) (lf 75399)) (node (lf 15691169481860) (lf 26885001246) (lf 15691169481860) (lf 15691169481860)) (node (lf 16383207115918) (lf 22852686856) (lf 16383207115918) (lf 16383207115918)) (node (lf 29676113) (lf 25550683196) (lf 29676113) (lf 29676113))) (node (node (lf 7048439728771718) (lf 17070935568468) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8199096845) (lf 7471891813004332) (lf 8199096845) (lf 8199096845)) (node (lf 126681) (lf 23927481356) (lf 126681) (lf 126681)) (lf 122046)) (node (node (lf 9575653213214728) (lf 8458424870280208) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 30702117) (lf 15417615620150) (lf 30702117) (lf 30702117)) (node (lf 30256771280) (lf 16239850215460) (lf 30256771280) (lf 30256771280)) (lf 214327)) (node (node (lf 20574972553) (lf 14177439071260) (lf 20574972553) (lf 20574972553)) (node (lf 11428729413) (lf 28369305660) (lf 11428729413) (lf 11428729413)) (node (lf 33481412265) (lf 8316453114640420) (lf 33481412265) (lf 33481412265)) (lf 201607))) (node (node (node (lf 18106885) (lf 51211318) (lf 18106885) (lf 18106885)) (node (lf 14105727527) (lf 8457052359783454) (lf 14105727527) (lf 14105727527)) (node (lf 15192072781) (lf 6909074462504968) (lf 15192072781) (lf 15192072781)) (node (lf 16593399685296) (lf 8177093236006972) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 3896777227) (lf 13763241588752) (lf 3896777227) (lf 3896777227)) (node (lf 25413638797) (lf 8739903607184428) (lf 25413638797) (lf 25413638797)) (node (lf 25473561) (lf 19901458446) (lf 25473561) (lf 25473561)) (lf 198925)) (node (node (lf 28097979021) (lf 7469964983286808) (lf 28097979021) (lf 28097979021)) (node (lf 16930540709030) (lf 8459667458015290) (lf 16930540709030) (lf 16930540709030)) (node (lf 120483) (lf 14317315465264) (lf 120483) (lf 120483)) (lf 211273)) (node (node (lf 49102491) (lf 55617564) (lf 49102491) (lf 49102491)) (node (lf 10890807817) (lf 46704178) (lf 10890807817) (lf 10890807817)) (node (lf 28628523) (lf 8175715893671974) (lf 28628523) (lf 28628523)) (lf 21917349912))) (node (node (node (lf 43848327) (lf 14594749278262) (lf 43848327) (lf 43848327)) (node (lf 12117354301576) (lf 23129511976) (lf 12117354301576) (lf 12117354301576)) (node (lf 32405562001) (lf 12940773193740) (lf 32405562001) (lf 32405562001)) (lf 65400563)) (node (node (lf 73231) (lf 7259544870211600) (lf 73231) (lf 73231)) (node (lf 29647405) (lf 27697650746) (lf 29647405) (lf 29647405)) (node (lf 47691) (lf 8316450161850382) (lf 47691) (lf 47691)) (lf 211229)) (node (node (lf 7614997) (lf 8737564460603416) (lf 7614997) (lf 7614997)) (node (lf 13081982624922) (lf 17074673999948) (lf 13081982624922) (lf 13081982624922)) (node (lf 61196997) (lf 16380510395452) (lf 61196997) (lf 61196997)) (lf 217429)) (node (node (lf 25677872791) (lf 14183076237340) (lf 25677872791) (lf 25677872791)) (node (lf 7614145052117128) (lf 16246171031632) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 63298283) (lf 7331291494119466) (lf 63298283) (lf 63298283)) (lf 26217568284))) (node (node (node (lf 4758337233296296964) (lf 15420057501768) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 6588487205) (lf 25009615916) (lf 6588487205) (lf 6588487205)) (node (lf 6128983214411523092) (lf 6204150601765900) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33484826840)) (node (node (lf 14177456430726) (lf 33323806736) (lf 14177456430726) (lf 14177456430726)) (node (lf 15494707) (lf 33340059726) (lf 15494707) (lf 15494707)) (node (lf 25475669) (lf 25271760916) (lf 25475669) (lf 25475669)) (lf 208165)) (node (node (lf 40185491) (lf 7472851201331224) (lf 40185491) (lf 40185491)) (node (lf 16545311) (lf 55384076) (lf 16545311) (lf 16545311)) (node (lf 64872167) (lf 23665336356) (lf 64872167) (lf 64872167)) (lf 209257)) (node (node (lf 30107054224) (lf 17070915889180) (lf 30107054224) (lf 30107054224)) (node (lf 5984586550283113484) (lf 12116138418184) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 123505) (lf 7331292299425840) (lf 123505) (lf 123505)) (lf 33337176092)))) (node (node (node (node (lf 83595) (lf 15419379335208) (lf 83595) (lf 83595)) (node (lf 5299825683971458054) (lf 30106239006) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 13040393805) (lf 8174474916549640) (lf 13040393805) (lf 13040393805)) (node (lf 32409246441) (lf 31724722236) (lf 32409246441) (lf 32409246441))) (node (node (lf 11279883) (lf 17074693664880) (lf 11279883) (lf 11279883)) (node (lf 23801976485) (lf 13767000756268) (lf 23801976485) (lf 23801976485)) (node (lf 108183) (lf 31175266316) (lf 108183) (lf 108183)) (lf 62065)) (node (node (lf 28089589389) (lf 39860248) (lf 28089589389) (lf 28089589389)) (node (lf 21181183845396) (lf 7895892329801782) (lf 21181183845396) (lf 21181183845396)) (node (lf 30255718560) (lf 13491339560998) (lf 30255718560) (lf 30255718560)) (lf 209815)) (node (node (lf 11015690987656) (lf 17063668104220) (lf 11015690987656) (lf 11015690987656)) (node (lf 28641168005) (lf 31730778220) (lf 28641168005) (lf 28641168005)) (node (lf 33483510473) (lf 22860551206) (lf 33483510473) (lf 33483510473)) (lf 26210220048))) (node (node (node (lf 51712645) (lf 55658068) (lf 51712645) (lf 51712645)) (node (lf 14103628297) (lf 8739489411272734) (lf 14103628297) (lf 14103628297)) (node (lf 13040390673) (lf 8386818101245960) (lf 13040390673) (lf 13040390673)) (node (lf 64874163) (lf 8389848737566780) (lf 64874163) (lf 64874163))) (node (node (lf 10342375949) (lf 16512031143952) (lf 10342375949) (lf 10342375949)) (node (lf 31859235493) (lf 8459665578967084) (lf 31859235493) (lf 31859235493)) (node (lf 59093717) (lf 12940773718030) (lf 59093717) (lf 59093717)) (lf 206095)) (node (node (lf 28097987217) (lf 7048439709847576) (lf 28097987217) (lf 28097987217)) (node (lf 95803) (lf 15420031539272) (lf 95803) (lf 95803)) (node (lf 8530729332999330) (lf 12943194355762) (lf 8530729332999330) (lf 8530729332999330)) (lf 221513)) (node (node (lf 9996488740972556) (lf 13768341875740) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5911824443228325896) (lf 55409726) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62248619) (lf 6626779413372970) (lf 62248619) (lf 62248619)) (lf 51195928))) (node (node (node (lf 52240007) (lf 17068650459190) (lf 52240007) (lf 52240007)) (node (lf 15966585310344) (lf 28498241576) (lf 15966585310344) (lf 15966585310344)) (node (lf 16522794081424) (lf 16239308101644) (lf 16522794081424) (lf 16522794081424)) (lf 126707)) (node (node (lf 4866634042318787590) (lf 7048713514014736) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 29647377) (lf 33334816826) (lf 29647377) (lf 29647377)) (node (lf 42523) (lf 11291507836948) (lf 42523) (lf 42523)) (lf 218397)) (node (node (lf 28628560531) (lf 30104666136) (lf 28628560531) (lf 28628560531)) (node (lf 96829) (lf 8742244632813646) (lf 96829) (lf 96829)) (node (lf 62245541) (lf 16245755795536) (lf 62245541) (lf 62245541)) (lf 221527)) (node (node (lf 11016497343630) (lf 17069305270300) (lf 11016497343630) (lf 11016497343630)) (node (lf 8177645701662856) (lf 6202088480577544) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62245549) (lf 7331841249937450) (lf 62245549) (lf 62245549)) (lf 26220194844))) (node (node (node (lf 22722974343) (lf 28505319500) (lf 22722974343) (lf 22722974343)) (node (lf 8199099941) (lf 28499290156) (lf 8199099941) (lf 8199099941)) (node (lf 7755433910044820) (lf 7330050516997132) (lf 7755433910044820) (lf 7755433910044820)) (lf 64346845)) (node (node (lf 6581132813) (lf 7049675586696208) (lf 6581132813) (lf 6581132813)) (node (lf 32664020627) (lf 32271032416) (lf 32664020627) (lf 32664020627)) (node (lf 24422941) (lf 31177363476) (lf 24422941) (lf 24422941)) (lf 207143)) (node (node (lf 41758355) (lf 16513104910360) (lf 41758355) (lf 41758355)) (node (lf 50165431) (lf 16246153205772) (lf 50165431) (lf 50165431)) (node (lf 60657319) (lf 8315628480913444) (lf 60657319) (lf 60657319)) (lf 209261)) (node (node (lf 84643) (lf 6555859302240286) (lf 84643) (lf 84643)) (node (lf 6020121941324106766) (lf 14315161690120) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195757105) (lf 8597929704060976) (lf 15195757105) (lf 15195757105)) (lf 13425303909406))))) (node (node (node (node (node (lf 4650039322884967428) (lf 14182426123294) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5263725831013024772) (lf 11840976345118) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 32132931271) (lf 6625950216243208) (lf 32132931271) (lf 32132931271)) (node (lf 29679153) (lf 8389847126954032) (lf 29679153) (lf 29679153))) (node (node (lf 22722978441) (lf 15420862808142) (lf 22722978441) (lf 22722978441)) (node (lf 14641550861) (lf 7260510700989484) (lf 14641550861) (lf 14641550861)) (node (lf 45591) (lf 23659044876) (lf 45591) (lf 45591)) (lf 64084156)) (node (node (lf 6581131785) (lf 7261743893483536) (lf 6581131785) (lf 6581131785)) (node (lf 16016933) (lf 7260786921075766) (lf 16016933) (lf 16016933)) (node (lf 49759) (lf 11704364717092) (lf 49759) (lf 49759)) (lf 198961)) (node (node (lf 78361) (lf 8740313239693336) (lf 78361) (lf 78361)) (node (lf 32305) (lf 55388180) (lf 32305) (lf 32305)) (node (lf 16267907625) (lf 27960320036) (lf 16267907625) (lf 16267907625)) (lf 203659))) (node (node (node (lf 68101) (lf 13424770706476) (lf 68101) (lf 68101)) (node (lf 8104935117636742) (lf 7893827524258846) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 10892382737) (lf 8174887233413128) (lf 10892382737) (lf 10892382737)) (node (lf 32409232049) (lf 31726819396) (lf 32409232049) (lf 32409232049))) (node (node (lf 40705675) (lf 10464707751952) (lf 40705675) (lf 40705675)) (node (lf 23264578189) (lf 8739491290320940) (lf 23264578189) (lf 23264578189)) (node (lf 111193) (lf 8175712404011020) (lf 111193) (lf 111193)) (lf 208131)) (node (node (lf 28093784719) (lf 15413589063704) (lf 28093784719) (lf 28093784719)) (node (lf 10915272581735446) (lf 16517668313146) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 117443) (lf 14316510158890) (lf 117443) (lf 117443)) (lf 219457)) (node (node (lf 79387) (lf 17065010286620) (lf 79387) (lf 79387)) (node (lf 15696546595972) (lf 14527769911332) (lf 15696546595972) (lf 15696546595972)) (node (lf 8742248285587624) (lf 25276479526) (lf 8742248285587624) (lf 8742248285587624)) (lf 13770105589776))) (node (node (node (lf 51718789) (lf 65095288) (lf 51718789) (lf 51718789)) (node (lf 23800925833) (lf 8458426749328414) (lf 23800925833) (lf 23800925833)) (node (lf 28105872017) (lf 6624438924614668) (lf 28105872017) (lf 28105872017)) (lf 64349909)) (node (node (lf 4830535840239196676) (lf 7047751441333264) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 8315629705185420) (lf 27696602166) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 65389273) (lf 22854259726) (lf 65389273) (lf 65389273)) (lf 218385)) (node (node (lf 40708755) (lf 6415395885439000) (lf 40708755) (lf 40708755)) (node (lf 25685227179) (lf 8458432386473032) (lf 25685227179) (lf 25685227179)) (node (lf 27576869) (lf 61948012) (lf 27576869) (lf 27576869)) (lf 210255)) (node (node (lf 81439) (lf 13768878748700) (lf 81439) (lf 81439)) (node (lf 31327621829) (lf 64071284) (lf 31327621829) (lf 31327621829)) (node (lf 121453) (lf 23935345706) (lf 121453) (lf 121453)) (lf 14590446446616))) (node (node (node (lf 5509489161) (lf 15419384053818) (lf 5509489161) (lf 5509489161)) (node (lf 31586604683) (lf 8738253802859560) (lf 31586604683) (lf 31586604683)) (node (lf 108227) (lf 7329638200133644) (lf 108227) (lf 108227)) (lf 127609)) (node (node (lf 21378702983) (lf 8737563386861584) (lf 21378702983) (lf 21378702983)) (node (lf 32392958609) (lf 55617612) (lf 32392958609) (lf 32392958609)) (node (lf 113355) (lf 12940775290900) (lf 113355) (lf 113355)) (lf 217375)) (node (node (lf 14588969297028) (lf 8738251655375896) (lf 14588969297028) (lf 14588969297028)) (node (lf 31277) (lf 14525078206472) (lf 31277) (lf 31277)) (node (lf 29151847) (lf 6204153822991396) (lf 29151847) (lf 29151847)) (lf 217441)) (node (node (lf 21650813585) (lf 33317492764) (lf 21650813585) (lf 21650813585)) (node (lf 16108059722890) (lf 11014210853896) (lf 16108059722890) (lf 16108059722890)) (node (lf 63299307) (lf 25279100976) (lf 63299307) (lf 63299307)) (lf 51157020)))) (node (node (node (node (lf 83589) (lf 15419376713758) (lf 83589) (lf 83589)) (node (lf 15691170269858) (lf 8737565265909790) (lf 15691170269858) (lf 15691170269858)) (node (lf 16383207118022) (lf 6626087655197704) (lf 16383207118022) (lf 16383207118022)) (node (lf 15195230769) (lf 27963990066) (lf 15195230769) (lf 15195230769))) (node (node (lf 7047339141565572) (lf 15421659725908) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8200149517) (lf 7049679344792620) (lf 8200149517) (lf 8200149517)) (node (lf 6165082517612825622) (lf 8174887770284044) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 64872127)) (node (node (lf 9575649051678728) (lf 15412515346448) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 30696997) (lf 7895067696074806) (lf 30696997) (lf 30696997)) (node (lf 25473617) (lf 12941315307556) (lf 25473617) (lf 25473617)) (lf 219445)) (node (node (lf 19253271211016) (lf 41434140) (lf 19253271211016) (lf 19253271211016)) (node (lf 102083) (lf 28363014180) (lf 102083) (lf 102083)) (node (lf 33483510503) (lf 6909078220601380) (lf 33483510503) (lf 33483510503)) (lf 215971))) (node (node (node (lf 9705989) (lf 26217584684) (lf 9705989) (lf 9705989)) (node (lf 5513169417) (lf 12803049026590) (lf 5513169417) (lf 5513169417)) (node (lf 13040392777) (lf 31174217736) (lf 13040392777) (lf 13040392777)) (node (lf 32407659185) (lf 7331843665856572) (lf 32407659185) (lf 32407659185))) (node (node (lf 53302923) (lf 37763088) (lf 53302923) (lf 53302923)) (node (lf 25413638821) (lf 17065547175980) (lf 25413638821) (lf 25413638821)) (node (lf 23374361) (lf 7331837223405580) (lf 23374361) (lf 23374361)) (lf 201993)) (node (node (lf 28089588361) (lf 7047752515075096) (lf 28089588361) (lf 28089588361)) (node (lf 25683644055) (lf 8739905486232634) (lf 25683644055) (lf 25683644055)) (node (lf 118467) (lf 46219312) (lf 118467) (lf 118467)) (lf 202053)) (node (node (lf 15482395) (lf 52465692) (lf 15482395) (lf 15482395)) (node (lf 8106588688450694) (lf 55399466) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8742248285049000) (lf 31718955046) (lf 8742248285049000) (lf 8742248285049000)) (lf 16518884679696))) (node (node (node (lf 10231303) (lf 26220206134) (lf 10231303) (lf 10231303)) (node (lf 31319216805) (lf 8459663699918878) (lf 31319216805) (lf 31319216805)) (node (lf 32405562057) (lf 11703822603276) (lf 32405562057) (lf 32405562057)) (lf 17075377129684)) (node (node (lf 23123270282) (lf 22586347536) (lf 23123270282) (lf 23123270282)) (node (lf 90673) (lf 33333768246) (lf 90673) (lf 90673)) (node (lf 65385113) (lf 6909075267811342) (lf 65385113) (lf 65385113)) (lf 214297)) (node (node (lf 7400970914441363) (lf 7470927055968280) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25416259227) (lf 15420836846668) (lf 25416259227) (lf 25416259227)) (node (lf 26511909) (lf 14318926078012) (lf 26511909) (lf 26511909)) (lf 211285)) (node (node (lf 10069198377856014) (lf 16517668303900) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 31327621769) (lf 14527778299972) (lf 31327621769) (lf 31327621769)) (node (lf 6561189211801688108) (lf 31720003626) (lf 6561189211801688108) (lf 6561189211801688108)) (lf 17068642594840))) (node (node (node (lf 4757210232804084740) (lf 26894702664) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8245948021818506) (lf 7473265665678376) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 15725791765) (lf 8596275604768780) (lf 15725791765) (lf 15725791765)) (lf 33484559065)) (node (node (lf 7258857692533894) (lf 28491950096) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32258740368) (lf 28508203086) (lf 32258740368) (lf 32258740368)) (node (lf 104091) (lf 23661142036) (lf 104091) (lf 104091)) (lf 199973)) (node (node (lf 8139287) (lf 8457051554477080) (lf 8139287) (lf 8139287)) (node (lf 49640620) (lf 14521858017292) (lf 49640620) (lf 49640620)) (node (lf 64869095) (lf 8174478674646052) (lf 64869095) (lf 64869095)) (lf 199017)) (node (node (lf 21650550928) (lf 17070110579740) (lf 21650550928) (lf 21650550928)) (node (lf 14649952781) (lf 11291504691208) (lf 14649952781) (lf 14649952781)) (node (lf 62772943) (lf 31721576496) (lf 62772943) (lf 62772943)) (lf 28505319452)))) (node (node (node (node (lf 83591) (lf 17068644167710) (lf 83591) (lf 83591)) (node (lf 85543) (lf 41457694) (lf 85543) (lf 85543)) (node (lf 16383071587470) (lf 6626362533106696) (lf 16383071587470) (lf 16383071587470)) (node (lf 29676081) (lf 26355992636) (lf 29676081) (lf 29676081))) (node (node (lf 7048439728771716) (lf 16522781974624) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 14645746213) (lf 7894104281216044) (lf 14645746213) (lf 14645746213)) (node (lf 111255) (lf 25269663756) (lf 111255) (lf 111255)) (lf 64609470)) (node (node (lf 19499129481) (lf 8459661820870672) (lf 19499129481) (lf 19499129481)) (node (lf 30702101) (lf 17066889353270) (lf 30702101) (lf 30702101)) (node (lf 15491466895520) (lf 12116950016038) (lf 15491466895520) (lf 15491466895520)) (lf 219447)) (node (node (lf 21649239689) (lf 14589757504540) (lf 21649239689) (lf 21649239689)) (node (lf 5840188786643076100) (lf 28369829950) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 33483510501) (lf 8386821859342372) (lf 33483510501) (lf 33483510501)) (lf 213919))) (node (node (node (lf 37032581) (lf 51213370) (lf 37032581) (lf 37032581)) (node (lf 14103629321) (lf 8738527338591262) (lf 14103629321) (lf 14103629321)) (node (lf 13040392721) (lf 7331286930716680) (lf 13040392721) (lf 13040392721)) (node (lf 16593398636720) (lf 8317830725410876) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 10339228171) (lf 19347290128) (lf 10339228171) (lf 10339228171)) (node (lf 31859237549) (lf 7895890987624492) (lf 31859237549) (lf 31859237549)) (node (lf 31765065) (lf 11291506264078) (lf 31765065) (lf 31765065)) (lf 203021)) (node (node (lf 23798817417) (lf 7892177451498520) (lf 23798817417) (lf 23798817417)) (node (lf 16930540709014) (lf 8741142436823098) (lf 16930540709014) (lf 16930540709014)) (node (lf 124611) (lf 16241460828208) (lf 124611) (lf 124611)) (lf 213321)) (node (node (lf 49100427) (lf 58769436) (lf 49100427) (lf 49100427)) (node (lf 14112033289) (lf 14526162962482) (lf 14112033289) (lf 14112033289)) (node (lf 29152811) (lf 8316453383075878) (lf 29152811) (lf 29152811)) (lf 26212317208))) (node (node (node (lf 52236935) (lf 15417633194038) (lf 52236935) (lf 52236935)) (node (lf 15966585310372) (lf 8737566608087080) (lf 15966585310372) (lf 15966585310372)) (node (lf 16522794081480) (lf 13490529011724) (lf 16522794081480) (lf 16522794081480)) (lf 127735)) (node (node (lf 10607664651) (lf 23123220496) (lf 10607664651) (lf 10607664651)) (node (lf 15179471377) (lf 28502960186) (lf 15179471377) (lf 15179471377)) (node (lf 63069) (lf 8386818906552334) (lf 63069) (lf 63069)) (lf 212253)) (node (node (lf 11416121877) (lf 26883428376) (lf 11416121877) (lf 11416121877)) (node (lf 13081982620826) (lf 7895895551027278) (lf 13081982620826) (lf 13081982620826)) (node (lf 61196965) (lf 14319999819844) (lf 61196965) (lf 61196965)) (lf 218453)) (node (node (lf 25677872783) (lf 14595394670620) (lf 25677872783) (lf 25677872783)) (node (lf 8177095005538440) (lf 16799283079276) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248621) (lf 8175716430542890) (lf 62248621) (lf 62248621)) (lf 83484))) (node (node (node (lf 20573393543) (lf 16519569137736) (lf 20573393543) (lf 20573393543)) (node (lf 8200149547) (lf 26888671276) (lf 8200149547) (lf 8200149547)) (node (lf 6128983214008076308) (lf 22853735436) (lf 6128983214008076308) (lf 6128983214008076308)) (lf 17144231350488)) (node (node (lf 14177456166022) (lf 6556819495873552) (lf 14177456166022) (lf 14177456166022)) (node (lf 25146779283) (lf 30120394836) (lf 25146779283) (lf 25146779283)) (node (lf 25475661) (lf 25540197396) (lf 25475661) (lf 25475661)) (lf 197927)) (node (node (lf 41759383) (lf 7895063669542936) (lf 41759383) (lf 41759383)) (node (lf 16543263) (lf 14525079255052) (lf 16543263) (lf 16543263)) (node (lf 62770887) (lf 6626778608066596) (lf 62770887) (lf 62770887)) (lf 200045)) (node (node (lf 18979) (lf 16522768597020) (lf 18979) (lf 18979)) (node (lf 106063) (lf 42012680) (lf 106063) (lf 106063)) (node (lf 15195757161) (lf 8175717235849264) (lf 15195757161) (lf 15195757161)) (lf 13422887981086)))) (node (node (node (node (lf 99979) (lf 17065021599784) (lf 99979) (lf 99979)) (node (lf 31052354215) (lf 32253730846) (lf 31052354215) (lf 31052354215)) (node (lf 15187877453) (lf 23657996296) (lf 15187877453) (lf 15187877453)) (node (lf 32409246417) (lf 31993158716) (lf 32409246417) (lf 32409246417))) (node (node (lf 37558923) (lf 10464695169040) (lf 37558923) (lf 37558923)) (node (lf 25413638827) (lf 7261747651579948) (lf 25413638827) (lf 25413638827)) (node (lf 126663) (lf 31712139276) (lf 126663) (lf 126663)) (lf 62049)) (node (node (lf 21647138441) (lf 13764315330584) (lf 21647138441) (lf 21647138441)) (node (lf 21181183838228) (lf 8740317266225206) (lf 21181183838228) (lf 21181183838228)) (node (lf 54887) (lf 12117486886954) (lf 54887) (lf 54887)) (lf 211265)) (node (node (lf 14864921996436) (lf 44060700) (lf 14864921996436) (lf 14864921996436)) (node (lf 15696547384002) (lf 31999213678) (lf 15696547384002) (lf 15696547384002)) (node (lf 33483510441) (lf 6626366559638566) (lf 33483510441) (lf 33483510441)) (lf 11222518873104))) (node (node (node (lf 39131781) (lf 55674452) (lf 39131781) (lf 39131781)) (node (lf 14105727497) (lf 15414394394654) (lf 14105727497) (lf 14105727497)) (node (lf 15187874321) (lf 8317823746088968) (lf 15187874321) (lf 15187874321)) (node (lf 16937804211378) (lf 8390123615475772) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 10346570253) (lf 17061789054992) (lf 10346570253) (lf 10346570253)) (node (lf 31855037069) (lf 8741140557774892) (lf 31855037069) (lf 31855037069)) (node (lf 56994505) (lf 13490529536014) (lf 56994505) (lf 56994505)) (lf 211217)) (node (node (lf 6203464102779016) (lf 11565293129752) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 5658706694147429402) (lf 16519547361352) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 117349) (lf 13080633310258) (lf 117349) (lf 117349)) (lf 211277)) (node (node (lf 9998687764228108) (lf 24447577116) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5912387943877872648) (lf 55412804) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62772939) (lf 6908254392180778) (lf 62772939) (lf 62772939)) (lf 12803740038168))) (node (node (node (lf 43855495) (lf 14182433463354) (lf 43855495) (lf 43855495)) (node (lf 15966585309320) (lf 30108860456) (lf 15966585309320) (lf 15966585309320)) (node (lf 8459670569717904) (lf 5992632050796556) (lf 8459670569717904) (lf 8459670569717904)) (lf 64874167)) (node (node (lf 9505142734590982) (lf 11839097296912) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 10703752284622864) (lf 52467784) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 63051) (lf 11703824700436) (lf 63051) (lf 63051)) (lf 220445)) (node (node (lf 28628560517) (lf 32252157976) (lf 28628560517) (lf 28628560517)) (node (lf 31291) (lf 8741145926484052) (lf 31291) (lf 31291)) (node (lf 64342725) (lf 6203878945082404) (lf 64342725) (lf 64342725)) (lf 207763)) (node (node (lf 13078217176214) (lf 27669338140) (lf 13078217176214) (lf 13078217176214)) (node (lf 20748875) (lf 18826139656) (lf 20748875) (lf 20748875)) (node (lf 16524545476780) (lf 8176266186360874) (lf 16524545476780) (lf 16524545476780)) (lf 26221245468))) (node (node (node (lf 27017941639) (lf 30115938380) (lf 27017941639) (lf 27017941639)) (node (lf 6051088909) (lf 30109909036) (lf 6051088909) (lf 6051088909)) (node (lf 8600134121530516) (lf 8174475453420556) (lf 8600134121530516) (lf 8600134121530516)) (lf 64346813)) (node (node (lf 10876100109) (lf 7260781820802064) (lf 10876100109) (lf 10876100109)) (node (lf 12806297306258) (lf 33344778336) (lf 12806297306258) (lf 12806297306258)) (node (lf 24418845) (lf 31714236436) (lf 24418845) (lf 24418845)) (lf 208167)) (node (node (lf 41758343) (lf 17062862821400) (lf 41758343) (lf 41758343)) (node (lf 50165407) (lf 16795909023756) (lf 50165407) (lf 50165407)) (node (lf 8671741968485542) (lf 8597103459721252) (lf 8671741968485542) (lf 8671741968485542)) (lf 197999)) (node (node (lf 85667) (lf 7470652983365662) (lf 85667) (lf 85667)) (node (lf 6020685853485732878) (lf 5851894024521736) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29679209) (lf 7331842055243824) (lf 29679209) (lf 29679209)) (lf 13765814292510))))) (node (node (node (node (node (lf 69253) (lf 14590448019486) (lf 69253) (lf 69253)) (node (lf 23264053893) (lf 7259821627168798) (lf 23264053893) (lf 23264053893)) (node (lf 28105870991) (lf 8174062599686152) (lf 28105870991) (lf 28105870991)) (node (lf 15195742769) (lf 8390122004863024) (lf 15195742769) (lf 15195742769))) (node (node (lf 27017945737) (lf 16520374444110) (lf 27017945737) (lf 27017945737)) (node (lf 8200149541) (lf 7893829403307052) (lf 8200149541) (lf 8200149541)) (node (lf 60999) (lf 6626775386841100) (lf 60999) (lf 60999)) (lf 64075964)) (node (node (lf 10876099081) (lf 7895062595801104) (lf 10876099081) (lf 10876099081)) (node (lf 16016917) (lf 7894105623393334) (lf 16016917) (lf 16016917)) (node (lf 48719) (lf 12116681580580) (lf 48719) (lf 48719)) (lf 201009)) (node (node (lf 19244814706696) (lf 8741137873420312) (lf 19244814706696) (lf 19244814706696)) (node (lf 42965956656) (lf 14525081352212) (lf 42965956656) (lf 42965956656)) (node (lf 6489413298765219880) (lf 31181557796) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 211321))) (node (node (node (lf 3412485) (lf 12804950881324) (lf 3412485) (lf 3412485)) (node (lf 15829951136902) (lf 8456777481874462) (lf 15829951136902) (lf 15829951136902)) (node (lf 15192072783) (lf 25268615176) (lf 15192072783) (lf 15192072783)) (node (lf 32408720081) (lf 32803711056) (lf 32408720081) (lf 32408720081))) (node (node (lf 44899979) (lf 8454714018508816) (lf 44899979) (lf 44899979)) (node (lf 31855040165) (lf 14179318143020) (lf 31855040165) (lf 31855040165)) (node (lf 25473621) (lf 8316449893414924) (lf 25473621) (lf 25473621)) (lf 209815)) (node (node (lf 28097979023) (lf 16513104885784) (lf 28097979023) (lf 28097979023)) (node (lf 10915272581729302) (lf 17067426224186) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 117411) (lf 15965777612842) (lf 117411) (lf 117411)) (lf 222127)) (node (node (lf 8141339) (lf 45111324) (lf 8141339) (lf 8141339)) (node (lf 101959) (lf 16246159497252) (lf 101959) (lf 101959)) (node (lf 8460291869348008) (lf 25544916006) (lf 8460291869348008) (lf 8460291869348008)) (lf 26210244624))) (node (node (node (lf 51726981) (lf 65111672) (lf 51726981) (lf 51726981)) (node (lf 31319216807) (lf 8739901728136222) (lf 31319216807) (lf 31319216807)) (node (lf 32405562063) (lf 19900934156) (lf 32405562063) (lf 32405562063)) (lf 65399525)) (node (node (lf 11839114384516) (lf 10877024615440) (lf 11839114384516) (lf 11839114384516)) (node (lf 8316454742348940) (lf 28501911606) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 59093657) (lf 6626363338413070) (lf 59093657) (lf 59093657)) (lf 220433)) (node (node (lf 47000211) (lf 6556133374842904) (lf 47000211) (lf 47000211)) (node (lf 25685227163) (lf 7895894745720904) (lf 25685227163) (lf 25685227163)) (node (lf 30726757) (lf 64045172) (lf 30726757) (lf 30726757)) (lf 213327)) (node (node (lf 10069194215795726) (lf 24984450076) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 28104297097) (lf 14526165583932) (lf 28104297097) (lf 28104297097)) (node (lf 15195216429) (lf 25277528106) (lf 15195216429) (lf 15195216429)) (lf 15419375140888))) (node (node (node (lf 9804456457) (lf 16518895689786) (lf 9804456457) (lf 9804456457)) (node (lf 12804953031818) (lf 7894103744345128) (lf 12804953031818) (lf 12804953031818)) (node (lf 124627) (lf 8174063136557068) (lf 124627) (lf 124627)) (lf 31779433)) (node (node (lf 27821153927) (lf 24465402896) (lf 27821153927) (lf 27821153927)) (node (lf 23801712784) (lf 58769484) (lf 23801712784) (lf 23801712784)) (node (lf 113307) (lf 16239310198804) (lf 113307) (lf 113307)) (lf 218399)) (node (node (lf 28493292676) (lf 7049676660438040) (lf 28493292676) (lf 28493292676)) (node (lf 31261) (lf 16383591111688) (lf 31261) (lf 31261)) (node (lf 27577895) (lf 22860026916) (lf 27577895) (lf 27577895)) (lf 218465)) (node (node (lf 30241275545) (lf 14596199980060) (lf 30241275545) (lf 30241275545)) (node (lf 14651005509) (lf 6624438387743752) (lf 14651005509) (lf 14651005509)) (node (lf 32409245391) (lf 25547537456) (lf 32409245391) (lf 32409245391)) (lf 27691621404)))) (node (node (node (node (lf 99973) (lf 16514593382430) (lf 99973) (lf 99973)) (node (lf 8033879178167428) (lf 24469072926) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 14321487285390) (lf 8174200038640648) (lf 14321487285390) (lf 14321487285390)) (node (lf 29678161) (lf 31722100786) (lf 29678161) (lf 29678161))) (node (node (lf 7048438653193348) (lf 15421668114516) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 14645748269) (lf 12804928074796) (lf 14645748269) (lf 14645748269)) (node (lf 111315) (lf 8315625259687948) (lf 111315) (lf 111315)) (lf 126190)) (node (node (lf 9575653213215756) (lf 16512031168528) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 30696981) (lf 8739492632498230) (lf 30696981) (lf 30696981)) (node (lf 12391577405141072) (lf 14315704852516) (lf 12391577405141072) (lf 12391577405141072)) (lf 220469)) (node (node (lf 19253271209992) (lf 13765120637980) (lf 19253271209992) (lf 19253271209992)) (node (lf 104131) (lf 28363538470) (lf 104131) (lf 104131)) (node (lf 32407670441) (lf 7331290688813092) (lf 32407670441) (lf 32407670441)) (lf 217465))) (node (node (node (lf 18094597) (lf 14591657289772) (lf 18094597) (lf 18094597)) (node (lf 14103629349) (lf 7471889933956126) (lf 14103629349) (lf 14103629349)) (node (lf 15187876425) (lf 31711090696) (lf 15187876425) (lf 15187876425)) (node (lf 16593399697616) (lf 8176268602279996) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 7118946179815563) (lf 12526286288912) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 23801973389) (lf 7895478670761004) (lf 23801973389) (lf 23801973389)) (node (lf 25473609) (lf 8177086793555980) (lf 25473609) (lf 25473609)) (lf 206089)) (node (node (lf 23798817421) (lf 10878098357272) (lf 23798817421) (lf 23798817421)) (node (lf 33201942183) (lf 8458842824288314) (lf 33201942183) (lf 33201942183)) (node (lf 124651) (lf 12942925920304) (lf 124651) (lf 124651)) (lf 206149)) (node (node (lf 41760403) (lf 38940) (lf 41760403) (lf 41760403)) (node (lf 102985) (lf 55402544) (lf 102985) (lf 102985)) (node (lf 120427) (lf 6909078489036838) (lf 120427) (lf 120427)) (lf 17064345530384))) (node (node (node (lf 37556871) (lf 14182432414774) (lf 37556871) (lf 37556871)) (node (lf 31317117577) (lf 8741138678726686) (lf 31317117577) (lf 31317117577)) (node (lf 30253879953) (lf 12116139466764) (lf 30253879953) (lf 30253879953)) (lf 126583)) (node (node (lf 23122482308) (lf 7048438636105744) (lf 23122482308) (lf 23122482308)) (node (lf 12868137) (lf 26892341306) (lf 12868137) (lf 12868137)) (node (lf 8741146621743256) (lf 7331287736023054) (lf 8741146621743256) (lf 8741146621743256)) (lf 217369)) (node (node (lf 76309) (lf 7893139524179992) (lf 76309) (lf 76309)) (node (lf 25684698795) (lf 16520352668748) (lf 25684698795) (lf 25684698795)) (node (lf 62247653) (lf 15968193531964) (lf 62247653) (lf 62247653)) (lf 212309)) (node (node (lf 21650814607) (lf 17067426214940) (lf 21650814607) (lf 21650814607)) (node (lf 31329718921) (lf 16246167885892) (lf 31329718921) (lf 31329718921)) (node (lf 12814822679287852) (lf 32793749546) (lf 12814822679287852) (lf 12814822679287852)) (lf 21918923804))) (node (node (node (lf 4758336132710927364) (lf 14183106911304) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 16105366963338) (lf 8739903070313512) (lf 16105366963338) (lf 16105366963338)) (node (lf 6128983214411523140) (lf 22316862476) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 17144231350488)) (node (node (lf 14175577117830) (lf 30102568976) (lf 14175577117830) (lf 14175577117830)) (node (lf 16516476129424) (lf 30118821966) (lf 16516476129424) (lf 16516476129424)) (node (lf 29583053978) (lf 8597101312237588) (lf 29583053978) (lf 29583053978)) (lf 202021)) (node (node (lf 14430743) (lf 8738526533284888) (lf 14430743) (lf 14430743)) (node (lf 97855) (lf 14523468636172) (lf 97855) (lf 97855)) (node (lf 61198023) (lf 8315216164049956) (lf 61198023) (lf 61198023)) (lf 201065)) (node (node (lf 30107057304) (lf 15421642156060) (lf 30107057304) (lf 30107057304)) (node (lf 5984586550283113540) (lf 11428943645704) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62770895) (lf 32795322416) (lf 62770895) (lf 62770895)) (lf 30115938332)))) (node (node (node (node (lf 99975) (lf 44123688) (lf 99975) (lf 99975)) (node (lf 7392742919) (lf 27690310686) (lf 7392742919) (lf 7392742919)) (node (lf 107089) (lf 6907837511914504) (lf 107089) (lf 107089)) (node (lf 29663793) (lf 27966611516) (lf 29663793) (lf 29663793))) (node (node (lf 3938827) (lf 16522790363232) (lf 3938827) (lf 3938827)) (node (lf 14641547789) (lf 8457054238831660) (lf 14641547789) (lf 14641547789)) (node (lf 108231) (lf 26343409676) (lf 108231) (lf 108231)) (lf 64609470)) (node (node (lf 21647138445) (lf 8742236311314448) (lf 21647138445) (lf 21647138445)) (node (lf 30689813) (lf 7473267544726582) (lf 30689813) (lf 30689813)) (node (lf 30256771232) (lf 43597862) (lf 30256771232) (lf 30256771232)) (lf 210235)) (node (node (lf 21649238665) (lf 15414394371100) (lf 21649238665) (lf 21649238665)) (node (lf 5840189336398889988) (lf 28371402820) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32407669417) (lf 8597928093448228) (lf 32407669417) (lf 32407669417)) (lf 211867))) (node (node (node (lf 39129733) (lf 52528712) (lf 39129733) (lf 39129733)) (node (lf 6587435529) (lf 7472852006637598) (lf 6587435529) (lf 6587435529)) (node (lf 15187876369) (lf 8175711867140104) (lf 15187876369) (lf 15187876369)) (node (lf 16593130201264) (lf 8388199470112828) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 3896777221) (lf 14175560022032) (lf 3896777221) (lf 3896777221)) (node (lf 31856089741) (lf 8458840945240108) (lf 31856089741) (lf 31856089741)) (node (lf 23368217) (lf 11428945218574) (lf 23368217) (lf 23368217)) (lf 208141)) (node (node (lf 28093784713) (lf 8455127409114136) (lf 28093784713) (lf 28093784713)) (node (lf 16929599868054) (lf 8742241948459066) (lf 16929599868054) (lf 16929599868054)) (node (lf 124579) (lf 16791216646192) (lf 124579) (lf 124579)) (lf 214345)) (node (node (lf 12803069781130) (lf 62971932) (lf 12803069781130) (lf 12803069781130)) (node (lf 14114132489) (lf 16246163167282) (lf 14114132489) (lf 14114132489)) (node (lf 62773995) (lf 8386822127777830) (lf 62773995) (lf 62773995)) (lf 11841667356696))) (node (node (node (lf 39657095) (lf 15419383005238) (lf 39657095) (lf 39657095)) (node (lf 8174891678910600) (lf 44079144) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 15421268398224) (lf 14315162738700) (lf 15421268398224) (lf 15421268398224)) (lf 65400551)) (node (node (lf 10607664647) (lf 6415394811697168) (lf 10607664647) (lf 10607664647)) (node (lf 12866065) (lf 30113579066) (lf 12866065) (lf 12866065)) (node (lf 47643) (lf 7331837491841038) (lf 47643) (lf 47643)) (lf 215325)) (node (node (lf 22295061) (lf 39884824) (lf 22295061) (lf 22295061)) (node (lf 12944407090330) (lf 8459670142369870) (lf 12944407090330) (lf 12944407090330)) (node (lf 64346853) (lf 15969267273796) (lf 64346853) (lf 64346853)) (lf 221525)) (node (node (lf 25677346455) (lf 15420031537180) (lf 25677346455) (lf 25677346455)) (node (lf 8177644761352328) (lf 11013942417416) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 63298277) (lf 8316453919946794) (lf 63298277) (lf 63298277)) (lf 99868))) (node (node (node (lf 22720877191) (lf 27700010060) (lf 22720877191) (lf 22720877191)) (node (lf 6588487181) (lf 45127724) (lf 6588487181) (lf 6588487181)) (node (lf 32939281045) (lf 6626363069977612) (lf 32939281045) (lf 32939281045)) (lf 33484820696)) (node (node (lf 74257) (lf 12526292069392) (lf 74257) (lf 74257)) (node (lf 32664022707) (lf 32267886676) (lf 32664022707) (lf 32664022707)) (node (lf 25475613) (lf 26345506836) (lf 25475613) (lf 25475613)) (lf 200999)) (node (node (lf 40185479) (lf 8739488605966360) (lf 40185479) (lf 40185479)) (node (lf 8471211551) (lf 14526153000972) (lf 8471211551) (lf 8471211551)) (node (lf 62770855) (lf 7330466055086116) (lf 62770855) (lf 62770855)) (lf 203117)) (node (node (lf 20003) (lf 17072526508060) (lf 20003) (lf 20003)) (node (lf 14919441935) (lf 12940772145160) (lf 14919441935) (lf 14919441935)) (node (lf 29679213) (lf 8316454725253168) (lf 29679213) (lf 29679213)) (lf 42810398)))) (node (node (node (node (lf 83603) (lf 45172268) (lf 83603) (lf 83603)) (node (lf 12529537205382) (lf 33327476766) (lf 12529537205382) (lf 12529537205382)) (node (lf 10892384785) (lf 6626774849970184) (lf 10892384785) (lf 10892384785)) (node (lf 32409246385) (lf 32798468156) (lf 32409246385) (lf 32409246385))) (node (node (lf 40704651) (lf 6062176698642448) (lf 40704651) (lf 40704651)) (node (lf 23801976461) (lf 7472853885685804) (lf 23801976461) (lf 23801976461)) (node (lf 102039) (lf 32785885196) (lf 102039) (lf 102039)) (lf 57953)) (node (node (lf 23794622089) (lf 20421031960) (lf 23794622089) (lf 23794622089)) (node (lf 93751) (lf 8741141899952182) (lf 93751) (lf 93751)) (node (lf 118501) (lf 44646442) (lf 118501) (lf 118501)) (lf 213313)) (node (node (lf 14863981684872) (lf 22568521756) (lf 14863981684872) (lf 14863981684872)) (node (lf 14595424355460) (lf 32804520052) (lf 14595424355460) (lf 14595424355460)) (node (lf 32407655081) (lf 23665860646) (lf 32407655081) (lf 32407655081)) (lf 13421542128656))) (node (node (node (lf 43326085) (lf 58803808) (lf 43326085) (lf 43326085)) (node (lf 23800925861) (lf 16513910216734) (lf 23800925861) (lf 23800925861)) (node (lf 15192072721) (lf 11014211902476) (lf 15192072721) (lf 15192072721)) (node (lf 125557) (lf 8317831799152708) (lf 125557) (lf 125557))) (node (node (lf 10346576397) (lf 6062589015505936) (lf 10346576397) (lf 10346576397)) (node (lf 31859235469) (lf 8742240069410860) (lf 31859235469) (lf 31859235469)) (node (lf 65385173) (lf 14315163262990) (lf 65385173) (lf 65385173)) (lf 213265)) (node (node (lf 7330463521249416) (lf 7259545943953432) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 5660817894048293930) (lf 17069305272392) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 28627557) (lf 49365052) (lf 28627557) (lf 28627557)) (lf 212301)) (node (node (lf 9998691925767188) (lf 14180660309020) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 5912387943877871624) (lf 55418960) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 62772907) (lf 7330466860392490) (lf 62772907) (lf 62772907)) (lf 13425302336536))) (node (node (node (lf 52252295) (lf 14593536337978) (lf 52252295) (lf 52252295)) (node (lf 10492233063875594) (lf 32256352296) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 16522794078352) (lf 6203738284902412) (lf 16522794078352) (lf 16522794078352)) (lf 126695)) (node (node (lf 9505144613639174) (lf 7259819748120592) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 23801975441) (lf 28506630216) (lf 23801975441) (lf 23801975441)) (node (lf 38427) (lf 12116141563924) (lf 38427) (lf 38427)) (lf 210207)) (node (node (lf 20440228996) (lf 33325903896) (lf 20440228996) (lf 20440228996)) (node (lf 16021037) (lf 28361953288) (lf 16021037) (lf 16021037)) (node (lf 64342693) (lf 22323153956) (lf 64342693) (lf 64342693)) (lf 211297)) (node (node (lf 13078217176206) (lf 28476217372) (lf 13078217176206) (lf 13078217176206)) (node (lf 61710027) (lf 6624300948789256) (lf 61710027) (lf 61710027)) (node (lf 122479) (lf 8177090820087850) (lf 122479) (lf 122479)) (lf 26886311964))) (node (node (node (lf 20573393541) (lf 32263430220) (lf 20573393541) (lf 20573393541)) (node (lf 14641550885) (lf 32257400876) (lf 14641550885) (lf 14641550885)) (node (lf 8600133718083732) (lf 8315212942824460) (lf 8600133718083732) (lf 8600133718083732)) (lf 64338621)) (node (node (lf 6581132809) (lf 8457050480735248) (lf 6581132809) (lf 6581132809)) (node (lf 16655125669538) (lf 33348972656) (lf 16655125669538) (lf 16655125669538)) (node (lf 59095765) (lf 32787982356) (lf 59095765) (lf 59095765)) (lf 197931)) (node (node (lf 48053911) (lf 7473263518194712) (lf 48053911) (lf 48053911)) (node (lf 50163359) (lf 14523469160462) (lf 50163359) (lf 50163359)) (node (lf 119401) (lf 23933772836) (lf 119401) (lf 119401)) (lf 209263)) (node (node (lf 87715) (lf 8455815409192990) (lf 87715) (lf 87715)) (node (lf 6020685853485730830) (lf 5992631513925640) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195755089) (lf 8176266991667248) (lf 15195755089) (lf 15195755089)) (lf 13770109259806))))) (node (node (node (node (node (lf 71301) (lf 14594742986782) (lf 71301) (lf 71301)) (node (lf 30781297317) (lf 7893140329486366) (lf 30781297317) (lf 30781297317)) (node (lf 32132931215) (lf 6203875186985992) (lf 32132931215) (lf 32132931215)) (node (lf 29678185) (lf 25279625266) (lf 29678185) (lf 29678185))) (node (node (lf 27022140041) (lf 17070121873486) (lf 27022140041) (lf 27022140041)) (node (lf 6588484109) (lf 8456779360922668) (lf 6588484109) (lf 6588484109)) (node (lf 36375) (lf 6697144131543052) (lf 36375) (lf 36375)) (lf 61978812)) (node (node (lf 10884489741) (lf 8458012553416720) (lf 10884489741) (lf 10884489741)) (node (lf 30702131) (lf 8738530559816758) (lf 30702131) (lf 30702131)) (node (lf 48671) (lf 12254120535076) (lf 48671) (lf 48671)) (lf 212277)) (node (node (lf 9857674860046344) (lf 8742237385056280) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 35395) (lf 14526155098132) (lf 35395) (lf 35395)) (node (lf 6489131342348980264) (lf 31718430756) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 213369))) (node (node (node (lf 9703941) (lf 13425307579436) (lf 9703941) (lf 9703941)) (node (lf 86569) (lf 8738252460682270) (lf 86569) (lf 86569)) (node (lf 13040393745) (lf 26342361096) (lf 13040393745) (lf 13040393745)) (node (lf 32408720049) (lf 31736256616) (lf 32408720049) (lf 32408720049))) (node (node (lf 53288587) (lf 8736188997316624) (lf 53288587) (lf 53288587)) (node (lf 25412589197) (lf 15416273442860) (lf 25412589197) (lf 25412589197)) (node (lf 23374409) (lf 8386818638116876) (lf 23374409) (lf 23374409)) (lf 222127)) (node (node (lf 21647137417) (lf 17062862796824) (lf 21647137417) (lf 21647137417)) (node (lf 25683650215) (lf 7473268081597498) (lf 25683650215) (lf 25683650215)) (node (lf 120551) (lf 16240655521834) (lf 120551) (lf 120551)) (lf 198981)) (node (node (lf 7616019) (lf 47737884) (lf 7616019) (lf 7616019)) (node (lf 20746823) (lf 16383598451748) (lf 20746823) (lf 20746823)) (node (lf 8741766846058664) (lf 27960844326) (lf 8741766846058664) (lf 8741766846058664)) (lf 14182422453264))) (node (node (node (lf 3936775) (lf 13425310200886) (lf 3936775) (lf 3936775)) (node (lf 31317118601) (lf 7895889108576286) (lf 31317118601) (lf 31317118601)) (node (lf 30253883025) (lf 11291505739788) (lf 30253883025) (lf 30253883025)) (lf 65399509)) (node (node (lf 19364385924) (lf 8455126335372304) (lf 19364385924) (lf 19364385924)) (node (lf 8316454338906252) (lf 30112530486) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 65385161) (lf 6626775655276558) (lf 65385161) (lf 65385161)) (lf 211225)) (node (node (lf 47001235) (lf 7048714587756568) (lf 47001235) (lf 47001235)) (node (lf 25416263339) (lf 8459669337063496) (lf 25416263339) (lf 25416263339)) (node (lf 28625477) (lf 13081975487548) (lf 28625477) (lf 28625477)) (lf 216399)) (node (node (lf 10069198377858070) (lf 14593515615260) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 31325522569) (lf 16246165788732) (lf 31325522569) (lf 31325522569)) (node (lf 12814822679300172) (lf 26351274026) (lf 12814822679300172) (lf 12814822679300172)) (lf 16518886776856))) (node (node (node (lf 9808650761) (lf 17067437518906) (lf 9808650761) (lf 9808650761)) (node (lf 16105367230114) (lf 8739490753450024) (lf 16105367230114) (lf 16105367230114)) (node (lf 108179) (lf 8314800625960972) (lf 108179) (lf 108179)) (lf 13237654830239832)) (node (node (lf 27824824975) (lf 25002275856) (lf 27824824975) (lf 27824824975)) (node (lf 32258742440) (lf 62971980) (lf 32258742440) (lf 32258742440)) (node (lf 108235) (lf 22050523156) (lf 108235) (lf 108235)) (lf 220447)) (node (node (lf 28494080644) (lf 12802243720216) (lf 28494080644) (lf 28494080644)) (node (lf 16013853) (lf 14519710525452) (lf 16013853) (lf 16013853)) (node (lf 29150759) (lf 6626366291203108) (lf 29150759) (lf 29150759)) (lf 220075)) (node (node (lf 30241275537) (lf 15420836846620) (lf 30241275537) (lf 30241275537)) (node (lf 10891856397) (lf 7328125834763272) (lf 10891856397) (lf 10891856397)) (node (lf 63299303) (lf 27963465776) (lf 63299303) (lf 63299303)) (lf 27700010012)))) (node (node (node (node (lf 71303) (lf 16518888349726) (lf 71303) (lf 71303)) (node (lf 15690632610948) (lf 25005945886) (lf 15690632610948) (lf 15690632610948)) (node (lf 16383207117966) (lf 6204150064894984) (lf 16383207117966) (lf 16383207117966)) (node (lf 29678129) (lf 32795846706) (lf 29678129) (lf 29678129))) (node (node (lf 7048439726935172) (lf 16521179750484) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14642600461) (lf 7260785578898476) (lf 14642600461) (lf 14642600461)) (node (lf 111303) (lf 8597100238495756) (lf 111303) (lf 111303)) (lf 126142)) (node (node (lf 9575653213215752) (lf 17061789079568) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16009749) (lf 14592978753590) (lf 16009749) (lf 16009749)) (node (lf 30257029793) (lf 15964972306468) (lf 30257029793) (lf 30257029793)) (lf 210231)) (node (node (lf 21649239701) (lf 21226339356) (lf 21649239701) (lf 21649239701)) (node (lf 100933) (lf 108192) (lf 100933) (lf 100933)) (node (lf 33481412297) (lf 8175715625236516) (lf 33481412297) (lf 33481412297)) (lf 199555))) (node (node (node (lf 18098693) (lf 14594746656812) (lf 18098693) (lf 18098693)) (node (lf 6587436553) (lf 7894102402167838) (lf 6587436553) (lf 6587436553)) (node (lf 10891858449) (lf 32784836616) (lf 10891858449) (lf 10891858449)) (node (lf 16593399697584) (lf 8317006091683900) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 72205) (lf 12801165244432) (lf 72205) (lf 72205)) (node (lf 31856089765) (lf 8458428628376620) (lf 31856089765) (lf 31856089765)) (node (lf 31769177) (lf 8317824282959884) (lf 31769177) (lf 31769177)) (lf 208137)) (node (node (lf 28093784717) (lf 7258858749180952) (lf 28093784717) (lf 28093784717)) (node (lf 13081309170838) (lf 8740317803096122) (lf 13081309170838) (lf 13081309170838)) (node (lf 120515) (lf 13492681738288) (lf 120515) (lf 120515)) (lf 209221)) (node (node (lf 41760395) (lf 54041628) (lf 41760395) (lf 41760395)) (node (lf 14114132549) (lf 14525088692272) (lf 14114132549) (lf 14114132549)) (node (lf 29153899) (lf 7331290957248550) (lf 29153899) (lf 29153899)) (lf 17068640497680))) (node (node (node (lf 39654023) (lf 14592999467062) (lf 39654023) (lf 39654023)) (node (lf 31319216777) (lf 8742238190362654) (lf 31319216777) (lf 31319216777)) (node (lf 32401363601) (lf 42014732) (lf 32401363601) (lf 32401363601)) (lf 31780407)) (node (node (lf 23123270276) (lf 11564219387920) (lf 23123270276) (lf 23123270276)) (node (lf 12868113) (lf 48797754) (lf 12868113) (lf 12868113)) (node (lf 47699) (lf 8175712672446478) (lf 47699) (lf 47699)) (lf 220441)) (node (node (lf 22293011) (lf 8456089481795608) (lf 22293011) (lf 22293011)) (node (lf 25684694683) (lf 16522768597068) (lf 25684694683) (lf 25684694683)) (node (lf 64344805) (lf 16243071440956) (lf 64344805) (lf 64344805)) (lf 214357)) (node (node (lf 25677872795) (lf 26863505436) (lf 25677872795) (lf 25677872795)) (node (lf 8177645701663940) (lf 16795923703876) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 12814616116631596) (lf 6909079025907754) (lf 12814616116631596) (lf 12814616116631596)) (lf 26213891100))) (node (node (node (lf 4758337232222555140) (lf 14595423774792) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 88621) (lf 24472742956) (lf 88621) (lf 88621)) (node (lf 6128138514200037396) (lf 6626088192068620) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484826856)) (node (node (lf 14177456430730) (lf 32250060816) (lf 14177456430730) (lf 14177456430730)) (node (lf 91699) (lf 32266313806) (lf 91699) (lf 91699)) (node (lf 113245) (lf 23929578516) (lf 113245) (lf 113245)) (lf 207141)) (node (node (lf 14433815) (lf 13764316401688) (lf 14433815) (lf 14433815)) (node (lf 16545335) (lf 14523737072652) (lf 16545335) (lf 16545335)) (node (lf 61197991) (lf 8385584908751908) (lf 61197991) (lf 61197991)) (lf 207209)) (node (node (lf 30107057296) (lf 16521157978140) (lf 30107057296) (lf 30107057296)) (node (lf 5984022775292528652) (lf 11703821554696) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16524813913294) (lf 6909079831214128) (lf 16524813913294) (lf 16524813913294)) (lf 32263430172)))) (node (node (node (node (lf 75403) (lf 15415754145832) (lf 75403) (lf 75403)) (node (lf 10351220159693830) (lf 28495620126) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 10892384841) (lf 7330049980126216) (lf 10892384841) (lf 10892384841)) (node (lf 6633282059200667696) (lf 31187849276) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 11278859) (lf 17072546181216) (lf 11278859) (lf 11278859)) (node (lf 14645746189) (lf 8738529217639468) (lf 14645746189) (lf 14645746189)) (node (lf 126675) (lf 27954028556) (lf 126675) (lf 126675)) (lf 31777377)) (node (node (lf 23794622093) (lf 10878086297624) (lf 23794622093) (lf 23794622093)) (node (lf 21181183845412) (lf 8739904949361718) (lf 21181183845412) (lf 21181183845412)) (node (lf 30256767136) (lf 12941583743014) (lf 30256767136) (lf 30256767136)) (lf 219451)) (node (node (lf 29167530633) (lf 16513910193180) (lf 29167530633) (lf 29167530633)) (node (lf 5840189336935760900) (lf 28374548560) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 33481411241) (lf 8317827504185380) (lf 33481411241) (lf 33481411241)) (lf 21915252752))) (node (node (node (lf 43324037) (lf 99916) (lf 43324037) (lf 43324037)) (node (lf 14105727525) (lf 8458014432464926) (lf 14105727525) (lf 14105727525)) (node (lf 15192072777) (lf 8316449356544008) (lf 15192072777) (lf 15192072777)) (node (lf 64349875) (lf 8319479992864828) (lf 64349875) (lf 64349875))) (node (node (lf 6047408653) (lf 15412515321872) (lf 6047408653) (lf 6047408653)) (node (lf 25412586125) (lf 8740315924047916) (lf 25412586125) (lf 25412586125)) (node (lf 31765017) (lf 12116139991054) (lf 31765017) (lf 31765017)) (lf 197903)) (node (node (lf 28097979017) (lf 8736602387921944) (lf 28097979017) (lf 28097979017)) (node (lf 16930540702870) (lf 14183076239432) (lf 16930540702870) (lf 16930540702870)) (node (lf 100003) (lf 46743602) (lf 100003) (lf 100003)) (lf 216393)) (node (node (lf 8194894349) (lf 65073180) (lf 8194894349) (lf 8194894349)) (node (lf 5912387943877872708) (lf 55408700) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62248651) (lf 23666909226) (lf 62248651) (lf 62248651)) (lf 13423423281176))) (node (node (node (lf 43851399) (lf 17066900647990) (lf 43851399) (lf 43851399)) (node (lf 15965644998792) (lf 27692932136) (lf 15965644998792) (lf 15965644998792)) (node (lf 16520780026000) (lf 15964430192652) (lf 16520780026000) (lf 16520780026000)) (lf 65400503)) (node (node (lf 10611335695) (lf 6556132301101072) (lf 10611335695) (lf 10611335695)) (node (lf 29647401) (lf 32261070906) (lf 29647401) (lf 29647401)) (node (lf 42571) (lf 8177087061991438) (lf 42571) (lf 42571)) (lf 217373)) (node (node (lf 22297109) (lf 28494047256) (lf 22297109) (lf 22297109)) (node (lf 13081846043802) (lf 8741145121177678) (lf 13081846043802) (lf 13081846043802)) (node (lf 62245573) (lf 16793901000772) (lf 62245573) (lf 62245573)) (lf 210263)) (node (node (lf 25677346447) (lf 16519547359260) (lf 25677346447) (lf 25677346447)) (node (lf 8177645701663880) (lf 5990982246471688) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 63298221) (lf 8386822664648746) (lf 63298221) (lf 63298221)) (lf 24470383644))) (node (node (node (lf 27015844487) (lf 28496930892) (lf 27015844487) (lf 27015844487)) (node (lf 14642600491) (lf 27693980716) (lf 14642600491) (lf 14642600491)) (node (lf 8600134121530564) (lf 6907838048785420) (lf 8600134121530564) (lf 8600134121530564)) (lf 33484296408)) (node (node (lf 2285640201) (lf 8738250581634064) (lf 2285640201) (lf 2285640201)) (node (lf 32662972051) (lf 33341632596) (lf 32662972051) (lf 32662972051)) (node (lf 24422989) (lf 27956125716) (lf 24422989) (lf 24422989)) (lf 202023)) (node (node (lf 48050839) (lf 15413589088280) (lf 48050839) (lf 48050839)) (node (lf 25684700831) (lf 14527763619852) (lf 25684700831) (lf 25684700831)) (node (lf 64868007) (lf 8174890991509540) (lf 64868007) (lf 64868007)) (lf 207213)) (node (node (lf 22051) (lf 17074673999900) (lf 22051) (lf 22051)) (node (lf 6020685853485732934) (lf 13490527963144) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195757137) (lf 8386823469955120) (lf 15195757137) (lf 15195757137)) (lf 51199006)))) (node (node (node (node (lf 99987) (lf 51206188) (lf 99987) (lf 99987)) (node (lf 15829951401634) (lf 12528171117598) (lf 15829951401634) (lf 15829951401634)) (node (lf 13040393801) (lf 6908249828777992) (lf 13040393801) (lf 13040393801)) (node (lf 32409244369) (lf 27967135806) (lf 32409244369) (lf 32409244369))) (node (node (lf 44898955) (lf 20438855696) (lf 44898955) (lf 44898955)) (node (lf 31856089771) (lf 7895066353897516) (lf 31856089771) (lf 31856089771)) (node (lf 126615) (lf 6909074999375884) (lf 126615) (lf 126615)) (lf 199939)) (node (node (lf 28089589385) (lf 14176633763864) (lf 28089589385) (lf 28089589385)) (node (lf 10911423350197270) (lf 7472855764734010) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 120549) (lf 12942120613930) (lf 120549) (lf 120549)) (lf 215361)) (node (node (lf 14864921996424) (lf 15415736553500) (lf 14864921996424) (lf 14864921996424)) (node (lf 15694935983236) (lf 14523474927652) (lf 15694935983236) (lf 15694935983236)) (node (lf 33481396905) (lf 6626778876502054) (lf 33481396905) (lf 33481396905)) (lf 51191824))) (node (node (node (lf 51714693) (lf 58820192) (lf 51714693) (lf 51714693)) (node (lf 22726658697) (lf 17063668127774) (lf 22726658697) (lf 22726658697)) (node (lf 30253883081) (lf 6202226456402956) (lf 30253883081) (lf 30253883081)) (node (lf 31779413) (lf 8319482677219408) (lf 31779413) (lf 31779413))) (node (node (lf 4830534739116168196) (lf 21244165136) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 6626779844921484) (lf 25012237366) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 56994457) (lf 6625951021549582) (lf 56994457) (lf 56994457)) (lf 215313)) (node (node (lf 7330465535301768) (lf 8737289582694424) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 5660817894048293914) (lf 7473269960645704) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 30724709) (lf 54607952) (lf 30724709) (lf 30724709)) (lf 216397)) (node (node (lf 9998691925767180) (lf 15417615608860) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 31327621831) (lf 60925544) (lf 31327621831) (lf 31327621831)) (node (lf 61707947) (lf 8174891796815914) (lf 61707947) (lf 61707947)) (lf 13770107686936))) (node (node (node (lf 6977933276680327) (lf 14594750326842) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25144153739) (lf 33330098216) (lf 25144153739) (lf 25144153739)) (node (lf 43603) (lf 22048425996) (lf 43603) (lf 43603)) (lf 126647)) (node (node (lf 21378702987) (lf 7470925982226448) (lf 21378702987) (lf 21378702987)) (node (lf 32392960681) (lf 30117249096) (lf 32392960681) (lf 32392960681)) (node (lf 63003) (lf 12253580518420) (lf 63003) (lf 63003)) (lf 213279)) (node (node (lf 14588969297028) (lf 12527365811224) (lf 14588969297028) (lf 14588969297028)) (node (lf 16021021) (lf 14523467587592) (lf 16021021) (lf 16021021)) (node (lf 60132005) (lf 6626091413294116) (lf 60132005) (lf 60132005)) (lf 213345)) (node (node (lf 13078217174158) (lf 30089975836) (lf 13078217174158) (lf 13078217174158)) (node (lf 54367883) (lf 6905775927597064) (lf 54367883) (lf 54367883)) (node (lf 25166390023270) (lf 8317828309491754) (lf 25166390023270) (lf 25166390023270)) (lf 26894700572))) (node (node (node (lf 22720877189) (lf 33337176140) (lf 22720877189) (lf 22720877189)) (node (lf 8199099917) (lf 33331146796) (lf 8199099917) (lf 8199099917)) (node (lf 45639) (lf 8385581687526412) (lf 45639) (lf 45639)) (lf 62241469)) (node (node (lf 10876100105) (lf 8738525459543056) (lf 10876100105) (lf 10876100105)) (node (lf 16654588003474) (lf 7049680686969910) (lf 16654588003474) (lf 16654588003474)) (node (lf 115421) (lf 8598063384919060) (lf 115421) (lf 115421)) (lf 199979)) (node (node (lf 48049799) (lf 8739900922829848) (lf 48049799) (lf 48049799)) (node (lf 25684438174) (lf 55385102) (lf 25684438174) (lf 25684438174)) (node (lf 16270021193) (lf 25275955236) (lf 16270021193) (lf 16270021193)) (lf 216433)) (node (node (lf 91811) (lf 23126890526) (lf 91811) (lf 91811)) (node (lf 32132931275) (lf 6203737748031496) (lf 32132931275) (lf 32132931275)) (node (lf 15195755057) (lf 8177091625394224) (lf 15195755057) (lf 15195755057)) (lf 26213914654))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25980ce1d388461dd5f9b7e494f57e5cd3255c5f9334d94fd3bfcf023bf5f8f05c83817e2c92624f8ce17e1d3fe53d86f634d9eaa53f5e6f0a89e6d751cc8e7515f8316b94f97dfcf2a7dece367365f772559f2d7dcdcce0e35f6f32f86fa3475f6b7b383117d9c2fa7d8c3620f05f5f0d486c20a883790ddc1720dd5f5b3218a71198c2ae27c8c7e797465f197893e1985efb3648c7a3c98da67be83797d5c80e07740fb0429cf1039c0fa03980417d4c9920cd5f4f22f87222365f4b0198191387cf2a3875f472628a293abcf2a3ab89157d0ccb232e8a717cfc8967cec9822885f371819a113a3cf023a35f3303283157cbc2a60c45f2b3279ca97c9c8a228b467f178867d7c8c6f672c5f1f22488217c6ccae3385f172e88d017c4c95a21c8a19772c8c27724dcf3928dcd7c3cdc21919f0b3c58e217c1cec27c0cf163655eff32a8ca229c5efb1ac9ec57bdcbd22055e9b7a68db97bcc96228183567b2838d7bbc0760ae802e0664c772328c757bac6f634a5ee707388197b8c8c223d5edf0b79e797b6ce46790839123bc8c223b4ecb3b38ec977fcb6a30c9dfd7b5c3521af83797b4c37a7b3de3e3645e2f0d282d678b838d7b2dcce0c441270b59e79048c12200281257b1c9fe3425e572c99e55740cad22a69d017b0cafa33a5ebf2f59e457aecca63208c8a7a95eb70ab9e5d7acc2a6797c8be7975eaf1b69eab3298d1d7a9cd1a7a8cbc62f38a717a7c9960cd5e9b3ca8eb9794c9967945e970d781be0ec5e6f25588be79b5e933b38e457a3c8be25582d60aa83123638d923ca8f2636e8e9a0e389aa2385e8b2639e872cc8ce97a0c6ee0be9cb179fc6f27865e7b28386e20d5838d1dec77a79dce9a399cf263995e730ab83793a7cf163a75e6f238831279ace9a3c98d91799c2ae78c5e632619e39797c8e23a78f1636a8379796cad23465e573298b1629c8bc63465e530bb8335793cca63468bce2f19e4b3389e473208c8a29c5e433b38dc978fcf263695e3b27f8a2978dc2ee32f866578cc34a72e9e2f0de9e2b36e8f2a3685e2725e8ce1101c0621015e2325b831574bc13e74b4de70378de63c78d51787caf22bb8941786ccbe3475e1729f8cca2c246032968a620a48601784ca6229380a21105cc70fe9cc674784d1783c0760665e0b04f8189781ca9a2d15e032a78b4577fca9a2ed4ddb3768f063ba8b91765c22e062457b15e9d95768cade7685dfb05489d9067caaa3424197065800e0675df7263894177cc9960ce5d4b2ba8b7a752844977bcb721335deb3138a9a2b7848a2d14ef30ff8ef1779cade1229d85778c9223465ddf0a285f70ff85f5776c13212e5dd70ff864e10f5dd32969dcf0ff8601772c9fa23d5dc705284d1770cada1e85d9701d9d9576fdc960665dbb37e8dd1396ceb63965db775e8dd12e7cb622e75db314e84d576bc70e235872976acb5e2e45da725d8941740cc322d24cef0219d01337ccde2488ced768c0ae1125d9f2da8bb534fcd3e0015d9b3c18ee9765c19a33f9c95723c3f27234d4f3538d9d764c0ba2505d8f2b48b491d1c7121d15d8b0fc807a15b8411761c0ae1105d8310e843e0078a4e1365d7f2ae84170fc841574cc3f274c4ef30a29d3d352cd4a3bc5d7b3c78de537bc3f20228abe1074d433508ded75dcb6e2765d733798f1e38144bf00b84be1805d6f37a8dff3c88dfd753c47a0fc9d6e1068a3a28f9d4d75bc00a003844229384d175acb721345d672ae9d630fc9d61108c3f21085d6301e8421757c7120228abe1cf5d5b1c4808a2af8741755c7120228abe1d15d530fc8aa61054dfb3c78df9753c442752c01e1344eef3bb8b9d751ca0223d5d433598f063955d3f31b860174eceea74dcf063765d332ae8c6e18080121085d2f2de84d174ac9fa25c8a2570fc3ee025842d488cd76481cf2a36e41e32ab8d01077c1de00781e1214c85274b9d2a216882e48848532149d2a48388364814853214967620e9685214c86a214966d1c0dc3e1c09c2974bc87621788465a65d2b484921a2109201749c0922b2842d529d4a62c09545748cb421258a9a1635d1f05589d9746c14a2dc84d939bcf0239b4b57260889a2894b532d58a3a2d45d1716c92b5744c8c225c8941602c4621149809743c13e14e8189742cb7a2f75d0773083c21ecc35e01047a71ec891e1e95d031c488ea2ad874573fcb762765cfb1ee89d973dc9920ce5cf3264833d73bcf263a65ceb27c88de0dd9ce73a78f1636a5ce327a83762869cdf3698f263af5cdb1b28709735c7b61f75cd32de84d9733cdba3ca8d8d732c9960cf467f0d486c219f43432df89d90ccc3422498331731c69605484d5730c2f20d683c172fca9e2d05cbb283834a7265cb72e98bb229c5cb30d883b572bc6de72ac5e21915ca724d8922728c1121ea5c9f17886b618c5c9b1b99c992fecbfa2fb9c6d726c2de0e356af2818a0a5ab5c9704e81422765c932988a3e723c0821085c8b0a285fd721c3e61015c8301d818d) (ReplayFast.packedGroup 6 0x3298d1a2f48bce1c587560099e4d546d04a4139e4d4a3ca727918ca23364e232ea8e2146dc6be0d494a235f88f646a81221b59fb246d928e1729839500c29a0a99d465484dcb3729e921c24e631b59bc535fce6235f513b7b58e73544870935fd4a223d8d7e2488d1a2f48d1e1b689467e4954e53d897236786be39c928250080d244e540354e953650089f20a98a0a78b513b46c94f139cd1aa44e4d9f2f4928a545952254780d20a9874e546830a20b872236787723928e71553c9223468bd22ee8946262897e54f9576559955a2c18a0a1d3954e20b87b61c887ee3a6ce9a1db4db73928db5552d54655b940f03491b327c82a60c29ece7b54d7f39894a235f88f646c9f9246e953e549940e4a6950725a80d20b583167339e7946ec9fe7e751b335f9f9244e94f646ac9fe505513b52881227ec85ca75a913a60d4d7f35f8e637e48dba53d4e232e88a7136ec9fe7cf4d7f23d94a27e48d7e54f951627f9e3a2889fce0d486be0f4888a50091b254d8a0e1b89ed935fc8f65289f9a27f9e3a2889fce0f4888a45e8a0e0d28d7e54b91c655895561b89f2d35fc34a283882a2c189667ef8c9a32f9fd63888d7e7268dba3ca8e36552870a1af91ad35fd50635f91a9388c5aa46b91ba46a874e7b782de36e8dc23ca8f163988e221dd845e1925fd71b994dd7efcd1a30f8c467ec9bd135fc1ae35f5f7f36a9f020c25f1f3229d9e3435e4f2659e4d7b9ccae33a55032f48d19505c3ce7c94d7f0338d7d501cbd24a5cd1a348929332f86fd4a1c7522219ee546fdf4234650432f481ce34689367c74e9b3a18e6139ac8be2374b0305c837d23dd4a2505838623d89fe39a8b022619f9e7e08e9a7ab82d60d28a0e7df838d3a6d41639a88f62c089864a49e7e41186ca27d92863239fea78c4b033a694a239a941623d89fe0e190424a589822d491be551957a2c085ce6f451bf3a688f6505838627f8e6a410929626085ce46f52975288a2a28883d609c826a2268b5246f92a2551957a0348b0261151bf2d4940652850437e094a13a6d4a239a941623d89fe0e19f3e7e7892225189725409e2246f834a2839cda38d8e3a3ca8f2636e8e9a0e390420b59295540d502788c6da347550346f834a7889e7e5405e230d28a0e72682de3278dba3708f2a3c58d8e3a58e22410864a4a5845e78851bf1b291bd7e7ca2a2889f7b22883d561fc9f279b51bf28392a255b82a227c9e2d39ac8f65058e6a5289eae79883d246f9fd27368e363ca8dba72e9e7e53751bf79883d226289fe288834a2229fb261f9eae46f587f7ab91b546fc34a2839f7a3ca8dba0e481ae53b51b746d86ca46f89f661f870946fc29a0ab9d4646f587f0de951378f8e3939ac8f626289fe2888a2a0f494160d28a0e5288e6a7f4987e79f951272686e67dfdf7e36e587f23d898a27f8a2a0f48a2239a85da5289fd254c9fd67f855335289fd22d4940734c95422c19bd139ac82a50588f627f8a0e5289f3e2228e6a4719546558955616a81ae1d387b65019fa139ac19623d89fe7cf94160e194a246985aa39a953654c81ae05c85ca077987d39ac5aa033954a3ca8dba72e9fbe06b8d7f7e7821e39a8f1635f5fbf79f9505552c0ce3988d767e7822205c95497cbc5aa06b83924889fa17b6c5aa06b9eda1c2550f1d38775501c7f23a18d750ddc9f60dd504327c940523dd4160d29f9a54390424a682d67ef8dba3ca8d8e3689f2e251895655988c2323954e27d88f57efdcba7fb5f2f7cb8312559829a7dcc97a751504354394164109f99540ca0e540928603482d67dc8315410de7e1b289ea410897a7ef82a27fac2ae4a55fbf78c94dd543d4167e6950e26586ca7ef9fea323956627c9e327fbde7e5425feb2659fbe1b29fea7c695097fade3227d954d797c9f27975e672658ce1543df9a5059e7e5435e57416905e34e8cea7959569543c99641050473298ce1410c9ea1b29e664109e320a682ae75194f1410d0424118ca67aa8d1a3368d3a5439fc630c86823415e671b289ea3239fea34e950e79995697facc8e1b29fea78c82ae417905a7ae5feb41090467ae5fe734e95797e3c2d60c45f8730c8d0523dca0234288f61ac829a0de540722f82ae5015cb32248819505df8672c93fd502c9f67e34ea73b38ea5501cc7e238517b50594a22628a2a28883d245e85aa5018d32504540720a9f3e222940250294060339f9e05c8e720888d8b3928d897f7cd8e3a1cf2a3a15cb37eb9fce1bd9cb20f39fdd7f6d4a216a9fd97f8cd324705fdf27f94a27ec85ca4699fdb75a9fd77cf819664181725548d325555cb327f9cb22498a297f4c5ae16a91c175ad4a204898364a3c0c6033928d44ed1b203491390c6c3fa75a430b0c689060c25fcf27f9fcb0f29f457f1cca67ae8cda31d9e557f0c9be26983797efc29a0ab9d465595fbb0c49fb77c08e3d7ecc5aa4695d472309d457ebc6f67aa5fab24189021925fa722f89520ab8c7e27c88e17e8c17220e82197e7cb06)) (q (ReplayFast.packedGroup 6 0x7bcc8325595ee726e83897b6c75222c5ed3260889628c5eb727f9e697acdf065585e930b69f751dec72227b877a39a5e8f01f873d7a1c1360645e772cd8cdd55dd5762385e6b2608a29796cc7a2365e571c7829a23c5e4f32f86fa34a5e4b1f89e2f39f8dad77bc6f63475de700882b9776ce8e3715dc726e87dd76cc0760624bcb1ee8bca2055da300b82b9766dcfe20487c5761c7522065d830b6831575ac74e1fc4ce72aa8ce5753c986288529f043898e2cf929d752c72239a87da39f8ea1071c9ee1c881c639a5d4725c9e3974fc2f20105d2f2be8ce5749cab61cf5d2327f8a2d746c98628c5ceb26e87f10a5c2f20a55ce32ba8449734dcfe2f75ccf2e18d05726c9f60a99f761c89555722c9fe7ce580b2a8873d55ecbe61fb557779a830d55cc9fa25c8a2155bc08a2af842155ad05e34655671ed87ed558c9ea551555f24d8ce9556c0861cf555779a8e69554c06a01c88f1029c0a62504e771f687ee3a18e75553dd222d442b325f82b1501d042501504b27c9eb5283ca0e78b4f2b27c9eb13c9c8be73a4a072819ce13c8ca0e7a34f1f18990493c5ca067c444072a584053c4c3f677b4f070fe9d813c0c3fa77b4efb0fe9db13bdc3ea7764ee70fe9d493b3c45e60244bf00c84bd392c4667494393283839110bc3ea10b44bb0fb84b91c9c70e1c9472b1c387291cbc70e1cb47f328287f1238c8be23848db22f88d9239c8be239438b28383890e5ca0e0e547fb28287f91fbca0a1fb47f728287f5386ce4a3864d873b38d8536ccece36c4d573c18d5534fcf2234f4e533c88e51375cf223754ee33c88ee539fcf0239f4d833c08d813adcf163c44e133c58e1139ecf2639e4e0f3c98e0d38acf2a38a4e3338c8ef93acce323b84e5f38c8e5d35cceb635c4d5b3ad8d5935bcf1e3bd4d473c78d6d245ceb22454007351800510cc3ea10c554b0b7838f283838d551c962286ca06286469b1a684ce29684ca550c02e773553f2839c9954ec9967b955370fd9da154cc3fa771552f0fd9d8554ac3fa74b55270fe9d19548c3fe74f551f2ba9d09546c3fa734441f0fc841d1cdc7121cd47431c487410a5c8ce0a5441b0fc8419104c3f210444470fd8445112c3f611244cb0fe84c9110c3f6110443f0fd843d10ec3f610e48fb23088f923cc8c223c47c71c687c51cec7121ce473f1c4873d1d5c7161d544db0fe84d9133c3fa13344d70fe84d5134c3fa13445ff0ff85fd17ec3fe17e55170ff9c89541c2ee73254a71bb9f65504ccb231d540f0fd9de5500c53275352a371488d6711529f1d488861eb529b00882c54a2c2d67bc51c726391c32cc8cd946dc26a04851af2948b4545eccba796505f3248c867a8505b2e89f41414c752250504b18a9afd0acc3360cf82b20394e831e08941399cca633a4e632e58e577668e55369cece3a04d971d39cd61dc8e6639e4d7f0bb8339071de761db41bf06f81c60104a170b99f2123dded20c245db52888f645e8d7e1768a1625e89862639049285ca161769eaa17386da35f917a23d94a236985ae36586be3984f6b3368d022be8b8630b4d974a2952650089fe28886ca1c28e3e3c58d963da4da755c905254a45db35f917a28588f6528905e1768da64168d3255d898225c9549416cd324a84da755c898225c91ad176d4a236985ae35f917a2858d324a8957627f9e3a28885da0f5889a09a82722d4954652980d261145db35f957628583ce176905946cca0e0b5838d416cd7e55d89fe45e83ce7f691c53dbc9f20a99ed5369d4a223d8a1645e8d7e41795724a789fe78e8a223db85da7f691c135fd17a28588f6528905a369897a2638d7e34e91af4a7956a5039541369d05a7aa86da27a8d7e1af9f821c28e3a3c98da67b5829a7518d3a4a782a655a517b285917a265898a4169f9655d517b52888f6285917a46b86be1b59f821739bc546bcca634686d654a8d3a54989fe7c79e6545ed17a34c94fd45ed1ae1af8a1641694a255e957227f9e3a0f283d2288917a7f485da470882a1b895321c2887e39095525578f0205c81ae360821946bc8f6285905f54b8d3254a505b34d9fe5414c9fe2889e3a1af929e3db9fd2470870a0318e3e46c8f1655a8d96751829a0c24f6f0f3889a50495065504f6b0c280c603491ae2269515367c29a0cd4d7f34e9529285cd7e2858946265897a26194a223d898e41289ea2488d1a2f18bce36783521af8f6e3da9051237c8be0a99ed673988dd414c6d64134f6b31e9e464169eb23da504f7e18cdd412d53e54995665039299285cd7e3299e865288d7e23d8a16546904a7db91ba53d504b23d8d7e5288a16546904a7aa86da1bf91b653d4a1735f8ca633a88f635f94a25468a153dbcf6e417940e4144a1735f8ca63468c3230f88f641286be0d489ea1b58d0670a8c7a3238c822859e567ac9281412cca63468bce2f1904a4139e49546cca63469eaa54686be1b5951e54886fe0bb976e25055230b98942270972234383c630e9fb25d7551f) (ReplayFast.packedGroup 6 0x2c36203025a1ff2b3842d87ec14a5466043252a04187dcb0e87cceb237d61ef2ba952d87ac99633a46431a0864e17e463f190891218f60a3263899604743230c8a0a105fc05a1c99d4205f61e70139c85878cb7214f9531877ca92015a1db74e8b95875c12e87561632da8aea30da161015c056721473f757873e01c84b5875cb6616d8dfe12e5d730258aca16d9d7210b59df87599de1879af9875c60a18199cd43bd0f243b8041874c93e3468d1e2ba865611261cf31b85fd705d9ee6c18612705569b019822684456875a1967620f9699872db0e1849c19871c28e19485fd59bc86259b61c320d884259c566f212886e59b568720c88565a161bf25e8a0232388ed80bc83a80b4ce72a68ce586ec0ae84161b73278b0633361b36429ae614a9be986bc4ce136813e164478f01c8aa21e3873d86acb722ac854a2ed61a7151807a06661a3152a121867d0aa3e28fda79b9119866ca021d15ab70058032066580f005803206257f7603846e11884765fd580f6ad8472116980d6addab65ff61976bd85226476193004818d863e18e6c799461439be5863e18e645850a632618f14885166bb618b8629b1a13d9941862c4fe13c98c5861dba263c85226b4614f861a14e63a84fa630614f141a14d861d94a6c884f66ea618386084fe1489ad9860d8fa13c98cd85fc506719617b08b8262206617711684626b9617330c9e050e6c39a05181d185bc036006819985ac02600a9f41859cab210661632038bdd7c7c94a7c742cf25282cd857c6c2412422305c8221856cc3a2ed4e1b31f8e19855e0662d1615362584f2623614f14a9acd852c07a1045e9b7a68dbd7f4cb6a2ac9fd2108614713884ee13a9afa706a08e64841e32808c9207888ed850c352412613f737837d386dfa60ab8eaa38686356adc4666ad613b124841184dcb7a13361330b6a0df258a0dd84bc02e0b2612b72587b2062612770799de18a9af9198c95219861232ac8415847c0760b25fd3005801a7d043832ba9fd10dcc37226a8381846ca022ea8c9234047f71fd89a2286611701fa11304d818d843c08223e610b020808a23c61071128cba2ba8d29840d05e0ef8c6183fcd0e0ef8d09825e0963af49af26b87f183ac8ee83a9ee183edcb634360f717e8c7234760eb02182b955aca4e2d047b301d807e23c41bf83a81bd0efd05a55a43bb2a684a906fc1be83a83be0ee82f61ec60f303f80ea010608f01ea08d83bc1360765eb37ac9f751a8c3621a860b30d883b976dddb610b5a732968c95683c10e82c59b368399b2184860a6855a0f66f9a721879a0d83ac35a0bc83b5733e02a1c942970d68295281c5fa31b8d0905ac94a27c886605c8a1a2818ebe26e8e7a73b87e273388e1001c16a00146337e982ae1b085e218c60e72c380de838cd5a3b760df0a889ea7dadf6a7d760db20388b1835c13e834c0660634e272eb8d0d1bac6ea3899edd81edf423475d4b0b6a07974fc2f674f557b21687b655e9d497b2c2a6255834a7b260cf25489664b860cb260889a1eb60c7260889a28c5e6f27c82da79b60c30d291b182fcbae34160bb25b80ca76046eb0b786e982dca5a2ed5e431f189d9389de4238959b3671860666c46eb1ba9f297b2c2de7b29549385c8e218cce1618c60b32ce889e1e960a7829a0b682c9b7214898e182dc4e2143850a63a60b313c84f664260a78299ae662e84fe6b160a782998b61459acd82bc4e2144850a6ea60ab13c84fa6fa60a713a84e663060a30a083014a6c00a4a6609f020895f2ae84211e4c95e1e453030b59eca46c4adb0b782da49b4793254896e4c0477f1e4877e2504ad72b68ad6250609b27888e14b9c94a255894e4b953074c189625ad609739e87e1819ca9e81960932eb8191823cab215d8421822c1ce0ec60870b68311820c72239a607f00384d181ec2d651360772228a2d154c5520c64ea77c08311385cea63854dff37f8e0961ed87a5f1820665b60730a883117a6de3e0df42cf7a6a0410b0c2ce00482c181bc98e2cc879d81acade1125ccf31e9ccd058cc7a411400705c81621c98e5e00160672a68d05818cb7a134605f3148a21816d05a31860570aa8311814c13e134604f3878d8d812c0721d160471c689d9810c9e2286603f1c89c5580ecad22a78a7180dcb6a29c5ee706b9ee61fd60332cf8ce980bc1ae085602b3978de1809cbda2f58a71808dee223b8d020ada01f2ab873d804cd1a3478bba1b6a0121fe601b0d2838d805c7562505d6b06b9d69804ce923738391803cda24818e867c4df120e2600b4818391801cab61cd6003280897e7b8905e7fa8d197ffc1ae65e5ffb1d488157fdde960ac5ff30d283797fbc0f20ba9df1416cbaa4165feb24f83357f9c74e5595fe32659fdb2cd8ce97f5c1ca0105fd302b84497efd17a2d25fb33298d197e6c1726555f970e789d97e4c91e24e83397e1cb2e29c5f8324f833d3b1ce8e3b15f670b9833d7c7df1e2385f2f39a9f1f73b8ebe2865f1324387f1))) (q (q (ReplayFast.packedGroup 6 0x55fc6e655f63fb247881938cce3237d63f702084118fccbae1b55f2727f9f258fbc34a8fac2a24c063e7117a1fd79ed20679e63e3020a31d8f7c6ce89847731d3882e1dc63db2e19ef6141851e6db5513544837d268c9a20df626327d817a0df454701e813e151a262134522348883918f5c16e0df63d31b9934d8f3c0ae0744ea31c88ea27f963cb1ec818d4b4e3862f4888a271881624d8d194b2d2d220b92c97f9c82e7f95d17745913d78bc7b678b87dd802e00a38d63c72769cfe1f163c32278c69803c1ae1eda00e0df63bf4cd85aa45563bb36d8e918edc95231f834a8ecc2ae1b29e5d3a8cea28ec47f31ed87f18ecc95227b88d9576d5f22f495d98ebc54678263ab2ab87358e9c6fe34763a322295718e7d17a2d04d433508d658dfc9828df639b2df87c5735c83a735639771587d665047f320e87f175ac85e1ed9d698e4c92e346638f28e8bdd772c972772638b25c87b2749522348882198e1cbd22229de2288638332f8d198dfc87e288637b2a68b41379c3ea0248de58ddd5f216894f516bd5f216b94b58dccc927b8636f1b9958d3a8ce8e3a8636b01ea31d8d9dc3a1879b11677d9de6bf9c0e18499e1111de1e11163632918a562d0635f128953612d635704da35526dc9b61f7635b124a3258d5c09a074478b1e2878675584b58d4c73a1cd9d5e01c8aa212d634f30d8d19855d17a855634b2aaa1d18d1c0828c8634304d81d1298c28a7734a4b2928a622ed633f10e843e02d9e1d749c9727729d261d045a72e285a605d99198cec15613660b7290a0b58cdc3f20fe857d8ccdbc61829bc1602c786602632f2ac841d8caca5a13663272ae855a893625b2ada259872e1ca67d63232ac84217f5c1c27f5631f2ae841d769c7527695edb1ea9eda1e9631b06ba0118c5c81e209875222e5a7328f9a71483c8564836313002800e074438b1ed81ae0e29dda1fc630f6bca0aa6e0630b1c588c625063038c088324e863072308a02725630320b88564f35e077818a9a88e5feb2489fe98bfe122105a2fb2ae8d018bdc3fe0fd86698bcc7ae1e88aa21d14fd73f48fd60104fb33ec8fae0105d872219d858bbccbe32c85fd8a5c91e289608327ba081877c52a8775d731189d712c0c9f62c060730b6a0711dec94e1de41c725381c5874cb728a5568759b9685870c84a8705f1f2789f1d82ac4e282a53071e493057fcc9ea7fc467b2ad867985ccad285c432302da1d1027c09e0c861a704fa1a584ec06e84e60cf25ba0cd8bac14a13262e72619045101c3e61014f1314f8f113c0c53e3c04d2b31c8a5a2948bde34a5f2f25289e27cb474325c87418b8c9fe75362df32c9ea23485da72309da51fbc83e1d387ed766c9da0539d9939dc7b639d40e70f182e60cf9e9603962db23187162658ca625062d770c99261f59c258adc1062d2618b25c89fa23b5aef05e8f496b0cca687a581b12484195fdc89e8ad4ecf5fd9aee3b39ac211a9819861e18a86162d3100a14e149a1818b3c69e27662cb8b19b961449b6d8b1c4e213e9bd5728c9921c487162ce9ca18b0c8c61c599c732f99c58afc82a81ba2bb8ae883221590d98aed0ea20f90d5825c9e620c87b6825a0418adc7121c5a2b304289921e862af2249b4180fc82e80f5ef7641993613b98e56d0c71a1c59ef56bbd7f66119aee1159b4181bc7121c5a06d84fc9e284fa041894c49689442c734e82c58aac92223c628b26588c61c5a2898a9d5627379f5d8a8c2aa0a88fd50b3c2ce0e362937db83d90b1ca7234c871244b82c63299eaa86f911a8a4871286f911a231871626589420e882ee40590aa8a7cfda66fc6ca66f62933e2a2928a790c61bd83d98a7c9560aa83123649e3e3db8fd98a4c2d60b6a292405629b0be866d8a5c53e2ed628b32b99c70bb89410b1ca7234c912e0b1871286f911a006803e3f682ca0ab86ca67142c71c4a1be4469eaa1aca28a0b19e7e1bda2950b1c6b21c4a1be4469eaa32988c61c590c60b1899625082ee0b9a29742a90163f699bf0ab89f278c42c71ac911a006803e3e282c63f682aa1b689f228399be40585e28a4c6fa42a628f26590458a2deaa00f957b1a09dcd3bec13e3be47bf07087be20649bf1d389f625a87220a98e6a0718e963a1957923acbba2be8c5d1d0c9fa23c467b23a874119dc67a26f86757e1cb227e14f2b2558f298a1c98a78e628353b81ae469627f052a06189ec00a007819189dc07e89ccaae1d1626f002800e079626b2b7847a2a9841a392c00a110455304f85510fac3ea392626729384d1859c07a859626328f8419897c25a0f7625b01f8745895c13e13262532a9a24f01e8419892c24207762472b7843d46cc35646c62432a9849a01b8419035cdde35680d588fcd5a377623b2938bb5875c4ea8756237093833988ccb6212e622f2ba843d88ac0ae10e62272d78b95888c0a2110621f028a21b2b78441885c08e037621307b808e03561ff024a1fd883caea110620b02681d92ffcbfe881cac6) (ReplayFast.packedGroup 6 0x40f903a329a47e7aa9fb287a8ce253e85d21b28a9e2b48c8216c9bc629c975a1b5868a73f430f53d934a1de830e0f393fe22f82a21b29e321dd94dd22fc9f653a47771b2a4621b89e7e538430f24594fe26191a60c382da5378cae8b8882a3a694e603282a20c28d9a39b9ec21dd430f24594fe8b891a624594fe261882a3a694e625a80ca543888a53a94ee27d81720c38d9622f94f1543c91653f877a0c183d63a68a1e74648bf1c7a1bd0c3c74e282896a22f82a627c95760c38c7a3638d9a3ab8e6e3269d2e5435d1b46994fa16c85d253a88ae06581725b68ca63469eaa1ff9f953a6c986329a032176491725b8e9a36e89fe539a38653b8a0a1d389165389e7e5378c9e4d289b30b6a0720a886ca3638d923ab9e3e26c899e0de49174d28e9a36e94e627fa38653b874e282896e1af835274694de32782da24594f255c88a253a91a62c09ece82e491722f8f6e36d8915746c9fe3a6896e0c18cbe7db8d1e4ff9f9e1b689724c082a653c4e9b34c94f91dec77a53aa2864a09d467b494f2539895627b87223a694fe9209d1a469888a032a0c653b4e9b1dea28681d92811ded4ea8a1928253e9e6253f8e9a469886a27f9d4679a94f25398afe032877a0a9934994cde7e84d8d1994bd4ee53994f653a8ec77f9895a2798ec577dcb4a2d18cae77d4bfb94b8bfa7188be6719652f71a9c723049c7594ac25a08b83b182ae52a82ba0aa6dc652b6b99b2213b9acd8d9ca02342615f2b48b6a0b14f1f8578f1e8d95afb1889af9949c60e18165236bf86167035d531259d5179ec90679e8da179cc9f279c651f0f18a15946c99680c651730f9fb1892c3a68926513155a139943c68e773650b2a4852a01565071d3896e2458d4e7cc604f27fa04d541de52541806a0b265030b2833993fd05a93dcc3a3464ec73b18a19813e4f68b85d9b0d886f63478d2224f892e7669f617cadf2a813a07193ec0ba11063bb1be9ea97d7e3ba7d764f7329a34e7ae8d0193cd50679482ee2658ca64119fb254e8c823228ef22b48a7219a848e78464ef1b48d0d7dac2a27da554b2618ca63364dcb372954993ac9322468339939ca9a33764e31f287621c94a332628a31937c4de2ed64db098819588fc82622b6183007800e046614f853a18214b850262d62272fba225380c05288f80dd000cdf6380842e00084b9935cbd246f5f3b2269f397d1c3d27d15f3325a9f31934c35a0ec64cf6709dde69b642b3a192060d2a42978bc9f6772a18a0a6871e78b83712e7c4fa2e764cb7668d197b6e4c27b688b9064c0360068191931cab67a364c3263898622e64bf1ee882592ec02200b81d992dc2860da64b30fc83f6128623f88f840592bcbde34664ab37b841e2a987a92d5c3ce2d564a712d84a60288449166d4b616694f50f0c6f60d88d1e348893e89f83c1928c06e927caa6107649b23388c20b2645b33f89d986ecc6e17e5f5b280a11a7d68d0186cca820fa87263948de9841dfa60ab8eaa36d837170ee1b29164777241890e1dd5c1f841a1ba0bd83c1181dc1e70e86066c4644332a8ca229c9e4691064972f49fb16c2dae26c284626ae59cf673861a6c461b3925a1b2142850e65261b3925991a148a1b1925c52614a8512642645b925a45a62e852e86c645b146a459925daf263385166c86493787a015918c2a22835f133a192067c44d3f2808d011fdc2860ae4397213a4621fd8eba0e541671c38dea37c8e5234f8d5a1c981660375dd3004800e1a3854277484d5923c7661c9648b1938381152c54a8c8648717d85fa0088a52112615f67899fa18899cd833c352857607725b94ea7c991a627f9e3a36e8972539a07653c872253b89ee032a0c736581724d24e9b53e94ea8a19e3a27f9d46831a0ce2488a2e53c94e6346882a2238afe1c88bba53b9fe61d38e99920c8a2746647f3299fe191ecb7e13464770a993010bfc2fe1995ee70a98a0d0e4c3561b8839126ac2ee32ba2f523fcb3254e43970e5839224189a91fece864819ee51fdcdc61fd8e8e23f87f986dc96686d609b252a099820c94e820633b2dfa33984ac8c284a6023280a021726c95672655772559575365c82e36549bf20d89bd91cc97a3239f19557c91e557522b34e922991bc1ae578646b1b99595919c48a17564632139ce9917c2aa7c7632f162a32e15f645b14798c1915ccaa33a64537e184b5913c68219b644b23388ca17f43171718279031c0c60c5644700a80361c581d220664432c98cdd73ace8648181ae0e583922439ce990fc5b256b6047231a04590ec59e0864ae72b98bdd90dca462998c9590cc8ca325642f03d9cf57b9c1ae7b9890e1fe49ab26a8a1990ac7b67c4c1ae7c447f737192063a38eba1fd64273438d0a2ea8c95908c83e705641f846905e7a8d4127a85f832489f81906c2a62386417005803a0ae6413846a2dd23edee223e897675762df8b78d1d903c4fa68f640b02082c9901c72243d640345ea37a72f8d0119ec08619e63ff31f8f21)) (q (ReplayFast.packedGroup 6 0x924503b66e90397dec0169059d257dac03e00682ba7495e2b0d29ff278a838d7cdcc6e5454b1732a8b1633a5b4f6f39b4e1149b05729c93e729811233b9cf57b9d8366048452600503f28088c286f8c8e7dc8cde78987122a880869058caa32887f640f8a7176bda6e7cd9a7918ccc7e18c503b0c38d3640e94fd3a4cf6e7b39f75373ce92373839153cc05253c5d8b2f18b81732c93e0f083621bda51e7d88d221ab8bd292ea2ed0c0c02a00f83028c25b4b7ed9f316abdb5211b9b396aac3d29205aa70b69f31699c34a255a475031c2da0315a63323a365697c43e88b8cba346436b00d803e0daa04568ecc7a7b15a332948b4d689e12275f8d05682e00a1c25a0327c9ee566eca120c3597727d9cf165bc9566d2596b7b3a085659de927b38f6d629dd467de9571624ca0283f588f22595715fcc96a7da57ef20c95615f8c2aa8e154fb2798a1953bc96a26cc74e26c54eb27da46146ec98646e503f75d8d0140ed03e40e830e34e94fa7ec8ca67ae8bba2f494ea47194ee20ca52d4eec9227e74c131d6a3aa80f4b0f2daa1592afd5f234d9fb257e4a8b95093ba68e850613b8abe9539a5e6298a8a3959aa52a2c4de13b9a5e14198a68949aaa01e895e6ab8a8a3049d96762a51265d847a5fb9a321da8b0d2afd3ba68e85022e184de6259a922af9d615f5dd7a0fa4b0f2b284662c3a1f270f53bb95093ba6a09a3a1418b8613797d67549cc95f5c4de95253bb9039a3a14197d64ee87661d784ee1379a0a5f8988d5f5d3ba1d7876676b9a3a14184ee2e184de5f5a5125ea97e3065825209897f15f5d89a5f89a6669853bb4ee9dae68e97d695057db119a1b15f5c506762989d5f1c22e06553bb68e850690384de4ee80525f197da62397d609481955f6d7c612497e55f1c4ee69553bb68e84ee69593ba2b2a54211e9a294eeda3a13b9a564ee97c668e8506137a54211e989287d99694eec44e6599a3a141a40e1379c3e65b8ede35693ba5f6808e03781ea66e847a065988d66ec19662453bb1139a3a13ba40e6829a264ee847e07aa2165f8596f1138a8e3038b0d5f6d96e5f6847a5f5596f121849268059672a38dea66e8df55f1c44e86c9a3a14184ee90384de5f199661379a0a626996e01ba545659c492623996601982527a157c713797d65f897aa5f1a1f701e9d9576bda3a13b85029038b866819a5a76b844e124849611e97ea6a69a2e86ccaca1d980522a3a1b20fa8b8a87d5daf2e1a40e76b9a05852c4de1045daf137a14a625405f0179dad953c4de55b44330248aca1198431952caa675865470899e85699c256699613b137a139395c2627c44b8f3958b8d765c13676564c71d6a4c5950da12903c4fa68e59bb3948eb21c98b8a2c3589766e98a2625850262c5a076819a221409a15843e10e149a40d843da4e13c9a9d2c2caca2c25a531378415606c06e6065a4b6929a061489a3d692c4fe13d9a15690da4a13f9a9966ed9ba69384fe6a759bb14b850668f59b76a28cca6a057df1379a667c493ba950a5462ac99ba723808a01ba54a13a99b669097de0818cf669488d684391d5952df12627610f33fa10d951e54662584e2623654714384ea681654369a851694fc4ea68f5a6b62884e662559bb137a32269953bb7c49a6668d989a13f9a5a33f989a13d9a0a13f9a5a33d84de2ac9c8e66ea32269aa10e0229a5e23591d605b81764ee5f131378195699c4de69981967325a67699851e1419a35699da4e13a9a65732d89a62c84ee62549a30419cc9086c1ae0d2816e167821a35d8d7a7c49e3e2685fb77ed87096d2c6e20d59b4980cc98e32ba03194eca961caa02b80a840594dda2668284565f8648f02b81d98e1e386820610f022a10d90ac3e20f782e67d85ecb1b99ec9283c9f20a986e21af8a0d746ccae2659d1a54e5fc72659fc5906c2a639a63873a58e867f962870d889d98a0c9f290660c705ca42a35da02d81dc01e063416b05c83721ac81697e5e18a772808627e89727e58a21735c9f605c9cd5803ca0227642b726289fe2888c8e86f9f720ad9f976028cdd7b4d2068065ec30f49e6174bc3d228c5d1b3388c8a2d25cf30d2817220ea00d6f2c3d28a15bb3147986d6d2c2aa4c059af73f9f8566acb761f14d873618e4560bc98e33a57cf263905155fc2e27a7557726387ad543db026d284526f254f725087820cf54f32a0a48d3bdc3621bd86a528ddd7a37e9c3e28d8ef52c2c42e87c8b09539d9ae5f3876666a54e36ec876660b54df2eba4ed512c11273c541f323897a411413b04e818d4ffc6e61b8960d4d2c3fe0fe86ad4a0c8ca77351a751885e25124e9b62681ee5f84ae72b9941a1b7941d365c76605f40a70ba80a52b9c6e255f49171419ac522fc94273f8ae51dec2ee0b986fd0e2dcfe1ff87c50c3d4f60c3838a4a0477727f8a210e2c77a4d283ca4ff834a0f491a626289fe288882a1dd94fe34c94fa225888a53a94e653ba2821d3a0120e28cbe0b794dd1ddd34a17691a6) (ReplayFast.packedGroup 6 0x40790fa0f78f5d3f8d08a7eb8f970b390653e0c98e1ea4f7306b8fed28cc8a228c4f5f20e9ffd3d4dba26de850a6b44f3368190391dccd3256442cf3cc87720b38d363dc8f5e3e08dba0d486be42a8f8a1b79ca25fd90323d485aa1c28e3a78f8b0243d4f833e083063e5896236e91193e5ce920b68dba42a4f83264898225d8d363dc90aa3e299664464f5f3d78d363dc8dba32f8f8a3e089764468a0e7db90153e0c96e0d487128c2a52e0b490163a486e24c0911a0a6a4753dccdba3f64f5f23187163d74f670f182e603e42cf3cc87720b38f723c98f9623187162608d323e08f666718f8d3d9ca0e3d9901d3e0d5927268f8e0b68f813e5cd323f74f733cc8f7234c911d3dcc7720b3801a25d871228088f200f82ba19c9b123c94f5f26499c53ccc7720b383023dc912e3f88f260d486be3cc91223e58f5e213a13e05c90fd3e5d7f63e58a0e4098e920b69f6e42c4f730b38f727268f953dcc77226082ce3cc91222558fe23db82a62838daa4099f0282190b23d9ccbe94b4f333cc912e7268f4d3ccc9763cc87123f889ea28088f223b829a31e9ed636a8e12727a12642c4f3325d89631c4801a00f8a020ae88f11dcc9620b387723c9e49244c8d3644a49630b387727268f2634c86721c4801a00f8fe23e589fe0da9f6e42c82da3a489624484f2719c90e644c9b123f789663e38f4e4478f7243e47730c09f7e3cc8f26435867227f9b120da9f6e3d99f6a1dc4f273c990d719c91aa4424f7327d87222374f2719c89fe6c4836a7db9f6a3c98f7123dc0ca23d4fbf2eb90393dfc7b620b89f6898817a7924f337df83023ef90de3d186be43589f673c8ffa7f38f7e3ef9f6e7da8f31437c8a274b95723df90de28391aa3fe6127231871625f99c57dfc2ce7df60df17090397dfd08a7cccd3641f5d2b22883ce74a5ecf1d0a09e8625c9b19c9b1327f9fce0da5afb44790ea43759cf6c4a12618599cd5fbceba4414f570b18f55558cbae31754fb0b18fdd444d03a8b4a14d43bc6066bea5210ddc7120dd50e33298a5e295a4ad424c3ce79849a30f189a1401c3ca798437786f900d0b3c3760b3871623189966718ca619ca3a50b3c2ce3dc43770b38f720c4c2e68b642cf0b38f420c482d224182da401909242aa5420dd898e44690e227ca40623750930b38f420c482da40182d22998a6e2918a5e29582c64248f6e78f8ebe810a2be425df6e5645093329a30a25e9f6e42843130c4909a0c482ce3d0a0de42d4fd778fa3dd3ecc71286f911d0c4c9562348a6629b8a462978a560b38f420b18f823a48fda8afa0423b09f028a883113e0ce923f74f433298f829284f3343799664244f273c982da3cc4f274288f423c990953ccc3521af801a00f803600a8e9247590ee2c09ece7cc4773006803e00d802a3ec8fd63cc8fc63ef82da2559f3203287223668e6e1dc5103225a06d0b3c67244082ce442c9fe0da42cf2978a6629b8a5629182c60b390b62838fd90b3c71286f81264818eba0b3909a447a2be55842cf0d586e20b58a0e0b3a2be3f7510720c94f9440c3021c4a1be40386723e7836a3db89fe78f90163ff8ebe5fb50eb227a06d42dc71242d50db3f38f2942de1be446509b1c4801a00f803600aa1be3f55007006803e00d802a8ee8fb13f3cc7a8b94f837aa83a27984f4f1c4801a00f89630ae87410ddc97a32ba3090c0cfce9528a5e2998a6e2958a460dd910a34c82c644489867988ca67aa89fe8c283020e883690c0de7e77b83010dde54a3e087120dd91062588d3627a911286fa2be44095460a98ebe3b09e3e7c09ed682190b679f90990dde54a3e0871a231a48227f8dba43689da0d190ea40188a23d380ca7df8375401c71a27f88c6276a54a3e0877628b957224891023479c9a0e79005952e54a441898a95483ca78e65531c588c6952910626299c64268fce1c4900695491021d0829a1b29e3227d90e9954c716231a54a441898a671909a9548fcd952c7123f38d36444a54a426a2da86f82e6440a55366f9005952cd368a29111951c3628115b1384999fa1849b11928c9868c2610f126a4a1681e10e681654332ba52f0bea309924ca6629b8a462978a560b164831c4829a0a98742440647728088f174ecb5e2a48b9274ea1e5905cb7254c58bf62f98e613e9935903c9ca3435a872a29a858a9c9ea8a963eb1559d7d8e3ca027c588ee1c48a717f0c25e065405f29f876601746c31b0867e0ab9fc1690da4262b57ab07c97a98d9d90662f84e263947df39f87dd3c9c35225a872205c82a63c9621740f82c187dcb3631761f3041a06934acd2a17f606b128a06a12d49a30b989a186ccc7a340615b32ba1597f6ccae7f65cab0b69ca9856c9867f660c720ea0c57e5cc8e7e560ff228a2e17e3c2aa7e34ab72619f3e2258b327a289fa33789362ad5c9b0b59c99812cb6a8e39d9d80fe10a257600b0d2896a8fa5e9b27d81720d29e9a54f5d932da8bdd55dc3a60774ab71e795762ada04966edd92)))) (q (q (q (ReplayFast.packedGroup 6 0x13a9b9521ce3da6f5480b202850e14784ea6b6480b20298ce13898f9202c4ee14498b5200dd5e8f888ed103cb06877439b1f59795074c7d25e6414721c887a59d40b300a803607440ab42880b20e9a24a20282420f78a1e24b83d6262880224f907e22285d61749f5602a81460e6802600a80ae03c84ae157840e2e09f41428c3a609080b27d58d19427dcb693b4d7f3c786826734a6f2539f4d204c81221a88624824813480887a59c40b30e9824202c40ab09083a602a8c5602c460764b881264d414f053a52218140b30dd83dd02ac24217480aa1b480b1204c7ca64a40b309083a61bf83de02c891a42840b30e982428c4940e175849e20483de4a486fe0f5877a262866a2508d7e0a280b20e682ca27e89d9204c3a61bfa24a204a381053e52643b4147276880228840ab09085d612783a60f583de26281460ce893202a839a074814e29b414709083a68c4909e051814e9268a6d427c2420e983d60c7909e0f7898a89281d202c8022174a3120b2a49a74489fa2b58ca6288880221fa2ce063954d427c2420e983d60f7898a175849612785d2503a24a1bf877a35f8cbe19a8ef28b9909e428c9c28e09f56288509f32f99c64148ad602ca37a0748136052858d29bca6e0f750838e086fd41fe2ce4a4894141dc4063de9c5d41bcb6687f9d6e12e4f7f1218f7d41ad94e6c9852a71d4fef47685b257c4fcf8d98fce6b884ea6b24fcf14384f66db4fab3ea9c063039c093eacbea2fd9c010b4e0267ec413b04e908a0b49f31236c03600a81d22f4882504ec2d241f803e04e88da41b888241a882a1c4a1be41d87227cb82ae3ea48db3f681390b4c03e4b4813b41b908200f871227fa0460d1813a329a2e23d0a1be7aaa4a221f8fee41d86da0b4906a27b894e0e3872236f9cee3f388d904ec13a42250839249081426c76661d472b1d98729423c13608c880e9234f8b311a0d9018c0623e25067012a211418c06294e5057255a41940cccbe94c50272a3a4e12e7ca922e7439706b83951cbca961cb413313b81313ffc2268d54ffb255a2813e8c71a3e84ff3156a2513f9c5768594157055a3993f8c15691e4fdb6d0803d293e2ae00f470f54b8a4e54c40071c380053f1c97e808478b1e2a3513edca128c04fa3911803d3e7c9fe3894f9727ea3891cbc0621cb4cab32a8ade87a4eef1b3a3d5164dc3a1649039396ce5a3bb4f8b2a59cce1014f7f028a20d3deca92721413304ca2313dcc6920a495213d7e53668a8f4b1179ee53d1cf466049b3a11d9b513d1cf4611784626154f4760d84666f44f3f3d18f3e6c24f476ab9ab93cfc4521169bd13b1ca928794b8f2a38b8e1cb4ebb1849a6d291c61218a9bc286e9bd928cca4246b469f7c8893e7ba430342790a234e8d3656496367ae9fb2329961e2ee8bd2471962a20c8ec658442cf0419df1087c3d228c41d70b280420ba82b100fc21e3e5803e0e18302006803607589fe2cc8dba0d18faa0b3818e0dd882a256903a1b3869e0868f4a3d18f7e2e18d0e340869625798bd1a7c16e6bb437727f8a2e1dd898a0f542cf075821e228877624889fe3e58faa2cc8a463468d1e1a2869e3898d0e40ea16e2c386ce0afdbc664984ea6e241d77cc81d5087c1d604ecd32420403f0b3813a0dd8eba00f90c63ed8f7a1c688c627f8f4e7db90be276908e27c82a60d19e927be9e6d00fc3763ae821e3e2813a0758cc60068a6600f8a463f68a5e44682be0a98f3e7a086ee52983e20908c9631f99fe1c199d93cfca5e4468c7e867421f08781393b4c93e77b4ebb04e8eba0b9803600a86f694781da7d84ebb04e83760b39fce4314eaf32782da3ab4a5f280a5451fee42a82c437734d81d504ec1d604e8d36405413b3e78b3227f81d63318302006803600a8ffe079837690d8f4e7d18f3a04e81723dc98810ddcb320d18f9e27f87128628d0a40386b219841d73f882ce1fe8ff242281d6297a0fe3e791023ff8f3a05c801a00d818e3ae8ffa79d8c7a0dd8b32256903a25383461b390493aecf3a3fe8712006802a3f9811a03397be1c88375362e4ee40e47fb0b3906679f87f92ccc71a2318a6f27f89d91fec7fa4184a5f4389089279d03a256c9fe537421b1b382191fed08a3ea871286f99be41d41d73f881d642282ce43190161fe86f242aa29e42d47fb7aa9089087c9fe95141d742290e242281d67ec906e43aa2ba0c0871286f8be20878e863ae9106810895a6be421f2ee90ea7f99069085c95a7f98e865fb41d74228fe2297802a00d81d63cf8a120c087121c58a6e22a898e2cc87aa0308f72213821e3ff8376279894a3e78a1a05c8ed23628215087c71286f884e3e8a0423d78eba3b48fc61fe8d8a2ee8216087816e16595624154fa3426a0c643c4f5f831884e8108eba3b487fa3628bba80b821e05d85965588fa129bc84e81b8a6e06b997a28483dd29bc71200680363ff83763fe87220639f9a3e74a5f28488b200a803607583023cf8a5e2998a6e2958a460b18a12) (ReplayFast.packedGroup 6 0x46f5adb25f88c21ec9dbd3d4cf526ba84f26b65aeb6ba9b1968cca4268c5ca308588564be964e8a993c9471cbaa86f9efe02191c68075c9b8c8895e3415c8f0979a15721c00a007819970ec0922b2a0e5702d83a13c981d29fca7e33296b56dfc44a2bb8d196ddca561124b071c68b05644db7e64584fe6f954b36f7991213f9b7552ad4b282594a96bcc4ea1459ba56bacf521399ae96b6dba21389be16b1da1668f84e2696527b1c5871a205803d146d03a82a927a6b184e61469ad96b1daf21409ac549ee0aa82b85268c344ef13b903949dd27649e9906146993549ec52e1459bd549ddbc6649851e70c527349c927a0859275245c13e24558fb7bf8ce9510e07251058eb2ee946a085948129bc9ee29b4cb72808c863424b071c59cb200f4a1f8cc99d513bca1e13b8cb613a8b0532dc4ee6ea851663e44ef146851e13b98e929ac8c280345ef29a8cb601085ee31d5a8333d9a8100ec01600e82c96a0cc7638851af46b9a81701c9962c59e469109e65700c02200282c96a0da826b85b9b25f88ed6e1db7a92d5acb7bf8ce1245c066066480b2028915638c1520ec556f01ba2422578cdd23bca0255b88ed36cc4ea675487b6749b9a1869b85135c4d6774842121cc87a21c48ef80f88ed245cdb2638852a24558e362e84fa63851af8b29aca13b9b0d04bc12e46ba5096f4cad62d346136b899d61849bc1062c02e00481896e0dcde4415b7b003a12d6dcc06a0ae5b53147975968ad28268a554300b801206644d728f8a4255084d56d0c2aa6c45b3b71099e618a9b016c4c7222159f2d6a0e2c66db5a2b3dc89d960bd9d667d84ee674574f329982d5cdda2a6a0845a684465f7789e390bfc65e2ba82fd5c8c56a14e8d0690386aa873860f00ba191182da7a69b9dae182860e670a3e26a2461f69e9a1218799c1188da7a6a2862268442ff10f844232f82fd0bac2ea90b571b34e93415c5de660f64d637ae8d610ccc33277c56cb219a0420ab8ebe78f81695aec33a0ccc3320b983dd36cc80a6bc9b8213d9919369c17236c8da67718b0159cd9ba19a4e5b2a38e5a1c955135448709556c6ca1ad939954cd3fe51386de51944cf9339a121859a890d9c4d23f884ce0d989d9470d8be141852a6b24eeb7259e0d37edbda6b886166f04d67280a371358c98e32991c1355c92e73f9efd2e7e18a5569dc92d9c6ca0ab9e721cedce682046a31bd86a11c9ca8e016872512ec14a076418325081826ce436f2a18472721418359c8242250824a08e88c275584ba00581820db96ba5cb97161f4973287880725d5940e438812e5c69736115906d0dbc8c2755836d060c24225096722309d56060836f5c584f614a97568789731060c242092823a12e808601188c275581ea060a1e21ce8eea35981865c5972e5cc97022a4836e88997225cd853689f473b0608242092823a12e80462309d5607a9d3635596ba2d9873628e8a3e54c85ba54b87392d9c8c275587ae503873b5c68b665c544bb230a2f21ce418307a823a09088c2755975609284ba0604b6702484560379c861d68a761cd418304b96ba5c59732012818235a8d4a2e744bb04b88c2755a2728ea807200580461d6940e43881823598d623558dfa5c684ba5b2974e024845603744bb2d984b959cc242092894259c972d59dca3a88e56732509b126ce824a270823a1e8824228996ba5ca87621f3967634e96716cec22e09096d16c4c94293d85c2090903a5cc8a8a89f8d196c2cc8231d4de70128de56bed5aa56395e64ac99664d95a4f50c95e656399be4d95a234c195f234c95f562cca8a62c9a4e13d9a216bbcd3a4ad5aaf2a984962d1530734e8d3657e4dff6ef995e13d9b2d15ccab215c9c8d04cc4ee07e813237f85b51e4d3061e4894a255930967fe0ea0b059db7a1800a83b597b36889067b458cf0029de562dc352198587711c9a1560dc00e76848db1c5803e29388d92a8caa22a788ed604c01204656b70258b09532e2e62a78ce9530d4c217894c9524d6b60f294915fdc2c267857ef7ce83d55efc57e5e6e0a640e43bb2ac83b95e5c58282a9039587cd3a564561360e84666f9528323392810e6c9967c641d3074839a5e8557b0e982460f7556316584a52fcd7125e988d65e64b972fc8b5e1f58b95231c3fa23288c62dc8ab229c45431509039553c01e5464c1707c8c1675c530323288c680e51af76ea23101cc8c224a891a89ca3aa01c87ad074c7ce07451331939ce144bc8c2755512315c9039447c8ca230892e246911b2ae8cea325510b2708d09440c8c22338932246a50143fc8c2233a40943dc9c234450f3270891a28850e32b490e143bc9c2246a05d43ac25a0f850e323288c62a6a035437c9c234350d730e9d91431c08e07e80dd42cc58640e50a301da49941fc8ca23395791cec8c21ce4df324689d935ccace8808e322f041b71faa20237c8d7206d4b071399949287ca1e2c198e214099092c1c52e1419b71287d91a6e084fe6fa487b8f69ef6)) (q (ReplayFast.packedGroup 6 0xc4d00650d4007234816a04290062658ca67aa8d1a001831207aa2e227f94ca0da86fe1de89aa54e839a45e8c8279182d22de8b6a2dd8d0e1b59a2a19aa4660d388ce75b848e120833a42885850c4c16a04280067aa86da3298d1a401831227f836a1bf89aa54e839a45e8c7a7918b6a0f9cd0e0e3c6b20cc434f1df99b90ccc34a0cc400726585e6001a2e220a89fe0d28ca63468bba7aa86da27ca2e633a8c7a2be834e0e389068ec434f16c8dbe3719e3e3bf8eee30b903a2e1a4ed001c5e640189963298d1a8b8882a79f8bba7aa86da8b98cea31e8afa50686ca0ab85b227c89be1c2834e38d8e3a3908e1e78f8e0e73b8efe0dc863623888e630b816e05c83e62a4894e7ea800610a8061179c3128b9834a7aa86da31e86ca0ccde7265e90490c4d0067b0917d058ca523b0412f1599039042c16a042812e17981620f783127aa83321bf431305883de23483123fe41631b288527eb9eaa1be95921b6816238d8e3a3918e2a78f8eca81088661b09645058c94a2149fae0589eaa22dc6da1c24163265816290f485325289967eb91fa058c16283346f31b795ad179cd3a04b431354186f21799e3504bd5f2042816a04b83de0c4833326aa28a4ee431304b88d27aa86fe7ec9eaa3fb8996329831217585d2399a51a1b48ce22b48b2e127849622e972232083323e8803a0b49cb6742858d0c4c3de0c486ca69643131b486865f7903904bcca67eb86ca7ec9eaa0c48fee26588d23388cea3208c8a26b86d633d8cfa1378e72175855614d8562127844e94683327d9803a0e79f860b49cfe22d88525d197565bb812e5e84e730b99fae2658ca633888d23fb9fb21b289ae33e8cf633a8ad23228e722d2975a6f5877e3069bcd39cc9963298ce23208cea7aa86da7ec83123fb88d20ab89be675975a0d1803a66b49af2658ce23228c8233a9bc617585d212784960cc9b7a00e951a8579c82163410b05a899627c8e7226b8f2a4258ffa0bb953a0e6917a31e8c8a042833a0a6a09a3aa8db67b595ad425de7e3fed59266f943539ccd3a26bc16a2659eaa39c877a1b28f2a1bf953a0e6917a31e8c8a042833a0a689ad3dbc996946848a5d699b93cae28e32289a22658ca633a8f667ef49af50c89ae56a4e739479e7e2349a4d26bc34a27c837a79e9e5d05ac9ae05a89863ab8e727eb9d161b29eaa1b68f2a0d489bd3cad1420ab870a38e9e3e0dc81724b34e732618e723abc3d678e4e737eba3ba39c95920b68e9256b4e737eb89863299fb28b889fe2ee882a3ca86ca3aba2e220a9fb22ee9eaa1b689fe8ee9fae2618ca647985b239c87093cac2a625582da8219e6e3a48d9a31e8efe3daa43e4734eaf0d490d939cce3a3909cee3bf8ffa31e8f6905ac16a4a949bf39c9e7105ac9ae3ab82a62558ca677b9f6e26f95920b6a0863a48d9259891fa78f816a59149bf34e82a625595aa3db8daa7c0a08656349af26b909226b89be6bb8f29415c98e3364f2b26f92b13b0ca5a2f749bf3299dee26f8d3a4258d3a0a9895627c82da8219e6e3a49eb23649f0231e9e3e73b8ec241596464419b121f3965259083724a186b277449bf7db89563299dee27c89be58283521af88de3ca8c7a411898e585872258849bf0b68e9256a49af26b89be4979266496943e0b69e6e3a49fb28b889fe31e94562239ec634086d2812526749999be4af52677ab9a65497de7e50992aa283959d26fc9ae26f947634e947926fdeaa1b69a664bb8d3a4bc49af7ec8bba26b89be49a8d3a499a2e2226888e495925e0aba38526fc9ae0d292a68b8889a26f52a74ad8d3a4ac49af7aa86da6998eae8b8889a22389ad3abdeaa1b69a6650d9eaa1b69a6634e943126fcb664a949af50d942a26f9421267d5ee4ab89ae2679ed24b4942e57589fe36e9f9e56e89223478d1a1b68bba8308dc63a39ef9267d5ee2679ef626b499f57b92ae7b495a626789af34d95e5267d2d25758a0a7db91aa36e958a47595ba0b68c9e7c6a0ba26ba50636481f22679e3e0df49af282896e82e88461d38d8e3a189ae3ab5f1b1afa0ba1b79fb523ec9fe23e437f0d486be0df47fb1bd87f97b4ded257a5e6b1b390395fbd7ee79a5efb7f995c57bdc9fe7665ed334c95ed0c0c30258c564f1ee8b8158fd63e085964d7a4c00a81d5e4b14e8195779e31622c5dd32718d09772c1ae1d388468045daf19a9dae771c022110410b042a2b576ece2a19f5a570819a5576bc9962c59fe275b5da334e95e9764dcca77b5d6f110a222002a50174dcdbe78f8eed74bc82600f5d137bf9e8973cc16e0dc4ed33b49f214eede7e93c48fb4eea3a5196c1568b34657195865a66e480384288028c788f91cbe02a1cb54a317da44a8a1457f829857e5285ce72eb9c85737c07a9275ccf7918d0572cc5066165b0f1618c323cf46071f486056bdd9d66f6861a6f058bf3d2846a6ae51c34709b9662f84f66c35953550a11d635d8d66bd850a14399516bde1966fc58d76ca9af614598d56badea2) (ReplayFast.packedGroup 6 0x79f869e06f803a0de800650e42a700e9bca06fc00606f86ca1eb82a6176469f66f959506fc00627c85da25282ae1eb869e17680061c186ca1eb8d3a0ab894a00e89f206f89ae66f9ff21b88e963688daa78f9e2a8e08e863a78ebe2438bba39a8a1a5a89ef21c7882a21596b25a487528ac47af0019e7e56580061c199be50e47931b4a0bd1c1c0061b285da1c182a61c1803a1fe9dee23887922f49cca92e86a31b4a2ee1a8479300185da1c18d3a48a96ca5a84707176894a0ab803a00189f294793061a7d40656c95d25789b827b545db00195f5160cb3a8f04567595997659244bb001959510ac9f2527946651f92d236e835205c8b02522947236b87b61c887dd108c34a74d9cb90dec3ca28542ff5659cba50e42a756c91e25748352219817284f410b04295f9071c74e20b81c505ad1ee1b791fd047d1e216794fd042c5b2478403b001811e0a992da0d4803a0429f6e27f97ee4ba8b664bd411f255803a042800627c811e0a989fe78697ee1b6816a680946651c88de1c8947d05ac0061af816a51942a779f803905aca0e56c411f7db803b00192ba00188d20b0810a0a99706670803a05a9d4a04783d67dd987e2288d927c08c7a78f8e3e27f895a1dd9ec67c5903a73189221ac99d2788837213a870905ac10a00e88d20b0800656582a667083ce25580068218d9a360816a4b486f617999e6068870647895e27e895d100ec0060a9810a27c803a752811e7dd987e3648c7a78f9ec61ac86d20dc837a40e834a05e947d00ec8d20b080060a999c2255810a0f3803a56491ee1b285b227f99e26759ef658386d6833856686c403b00188d20b082a6670810a0f389560b6a0863a48d9278f9ef6556803a47f8172592411f0019d4a54c811e680842105ac2da3a495b1047c0061ac86be5839a3a79b410b00192ba04283da047410b7db80064ae800623482c204282a667083da0f8816a2c985c255686d6678416b00188d20b082a604299d610a816a0bf959510ac8d20b099c20f686f63bb44233a494650bfc0060b682fe3a49eb25408bd243390d220aa0590bfc0060b68e927ac965620c964905ad6666599639042c10a001816a0bf86da69981bd0bfde1a04280063a5816a7b281bf5268d3a527410b7db80063b08b2679f83621bd810a00188d21e49c1e10a81be349869e160892224d8c9a073824608d96ae1eb84b23d194ce536927e26c94c506fc42a0bf800604286f60d89c1e06f842a1a986d21799dee3b49fd208a887240e42ff1799dee0738cba742409b02684b906fcf3e12994bd042c00604281be3b086fa7938eca2b48a320bf89ba7719dcd06fcb26042c0060429f6e3b0410b1bd8d2279f8ad210a810a30b9d09042c00610a86f60d89c1e4d286a604286d206f8aa61798422073801234a41bf2b481be85c91ae17641bf06f84a110ac8d20b083e210a41bf04380fe8d88b4206f8a4208d9cc217f4eef1c199e53b2c48a26e4ec326b8e9665981693a5d61e58e4e731b7959530bc1ce1794b273b483e226fc24217949bb32f86fa8a645831609ee926bd66a34e9665239cd1a2e99f41238c6f634848db03fa0691fbc9c62e0403b27c8039179ddee160c6f624f9f6105ad30a34e930d042c6f60d886ad00ec3720df82a64b640073298006042a47e00e821e4019fb21fb89aa8e9816a552a2e2311858105ac01600c83fa0fc9fb205a85e51fbc0061fb8039214c066860818d1fbe49600fa04d179cc42179403b001803a04245830fe83f200580321608bae33d819a82985d9160c3fa14686d2160451b0fe83f21769ab6202438f546a1fa638403b7ec8bc62f49eaa1b68ca62349e6687a8c7a30c8c4200e802621483f20fe838e146403b00f89aa70140273299e8a7ec8bc62f49eaa91f89961fba3a61de8852009801600e833a7a783c6046485300f9c051fbdfb2329a1ea30f9e8a2f4803e2f19dee70183fe0fc901200e8ff690890011b0c0220b8a015160c5828da8589146c58214645e706383e720290b1042c0060429fb22618e6630fa2e105acc327ec410b04288d20b08386179410b0019eaa0429e7e1be83da3299e8a047925249583522d99259047c8d20b083e5042c0061b09fae1b2810a0478c7a3299e8a4b99fb22f4803e7aea0ce3dd411f7eb88d20b09fb21b2810a3378b2605a85f679da24630f8c423299e8a2f18bd22ee9eaa1b689f241386d64ac811e49c416b2f4803e7a883f2673411f008802e00484da107811e6c39b4e7b9815e05a835262f9511042c2a67eb8ca67a292e67ec8bd22ee89f20428c7a2389e5e3a58eaa26e83523a18d4e821960658287ee57f410b7eb8ca67a29fb22348cde2c98c3230f87360a988d20b0810a67d99ee67a87ca560a13256746c323482c2179c3da10ac2ae67043e70a999c10c4c71a236416b4b292cd042c8d26be4007329816a0428006346842a56489aa8a2953a0e6917a7af842a564839a31e953a45e83127aa86da3298d1a2f78b6a27f83e510ad9be))) (q (q (ReplayFast.packedGroup 6 0x25f8a027b8a1ba0a588f21c48d6612e83521af89ea42ba4129078d1a7d083965868f163af9e3e2c096252adc9ea0a69ed636a8e122ad82b62dd86be00980e6727811e31e8bae34f4b77009839256544bb2ad842300991e10e5c97e23c82e62309f521cc839e27687c20ba80410e4df6e068c0260338ab60f789ea2c582b6556839606890ce43494665839e320a6a001068c0ce0e58b162ad83de25fa3a624f8d9e03383960ada3a60098ab60f78b1654c8a020da8cb217e84ba345a11a32e87de25f89ea7b58da236a920638481a2408944e108a38d068c93654f839242b91ee06881ae7d0a4be58b44bb9048e8e69d439700980ce0ad8e922c5897e2ad82b6009a2c232f950237184ba34690224438f5a2ee83952adcb762ad8b160f182e60ad9e96410803e0098b1642182b13a3c5e242b4ab73a380ce1bf80260ad8a4e2ad4e8f00980063a395ed3a4d0ce4348dc53a3cb160bb82b62938dcb32fa2f6371442331e9c9d0bfc2e67fd40cf79f82fe3a383de0098b162dd897e0ad8a0284694de23b811e84a80ce27a903a56586ce0c480261b9816e108989a628902235ea2de1a198b11b9c02646486e60d28dc93a3cb760ad8a5f0d886f64d28a5e90442ff2c5a51e2dd82b60098d820d28e6a28094de40ea3de36892060bf4e6b00995d1360c02650e4b77009800657b4b17001802626782b62c58d820c48b763e48dc52ddc2b600180262678d822c5831279f8b7632f80ce27a8d1e1b68dc69189021371ccbe3468bce2f19e7e6248d9b8fc9f59360df6e2c54d7b93f8c523f64b7700986b21af90ce6244b1703389ea001802626782b62c58b760c49086565943a478a412624842234ac6fe30bc6d240e4b771b280260ad800626780ce2c58a4e30b89ea2dd4c2f1b68ab52ddd2ba91894392c5c0ce001802626782b62c592ba84c95952c5cb160f88ed256c4b1729390862c595b11b9d1ee1b991912c5c6f69044ab7421a41128cc6fe9044a0f16e9039269c7161c69d2d237e38232f82ee25f81e223090528098c863f144bb1b894390adc02668840cf57d8027001802623782b60338c8e28c434f1b98dc9033d1ba6aa8986475834e7f68ab603384ba176c6b23e79e6912ec34a5718b0265d8dae360a2e222294d6176967d033d1ba0d38ab62619fda5719aaa475817227d93f651a85aa0338d7a78f837e12e94590d3d1ba6aa91d657186ca50b9e9a65d92d258a42b7237834e0ad903e0d3c8de009800630b95ea2699ec247585b20e68c82322953a8a289aa0bb8cae27fa2e22619e7e7ec917a0b49e462dd8b6a3439a2a19a834e2338f6e75b49a7269942e79f92ae2838b1530bc8de009800630b9ec2475942e34a95921b29e9a5714d2b7b091d67ab86ca16c834a372958930bc8de8b889fe798802600189a60f597ee22395c630b9fb27ab8bba1b2a4624b092e24be9cba349ddda7f94c2f79883d6571a2e222389fe5fb9262520946a25a9fb22ee94427f79fe5283c6e256948df50788dd26edc426c0861670448df23780260018a0e26e8b670e689aa265a2c27ae49bb2d995e628395c627a9e7e7aaa4961b286da00fa46226e4b6730b95e5283ca0e2d94c2f571900a4039fb29258d6263a4a0f5719fb29258bba00f90723588a0d2d9d48e58c9cba3718e8e44590b67eca4963588bba5a99efa5a248df0018b6691c88dd2d9c006009941e7689a4d224c03e224927925ec97a3364b171b2a461241c6da918402700180262419f968b88b16222803e41ca04d2c5d1d67f39eaa1b68b664ab86ca0a88b161c24b6716c95e92c5ce3a5719e3e5024aa392e9cc128cc9fa7cf89862e78aa23374a1b0f29d45269c9f6571490700980067eb941e24140e71b7870a0398e362699db926be1be1c49f723238a027c591c687d49074759eaa1be830257989ea5718d3a05c886626b837e3689e3e3878ebe28689062409cad26bd0be26b9659180c60273f40274248025285c9aa8a282b1022c08a1e940270e180067aa9fae1be941e57183022378a4e57989ae84c802626e4a0f575821656e49bb9259fb22ee9ca23e18d624b849af9259fb22ee90ba358963d237dda257948b7206803d1fee46e48847df0d2835251944bb8b8953a31289fe3438c568569aaa25687de1a3903a065a2fe202417b462918605e84b91f7c9962c582ee32b9dad1ebc6861a386651cec17a485470714a98a11a7c5be40e45db16a80cd088c5aa52d40cf21780ce08844bb1ce8371039c6be44e403b0b989960f180e600e835a822442b00784490a2c28a19a433327c94620ab9ed50a9cb3e729a5190a2c942787a4f906fde6a73c903900ec2e62658cae79495063d988ce0a29671001c006176955a00e81be26282a62f8821e4b489fe1dd9fce20a842a0d299be79c8da212e8cbe786a34e1b68d0231e833112ed3fe47b9cea58b442b10a91910a9c006176955a0a9869e0d29e7278f8e3a12e9e1a04288b512ec69e66f84b91a7c00600e81be7f39439176c006) (ReplayFast.packedGroup 6 0xa2c00634c89fa0d3a37e032834e36e875a1b2821a25c89fa23088d2286948651e946227d81721ed883a78e837e78b8daa36b8c7a3848e7e73587e21c78b8623c8d0e0a6831e3bc86d6727863613795924188cbe11382890d3c0061b2821a03289fa009834e8e88362407947a51b946240689f605ca4020df88de3f18da236a9e3e56491a631e8e1e3848eb638e86de18f862e86d870a109840255893f90d3c1ea0328a1a0dc80e60328a1a0d3437322b83750d3c03e08680ca27e834e1bf83710d3dfca50d421b0018d32086834e79f95910d3c21a27e80ca7d191de086834e1b29e9a573434f086836250d421b25c89fa288882a0329f4679f895a40e821a0d391ca0d29cba36f8fd6474434f0d8917d086c95a79a903a8e8859e0de834a086834e561437b2569e6a40ea3a20d8897227e859e00f942617686da0dccfea904436328680cb0d889fa5fb800634c80ca27e83622d58371032c9fa0d88b561b280ca45292f227d81720de92d67db83525649d161bc95110dec9fa76643630018d320ef837a103800625b80ca25c89fa288888e1cf8362564a3827868bba1b6a3ee51e946e521946227d9f5e7f9473f25c9e3a0ef89fa288826a09c80ca009a4020de840e001896e7de8f4e2309e7e564a0721cf8d8e200a33e4818ece72e93f90efc37a0ef43731b282a2001896e03289fa7669f6e5648c9e81c86f23638d923879e3e72a837247e8172591440f0018d3203292b50efc9723ab437b25c837a0f39e390dedf7a0328f4e25c89fa2309e3a28881e222b8b9e321a0263468d227d0839e73e43630b68006327896e81c8d8e3879cae59487b259040cb6299f6e25c89fa288a3a278e98a674a9f3e3d388c20d8a11a2e78c8686e9f7a0dea41e90498920ef9ea61b6839e0e983a21ac86d63269f422768b5a2df80ca103913e23d800625b89f60a8890647248f7001896e47d91e647c87b328289b1103d21247a92024518a0a53b40cb20a80ca05c85da620859607e858631797b61268801032c02600192aa56d8be223480ca10385be1618c5e757849a613985a5ed805a2e3440f23091b62009bd261697b6615840e600437b25c89fa1ec818e60d8f950d8c97227e8a228e89e3a62988c20d8895a2769fc240e88ee05583791fecace2f0438b2738389160c5c6160472b2a087291f7c24a3e2436f013836d1c9c7d61c947db3289b091d5c05240947438ed80051b9c07e602467f34d8005009ccc6009457b7ec8bc62f3a49600f9e45159c24a7d544bb282a505059c04a059442326494f50f2e4b2914438b27183890e5cfda840439342885790adc56e06541a382d8d0505ad87a3a681fa5ea411f1fa8d71039d88e4b4897227e88c279f99c68e08bce1d5800a0079d2692da3c5033c772001c00600980ce0399ed2267898a78e811e1af9e6a256965d047c0e6001802603382b657196362678a1252483d27a691d5039c16a03380e68e8839236e811e75182b6009839606883ca2ad41a303380e636e82b6047a3a632680268e8957222883920689532751816a0e585e250e82de7c39cb90e5d60e589961a1fe835227d83ca19f92c505ac0ce55c80e62288421042cc9a72b40e704780ce751802605a80e60f2955a04285b223d96a1042c9b605a80ce75180e60f2802604787de55682b654c957220a89fa25c85da0d3947d039c026047955a05a81ea033897226d957220a89fa25886de04285da4bd82a2039416b26d811e0339d460ad802605a83d20f2955a04286e505ac11e0339d460ad80260e583ce47f816a48786be27d810a1c28e3a78f84ba7b54397047802655680ce55c9d460f5888e00989b62b689fa5fb811e0ad953220a8b162dd89f63459cba78c8dbe481829a159839639e8e361d087b61c2871e30787d9345c02649b97f251c4b77009947e4bda00a59e4b174b6964a53a94652adc9620d480265748b0236a95c24ae9f026a94963009811e56c490765a9ed51fed626513997658b437b3f38c52470411f1b280ce55c882a0ad802624181ea258837a2ada3a2256903a047816e360834a91a87f92adc1ea009810a26d8d8227ac34a0d345db27d8172176870926dc2b60099595258dd4627e9d9a0f549070339d460ad802624183d20de91ee1b9811e2568109241c02603382b6751957227e8972230896276698a60f597ee09a82729009f7a1cfa33e3d194bd1cfc9720788b9e32189fa230873e12d84b27b38322787909d23dc2b600995927a6949d19fc2a223d45db38e8e4678f8da67958371068c1a247f42b7009800657b86ca0ad9f6e00992ba50e95d278689f624145670a8930d12ec2a245343970a892fd0e4c5da03342b71b280ce00982b627f9f4647842b700982b6422943a42195d2237997657842b77f380cd068c56651940cf00995f6009800657b80ce00995b206880260e48e722c5897e2808ab623c871e12e83521af89ea39a81722c088663698dae38b8e7e26d867d068c0260ad83920688ab60338b16)) (q (ReplayFast.packedGroup 4 0x6f9f461dd82ae4638896256817a40e41bf475821e7b440d306f89fe00180ca009899e7e98eaa36d8d4e31f82ae25480e61b28662841a0ce0d1815e086925246083325fb830a23e94522289f9e03080d232f891a4fca4ca0c5421b26782ae0b09f6e67083ce450a07247941bf00180ca009899e25489f20ab8c7e1b28e161778e1a10082c284199e267e86d233d903a14aa1c9039c00634c86ca00181be039821a2548c7e841a0ce05c9fce51540e706f86ca001821a841816e05c80e640e421b0329fce50b41bf00186ca032802626789520ab8c7e7e9a1068338eaa05c8d4e36d81be03992ce515a0727db9601039c9fe2569d9a51e40cb0018d3203289fa0a29f460398dba8df91de25c89fa288882a0d2821a03288c20d395926718cbe1d2a31a577434f1b2837200140e703289fa0a29f460e189722308a220398006032821a27e9f460de83620d391f90dec97227e8a220329f460e188c20de80e703999c68e0880622b437b1b2821a001836256483731ba9e9a591436308683868e989fa25c80ca7d18a220da92929048d220fd80320fc83fa30d8c3e31184a68f28586146434f1ba95910a2c00634c828a08680ca27e83627d1918e3ce8f360398a31) (ReplayFast.packedGroup 2 0x2a886a106fc0061b2a10505ec9be3b440e70018d3603292b1034c56240e40cb03280261b280d21d09ed2267898a08791d627f8a22571888a65d95d5034c00634c80e61b280ca001802603489fe05e821a06f9f462548c7e8509181086dfce034417b27f80d226280e61b280ca0099fce))))) (ReplayFast.packedGroup 0 0x21b1bd8d2277b8bd2))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7317582353594601511),(1,61469),(9,127517),(14,2300445528026483864209),(15,105667),(21,10280714513697293),(23,11407790846519817),(24,2678969353654309),(28,16317709918405),(34,8177094996856965),(38,14179201261193),(39,12528190827145),(41,8670227166728839),(42,25682068111),(44,26213949583),(49,9857678891561489),(50,115229),(51,32259992605),(52,25413622316),(53,5279627789579062276),(57,39860760),(62,13834129845393),(66,21336205061654),(71,2021525393510518287),(72,13766483845257),(73,38401752601),(75,31859237420),(76,2021451102655880713),(78,195),(81,8458006237059089),(83,32798500004),(85,54105771),(88,32677945038),(89,713739135548108042061222406),(90,6203463699599377),(94,25145196177),(95,923708835992394799626),(96,4439155487956083343),(98,23124058253),(100,26217619597),(101,45162637),(103,31869745340),(104,16800230242476),(109,1025254872427242722310),(111,22297100),(113,3665026476184084),(116,8318039591262733),(117,917636171643910927750276),(119,27690344591),(120,60141781),(133,7572182309449),(134,16586538040976),(136,15415736558097),(165,23932512403),(169,17144085828249),(172,1968078748044876128906),(173,25410478221),(175,6626779434350637),(176,55652501),(177,4367733418503521393),(179,8772542816397457),(180,8777569419494562),(186,27017947271),(191,3843903804776723089),(192,15421664700470),(195,45137964),(196,63276702),(198,31854777994),(200,85655),(208,16178660071066),(217,16109940594859),(218,29579113630),(219,20080191621641),(221,30253595792),(224,32125832847),(226,16452059739274),(227,8421869745159830),(228,31859223181),(229,8636761198649506),(230,33484271257),(238,8354456611933320),(240,25143891615),(242,2300987368114447796360),(249,16241463478412),(250,39487557129),(257,20075359784997),(260,23129574020),(261,30646816933),(262,15691170269828),(263,30645766788),(264,4439754450139165334),(266,30917873291),(267,20217226874374),(268,20217633197577),(270,24471752326),(271,30917873831),(272,30914203270),(273,3898511325723962502),(274,30917873286),(302,1118156606040701152273),(303,16654183782027),(306,25009673866),(307,8597793083047956),(308,31452124810),(309,6662652217611941),(310,31455794826),(315,8316454742086796),(336,25412061740),(337,22995356301),(338,31854512772),(340,62215821),(345,16452052925583),(348,31859231381),(350,33484563106),(351,3392911074172934184),(352,16593122054801),(356,16243075664012),(358,15416292327473),(361,4257600133638937105),(363,16522783277105),(377,49102478),(379,4404076394907765892),(381,25012299410),(382,32529542323),(383,32528492178),(384,8425243589309619),(385,4258729885468762701),(386,25279680672),(387,38609037),(388,12255732246576),(391,25276006548),(392,32798492832),(396,8326480686621),(399,21311373730854),(400,16655798593191),(405,3898512979292679847),(406,7755020648674987),(407,62505632),(408,8326480935450),(413,11052161512006698),(414,32935873173),(415,49693),(422,25682598059),(423,32392958508),(432,2273100447006618366611),(441,31327619725),(442,16255839775),(444,16517668306487),(448,27967191120),(449,3392346054689053221),(451,11842745355919),(457,22279759104525),(458,11406963394220548),(459,2960719208271909),(461,30657319109),(462,4040298418821931021),(464,22298141),(465,30657317508),(469,22279761463817),(476,32260026934),(477,59093200),(478,25684423319),(479,8671395412546198),(482,14596632305833),(483,61180553),(484,32812398253),(489,15970888681608),(491,8668368661730966),(495,14321486209675),(497,31461054090),(502,65398450),(503,16454074589839),(507,16386972564138),(508,11757019469455886),(509,20843670148),(510,12885191691901991),(514,8315629300946989),(516,7895062600262216),(532,13766481746569),(540,16241463466029),(542,16791487719466),(548,32408962705),(557,14320815146638),(559,1163920077271455141278870),(561,16317441463973),(566,3284824613854710917),(568,62486175),(569,8390197725715106),(570,16593115471465),(571,29046954149),(575,17143548964505),(581,23130348169),(598,32405550765),(599,32928516740),(606,17144231350485),(615,17070924277789),(616,17133874262673),(617,62490254),(618,33468270233),(619,4494081046404485794),(622,16793100437566),(633,32405550636),(634,4130563178013),(641,15143566666931),(643,23800914476),(645,2300463153815142081162),(647,12943198595120),(653,13689750181400079),(657,6556823788210709),(658,32274471075),(659,63276689),(663,32402405023),(664,32529540757),(666,55940250),(667,23380213668425),(671,4124282219154959),(674,22859012653),(687,32274759792),(693,16042699105430),(697,25012288575),(704,9997661133616145),(705,32397664910),(706,2165675699789123078),(707,16455824401068),(713,15418307985048),(716,59082394),(724,17074703667368),(729,33483484825),(741,3359310861627470141453),(754,16592989691590),(764,4403831274281687125),(766,4295746327954907708),(767,6489096157701104168),(772,1121159964927322832015932),(773,1967267169773035021),(779,49641004),(797,33081648818),(810,33480855193),(813,63810236),(823,65399016),(825,17144229513944),(827,64326293),(841,19737274522185),(842,13150834998316),(847,64084181),(848,151309),(849,199439),(850,208749),(853,2301077618371229992090),(854,207625),(856,17143548970146),(859,199535),(862,32408691362),(863,16793237014676),(865,164625),(866,31733151276),(869,496772189428932916024329),(870,2227056137202136609954),(876,6202626021271565),(878,63292105),(881,16590033219234),(882,16590033219222),(883,44978421262),(885,201509),(886,10316732260993068),(889,1894047872303766025),(891,51728549),(892,29584888986),(894,16791489300528),(895,2180468788219767463981),(896,665327331016819347974),(899,213813),(901,2092913248070296596),(903,211767),(904,8531211309384866),(905,32404240557),(906,211771),(908,188199),(914,30914203269),(916,201541),(917,28097976877),(918,1967304213336971277),(919,208709),(920,5858627669931890732),(921,65392856),(923,217929),(925,1016519721563463126084),(928,4439754863674731657),(929,211791),(936,2183831177381321289),(937,28942717430804),(940,208745),(942,23932717589),(945,10281332988987913),(947,8174891275718697),(948,49103007),(952,201581),(953,16448427742887),(954,15146515769997),(956,32932193941),(957,25282040991),(958,16105368540813),(959,217969),(960,31858451115),(961,12806295212199),(964,16311526971047),(967,32798492820),(968,7982884077081),(969,33349025987),(970,17143403721361),(972,8316454204688544),(975,15966584522793),(976,33479296671),(978,3176386031696237095),(980,3753621669412905005),(981,586255627069774972821512208),(983,6203878974492713),(985,27019522705),(986,890947545843391337292406832),(988,32932980379),(990,10281332988987908),(991,32124522121),(992,8776878598490248),(999,32405551277),(1002,8390129538359856),(1004,17143413137492),(1005,7261737586039324),(1007,63298092),(1011,12117487982637),(1014,63283395),(1016,53303467),(1017,31853726349),(1019,16522776985649),(1020,31319214733),(1023,21243959945),(1036,48060587),(1038,88108),(1041,65399000),(1044,8670227180917398),(1045,17144231350473),(1046,17006119453858),(1047,8636764689630370),(1049,9291426235685385),(1050,2199420568770440624173),(1051,2001149307240846345),(1053,1381111266239533025348100),(1055,28370107059),(1056,31993984158),(1059,16452050296461),(1060,33479278225),(1062,2180467588098120782405),(1064,55388813),(1068,8315629300946988),(1073,4758337853920645636),(1077,16455824940209),(1079,61974204),(1080,16455825729186),(1082,15416961609869),(1083,16593262585521),(1084,59090640),(1085,32811099836),(1087,55397013),(1088,28360118404),(1090,64071356),(1092,8316454204688524),(1094,4440178865802946725),(1095,32944268965),(1096,31859231276),(1099,55413413),(1100,16449637535366),(1118,119527),(1130,32405536401),(1131,16241463478317),(1132,19662107328025),(1135,16386702279842),(1136,16240656586797),(1155,2217217242806245169680),(1181,16243075651629),(1182,62496963),(1184,55407795),(1186,3417152627159572),(1187,2300843185038520583330),(1189,62485662),(1190,28494080647),(1191,17138985554577),(1192,8601230921214485),(1204,63292111),(1216,8636626584839842),(1280,23801450149),(1281,32400831633),(1283,31319215759),(1284,64087730),(1285,16591650635409),(1287,127701),(1298,13835339641494),(1320,7754467668475538),(1321,25146769038),(1322,3824970893264441356),(1324,1811173830293925683245),(1328,4041782088851023400),(1330,17144227414744),(1335,32404240045),(1336,1921998196476869644842),(1337,2143576213353649967630),(1340,22279223282185),(1342,1145030521620654243791900),(1347,6697147647949865),(1349,32528492181),(1350,32126883466),(1351,16524806543015),(1352,32932193938),(1353,31858448015),(1354,32123213453),(1355,30914203279),(1357,31320526479),(1358,33481125529),(1360,45164173),(1361,24202299088921),(1363,32126883463),(1364,15147331818117),(1365,9893142582298644),(1367,65392839),(1369,11759150178277958),(1370,8742248554809544),(1371,33465387657),(1372,59091664),(1373,14181890072719),(1374,15421264446095),(1375,17132664727699),(1398,16454049120334),(1412,2143215221273492738599),(1427,16386972556970),(1435,14183085425233),(1437,32274501292),(1441,16520375747153),(1446,37558921),(1453,2165675699789123087),(1454,7896163329056904),(1477,8777846449324702),(1478,16515248443420),(1485,15965241819177),(1491,65392841),(1509,8316454741559356),(1510,6626779710703756),(1519,12942928595084),(1521,23801699981),(1523,8777841881485974),(1525,52238241289),(1526,3842321375579657),(1528,3876132708717081),(1533,14593801877524),(1538,31327619716),(1539,23128252557),(1540,7048439057683078),(1542,15691842407049),(1547,8315629296704020),(1549,39922315),(1565,3392488166030070281),(1572,16590033221794),(1573,8316453933619245),(1577,16591648799896),(1581,8326480950813),(1587,39922311),(1589,4402140014942677037),(1598,4493834345506768034),(1604,2143215223620707049517),(1620,28499323533),(1627,11423989273),(1642,32132142730),(1644,12943195455636),(1645,32810025081),(1651,32795871380),(1654,14179335478925),(1655,25279678612),(1663,8600134105508498),(1665,8316453934678061),(1666,2185560688702478),(1667,16588423123601),(1672,65134816),(1673,25278107813),(1674,8635316608267443),(1676,17075106320552),(1680,4185966819975155757),(1682,6626366317419021),(1683,15421664738400),(1684,30645766701),(1685,12116107205129),(1687,47796391),(1688,65383100),(1690,3392699276957342220),(1692,33350342356),(1696,2273299345634812585122),(1697,31720030253),(1707,8742248285561509),(1712,65392793),(1713,3392911073634973741),(1714,4494186326666609826),(1718,15146918425229),(1722,4404008780997158050),(1724,4185966812435077645),(1725,16791489292336),(1732,6677217972756),(1742,16793096759358),(1744,6677217972761),(1746,1317236651879312401),(1748,14523460508173),(1756,20440229001),(1757,26220252806),(1758,55650955),(1759,31991615110),(1761,14593535063701),(1766,28633549465),(1772,2180107296821870860808),(1792,55650951),(1794,1737170467761924885000),(1797,14317584984144),(1806,529875304121149771747844),(1807,10351220562611727),(1824,20036262538),(1825,45161095),(1826,59089097),(1827,3771635239927183396),(1828,31586339477),(1829,29583022731),(1830,25278106244),(1834,10915272582786585),(1835,21318890974742),(1836,8312863712877064),(1837,8530935482505890),(1838,38400704029),(1839,8742592823282888),(1840,25543124622),(1843,4493904851952564386),(1844,4331880542267612314),(1846,42965950493),(1847,31316855437),(1848,32125832838),(1849,32408672903),(1850,14536653850295825),(1851,213845),(1853,13833189533832),(1854,16178660089498),(1855,16455553885338),(1856,16455825723560),(1857,1792762621681473227908),(1858,16524812852395),(1859,12186336434820),(1860,4494080773546411170),(1862,4494045310533587097),(1863,15146515510411),(1864,59089056),(1868,16861283309733),(1870,2021525594702891529),(1871,6836922120737924),(1872,166669),(1875,33479309520),(1876,31319218341),(1877,55675557),(1878,28506688165),(1879,52529829),(1880,30646815373),(1881,32928516749),(1882,11757019470249489),(1884,2021310365301481487),(1885,16318114931866),(1886,199463),(1887,32928518309),(1888,19253279076872),(1889,14252096430734),(1890,16593130984618),(1891,8460704588861608),(1892,16586537778841),(1893,12186470390404),(1894,57767583),(1895,16524814698668),(1897,16933634019990),(1898,12814822948522028),(1900,11839786261130),(1901,20148507397638),(1903,15146515765892),(1904,4205497314038876296),(1906,8660794178548753),(1907,32529540754),(1908,64067260),(1909,15831162245287),(1911,25012299413),(1912,122073),(1913,4331844944100139150),(1914,17074301002407),(1915,64583327),(1916,17131724417160),(1917,1135521152921453744443542),(1918,15146523645579),(1919,32140284588),(1920,8742592823282856),(1921,8742248823216296),(1922,11842739051140),(1923,23124581002),(1924,31585291913),(1925,12674429190720552),(1926,97463),(1929,33484826837),(1935,213789),(1936,8248289593472138),(1937,8777776389260450),(1938,23801438349),(1942,11979535153146436),(1944,65389216),(1945,33484826777),(1947,7982882241049),(1949,33484300969),(1951,95927),(1952,25146769567),(1953,11839114910340),(1955,30654171789),(1956,37821063),(1957,11016496292491),(1960,4404009124594541730),(1962,127678),(1965,59085472),(1969,64078524),(1971,15490522110117),(1972,33349019732),(1974,2300951271014705209480),(1975,38401764895),(1979,23125371533),(1981,59078303),(1983,8777913827689634),(1984,215833),(1985,181017),(1986,215863),(1988,37820973),(1991,7984500744212),(1993,32405536913),(1994,1117615469021170512406),(1997,32931145365),(1998,30256763537),(2000,17005177570466),(2001,30256738961),(2002,11839114384521),(2005,16452047937679),(2008,13081841052814),(2009,14864923570824),(2011,93855),(2012,65383060),(2016,33193800328),(2018,65398935),(2019,19253286944281),(2020,26749511816),(2023,8494925140278424),(2027,65369759),(2028,127726),(2030,22070769757204),(2032,28096676493),(2033,8777496128996505),(2035,59063961),(2037,3735817411837107844),(2040,17144230531737),(2041,22967089928777),(2042,33193800340),(2043,17133872687239),(2046,16383207118025),(2049,32939020485),(2054,19662099986966),(2055,31862131332),(2057,8531072656442530),(2060,33472999081),(2067,17143555261602),(2068,31452124813),(2069,19253286941206),(2072,32123213450),(2073,61196988),(2074,6415673073930374),(2078,16111010151586),(2079,31452124805),(2083,62212749),(2084,8495739553780868),(2087,32928516757),(2088,8775843361131652),(2089,6626779440683053),(2092,13081841319566),(2093,32677943980),(2098,8178263236616840),(2100,19364385929),(2101,22989052553),(2103,32392946220),(2104,185097),(2107,14175577119366),(2108,3500750621911618697),(2109,25550220467),(2110,4367591989247564450),(2115,61164169),(2116,19364911748),(2117,26478714509),(2119,28493292685),(2120,31854776485),(2125,32126884011),(2126,23799861805),(2129,12238790613547),(2130,22591899693),(2132,3068228997557279244),(2133,17074703661224),(2136,16455819415183),(2138,33213237383),(2140,17074570515112),(2141,3392910653373043239),(2142,7297072978272909),(2143,2180469415755275064845),(2145,3753621256284446765),(2147,4185967232828887085),(2150,30659676804),(2152,31854514341),(2153,44911245),(2154,32274470565),(2155,4259644135578883748),(2158,32932195507),(2159,65383108),(2160,15420035998287),(2161,32530851479),(2162,16241730332780),(2163,32931145362),(2164,16524543877803),(2165,2021521471400058893),(2166,5282166917628467244),(2168,31856088719),(2170,33484820633),(2171,32122162831),(2172,3284824613856813702),(2174,32126883471),(2177,6489131755068493864),(2178,14175577117833),(2179,32122162822),(2181,65351829),(2182,31316856454),(2183,31316856457),(2184,30914203273),(2186,24471752335),(2187,32125833383),(2189,3896785296205881997),(2191,2217904083132399296654),(2192,31317904009),(2195,15691170269837),(2197,25009673869),(2198,32939018893),(2199,15416961612941),(2201,31049471626),(2202,16035439791781),(2203,27690344069),(2205,31865277069),(2206,23123270279),(2207,32123213455),(2210,33471426201),(2211,65398937),(2212,30112826008),(2213,15491464793760),(2218,17003294591124),(2227,7755020111804075),(2229,8317006100077116),(2231,16592046488738),(2232,65389264),(2234,25009673871),(2235,64841362),(2238,31735527589),(2241,55909003),(2247,32927468164),(2248,31854774916),(2249,16860072462989),(2250,32663754378),(2251,3392911280600848516),(2253,12942929381004),(2254,53310635),(2256,10877042236038),(2257,31854774933),(2258,16868546273963),(2262,16860071664265),(2263,6415673073933960),(2267,15417615613471),(2269,16522784325681),(2270,8742248823246024),(2271,30256766665),(2272,122039),(2273,3876132708717076),(2276,122067),(2277,1921998830070982023740),(2279,17074703681736),(2281,33066413214),(2282,31865278661),(2283,11773214268036),(2287,22586352156),(2291,11497396838026),(2292,24444157468),(2295,19526677969434),(2296,32927468181),(2297,20218437193225),(2298,16861685436581),(2299,6055643593241),(2301,23129574037),(2302,14940098106510),(2303,8326481460761),(2304,17074703677640),(2306,28497488530),(2307,61962395),(2308,16590033222818),(2309,31854777999),(2311,8495886267671714),(2313,8742386795653308),(2316,17075373451475),(2318,9575652810562572),(2323,4438204754808360086),(2325,33481150168),(2326,16314754759322),(2327,7984500744217),(2335,33483477657),(2337,25012299431),(2338,16449637535375),(2341,65397455),(2342,55388804),(2343,31316855428),(2345,8178604278108836),(2346,3898195765886259332),(2349,12803069782666),(2352,17143418954384),(2353,32935057993),(2356,11016496293518),(2357,8495544686970018),(2358,28097992845),(2359,16524545476653),(2361,33484298981),(2362,28360124552),(2363,31733151405),(2370,20080727443981),(2371,16655527532178),(2372,25413634697),(2373,33483510481),(2374,17144220045977),(2375,25140474513),(2378,6238580965450381),(2383,3392699266219923981),(2387,51726893)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25408,get4 s25408 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25408 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11806601f980661b90762d78a92376440340e9e0a0199806144986d0dfca928768ec5030c0c216497960df866240e84022fe85de6f89ae66fa9bee6f9876a0138a920de8eda3b78e5235687566f7807e78281ea70e80de16b808e176998d177cbfa03086461779b226c79b1a2d78a7a2b1876a2ff8ed675e8d6e8f985ae176997e1fa8bc1177c0c201385127199c6e084876a2a18bfe70e8ede16b8d5a43185de176c4b61c34403164862e40e9796164864617a9b1e176997e1009b1601f9c8e78244031d98401198c37e13786626b99bea6fb8faa74e466318c837e31780c212d93410dfc5920df8c625e5813e1989be26b99bea6fb8bee1a884de06693c201f87ca6f746a36fb9be22fb9d39198c5920df8c6218d464b08481fa666464771d85126c9437f0df862e17a9afd16bc5ae6af437f6bf837e13786366fa9bee2fa9d3918dd36a18ccc1e3019c750dfc37e18c9c8e06546330df862e40e8512065825e6a7462f7f09a5917ad03a1449c31177d98e14499a1176c23206545af6cf85126d9437f0df933516adbea76a9bed0dfc0c21288b2a2ce8b1a1b985aa6bf84de2f89c2616b825e65c837e69645af13784063788d4a2a58be2030979616b85da2d68b920df9be9176c13e0fea1ae93b895a27188aa0638826002801a01d9f9281a8a7252985ea0f599b116bd9a674e99a10dfc4063758e0a0df45ab8e09535159cc4615983462b89ded166cb7a158c53a814451b87e9e7e0e0442f098840f15a8195100c0522a090c68388bfd0d8cc561e58361018c7ca018434f0d3814721981450efe3e638c87f90dfc1fa16d437b2f9a2050dccab2157981905fc12a07d817d016c05a14787d61c99d42061434f0d38862483417f1d7817d0d8c26e22e417f1f38a8205f435329e87d6365434f486886e480434b2ab9e8d0d1c80e74243334d6935e20b93550c5d54e738431327f8d0d0c3c5b2455430b870968221696950c0c85a48542d745581ae4d742b377e84d90abe33a276428b2a299c9088ca8a6a7421b6499afe13d9b8905bda9e1c19a15039ccaa74640cf6c9994e13d9bad032cc8e0b04027002840a236400719f80ce00982d60d280e6032800632f903a34786da8068dbe78f830d001c0ce009800625b80ca8dba3ed009c67e032802650c95aa7db816e5634027039903a0338306032802604e943241e9a220a89dee0f086f69048b2641682c260b40e70398cbe0018d3234d9e7e34786ca1b6821a03980ce001896e0c180ca009a3ee4059012525945e3718352198899d086df6e03941bf8888279039c00634d80ca56380e605bc6de03382da001896e7ca40e70018d3634c80ce0c180ca03990aa429960a56486ca0a886d262497f5039c00634d80ca0099a2256a86d203383060098e261e48c7a2809e6e26740cf19f86ca03381be03980ca0018d3257c40e703982ee05b831237280ca1d095e506fc0ce032816e001822200180ca05b90164049e7e371945e62d948d033c1be0ab800603280e68db82b20c2810608680ce0a28d321ba96610a2c0ca001802632782de72e89ea3708d323c985968dd9f0a44987421b4864a7b48cb61098a0293b9cb645e84b1086c0ca05b831208686fe0a290a61d0a41258c428b1bf831203280060c086ea430421b171816e0c480e6032828a429874258c897e280a41262494de1a0868608695090a2c0ca0d29cba36f9e3e0a2903a0c3e3de572428b03282890c2c0ca47642b3032800647682b216b89ea1dc42b3032a36e05b831269782b21bf9c2283d86d670485c2530950e0fc83039049a4d0acc16e032958e03289ea0a285990abc0ca05b9431086c8ee9078d1a4169ada20241bf00180ca08681be1b28cbe34ca38234786da0ab834a03982ee07a816e03287426828fee0c48dca57942af06b95d9086c1be08680ca1b2816e51780ca05b8352001866252390164048dc6088cd3252541bf086822203286ca05b81ea0f786fe2b99a8e1b584de56380ca1b289ea06f8fed088c0ca05b81ea0f7821a5179446178a3a632c85fa69b421b1b29e7e07a816e03282220868fee0c3828b6938a02537422305b80ca50c89ea563421f60e81ee663416f19f816d05ccace10b8e322ef416f05c80e605ba51e0f186ce13786d669e416f05c80e6032816e0099a2105bc4de764816d086c59e476416f03284de1b586ce065992605b873905cc67e7db80e605c821a00182e60f19e9603286ca087960a42a90a60d486620ac8301087c21e0b983c67a5800634c800603295f2293907a0ac8632579421f03295a9086c172032958e0018d3203281be3fb922659886f21af83521c28e3a78f8b025a741bf0018c9e40e80ca1b28bae04e907a47695aa17886320d486de5798d3e4178c7a06f9cda165822216a8396317882a2be8b3a56f89663338f0a3c38f1a3879e3e3838e6e1918b0218b890e1cb876d06fc35238e9e3e2c095c905cc0e694780ca001802634c903a0869226766969e280817206f9ed1) (ReplayFast.packedGroup 6 0x1fad8de605820a6d747e3115861f187858d1c7c06e8c7461f34183f215e87e1115c71e14e859a18787ea098825a094874a1588a3e893845652e471f1fa82520968262187871e137855a1158d063438a0220287560019341202e25a094825a07aa1568199fb2763875a5fa9a2e6859a920248e011c7c71e1fa47fb00193e51fac5d6187c7ea14e859a1fe82620968c5a3fc813e783861d1fede4a1fac7ea8c98d051fac7ea1fe8c423118bc62f3880a3f69cce00c8016063480b11685db00185d9200c0064d947fb7ec87e11fac25a1708f311f8c00616b40b702d9df51f4caea88b87d2110412332a8cea26381211f4c01e79f95191e3d82661b85065ee418793081867b64363116876e0d8878e19647cf1f39c6e2fa9c711f3cbf63039c751eddc2a3069c311ecdb8a70c84fa6bf445768b97ea1159a151e1d1e234b91d91dcc876204476f6d1984a1159afd1d5c7567198c0e71847573068c2271b474b1d29c6a2fa9c651d2cc023069c75116c45a70b474361997ba07d97c91cfc73e716876a618473f1d7876261a473b29e8a866c8472f170871f09685e91c3d80661b84fa609445b1169b45191c64671946bf6bf9c2e11c9849116c45a6bf465b1969c661af9949130cf0610e843e1308d1a28ea1691c1c43a10f801e89946a31a89b651bcc6326d946cf668997e13e99891b2c8263e088a91afc7ce71746a3637852a6af458f1639111198dc666c6852a650465b8e587d21f2993d192db5e60581fe66046476e884fa6c646336af84fa6cd435304a81ee0d4458385d8b09087c21e64240030009bc5018c1fe66340030c485820008632341864632393de3208c8a4f98fde31e80620b493d24f088326b0a45e4924647000863204c8583341806215e85ad0cbc25612a430f0cb832625040630fc83fa5e540030008ad29038582191806219297961648b32196406319185820c380021138d0e27f865a5e5849a018465b3418c828198ad20fe8b7a53e8591018c3be0188c1e70c464734389fe16b45830c380022b48582191864a5e58a4e164464b2b49cde92783be0068591191e0662b48b4e36e85ad176d34634d933d160c30e3418c7a0008bba2cd85822f48d0e27f8a0207e85da4fa93ce4f68ea24ea45db34d93b216dc2164f545af4db8d364d9430f0c382b1164c3fa2de9ccd0c3c00230fa3be2cd8bc62f48fda34389fe16b830e5e583be126807a84485a90c3e0660fe9f4217685aa126a0d616442b30c39369055c15619682b1162c5b6162446f3ec90ca3e3996e407445311b84521189b1d11bdabe11b9b6118ddb5e1f29b5918ccc1e3099c6d18bc85671545eb0889039177d0323b945db0779dee87e45b7084820665045ab192986608097c9144c4a62baa4a5100c40265c44ef6af997e6c78a7e6ca40030009bc507ed3c634d93bd000c6320008c5e7ec8131012c04a037418733b8cd9011c14a8f34003011a10e011800207e81ea13b8dee64992766129c3670ca2d6709804a0618a8e35a8d4a2e544ef13b8b3e2ce863204cc1324fb44ef00081fa07a80461209d5e612992649d9c368b59b46012a3e6350818507ec04600084ee176875a16d863207e85aa14445db0119d5e000851216a984916dda6275545138b591d113bc6324da8512011800213b8c6116bd17634d916d07ed7ba61b987207e98621c98b5e1f58a8e39844ef2a983f213b803e16b875a1e185b6046984a08198a255da2dd16dd92670c805a70945af2a99d5e2d38ade61285aa6d1a2d6117919d16ac20664944ef22084ed162d7ba0839851144c6321449369046c11a5ee81f25f2451300080462ce84ef7579926612a2d608191650efc58a13b41fb6ec97b9046c1fa0819885000c0023178635000c0021768002011849a18c88521e585ad029c11a0488996029413334d83124f9406369e822a018400300086324da8c620979a79000c04601e86328eb813206584de4da8c5e0ef800111dc4761179b610efd84a1179b450ded7925e288d65c2400318c984a70d9c326d19b8a2d78ace8f980020ef9d7a3528b923818b9a2a385b620e9c266029c2904cc04601e8132063801e0de844e886440307e97e90dedc2e11d984904cd33618c80461208c5e4da4063612999270c81326e240476f180626bf86320119796164813e11b84520de9b626d9878e6d685123189b5e1f293c10dec04611b9c2e011844e88740c3030980611d9b1d030c46e11a9869018dafe011846a6124047030804660e806213785920199796782824e696406301180c260e84023189be26fa9bee2fa8b5e6b985925a6998e0479b3e0189be61e3848e6f787ca53440636fa9bee2fa8a922b180626f785aa3b69e160dea4c66fc45ab6fa9bee2fa8a923b885a9100c592030804660e80665e5813e10045db0939a79011c63201185ad018c75e01845af3189369011c0c25e5859204f804661c85130198403095818d011c0c2164804609782565fa404718c80c25e5859204f8402137818e)) (q (ReplayFast.packedGroup 6 0x16f804e40c81fe16f903a171805601394023468aee112801e89e84ca23880bb0f7816d02dcade88680ba02d421f0f79a9d07fc05601387d207fa38201584c201341ff015804e40c8705013c05607f804e163847a2ba8442002865907fc056013858e100841607f821e1f3837d105c402015804e16385c240ea26a31682720884403015804e163847a175804e187421f0138056163847a08784420028411087c58e28e841507fc3f62b7940e2699aae34387ee733404f0139c31038cd1a32f9a5d013c21e01580e23df853a07f804e02b83827dba34107fc25a07f85ba17a41ff1db85ce15684025fa404f14e80560388f7e08785d6174844e11e84de07f85663039b1e61a999e0138ec60238dde35688126a6456722e974e04c41ff0158aea1d5870e61281fe0f79f6e7a4844907fd97207f9a9514ec72e015853a11e85be1ec903914ec0e20158aea7a48441118d53a32a8449038c21e038846114ce3826df44631f38abd100d8766a640e30878c5a09880e20878c5a0989e92015843a1108cc2346421f015848a0878be2175826209687e1087c21e1009039101c25a69e44030df80561229e92886437f1708749087c05612284de721a219046c11a0874347137956d0c1c24e83441fb276a2ce054951906ec9920f840570158001018c0626f840d71009a59015db46035805606e875609c885106ec1fa01585c61d241736e8a17e650405706e817203581fa0d187561f38056159a1f9015c7ce1748532137859a11387ce04e9a221648ac20c19c6e65299a26c8873a0259db60154307303999e6519b1e0259db694241bb03581ba0c1834506ec1fa06e858e12480d60d1840665299a20df986d101c58e1248c0e612999e651837f07b88f50d1c1721d241bb035817206e874a0c1c7561f787cd06ec17203581fa06e99a20c1855a06543071139baa71b8aca70f8df63ac873a1d2875622e875a2c48cc668841bb05c80d670b8c0e1d2417370c81fa16f830606e8be2113837e89f8346124984a02481710dfc1ba07e837e1248406311984a22288f5101c1fa06e837e12485be61288f62368d060f883de82782e677883390dfc5be0d1c64640e430770c81fa06e85be40e99261419b8906ec1fa038c5be06540d707e849603880d616e903a1a8825a68b40d703881fa12780d606e837e174853a0d1830618287ea1c3437f07e80e203584966af849e6059b66113858e18c9b362d883461f7860a0dfa11618d434707e80e26d980d606e8abe2fa9b6906ec49e12585be315903a1a886f204f85626769a2e76c8bca7e483e1035c1fa12780e260599820239b6612581ba0d1840640e853a63780d607b870d101c6ce0d1c1fa038849616f903a06586a106ec49e605998202384966af804e6d9844e18c903a3de85be3778d5a0d181ba18243476059982023870e19281bb2049a2d038c0e270c411f7ec9a21038c1fa12784961138462047903a16e88823068bea101858e06e809203580e20c188de6a843072b48345038cc1a1f880aa1c040d71638bea07e844e03587f60f883de0c183860389b2665f98c22b49d0a04a81ee41987e606c8d4635440e30c181fa113804e3b18dde35680e11fdc8da68580df3b18dde356804e1fd80dd035cc1a113888a6c680d61f883060f841bb60197ba61998729428ad27428dd20d187e635197ca025812a5fa83de0e181b9101c8822fa81fa047903a16e8462127849614e840623b87de70d48ef3069c29101cc1a07e844e101809223c86e623b88fa6c5997e6b3805228d8d5220448fb024804e3b18dde3568811035c04e0358ec523bc44e68f997223b9a1523dc00645548f36e8999a6c688ef28d8dd23b1440760197ca609986628d86e6374840661848df02a8d21236d8a207b9971222c88a65081ee666488b08281fe621488307e84621d248130f88306038c0e21fdc75a22e474b0019369047c1fa0478496191dafe14a9925047c11e1378646166a4da1d2464707e84960478c1a118864609886cd047c4de936811d1b3c4de174417305c9c35047c4de5f181fa1138496127846204787f616686461b381fe681825a1c347f707e84622af470f0019171047c4de619870e16698722d7811e5f197c9118c49e125844e2f885c616f8c4240e819641a84620248171118d80614a97b905ccb5e05c41fb07e80030018001029ccd23358e82029445f58484621179869012c09201247b71fd83b1196e31e341460b6d98c1a6d744575fa98a20829a950d8c4161048a3e81f41fb0d883f207e84563418aba1ed8c8237b841e00685d619682727aa8ca634382d227088a6204860a214da9a3039a9d182c77e8718609204e2d619f480f0019249196c65a19f800634e93bd19fd3c219f969d1f8da963069a9d1edc1fa688413300181310d8c45607e87e20d8876f001971a4cf43631db836209b87b6202c0064f047e317581fb1f881fa14c9a2507ecd061f883fa20287e211580060fe8d0615e836207e480b15e85d9) (ReplayFast.packedGroup 6 0x8036173855e2ba844200a8b6a88b8cbe3df83f62ec9cb634788ca77580b603f86be176421b00d811e00087d25ef8ab27678aea110800a8cb41f72219d860ee8631047c11e101811e17185ba40e803611e800208696762dc8f121349e7e10a413307d97b9047c1320478b06100c0360fd845200043a76f19c36649a1d66e243330e783d908dc0521ca4133000811e00d8bd230d8c322ba8b6a2c183f62ea8bae6248e22026a2de40e85de2328132823a27614484b66838656041899904ce0a611f8279047c11e04c9a2107cc2c266c41ab1878d361fe413304e80020db8b6a00d8aea2f79eaa32983f60269e468099a62120941279991324a68f1d03fdefe791858903ac91e24d8ce5026de46337403700d85ea2f4809a03f800203aa0ee04d800a82440ff00d800217a8c3230e80fe04c80ea2f48c362f881f246594b652b884e6669c626c69b5e06a8a8634d858107cc0fe00d800214f85e903fc00202680ea100409b03a803617a8bd20008c3a03f83325ef809a000803617a8c3a0cc8c3204c8c3607c84a608d433300085ea03f806e192423703a919503fc00200d85ea30e8c321178c3613080ea1a8919503ac03617a800230e80ea08d80fe3f98552093848903fc5ea000803630e80fe5ef86f240e831a3f8857e05489da0fe8c363f68baa33ca2de1a69ea103fc23603a85ea0008ab201b80fd09fc22a122423700d85ea00082360578c3a30c845e03a8c363f68bd22e1902a52d94ae62494a908dc00200d85ea30e80ea30d8fda2f4827a09f82365ef8bae89f42370fc8ab28b783a689b80ff2eb841903ac03617a8bd20008c3630c8c3a03a855212c8226043824e03f847207a8be21378646079c0060cc40eb00d85ea2f4800230c8c3a19680fe12a97be03a823687e814a3b481e503fc0021a880fe8c886f30008bae17a46a317a800200d84b330c8c3a12c465b17a800200d8c3230e84a600d85ea0008c3a30d827a03f864b2eba321191dbe26669c6275c9b5d18dc56a173463327180b917cc3ba2f7928e79185f118bc30a1c345ab23281fa347418722e8bb232981867b685aa7dc87121d18c820059cb5187c0064fb45f3774a3f916fc9c616f45ef5a1968e5a7882e5aa440b08d9a79072cf2672d41c307081ce072929e2f68ab20fc9eaa3298b6a7679d5e102860a79182d21629fd617b85f21bf460b29982c643e8fb2439912a1c8862d17ac74a170c00634e936516fc81a33c891e41145ab32990550a3c28e17d459b7919ac9164dc626198766715430b0c28c2a3089be5162cc7672d430b6f88c26718420359b830907dd82613d980507cc20207c81f514fcc3a30c84a513bc4ea65042f30bca4d10eec7161c688b5080c202621406326980dd00dc06200083ba00da1a90eec00201883fa00d83ba052831a7ec85890eec53e0008062164844e2698b720fe8d1a0379f4240e83ba8198aaa24584ee863459300d853e7eca15604c85d913bc4ee33298d500dc00200d806107dd98e07d9be100dc3fa1148bae00d831914fc00201885922ac853d164e1e226985772dc83fa46f453f00080620fe8b7214fa1e22698576166859217384ae0999a79166c002018853e174859301880020fe8d7915dca9a46f450f2dc836513be18e15d8a762aa98d616484ee6cf96b666344ef14384ed080d90a0809941164d8de29f988507cc20e07c999915fd7425d7850e5b9457715d857d11dc55e754445f11784766cf458b3c980dd15fdbee2fd9be515dcc063099c7111dc45e11d4063018811d159c5767a1447711d981514ecbae72644c3162983a642820a6f8440315d81950cbc892114406300080620fc821f346813a41641ff157a121018c06207f97be100821e0478b360cb8c65087c11e1008892087448b2eb84736b19039087c21e000445b1e191dd100c11e10081ff07f811d067dde611689c606741a332081a1116cbb62db9de507fc002313845a07f8d79116cca67788ce9114d05a346440306c80010dbcaaa93941b306c97bd064db1e65184f66e940c369298a1018c0627ec85d9018c06203081327eca155030c0620db857e06488920008ba22ea9fb203091bd064c0022e88bae2ea819260391bd0dbc0020188132312927a7ec821f346905a07fd07a34d908506ccbae06541331149b3e85d9be5037cbb223940c340b8d3640d40bb7918d09018c11e000806240a8d79018c0023138459013c0c26b9983a11c9be5000c04e000405716a806260e404f015804e50081fe122848602e8402166951e1f985de13785ba14680de6c89c6e61b821e65299a20db808e0e1812a07b8dd235181b1037c1fe015804e10080ba17785ba137859a121848a113940204c8c0e1d5994661a999e6c7808e07b80dd04cc1fe015804e10080ba17785ba1668486122870e04c8ca687a83e2105c8da5fa413302e8131100c05607f848a1f380ba7ec813105bc88a1d040bb07f8056013940216f85c640e816e1668ee689fa13652980b905bc1fe))) (q (q (ReplayFast.packedGroup 6 0xfc83fa063858500fd2d200f8fc204940bb45580ea1b580ba068411f4d49caa48c40bb27f8bae340811e36e92d202e93164d486ea4d340bb32f935e4c5935202e9355047cdba4b49f6e86e935e7db9fce4d38c9e4d4935648c85e20b6976212e40eb30b80e323d84de1b589fe766837606980e24d6819605d811e0ac85d205d96da13786d620a9e7e27fa3d203a990e1a286822cc89da64081aa1698cf659da0b62929d766478a722ac861662e41ab18793d21ff9fb1047c9fe76684de06593324cb811e2618ca67ec8b8a53285d27679919069c0e2068cd324da40eb8f480e9067d2d200f8f2e8139175061d2d200f93d63f2a04d05bd2d200f8f9a8139331038d2d24d684de1ac86d627f9e7e766837620a88f64c5859e8f482d6038412781393c5035c72227b80d5048d24e4e693d64ec8d26049411f168859e45c41174929172564939602d93ad038c70a36180e103fccae54e82ee1e5877e73d90a25b840fb0a69f724f740eb06b9cea35d80e305da439031c96a03140d71d38e75031c9ee0aa87225559f8d02ec35677240b70b686de6d240b32bf937102bc0064c9409b0019319013c006458404728f956900dd7e6695989d00ac2da1b785e272b863e19d89022429d8203187f255981a641b401b5ed9cb26084003000803600a801a011823a12185ca2eb85d5011c002011801a00d83f635e404700d802a011804e00a8002006a1e200d809a02ba38232f8d1e85880aa02c903a174822e03040b316e856a115845902bc0360268436006802a000940e02b8cde118836e3209fb20fd8b6a10182c679f9f6e11b409b00d802a02b80b9013c036006800211e81fd006c03600a801a011e1ee038401b00d802a000801a11f80ae01380465ef80d63ff404754980b6011404f0fd804e08fa416146927a037401b00a8002026801a03a80b206c40eb00a809a000801a02c827e5ef40b32eba415006c03600a80ae02c801a8d080d77db80bb0e09b7d006c036006832200a80b208a800202684b68d78ade2a68b428e08cbe03e8b6a2f78d1e769a48a07c40b714688e102cc02a000809a5ef952600da41602b8bb279f851a6dd8575026c09a00d802a02b83f600080b202d84528e09b7502dc3822f49f6e07740b3000803602683f60cb80020268bae00a80360e08bd27dba26e726409b00d802a02b85320068036120800200aa1620c281a9018c73e164401b0069e7600d83f615e401b00d8062026801a000409b018840a00a40637aa802a026a35e0188036000864e7ec86fa2da87da02c83c9026c03600a80ae120846201883e269e4063000836e00a80360fd80628d784b610da03279f95265ef82320d29eaa7ec864e2da9dfe18280fd018c03600a80027ec8b6a2baa1620708bdd015c0064eb404f089847e5ef402b00d802a01384863df80e1013c03600a804e8888aea038404f00d83f6000805608680020158bae00a803611f804e17781b1015da2200d802a028804e00080568889e128868a56026405700a8036000804e006dfb2028848e1188cde11f83f62da8aea1449e4680c801a045402b000802a2eb804e065802a00d83f60008d7a046804e23d402b0138002018840e000806200a804e00d83f602d8b6a2ba8bde1168322035805622e880603a9fc102dc00200a804e00d83f626980b6116406300a804e00d83f600080ba174845a0c8816e105806222c88ba1d483f62ba80eb07288ca32c81ba25040bb00a804e046845900ac04e000802a2eb819602e800200a8bae00d83f66988ba201380ea3138c3a3149a2605b91d626986be5578122467919a2088c1246840eb02e800200a803603a84422ba819d03acbae002801e14e831a5ef40bb000802a2eb804e065800200d802a0fd8d7a00a8b3600080360fd80ba0ee8c662ba81bd02ec02a2cd80022eb80360fd9a622f8804e30d811e2bc811a113878a1b28fe20e9402b00d800202e83f67aa80e26978b6a2ba8bde19384420db87da00a82d102ec04e00080ea02e856a17440bb06180ba013805618b418703a80ba013800207d9ed903ac0360fd800202e81860ee9fb22da8aea2f785f218c80e9061c0ba01380360fd80020618402174418701380360fd80020469fb22da8aea2f7818606885de5ef8ab23d582d102ec04e00d83f60008ade2cf9fb22da8bde22e85be0ee80b9101c3f62baa02643544032ec8ba67b6a4c21c498f9086c9a611441230db9d11026c3f60db809a7bf8121067c9a6100411f31989a62ea8ba226b86324a3891e263a3aa1b240b701580de067404f013811e0008c3a00d80b609883ba0fd8451047c00204780b618d804d07dda6289d404f00080360fd804e2c18452013800204780b600d8aea7398441013c11e00d80e2000811e02d8fe600d8b6a2ba8bde888844200a81f601385da2da8aea0fd809907dcb6a07d40eb03a881907dcaea0fda17207d9d0106fcba202640b702d811e038803502dc11e00d80022ba80b630e8c3606f40b7047821a) (ReplayFast.packedGroup 6 0x4d846f31af86df34d86db001936d1b5c6be34d80064fb86d334e86bd1b2c2d67aa86821098749035cbba03546c37ec8bd62f6840e41146bf00588011a8e3ea16f8cdd1a6cb7a119468b0019391137c3c23bd44d713784d5027c09e40e427f137827d067c4de0674027009903919dc4de7d243631378361118c46240e437f0df9039143c4de14346631379dfd196c4de6e646571379db1037c0de40e431b1378319191c4de76f463f137995118dc4de59d46331378ee918bc4de7b346231379d650d9c4de0d9418b1378189185c4de550460b137a255180c4de8fd45f3137a41517bc4de76445df1379d9d174c4de76545cf1378b0d172c4de60645bf1379d5116ec4de75f45b31379d610f0c4de0f045a7137a2e9168c4de3f8459b137895d055c15640e4597137a321164c4de8d1458f1379e05162c4de89a4587137a241160c4de89f4577137a06115bc4de827456b1379eed159c4de54a44bf12f9039157c4de74c44031009039156cba640e45571379c91153c55e40e453f155903914ec56e40e4537153903914cc55a40e451b14d9039131c4c640e441b1378419134c4de17244cb13785cd130c4de132419b137819912ec4de13444b32ec903912ac4de1b5413b04e9039123c0064f7448b5d5848a13984e25d0448b5d784f25cf44874e485e24df4483120851613997ad120d7b213f981d11fc382548837511cc006454446f2de83f504ec13a83e41f304e81f10bfc13a0bf446704ea079031c13a031446304e8589117c13a16640df04e80dd116c13a358445704e8d55114c13a8b742d304e82d105bc13a05b443f04e8e2110ec13a83c443704e989110ac13a74f442704e9fc5105c13a935441304ea025103c13a791440b04e9f41101c13a741440304e9cb50fdc13a29c404304e80410d2c68646b433f24689320cf42830a086610a3dc6214b99590a0c34a149852e631414f13997f9027cbae053892633f809e0a399ce0a080ba67f409f053893e0c88d1e34686d277b8d7e1a1903a027839277f8fce12b85cd0f5e1720efcf3e176414f3c7814e5458cb60ef82c10f2c0064c743bf0c786210eedcc2529a1cd0e9c3de0e0d9c26a2862a68443776708eba684436f083a1d50bbc87a0db861a0bb436f36c98890dade2679982c10d5c55a11ea24d0d3dade14898fd0d2db2e148995d0cbc61a6a2430b1d981150c0d9f6706861a71442f75d189d90bbe1466f042db2a29ab10b5c0063e942c7314858d0aec3fa0fca3365e6427f848841201e83bd089c5226b5421b1b69e1a2b942030b6a05507fc0064ef41f700193b507cdf6e79f92966248bc636641df0019399075c616684419f3f889d9030da4a85480c1051c1460d3920a0c09225051c146067968e217969d072cb2291541c77e08d19070ca4217f41bf10f843a294802217f41bb001934506ccef2548833a008981106bc79240e41ab26581a715e9045049e38623a81c500ec2e60f19e96049a28a00e40d720b80d5068c20217b419f07a8771065c23215940eb16580e9061c0167b1416f07582b9055c0163e741270bb8a1500ec9aa00e412323386c1047d28218041171198de503fc7d639640eb1098f49038e22a10e82f67d840c733d8baa2e89ae902ec93e1de8d1d02bd3764dc82164de403f001937d00cc0064ca402b73e86c1005c00600580328b8888e20a9fb22ee89fe7ce9f46507802a48e9236490923e1c89fe625389ee02e402b00589fe7d19f3a00c90927ec8bba8b8888e50780ae7aa86da00a80c600f93ca4e393a634991b100fd96e00f40c74e2996e571402b00589fe7d19f3a00c90927ec8bba8b8888e00a941e02b9eaa1b68ca626194ca1b49d9e3408c7a3c8936102bd31e48b809a4c897e202b40bb0358e8a2e19cee7968d0100fc0c64e1403300a936a34c936d00ac01627f9f3a7d192d250588a27e798a68b889223468d1e2ee86da00c86d62eb8d0231e803e00a81224d8a3fe48d8ea248f403f4c7933202693223a880ad00cd2d200589fe7d194167e78922347891a3468bc60558bce2938c2e1b4868a1a08df266a800e00c81426a08d0225791c100ad5c63c89239005c8f61ac80ba0388c2e00a903a005837627f836a4db89863299eaa7ec9e6253283d61bf82b27d5877a26a953a0e68c820b488ae94680fe1e5877e17596be07b96f9005cdba061819e05b803e00593b206b939a3739d6900adfce7db802a45d915e067915a44d941e1b782da47582b20aa89567ee870900adfce40e80ea04981967db9fce27f802a2618ca67aa9fb25079e628b88f4253286da2ee83a220a82b21c28e3638e8e3e3908e1e3a19cee7c08efe047880621f894204588ca3da82d231e8fba29b8fd1047c11e2448902242956648fa0564f2402b4fb939a493886a16c86de1c280b638d8e3e4ec8e1e38a8e867c0a37e00a93d5065d3c24e293c648e85b21b7941e0b6870a5718e3e0aa89563a941277db934d03ad36e005c9fe2eb8d027eca2e215e8c4600c8016)) (q (ReplayFast.packedGroup 6 0x4e88c20169d5a23288ce24b893243f8bf254885fe437828a11ea3e904ed78243f813a94484921c790f504ec13a04f853e437413f93a88c20169d5a16f97765b896c25c1977e1f587660aa92dd04ec3f2274807a14c813a42881f25e080fe1aa940204f85d202f413b428813a5d5853201e88c20169d5a08f859a2fc423f14c80fe140976d07ce13a14c413b14c807a0fc940204f8efa1698a3e17280bd03fc01694481f203de4ea43a40ef953853d016d12e09585b2016806e03b85961c140ef0fc8256016806e24a891a843879e04e854203b9756015911e00590fe1d689d227388ca233892e24c80fe1b2841e28e862603d8042056823e55e86ae17f952e0a2423f015853903bc9d227388ce03b823e05680411b2c11204386270f8853904ec05a84388ca230892e246911a189405b016891a24a87aa16c82561d3405b04e80561b285b2095875a00d805904ec91a24a87aa2a983f223288c2270813a189d0fe18946cb1b287421b1976d1d0c6ca246892a1ea8aa60fc88ca23089c21d0813b3258b1e04e474343f86ca189d76e5e186265c146cb246892a1ea90fe16c82561d380561d540ff01588ca2339dce1b287421d18b6203f4757005875a24c9cf60f881ea016d6e25e0975a5dd8006016474f1c183f224b90e234647475b396f618696dd1d0d7125e9861a5da46cb5e7970e186976516cc92a24685b21ea85be14f854e43745b32708372124a5121c78d1114ed6d25cc972a1f586c9095e08e01e892a24682561eaa4aa2a98b3e16c853a23088ca32590f5095e08e24a89c2246a10e1e782567c4853a343473f8d68d111b2c8c25ca973a1b297010acc0060ac44ef13b857d0bbc2ee21e873e13a9bd91cfc2ee64e473b52c84ea1459b9d1c0c06e165450b52c84e663b44f363d870265144ef5b6850a5b5434f6e884ee6f840cf033834e13f84f2634472f5d584fe5b4414f188850a05397fd1cadc321419925073c1ce29687c51c8da466a584f2686471368798ae1489a9902fc93224a88ce02f422765784fe6ef4193064822613f87111c6caaa17747175e396f214897491c4c4f2632470b2aa81850c4c0160c442c70b197bd0afc2be1c2851613f9b6d1c2d90613998e51c0c4e6645422708998f5070e14a6948012070454b0c6800e152443b33c850d0bcde960bc8439009ca0e009436f302836d0bfc3c60bf446f0fe846d135c4d6150419701e81950ffc3fe31b83f505bc2d605b45ab32c85a9188dc0a5ff40bf02f8041130c62233d88721c184c21c047075b89b525e0470333e819d130ccf6166800e1c086961304703188887111bcad211b46eb32983691b8da9662a852268646538f8871e0ce462b099824e42c461f8739f3655f455b11885130b5857912cdcfe7ec4463005800600f932a34e932d100c32a0f843d725e82c10e2c40a346429357191d6219883a5a940573ef8055075c0160f7837505fc00600f931104bd8025f4862a61740df67a988a67c817e658409f6a281d669b40571568c2e33d801612c91220b580de1028402027836a41199ce246898e17d829200ba45a0e286921b4805619f409f33d9122100809e0b5801612c855a10280de30b812e0f58512438917a2d084622f79052921879a12843d769783d5100c2d600584b2156840a34780de33d912204b9f6e1878402176a1723cf864e2ba8461100c55a1028d1e0378652100917a2ba84a5194ca522328c76058864e19484a61288b421e69051187c0165c5861d015c0161fe885601542035519f0608046df34e93c11b2c8d65714693705a1ba1af42931a4829217d46bf6c199ee18a9c49187c36a0e0460b00f9321158c86221281f5133c12e1738d1907cc0d22a2856228f85b207c44272a78c6e0b58ad20e1c11e0fd41f30348a8a0dd868e18241ab00583d9042db92713850664c40fb0a684cd00fc10a1af8d3a00f86de2d9874900fc03e0428cbe34686be34e8d3600182d603e924e187996e2f381f24f840fb1af8d3a00f86e200181aa203996e03e928906ac03e19c84aa00182d63ef857a34f870665b9361042c38600f86721bf86be04280067aa86c900fc03e79f81a90a2e44e19a403f06a828a04286ea005803e0b58d3a5649eaa1a084251bac10a001801600f86cb34d938106ac6ca0a286ea34e80060b581aa4e546eb1b2800634d93991b2c00600593910a2c0160a2868a34e828a00193960a283860b592962ee8bd21b2845a56795a208595991b2cd36077828b042828a1b28d360019e7e50793811b2c10a0059e7e00f428b0a2838600180160f692464f682c20b7c2aa670428b04280060b58d3634e9e7e56493827eca4961168bba02b410b0a2800600586ca04293ea1ba8c2e4e4410b1b2828a0b7863a0e1800634d8c2e4e69ede3709f0a042a3a51b2deaa0a2863a0e18d290a2c6f212a828a1af8d3a1b2428b1af84aa1bc83861c1870234e88d20aa9eaa1a086860b580160f682c21d280c60a2470700192311c0c6f25078006) (ReplayFast.packedGroup 6 0xba9f6e24f89365468d220e783ae209802672f9e0251298ce6dca069009cc2e01590b2546817631880262d38f06227879600d8f5e11c40270058b3a22a802605b421b05889d22a781760b5917a086830210283f63468d1e3218c420e783aa0b0842272f4303058851a01589d60059d8a688421b45e851a2758a9e30b80560b580166e1a4b632198360fd80ba7629cbe780944a28383dd058ccfa05d8c2e2a782d60c1833208681625dc8d1e3489cfe102416345e8cfa4208c420589cbe780849e0c0433345e851a33e8a9e01582d6005833272f9e02283849e0c08162346840a59388b1058ca9e0b581622f587fe4c089d9058dcd205888c232543030c0838633b87a10e1c93a24d892a1d488be34643332a782d645e851a01580168378c421a78c5634680522d3892224f89361028cee1e8964e1f0840288283b10c1c05642c8cfa2a7830629aa432276430730ba3390bacd1a11ba33a16a41e78bb8d1d05dc17667382d60058c2e001803e68881e64cc93ea4f19f6e17e8a422968c721058d1a4f58c3e20c86bd079c01634d8801074c0060748d364f6417730b81761468a9e01582d6079a1ba33e917a0c18c421a7a0de1148d1a01490822d3838a248893e32c840a1f082960ba833a3259552010430705d8a9e2d19cbe283849e075838a0b99cf5079ccbe2a7817633e8d1a7db917a3108b461098a0e07541772a780560b5817631b8cfa36285fa45e83868e041770059a220158cfa3628a9e0b5845207990b20c18c622f1930205d430701581e642c8a9e0b5845233e8d8a30f8d1a32c840a3258b7e4a58a6a0e78375079ccfa0b581e669c8bc60e58d1a1b9a2a9079ca9e0b584520158cfa362917a00583f610284160e981e60cc8375079cd1a30f9c1601588ca05980ba07984220c19cf50e9c0562328166790438b00583e20dd437b24b80ed0d5dae229199d50cdc0160e9416772581650c3dcf60cd87820c3416705990b10d4d9ce60d84d90c0c99225d82c10a8d0a20f9429f00583e20e04257005800600f933208fcd3600c42370c0814a1479af5052c14a62241f300583da0e041d300193e1072c0160f79a7d070c63e034419f35f85fa673419733e9eaa30b81778ce81f9052d93a1869921012cdfe052852a012414b631995e13e98f104dc14a04d83e5059c152747410b001933d03bc69606740db26581c9024df1210b825a28b408f69ca4de343408b24f892219d86560ce406f1ce8509017c06e02240537628389012dad214198c5006c68212a400b470810a21c800a012801a944805263985026494053141852e6e2404b002804a21c91c20148766017809214187266cc8e5e11e8d5e1809a526748a3a54b998607b808e0d482a20364093636847a694a14a28e8e49017c00a5f6804b21c91c2012850614b9b8e03b9b89012c872470992a63980ee1408729002c8724709b9664d83ee13f9c3294480ee0069c461d98a820029c528fa856e113847a67d9b5602483ea37a8166394829e08d400b13f9c3203b9c462a08c7a0128602694a14a67d830228e800a01781c2393863a75e84321109b55012c766113847a6d58aca0128b1231f82365f58e4d012c7663b68ede3948d5a53c817601241833959f120969d21056c49e33a40ff03f831104ee10e33a40ff0b589863298cea3399fb245e8b6a11740bf13b857e14585225cf40ab27080be02a80fe944873d03fc0aa01e80fe096813a00591020f8413b02a80fe096853201e976e04e8502743975504ec0be5e040ff04e80aa14c80be03f85c61519a8504ec0aa01689ce24a89c2246813a28980fe85e81a25cb413b02a826203fc0aa14c807a02f9d0e6a140ab27080aa00580be34340ab24c891a24a892e01688c275680be02a89ce57180f603f88ba06088a6209805a2309d5a03d89c222983f2232a2fa10440ff23095c603d892e3118d1903dc1d25ba96f21f296ed02fc0aa273892a15380be03f8c3a43b8c52205800203d813a171a1a25d584fe5b8413b23095c6475829205d96ed03dc0fe313892e24a8c3a2ac83f2232835603d40ff02a88c20fc892e246a3924388cea7b440f72bd843d02ac0aa03f80bf2ac892e13340ab03f80be02a854e2ac805a273892a098819631485ce88f40ab02a80be03f8ab20d5854e274892e24c910a157866a43c80f67c4a52a1bf8ae65c940f703f837204e80f502fc0fe15380be270891a28886c600040bf02f80fe1538c5204fc2721b340bf27080aa03f854e2468a2a0008f021cb40ab5c780fe1538ab217380fe15380aa003807a0c6813a03f854e2ac88c20169d5a232892e246975602f8c9616f8ce902fc37a13f96ea07c96cd02ac0fe0dc854e2ac83f2274892a24b841a125847a2bd88c61a980aa02f825a7c4413b04e80fd02fc9d227380bd04ec54e15b857244240ff23088ce90280fd02fc15a02f40ff437813e04e88c20169d5a23288ce24b893214f80fe943907e17f975619b850611e96ea5b385ba07cc8d65bd413f)))) (q (q (q (ReplayFast.packedGroup 6 0x28e812229081120388c2e047a1fa0b58322546801e00384be6de844a883816232f813a199403704480e230b811e87e8b7a0b580fa8ce951a007800e0548a6a6de8036883816204e9ce100dc036038854205180760388c2e047951a8ce815229a9b7a2de80fa0449f6e04e817d051c0e204485421468f3d00dc0e230b811e546808a00a8542015851a33e8036059413b02280e2150851a12d84a6041864e07541230478b7a03880560b5823e34f411f022802a0388542009808a00a80e2015851a0058145044c0e2022802a1508025022c0e230b811e7db854204881127ec8cfa32281962468089048c0e230ba33a0479f6e150805614d851a005802601d8cfa048813a051cc5e688413b87e81fa0c5975a5e0977e5d496fe30596e1048cd22347951a24b8165047c0e204898360b08c2e92d8a020388c2e0474123048801603883da30b854207c847e33e8f7200b811d048c01603883da1508375047c2ae546a391038c4aa03884aa33e86860de8d1d03ec2d611940e3038868e06380fa0478541038c0fa15080e2047c55605b84b9038c0fa1508016047815e15283620f081aa0f780e205d411f03e868e869814903ec0fa1a399ce1a18d2230b8d1e24881e26de857503ec6860b5869a34840e31a185c63488d1e7fa857624d8cba09c87be742407730b80e203e811e777807503ec0fa047c12267340fb0158d3e0b040e304d811e03880fa0e041371bf8ae626e9dde6ce411f0b9811e0f1838e071411f044851a047812317d85fa00ba329047c02612d8dfa001a3bd038c0160f6851a044802612d80160388ece17640e33c18686038411300a9eaa1a19fb22de84da00b85f60d440f73149571039c0063ed40db05c822614b850263c40b302c9591032e20e34640a700a80c900ec6d600e8cde3298ce2263809e029836a06740a702086d5027ca422948b49020c02a005a292020803a00aa2160dd40837db803a32b802a020836a07c408331b9eaa1a0a1c605f8c823228cfa4a084aa14f86425cd8cd62b583fe047908101ac02a0b08c8e34f403b1a8853d00ac08200e802a8a3806a02782e62658c8e04480a632b953a048828a30b86ce03980da03d9cf5048cc6e29892820c381b100ec06a8a3803a0f1861d044c02a8a38cf6323806a02782e626580160298cae54e88fe06c828a1bb8c2e0ee80da1a384d204d96ba19d8fcd036dc0288640a733da1ba8738c2e1a384d206283e501ac06a8a382d6020857a3ca406b01a85128a3406b00a85d600a8016265806a5aea28e8f88cf60209fae7d98c8a33e82d67ec9eaa1b08e6645e808a0e782a2734408b32982ea3994083156a28d01ae28e00a871e156806a175814501ac2e68a3802a265806a92680a6399404b1b781fd010c9ca340402b265802a010839a7998cde7e28ca20b3833a127849a67385fa1a385fe00b8c2e0228fcd010c02a91f804a020810603d855a01581020449fee03689960b58cfa1038c8a3208c2e0488296010835e1f084c62e081461158139051c2b2184412326585fa7739a2a32b87ba04840f712a834633d834a7aa408300a808103bc34a347404b00a804a020c2fe77c404b2658ca6056402b8a3802a26582d60058c8e33e8cf67009b7a07080f60a182ca020806a0a981467f880ee01286c222940ef03d8c8e265828670082ca020806a0519fe20a982d600586c2068404b274802a07289a2283a4b603b8049072c9960729f660e79ea9051c0da32b8cd211284ad03dc02a33e8c8e0708cf603682d61038c7a0a6801633b82a66b08b3612780f622981a25de84b103dc7ba276833e03d827222e40f724a881a03d824207f95c60519f1d0bfc2e6156402b329a51a2658ce219ea1be6de802a72089a2156402b2658ce233d80da0b5840e33ea51a19ea1be00a810204ea49a0b283e60a1834100ae51a2658ce219ea1be70080da0b5840e33ea1ea2cb82fe0c7830230b855a0c1808243f82ca0d680290c1c9963388cf633ea1ea0ba83e50c0ccf613084aa0f987ae81a42ff2659f6615642fb159881d08fcc8632483f508dc4f26bc991108cc23208d851613f9a3508de53e696423369a989905dc4c208d817621c4033005803e00c421b15683d60cd41d302083e5073c5624ed93c2213a0de45941437a0868252885fe82c8142073418f69b832e67041771a384d505bd8361969b79058dce21be82fa101409f26582e61944037230a431009c6da015802634089de34f8c2e05d829a00586b200d9f6e00181d234d8c7e254848638540770ca809d00dc01600f823d009c02600580366888cfa05d90a27258c2e92d89da01d818e50199aa4a5403705d80264288cfa725917a01d80d22a780360588b4e06382d62278f660e582c1058d0a233e9c960b5807610a9f6e0349c8205883960bf825e08c87b5058dc0287c82c100dc17600990a233e9c9601d9f6e45e80d272f9e020638f6604398ce81a402733e8a9e30b8176015816227489d60a1821a42c816692d917a) (ReplayFast.packedGroup 6 0x73936e03f9fae00a8689073ca1200181e607481ce07786f617a8d224f18bba2f485b5073c01207341e70019355078c9822268775076c0ca0268762042401303f82d600481d71b18019004cfbe15e8011074ca1200a404f09c804d00ec86221b8039073cd3a1d241cb2298246209406324c8365003c00e01841c700382c5070c00e08c41bf003878d033c00e03341bb003823506dc00e188414f003814d02fc00e02f40db00380d906cc00e0d3406f003806d023c00e0234193003819106ac00e1c441a700386e1067c00e0af41330038131065c00e690418f003828d062c00e0a0417f003827d05ec00e0ae41770038a05046c00e0464173003822105bc00e32d41670038a1d058c00e3d4415f0039a49056c00e909414b00399dd051c00e8614143003a06504ec00e5ef41370039abd04bc00e65141270038d09048c00e64f411f0039995044c00e6e7410b0039bdd040c00e6a440fb0038d0d03cc00e61c40ef0039b1503ac00e60140e70039c0d038c00e5b140df0039c61035c00e6f940d30039c2d032c00e6f840c70039941030c00e5ee40bb003986502bc00e66040a70039a2d028c00e5fa409f0039909026c00e60e4097003999d022c00e65f40830039ba101dc00e6e2406b0039825019c00e6f1405b0039925015c3da01340530038721013c00e030403300c865d012d2d236e831201380060038b864598f2e45a843608780d647540431689ff900fc09606d40030038312000403b001939d00dc00e228800100cc00e27f81867c9871a343402f00384dd00ac00e1ad8001009c00e15b80265ef80be10e402733c856e18c800e1548489008c00e6a6401f0038716149852e5b5401b0038001005c00e6254013341800f00180121bc9eaa507800e01a9f6e329802a0078026005801a0e8804a1b493de20395921fe802225289e2080805a5f380e1006c02a00585c200993de0b7880d004c026118400f00780561648cf61658012823802e00382ee8bb801a347402700782d600c80562ac802611440330b586f29259fb22ee800600f803600c860a116809a08583c900dc0061bc9fb22eea49600a802e0b580167db845a507857a0698d0225189de00d93ce4ea81fe4f692460aa812500dc0ae00d93ca4e893b66d0923d00dc036571923a4e7883e08040373ed82164e9820248d402f007853e12a801e14f802e16f817a00d8cf6337825500dc01e14f800e005811e00a825500bc01e14f82d61b38d7a007853e16f800e0ad8009009c2d600680c5008c01620387fa123867e00182aa6c493ad007c02200b801e020807601580268378c2e34f82c202e804200d8cbe00e8d1d00dc08204d402701d808200886ea009801e015800e00590b24288d3e0b09c0200d82e2176808a3cf402301d8c2e02099ce008803a3478cbe83d403b01d802e837801e0208039008c076020802207c802a00999ce00b801e015800e00590b20488d1e8e9864e0ef402302099ce00b801e01d80160148a422969f6e03e9a5e17d802200480663379046828898e04b809e837940694583561af80a204280060399339028c46a03a9ab9019c02e007808201d80260298f3e8378039014df6e17e402f020802e1ba86f100bc076020829e00a801e0cd80a600999ce7db806601581be3cf80d200382d60058c2e34f8d0217e85f62718a42296802200b801201484168668c4607686be0a4800603792a218181ce4ef4067007808201d805600380a267383367db8c2e17d860e01940a301d801e02080560038d3e6de9c82019c5d642c401f020807600780267e2802a015800e0b59eaa329836a673829e07c8d7e2839f6e42ca486128862a5a682f1007c08201d8cde00784b61a786d5007c0823378076015800e005801e18a80c9007c0823378016688808201d805600382d61a78c5e42c84a631a806642380a20588cde66d800600740cb0f883de0c9832a04080f26739a2201d805600382d61a78c5e42c84a631a91324238405020c0821bc40a700585d9022c0ca2488cbe111408302280767ec8ca600a8c2e33e80a603ba1ba10980827db8a0e08640ef01d802a015a1ca0e2837628382720208692306837d022c02a01d805600382d600590b27aa8c2e3208c8a15e80a60b4808a87286120e28c1e1fe867e0dd81aa09786fa1a48006038c8324d7408b86e9f6e118407712a80760038fce0388cfa02290a218c408b02280e201d8cf67c4812203b40e318580e20444123248893e88d9fe9038c39235f81e6673408b01d808a038411301d80e300391ad022c08a15a8cfe33d808a67381f20a78616050822a179408b0038fce01dc00e01d91c212a811201d801603883e202240e305e80e1047c3da6a1411312a80e217b817a1b340e3005a25e01d808b0039a8501dc2d635e8cf61b58cde1989fb1010c3c6010803a0ed4037003a11e07482c9007c03e4cc400f022802a0388542146811200384a63cf81ba0388542003851a04484a60058f3e34d8109003c036)) (q (ReplayFast.packedGroup 6 0x2aca54e0dc85be82385de007800e00181e602188a622b8272197404f007800601d801202481461b3827200c404323d808201981e607b94e500ec18e71f401f01d808e007802900dc31a05485a201d8042143401f168831a0548df22dca1e213286ce0fe826e09984920438106289805601882f1003c0761b3803a013803609b80020148b7a0d980aa003801d014c6ce00d824a00e85a201d882624a808900dc6ce00e804e132800601d8052090823a8788036000818a7578496019852e6ac4053168881a2078bd624a8365013c5a208b82620be403b00e807601380aa01e8645013c03a1b382620968006014403b1b384ca001803a125804d00ec6ce00e888e004403b1b3874a1328006051849200e8752832801100ec03a0798afe1b6a2e20044087000803a01984fe538403b037995a13f9bb9001c01202181e600188f6211885e21d80e64b481f5001c08e00f808607980761d280061c28039001c03e9378b6e173882a1d28006216884207d881e20582428a5408f01d80f9022c50e03e4087004882a7224083134849212587a5001c82a00f85ce1d280067fe803b079803a21681fd01dc9fe004406b09682d9019d9565f0995a1e980f1016c0ea00440474269c79010d6ee14882f500fe0de075a0de7c9826600ac6c600040236fd87666ff400f8d28125000c00200a8182006400301080460088066000805a01a807602281ee04a8082021800e0518a9a023813617780ce00f844e027408f008804201d80ee011808202181461d881e6000800e00a80a677a408701d8022020805a011806a02281ee23d808600a407701d80830008066020407701684f601d408709c815d01ac00200aa1e2016806600886ce090815d019c002010806600a4023010802a0008022019cc52313800d008c002010802a01a8022028800d008c00200880460108122030812e1d9809a07940230008066011802a008808e12584d2030802a01080460198002008808e02584961348086029c98e1dd8019021c08600640971258ab2046408f010802a00386ce07a824a04780960c280ad008c046019804200a81ee23d808e02e800e09c802202981ee0458195008c02a23d8042008800d02ec04607b88f600080ba030c02a2ac8496026811902ec00200a80a3125809f006a2e2163408f0008ab28748029008c27200840871258b526ab889a2609dc1019c02a11e94021348066021827205c408700a8042162800d019c02a11e8042132858a314800d011c066021813206f804200a804611d800d019c08604c81be010802a1348496019408700080e2040850d020c02a006a34a06140670038c521b3404709c80a1010c0029538aae010a4de0238082019874a02780861cc9f7207980461b68afe064409f0278102031a01d013c04e051409f0108069023caae00a804287440832ab87360108102031806b1b38029010c02a010809e8ea406789d88c201f8102191404303d801900ac02a000804201fa2768c18199010c042006400715881fe20d80064f34043010800218d806a019802a097803101ac00e01080021dd8982261a379010c00200a804201e8649010c02a0068066228800202781e615481da0348162010876213880ed019df1200a404304487620204037160804100ac00200d813a0199d5e01981e600d802a06e80ba05a876601a4067019809a023402b019808e00a809b226801900ac06600d808e00a8246070402b00d8066312813a2ac802a011a4dd00ac02a0508066312803604e8ab202385de9378b6e03f81ca0f6813a1649f9101ac0c213a8069019c09a198803606c80d604281e6076814e11380661d8816b04884ea044414f00d817e04e411b18d8b49042c08e031810327f8019035c0369538139026c03604ea54e003403700d8b72006870a9374037026808e00d80cb09e858231940c77ce8019027cdba006409b2a68b7202385f209e8c4a937408f00088f6046808e17c8139023cab223d80c6026801a95389fe061862e03f808d026c09a0278c4a06e801a22581e675780ba1d9820604840c723d85f2046409b1678099008c0a2008876604040bb026810a035409f02e80c6032820a02740c7084820603140bb02680ba08380c1004c5ea001801216b414309d816a23d410b1d98109003c7a600381e5015c74a079825208e826e0998a0e12781aa01581a62bf85a206886da206891e1b040f31d981e502fc13a02f850d03ac0fe34c86d9039c70e217880902cd0ee02c40d306d814e03a84e201a40b7120876601b40b33ef89fe143406712080c2026806a0db80f100bc1c6051402b00a802e17a404b050a39d00bc02e19c9f6e001802a03f81ce27fa40205d86b603480e617880b100ac02e0799f6e00a91aa01281567f380061ae859e0198fae02d8f61019c31235e806500ac02a00bc1e600181ce07786f607c81d22978d2200b81ae2ee8bd22798c7a4f393da3a881fd074c1d207741f334d81cd077c0064d441d37bd85e9073c006) (ReplayFast.packedGroup 4 0x49816e31b802680180220008166145801d008c586052400b023801a0048dba00283d200383ce6298c4a01d9d4e68c8159007d92e64a87625ed401b00380760049f3a03f8049005c00a0938029003c08e0028016097800e01f807201d8645003c00a005824e000825e02380061e981e600384e60068552538875e1da9829006c002001800e13987a607985526ee9bb61d89831003c7a6079800e0068022610401b1d7876a60f400f1e9800e07940170238006005807602f401700481e200181e6004801e000801a22880ca757801606e401b007808e001a1aa00681b9007c0120238006002807609a8a22246850e067401b00081e6757a1aa02d4017021875e01b400f6ff98461d89bf9002c0320044007003803e7c4800e00583f2001801a0028d7a036400b006800e00f84d200584963148009006c00e01d801a31480f9006c00e005803e001801a95384d2125803a12480020208066079852e011401b001800e00f84d200584926148496878a54e0104017003803e0018076005801e03e8c5202c8036006401f003803e7c440177c4802d003c6ce003801e001801601a80d9005c00e007826209c8015003c04e16585be003805e04f800e7ad8011003c04e))) (ReplayFast.packedGroup 1 0x1680121d28156023802a1c0800601d80be7c4800601d808e0038a9a005817a0068ba2312800a2ce8b1a07983f6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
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
  have Z369:=zu 7 0 [5,23,39] (by decide)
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
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z944:=zu 18 0 [19,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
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
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  intro h16 h23 h26 h28 h32 h64 h78 h87 h90 h92 h96 h102 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25408 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [14,38] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z883,(zp true [14,21,35] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z2026,(R (R (zp false [3,17,27] [] 0 0 (by decide)) u28 28) u92 92),Z2026,Z2026⟩,⟨(R u64 Z2848 64),(zp false [23,51,53] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z181,(zp true [38,41] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1104,(zp true [21,26,35] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk43.2.1.1.1.1,(zp false [5,23,24] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z363,(R (zp true [7,35,37] [] 0 0 (by decide)) u102 102),Z363,Z363⟩,⟨(R Z1305 u90 90),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,(zb 20 5 (by decide))⟩,⟨⟨Z559,(zp true [11,41,47] [] 0 0 (by decide)),Z559,Z559⟩,⟨(R u64 (R u32 Z1629 32) 64),(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),(R u64 (R u32 Z1629 32) 64),(R u64 (R u32 Z1629 32) 64)⟩,⟨Z2647,(R (R (zp false [17,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2647,Z2647⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [21,26] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z985 u87 87),(zp true [14,26,41] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2055,(zp false [3,23,39] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2873,(R (R (zp false [27,30,57] [] 0 0 (by decide)) u28 28) u92 92),Z2873,Z2873⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [7,11,28] [] 0 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1126,(zp true [21,35,55] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,29,39] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(m.conC 2 (by decide))⟩,⟨⟨Z387,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z387,Z387⟩,⟨(R Z1382 u28 28),(zp true [28,35,55] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 31 3 (by decide))⟩,⟨⟨(R Z617 u92 92),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1781,(zp false [17,29] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨Z2675,(zp false [18,23,51] [] 0 0 (by decide)),Z2675,Z2675⟩,(zp true [7,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [22,55] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1019,(zp true [14,38,41] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z2081,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u92 92),Z2081,Z2081⟩,(R u126 (zu 57 1 [56,59,61] (by decide)) 126)⟩,⟨⟨Z270,(zp true [7,14,28] [] 0 0 (by decide)),Z270,Z270⟩,⟨Z1143,(R (R (R (zp true [22,26,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Z1143,Z1143⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(zb 7 3 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1493,(zp true [35,38,47] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk49.1.2.1.2.2.1,(R (R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 37 4 (by decide))⟩,⟨⟨(R Z697 u16 16),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1873,(R (R (zp false [27,53] [40] 1 0 (by decide)) u28 28) u92 92),Z1873,Z1873⟩,⟨(R Z2731 u125 125),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2731 u125 125),(R Z2731 u125 125)⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [28,47] [16] 1 0 (by decide)),Z141,Z141⟩,⟨Z1077,(zp true [19,26,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,17,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨Z330,(zp true [7,21,55] [] 0 0 (by decide)),Z330,Z330⟩,⟨Z1243,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),Z1243,Z1243⟩,⟨bk109.1.2.2.2.2.1,(R (R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [11,26,41] [] 0 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1525 26),(R (R (zp false [3,27] [40] 1 0 (by decide)) u28 28) u92 92),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨Z2575,(zp false [17,18,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 47 2 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨bk109.1.2.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R Z2810 u23 23),(R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [14,47] [16] 1 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z930 u90 90),(zp true [14,21,55] [] 0 0 (by decide)),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2038,(R (R (zp false [3,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z2038,Z2038⟩,⟨Z2852,(R (R (zp false [24,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z187,(zp true [38,59] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1108,(zp true [21,26,59] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk43.2.1.1.2.1.2,(zp false [5,23,33] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(R u126 (R (zl 61 1 [60,57,53,45,29] (by decide)) u125 125) 126)⟩,⟨⟨Z372,(R (zp true [7,37,38] [] 0 0 (by decide)) u102 102),Z372,Z372⟩,⟨(R u26 Z1315 26),(zp true [26,35,41] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2435,(R (R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2435,Z2435⟩,(zb 25 2 (by decide))⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [9,53] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2652,(R (R (zp false [17,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2652,Z2652⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [21,35] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z990,(zp true [14,28,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z2059,(R (R (zp false [3,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2059,Z2059⟩,⟨Z2882,(R (R (zp false [27,53,57] [] 0 0 (by decide)) u28 28) u92 92),Z2882,Z2882⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1131,(R (zp true [21,37,55] [] 0 0 (by decide)) u102 102),Z1131,Z1131⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,57] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z391,(zp true [11,14,28] [] 0 0 (by decide)),Z391,Z391⟩,⟨Z1398,(zp true [28,38,55] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [18,27] [40] 1 0 (by decide)) u28 28) u92 92),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2679,(R (R (zp false [18,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2679,Z2679⟩,(zp true [7,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [26,35] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1027,(zp true [14,41,59] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z2085,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2085,Z2085⟩,(R u126 (zu 57 1 [61,49,41] (by decide)) 126)⟩,⟨⟨(R Z296 u102 102),(zp true [7,14,59] [] 0 0 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1147,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u23 23) u87 87),Z1147,Z1147⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zb 11 1 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1498,(zp true [35,55,59] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 38 5 (by decide))⟩,⟨⟨(R Z748 u16 16),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1880,(zp false [29,57] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2756 u62 62),(R (R (zp false [20,27,51] [] 0 0 (by decide)) u28 28) u92 92),(R Z2756 u62 62),(R Z2756 u62 62)⟩,(zp true [11,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [28,59] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1091 u87 87),(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2155,(zp false [5,17,54] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 59 1 [58,57,51] (by decide))⟩,⟨⟨(R Z347 u87 87),(R (R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [9,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 0 (by decide))⟩,⟨⟨Z512,(zp true [11,28,38] [] 0 0 (by decide)),Z512,Z512⟩,⟨(R u126 Z1554 126),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 47 5 (by decide))⟩,⟨⟨Z821,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z821,Z821⟩,⟨Z1959,(R (R (zp false [3,9,27] [] 0 0 (by decide)) u28 28) u92 92),Z1959,Z1959⟩,⟨(R u127 Z2821 127),(R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u92 92),(R u127 Z2821 127),(R u127 Z2821 127)⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,59] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z934 u90 90),(R (R (zp true [14,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R Z2047 u111 111),(R (R (zp false [3,20,27] [] 0 0 (by decide)) u28 28) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z2857 64),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z192,(zp true [41,59] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1112,(zp true [21,28,41] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨bk107.2.1.1.1.1,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(R (R u127 (R (R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z379 u16 16),(zp true [7,38,55] [] 0 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u26 Z1325 26),(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,(zb 26 2 (by decide))⟩,⟨⟨Z593,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z593,Z593⟩,⟨Z1742,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1742,Z1742⟩,⟨Z2663,(zp false [17,29,53] [] 0 0 (by decide)),Z2663,Z2663⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z996,(zp true [14,28,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z2063,(zp false [3,29,33] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨(R Z2890 u128 128),(zp false [29,39,51] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z249,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z249,Z249⟩,⟨Z1135,(zp true [21,38,59] [] 0 0 (by decide)),Z1135,Z1135⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [6,9,27] [] 0 0 (by decide)) u28 28) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zb 5 0 (by decide))⟩,⟨⟨Z395,(zp true [11,14,41] [] 0 0 (by decide)),Z395,Z395⟩,⟨(R Z1408 u92 92),(zp true [28,47,55] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 35 0 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (R (R (zp true [13,22,41] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1850,(R (R (zp false [24,27] [40] 0 0 (by decide)) u28 28) u92 92),Z1850,Z1850⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,29,51] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [26,41] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1036 u92 92),(R (R (zp true [19,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2095,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Z2095,Z2095⟩,bk107.2.2.2.2.1.1⟩,⟨⟨Z300,(zp true [7,19,38] [] 0 0 (by decide)),Z300,Z300⟩,⟨(R u32 Z1216 32),(R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨bk45.1.2.2.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u26 Z471 26),(zp true [11,21,59] [] 0 0 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1515 u125 125),(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 41 3 (by decide))⟩,⟨⟨Z756,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z756,Z756⟩,⟨Z1885,(zp false [39,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u126 Z2762 126),(zp false [20,29,39] [] 0 0 (by decide)),(R u126 Z2762 126),(R u126 Z2762 126)⟩,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z165,(zp true [35,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨Z1096,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87),Z1096,Z1096⟩,⟨Z2178,(zp false [5,20,23] [] 0 0 (by decide)),Z2178,Z2178⟩,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z351 u87 87),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1255 26),(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 17 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,35,41] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u32 Z1575 32),(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u92 92),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 51 5 (by decide))⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1967,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z1967,Z1967⟩,⟨Z2840,(zp false [23,29,39] [] 0 0 (by decide)),Z2840,Z2840⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [19,47] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z960,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z960,Z960⟩,⟨Z2051,(zp false [3,20,51] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2867,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u92 92),Z2867,Z2867⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [55,59] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1122,(R (zp true [21,35,37] [] 0 0 (by decide)) u102 102),Z1122,Z1122⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [5,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u64 (R u32 (zu 63 0 [59,55,31] (by decide)) 32) 64)⟩,⟨⟨Z383,(R (R (R (zp true [11,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z383,Z383⟩,⟨(R (R u26 Z1330 26) u28 28),(zp true [26,41,47] [] 0 0 (by decide)),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,(m.conC 5 (by decide))⟩,⟨⟨(R Z612 u92 92),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1772,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1772,Z1772⟩,⟨Z2671,(R (R (zp false [18,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z2671,Z2671⟩,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [22,41] [16] 1 0 (by decide)) u23 23) u87 87),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1005,(zp true [14,35,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z2067,(zp false [3,29,54] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨bk113.2.2.2.2.1.2,(zp false [29,51,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z262,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1139,(zp true [21,47,55] [] 0 0 (by decide)),Z1139,Z1139⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zb 6 4 (by decide))⟩,⟨⟨Z399,(zp true [11,19,35] [] 0 0 (by decide)),Z399,Z399⟩,⟨Z1466,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1466,Z1466⟩,⟨(R u113 Z2521 113),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 35 5 (by decide))⟩,⟨⟨(R Z692 u16 16),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1859,(R (R (zp false [27,30] [40] 1 0 (by decide)) u28 28) u92 92),Z1859,Z1859⟩,⟨bk113.2.2.1.1.1,(zp false [20,23,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [26,59] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1040 u92 92),(R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z2099 u102 102),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,(R u127 bk107.2.2.2.1.1 127)⟩,⟨⟨Z322,(zp true [7,21,35] [] 0 0 (by decide)),Z322,Z322⟩,⟨(R u32 Z1221 32),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zb 13 4 (by decide))⟩,⟨⟨Z489,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z489,Z489⟩,⟨Z1519,(zp true [38,55,59] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 42 5 (by decide))⟩,⟨⟨(R Z772 u111 111),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1889,(zp false [3,5,23] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R u126 Z2778 126),(zp false [20,33,39] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z175,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z175,Z175⟩,⟨Z1100,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1100,Z1100⟩,⟨Z2203,(zp false [5,20,39] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u126 (zu 61 1 [57,53,45] (by decide)) 126)⟩,⟨⟨Z356,(zp true [7,28,35] [] 0 0 (by decide)),Z356,Z356⟩,⟨Z1299,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u23 23) u87 87),Z1299,Z1299⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [9,27,51] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 18 4 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u127 Z1611 127),(zp false [5,53] [40] 1 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 53 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,19,28] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z2018,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2018,Z2018⟩,⟨Z2844,(zp false [23,29,57] [] 0 0 (by decide)),Z2844,Z2844⟩,(zp true [14,28] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [14,38] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z906,Z906⟩,⟨Z2028,(zp false [3,17,29] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u64 Z2849 64),(zp false [23,51,54] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z184,(zp true [38,47] [32] 0 1 (by decide)),Z184,Z184⟩,⟨Z1105,(zp true [21,26,38] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (R u126 (R (zl 61 1 [60,63,57,53,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z365,(zp true [7,35,38] [] 0 0 (by decide)),Z365,Z365⟩,⟨(R u26 Z1312 26),(zp true [26,28,38] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 23 0 (by decide))⟩,⟨⟨Z565,(zp true [11,41,59] [] 0 0 (by decide)),Z565,Z565⟩,⟨(R u64 (R u32 Z1634 32) 64),(R (R (zp false [9,27] [40] 1 0 (by decide)) u28 28) u92 92),(R u64 (R u32 Z1634 32) 64),(R u64 (R u32 Z1634 32) 64)⟩,⟨Z2648,(R (R (zp false [17,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2648,Z2648⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z35,(zp true [21,26] [32] 0 1 (by decide)),Z35,Z35⟩,⟨Z986,(zp true [14,26,47] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z2056,(zp false [3,23,51] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2876,(R (R (zp false [27,33,53] [] 0 0 (by decide)) u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,11,37] [] 0 0 (by decide)) u102 102),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1127,(zp true [21,35,59] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z2242,(zp false [5,29,51] [] 0 0 (by decide)),Z2242,Z2242⟩,(zb 0 5 (by decide))⟩,⟨⟨Z388,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z388,Z388⟩,⟨(R Z1383 u28 28),(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 31 4 (by decide))⟩,⟨⟨Z618,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨(R Z1782 u102 102),(zp false [17,39] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2676,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2676,Z2676⟩,(zp true [7,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1021,(zp true [14,38,55] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z2082,(zp false [5,6,29] [] 0 0 (by decide)),Z2082,Z2082⟩,(R u126 (zu 57 1 [56,61,41] (by decide)) 126)⟩,⟨⟨Z273,(zp true [7,14,35] [] 0 0 (by decide)),Z273,Z273⟩,⟨Z1144,(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),Z1144,Z1144⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [6,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(zb 7 4 (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [11,21,26] [] 0 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1494,(zp true [35,38,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk49.1.2.1.2.1,(R (R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z724,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1875,(R (R (zp false [27,57] [40] 1 0 (by decide)) u28 28) u92 92),Z1875,Z1875⟩,⟨Z2734,(R (R (zp false [20,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2734,Z2734⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [28,47] [32] 0 1 (by decide)),Z158,Z158⟩,⟨Z1078,(zp true [19,26,59] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,17,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 59 (by decide))⟩,⟨⟨Z331,(zp true [7,21,59] [] 0 0 (by decide)),Z331,Z331⟩,⟨Z1246,(R (R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Z1246,Z1246⟩,⟨bk109.1.2.2.2.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 14 3 (by decide))⟩,⟨⟨(R Z509 u90 90),(zp true [11,26,59] [] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u32 (R u26 Z1530 26) 32),(zp false [3,29] [40] 1 0 (by decide)),(R u32 (R u26 Z1530 26) 32),(R u32 (R u26 Z1530 26) 32)⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 47 3 (by decide))⟩,⟨⟨Z808,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z808,Z808⟩,⟨(R Z1939 u102 102),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u127 Z2815 127),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u127 Z2815 127),(R u127 Z2815 127)⟩,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z931 u90 90),(zp true [14,21,59] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z2043 u111 111),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2853,(R (R (zp false [24,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2853,Z2853⟩⟩,⟨⟨Z189,(zp true [41,47] [16] 1 0 (by decide)),Z189,Z189⟩,⟨Z1109,(zp true [21,28,35] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R u43 Z2225 43),(zp false [5,23,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u127 (zu 62 1 [58,54,30] (by decide)) 127)⟩,⟨⟨(R Z375 u16 16),(R (zp true [7,37,47] [] 0 0 (by decide)) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u26 Z1316 26),(zp true [26,35,47] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u64 Z2452 64),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩,(zb 25 4 (by decide))⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R (zp true [13,14,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2659,(zp false [17,29,33] [] 0 0 (by decide)),Z2659,Z2659⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [21,37] [32] 0 1 (by decide)) u102 102),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z992,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z992,Z992⟩,⟨Z2060,(R (R (zp false [3,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2060,Z2060⟩,⟨Z2885,(zp false [29,33,39] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1132,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1132,Z1132⟩,⟨bk43.2.1.2.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zb 3 2 (by decide))⟩,⟨⟨Z392,(zp true [11,14,35] [] 0 0 (by decide)),Z392,Z392⟩,⟨Z1403,(zp true [28,38,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [13,22,35] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1833,(R (R (zp false [20,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1833,Z1833⟩,⟨Z2680,(R (R (zp false [18,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2680,Z2680⟩,(zp true [7,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1028,(zp true [14,47,55] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z2092,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2092,Z2092⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1201,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87),Z1201,Z1201⟩,⟨bk107.2.2.1.1.1,(zp false [6,29,33] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zb 11 2 (by decide))⟩,⟨⟨Z455,(zp true [11,21,41] [] 0 0 (by decide)),Z455,Z455⟩,⟨Z1500,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),Z1500,Z1500⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 41 0 (by decide))⟩,⟨⟨(R Z749 u16 16),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,(zp false [33,39] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2757,(R (R (zp false [20,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2757,Z2757⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z162,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z162,Z162⟩,⟨Z1093,(zp true [19,38,41] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z2175,(zp false [5,17,57] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 59 1 [57,51,43] (by decide))⟩,⟨⟨Z348,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z348,Z348⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R (zp true [22,38,41] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 17 1 (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(zp true [11,28,55] [] 0 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R (R Z1566 u78 78) u90 90) u96 96),(zp false [5,17] [40] 1 0 (by decide)),(R (R (R Z1566 u78 78) u90 90) u96 96),(R (R (R Z1566 u78 78) u90 90) u96 96)⟩,⟨bk113.2.1.2.2.1,(zp false [17,20,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 51 0 (by decide))⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1962,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Z1962,Z1962⟩,⟨(R u127 Z2827 127),(R (R (zp false [23,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z936,(R (R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Z936,Z936⟩,⟨(R Z2048 u111 111),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u64 Z2858 64),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z193,(zp true [47,55] [16] 1 0 (by decide)),Z193,Z193⟩,⟨Z1113,(zp true [21,28,47] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R u127 (R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111) 127) u128 128)⟩,⟨⟨Z380,(zp true [7,47,55] [] 0 0 (by decide)),Z380,Z380⟩,⟨(R u26 Z1326 26),(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R Z2483 u111 111),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,(zb 26 4 (by decide))⟩,⟨⟨Z596,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z596,Z596⟩,⟨Z1754,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Z1754,Z1754⟩,⟨Z2665,(zp false [17,29,54] [] 0 0 (by decide)),Z2665,Z2665⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z999,(zp true [14,28,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z2064,(zp false [3,29,39] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R Z2891 u128 128),(zp false [29,39,53] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z251,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z251,Z251⟩,⟨Z1136,(zp true [21,41,47] [] 0 0 (by decide)),Z1136,Z1136⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zb 5 2 (by decide))⟩,⟨⟨Z396,(zp true [11,14,47] [] 0 0 (by decide)),Z396,Z396⟩,⟨(R Z1409 u92 92),(zp true [28,47,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 35 1 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1853,(zp false [24,33] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [26,47] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1037 u92 92),(zp true [19,21,59] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z2096 u102 102),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u127 bk107.2.2.2.2.1.2 127)⟩,⟨⟨Z304,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z304,Z304⟩,⟨Z1217,(R (R (zp true [22,28,41] [] 0 0 (by decide)) u23 23) u87 87),Z1217,Z1217⟩,⟨bk45.2.1.1.1.1,(zp false [6,29,54] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 13 1 (by decide))⟩,⟨⟨Z472,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z472,Z472⟩,⟨(R Z1516 u125 125),(zp true [38,41,47] [] 0 0 (by decide)),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 41 4 (by decide))⟩,⟨⟨Z758,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨Z1886,(zp false [53,57] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u126 Z2769 126),(zp false [20,29,51] [] 0 0 (by decide)),(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (R (R (zp true [13,22] [16] 1 0 (by decide)) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z172,(zp true [35,55] [32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1097,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z1097,Z1097⟩,⟨Z2180,(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u92 92),Z2180,Z2180⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R Z352 u87 87),(zp true [7,26,28] [] 0 0 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1292,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),Z1292,Z1292⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [9,27,30] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 18 0 (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,35,47] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u32 Z1578 32),(zp false [5,29] [40] 1 0 (by decide)),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨bk113.2.1.1.2.1,(zp false [17,23,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 53 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1996,(R (R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z1996,Z1996⟩,⟨Z2841,(zp false [23,29,51] [] 0 0 (by decide)),Z2841,Z2841⟩,(zp true [14,19] [32] 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [19,59] [16] 1 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z971,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u23 23) u87 87),Z971,Z971⟩,⟨Z2052,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z2052,Z2052⟩,⟨Z2869,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1123,(zp true [21,35,38] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨bk107.1.2.1.2.2.2,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (R u32 (zu 63 0 [59,47,31] (by decide)) 32) 64)⟩,⟨⟨Z384,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z384,Z384⟩,⟨(R (R u26 Z1333 26) u28 28),(zp true [26,41,59] [] 0 0 (by decide)),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨(R Z614 u92 92),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1778 u102 102),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2672,(zp false [18,20,29] [] 0 0 (by decide)),Z2672,Z2672⟩,(zp true [7,14] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (R (zp true [22,41] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1008,(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),Z1008,Z1008⟩,⟨Z2068,(zp false [3,39,53] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R Z2942 u125 125),(zp false [29,53,54] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z263,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),Z263,Z263⟩,⟨Z1140,(zp true [21,47,59] [] 0 0 (by decide)),Z1140,Z1140⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zb 7 0 (by decide))⟩,⟨⟨Z400,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z400,Z400⟩,⟨Z1487,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),Z1487,Z1487⟩,⟨Z2522,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,(zb 37 0 (by decide))⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1862,(R (R (zp false [27,33] [40] 1 0 (by decide)) u28 28) u92 92),Z1862,Z1862⟩,⟨bk113.2.2.1.2.2.2,(zp false [20,23,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zp true [11,28] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [28,38] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z1041 u92 92),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2100,(zp false [5,17,20] [] 0 0 (by decide)),Z2100,Z2100⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z323 u23 23),(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1224 u23 23),(R (R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 13 5 (by decide))⟩,⟨⟨Z500,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u23 23) u87 87),Z500,Z500⟩,⟨(R u32 (R u26 Z1520 26) 32),(zp true [41,47,59] [] 0 0 (by decide)),(R u32 (R u26 Z1520 26) 32),(R u32 (R u26 Z1520 26) 32)⟩,⟨bk113.2.1.1.1.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R Z773 u111 111),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u92 92),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2783 u102 102),(zp false [20,33,51] [] 0 0 (by decide)),(R Z2783 u102 102),(R Z2783 u102 102)⟩,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z176,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),Z176,Z176⟩,⟨Z1101,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z1101,Z1101⟩,⟨Z2204,(zp false [5,20,51] [] 0 0 (by decide)),Z2204,Z2204⟩,(R u126 (zu 61 1 [57,53,29] (by decide)) 126)⟩,⟨⟨Z357,(zp true [7,28,38] [] 0 0 (by decide)),Z357,Z357⟩,⟨(R Z1301 u90 90),(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [9,27,53] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 18 5 (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u127 Z1614 127),(zp false [5,57] [40] 1 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2626,(zp false [17,23,57] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 54 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,19,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z2020,(zp false [3,17,18] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R u64 Z2845 64),(zp false [23,33,39] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩,(zp true [14,35] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [14,41] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z921,(zp true [14,21,38] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z2029,(zp false [3,17,51] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2850,(zp false [23,53,54] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z185,(zp true [38,55] [32] 0 1 (by decide)),Z185,Z185⟩,⟨Z1106,(zp true [21,26,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,23,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z366,(zp true [7,35,47] [] 0 0 (by decide)),Z366,Z366⟩,⟨(R u26 Z1313 26),(zp true [26,28,47] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 23 1 (by decide))⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [11,47,59] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u32 (R (R Z1646 u16 16) u28 28) 32),(zp false [9,29] [40] 1 0 (by decide)),(R u32 (R (R Z1646 u16 16) u28 28) 32),(R u32 (R (R Z1646 u16 16) u28 28) 32)⟩,⟨Z2650,(R (R (zp false [17,27,51] [] 0 0 (by decide)) u28 28) u92 92),Z2650,Z2650⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [21,28] [16] 1 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z988 u87 87),(zp true [14,26,55] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2057,(R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2057,Z2057⟩,⟨Z2878,(R (R (zp false [27,39,57] [] 0 0 (by decide)) u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,11,55] [] 0 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1128,(R (zp true [21,37,38] [] 0 0 (by decide)) u102 102),Z1128,Z1128⟩,⟨bk43.2.1.2.1.2.2,(zp false [5,29,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z389,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z389,Z389⟩,⟨(R Z1385 u28 28),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1784,(zp false [17,53] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨Z2677,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2677,Z2677⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1022,(zp true [14,38,59] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z2083,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u92 92),Z2083,Z2083⟩,(R u126 (zu 57 1 [59,61,49] (by decide)) 126)⟩,⟨⟨(R Z294 u78 78),(R (zp true [7,14,37] [] 0 0 (by decide)) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1145,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),Z1145,Z1145⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zb 7 5 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,21,28] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1495,(zp true [35,41,47] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk49.1.2.2.2.1,(R (R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 38 1 (by decide))⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1876,(zp false [29,33] [40] 1 0 (by decide)),Z1876,Z1876⟩,⟨Z2750,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2750,Z2750⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [28,55] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R Z1089 u87 87),(zp true [19,28,47] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,17,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u64 (zu 59 0 [57,63,51] (by decide)) 64)⟩,⟨⟨Z333,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z333,Z333⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨bk109.1.2.2.1.2,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 14 4 (by decide))⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u32 (R u26 Z1531 26) 32),(zp false [3,54] [40] 1 0 (by decide)),(R u32 (R u26 Z1531 26) 32),(R u32 (R u26 Z1531 26) 32)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [17,20,27] [] 0 0 (by decide)) u28 28) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 47 4 (by decide))⟩,⟨⟨Z810,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨Z1955,(zp false [3,6,29] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2816,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u92 92),Z2816,Z2816⟩,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [14,55] [16] 1 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z932,(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z932,Z932⟩,⟨(R Z2044 u111 111),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u64 Z2854 64),(R (R (zp false [24,27,53] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z190,(zp true [41,47] [32] 0 1 (by decide)),Z190,Z190⟩,⟨Z1110,(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),Z1110,Z1110⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z377 u16 16),(R (zp true [7,37,55] [] 0 0 (by decide)) u102 102),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1317 26),(zp true [26,35,59] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2457 u16 16),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 25 5 (by decide))⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2661,(zp false [17,29,39] [] 0 0 (by decide)),Z2661,Z2661⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [21,41] [16] 1 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z993,(zp true [14,28,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z2061,(R (R (zp false [3,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2061,Z2061⟩,⟨(R Z2887 u128 128),(zp false [29,33,51] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z244,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z244,Z244⟩,⟨Z1133,(zp true [21,38,47] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨bk43.2.1.2.2.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z393,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z393,Z393⟩,⟨Z1404,(zp true [28,41,55] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 33 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u23 23) u78 78) u87 87) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1837,(R (R (zp false [23,27] [40] 1 0 (by decide)) u28 28) u92 92),Z1837,Z1837⟩,⟨Z2681,(zp false [18,29,33] [] 0 0 (by decide)),Z2681,Z2681⟩,(zp true [7,59] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [26,38] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1031,(zp true [14,47,59] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z2093,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2093,Z2093⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [7,19,35] [] 0 0 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u32 Z1212 32),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2294,(zp false [6,29,39] [] 0 0 (by decide)),Z2294,Z2294⟩,(zb 11 3 (by decide))⟩,⟨⟨Z459,(zp true [11,21,47] [] 0 0 (by decide)),Z459,Z459⟩,⟨Z1503,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨bk113.1.2.2.1.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 41 1 (by decide))⟩,⟨⟨Z752,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1883,(zp false [33,53] [40] 1 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2758 u62 62),(R (R (zp false [20,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R Z2758 u62 62),(R Z2758 u62 62)⟩,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z163,(zp true [35,38] [32] 0 1 (by decide)),Z163,Z163⟩,⟨(R Z1094 u87 87),(zp true [19,38,59] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2176,(R (R (zp false [5,18,27] [] 0 0 (by decide)) u28 28) u92 92),Z2176,Z2176⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R Z349 u87 87),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1253 u96 96),(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),(R Z1253 u96 96),(R Z1253 u96 96)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(zp false [9,23,57] [] 0 0 (by decide)),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,(zb 17 2 (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,28,59] [] 0 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1572,(zp false [5,23] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.2.1.2.1.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 51 1 (by decide))⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1964,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Z1964,Z1964⟩,⟨(R u127 Z2830 127),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u127 Z2830 127),(R u127 Z2830 127)⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u87 87),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z944,(R (R (zp true [14,22,38] [] 0 0 (by decide)) u23 23) u87 87),Z944,Z944⟩,⟨Z2049,(zp false [3,20,33] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z2860 64),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [47,55] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1114,(zp true [21,28,55] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [5,27,33] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u127 (R (R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111) u125 125) 127)⟩,⟨⟨Z381,(zp true [7,55,59] [] 0 0 (by decide)),Z381,Z381⟩,⟨(R u26 Z1327 26),(zp true [26,38,41] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,(zb 28 0 (by decide))⟩,⟨⟨Z602,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z602,Z602⟩,⟨Z1755,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1755,Z1755⟩,⟨Z2667,(zp false [17,29,57] [] 0 0 (by decide)),Z2667,Z2667⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1001,(zp true [14,35,41] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z2065,(zp false [3,29,51] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨(R Z2892 u128 128),(zp false [29,39,54] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z258,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z258,Z258⟩,⟨Z1137,(zp true [21,41,55] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zb 5 5 (by decide))⟩,⟨⟨Z397,(zp true [11,14,55] [] 0 0 (by decide)),Z397,Z397⟩,⟨(R Z1410 u92 92),(zp true [28,55,59] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R Z665 u78 78),(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u23 23) u78 78) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1856,(zp false [24,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk113.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zp true [11,21] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1038,(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Z1038,Z1038⟩,⟨(R Z2097 u102 102),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,bk107.2.2.2.1.2.2⟩,⟨⟨Z307,(zp true [7,21,26] [] 0 0 (by decide)),Z307,Z307⟩,⟨(R u32 Z1218 32),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u26 Z475 26),(R (R (R (zp true [11,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1517 u125 125),(zp true [38,47,55] [] 0 0 (by decide)),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 41 5 (by decide))⟩,⟨⟨Z762,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z762,Z762⟩,⟨Z1887,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z1887,Z1887⟩,⟨(R u126 Z2771 126),(zp false [20,29,53] [] 0 0 (by decide)),(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R (R (R (zp true [13,22] [32] 0 1 (by decide)) u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨Z173,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z173,Z173⟩,⟨Z1098,(R (R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),Z1098,Z1098⟩,⟨Z2201,(zp false [5,20,29] [] 0 0 (by decide)),Z2201,Z2201⟩,(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z353,(R (zp true [7,26,37] [] 0 0 (by decide)) u102 102),Z353,Z353⟩,⟨Z1293,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u23 23) u87 87),Z1293,Z1293⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [9,27,33] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 18 1 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,35,59] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1584,(zp false [5,33] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,23,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 53 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z2006,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R u64 Z2842 64),(zp false [23,29,53] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩,(R (R (zp true [14,22] [16] 1 0 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z983 u87 87),(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2053,(zp false [3,23,29] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2870,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u92 92),Z2870,Z2870⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,11,21] [] 0 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1124,(zp true [21,35,41] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R u64 (R u32 (zu 63 0 [55,47,31] (by decide)) 32) 64)⟩,⟨⟨Z385,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z385,Z385⟩,⟨Z1360,(zp true [26,47,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk113.1.1.1.2.1,(R (R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 31 1 (by decide))⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1779 u102 102),(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2673,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u92 92),Z2673,Z2673⟩,(zp true [7,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1016,(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),Z1016,Z1016⟩,⟨Z2069,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2069,Z2069⟩,⟨Z2946,(zp false [33,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z267,(zp true [7,14,21] [] 0 0 (by decide)),Z267,Z267⟩,⟨Z1141,(zp true [21,55,59] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(zb 7 1 (by decide))⟩,⟨⟨Z402,(zp true [11,19,38] [] 0 0 (by decide)),Z402,Z402⟩,⟨Z1488,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),Z1488,Z1488⟩,⟨bk49.1.2.1.2.2.2,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 37 1 (by decide))⟩,⟨⟨(R Z694 u16 16),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,(R (R (zp false [27,39] [40] 1 0 (by decide)) u28 28) u92 92),Z1863,Z1863⟩,⟨bk113.2.2.1.2.2.1,(zp false [20,23,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [28,41] [16] 1 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1065 u23 23),(R (R (zp true [19,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2101 u102 102),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2101 u102 102),(R Z2101 u102 102)⟩,(R u127 bk107.2.2.2.2.2.2 127)⟩,⟨⟨(R Z326 u23 23),(zp true [7,21,38] [] 0 0 (by decide)),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1239,(R (R (zp true [22,35,41] [] 0 0 (by decide)) u23 23) u87 87),Z1239,Z1239⟩,⟨bk45.1.2.1.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zb 14 0 (by decide))⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u32 Z1521 32),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [17,18,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 47 0 (by decide))⟩,⟨⟨(R Z774 u111 111),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u78 78) u102 102),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2787,(zp false [20,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z178,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z178,Z178⟩,⟨Z1102,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u23 23) u87 87),Z1102,Z1102⟩,⟨Z2206,(zp false [5,20,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u126 (zu 61 1 [57,45,29] (by decide)) 126)⟩,⟨⟨Z359,(zp true [7,28,55] [] 0 0 (by decide)),Z359,Z359⟩,⟨(R Z1302 u90 90),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [9,27,57] [] 0 0 (by decide)) u28 28) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 20 0 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,38,41] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u127 Z1617 127),(zp false [6,23] [40] 1 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2628,(R (R (zp false [17,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2628,Z2628⟩,(zb 54 5 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,19,55] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z2021,(zp false [3,17,20] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2846,(zp false [23,33,51] [] 0 0 (by decide)),Z2846,Z2846⟩,(zp true [14,35] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z922,(zp true [14,21,47] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z2032,(zp false [3,18,23] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u64 Z2851 64),(R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z186,(zp true [38,59] [16] 1 0 (by decide)),Z186,Z186⟩,⟨Z1107,(zp true [21,26,55] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,23,30] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (R u126 (R (zl 61 1 [60,63,53,45,29] (by decide)) u125 125) 126) u128 128)⟩,⟨⟨Z369,(zp true [7,35,55] [] 0 0 (by decide)),Z369,Z369⟩,⟨(R u26 Z1314 26),(zp true [26,28,59] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 25 1 (by decide))⟩,⟨⟨(R Z587 u16 16),(zp true [11,55,59] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [9,33] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2651,(R (R (zp false [17,27,53] [] 0 0 (by decide)) u28 28) u92 92),Z2651,Z2651⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z989,(zp true [14,26,59] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z2058,(R (R (zp false [3,27,33] [] 0 0 (by decide)) u28 28) u92 92),Z2058,Z2058⟩,⟨Z2879,(R (R (zp false [27,51,53] [] 0 0 (by decide)) u28 28) u92 92),Z2879,Z2879⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,11,59] [] 0 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1129,(R (zp true [21,37,47] [] 0 0 (by decide)) u102 102),Z1129,Z1129⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z390,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z390,Z390⟩,⟨Z1397,(zp true [28,38,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 33 0 (by decide))⟩,⟨⟨bk45.1.1.1.2.1,(R (R (R (zp true [13,22,26] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2678,(R (R (zp false [18,27,39] [] 0 0 (by decide)) u28 28) u92 92),Z2678,Z2678⟩,(zp true [7,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1025,(zp true [14,41,47] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z2084,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2084,Z2084⟩,(R u126 (zu 57 1 [59,61,41] (by decide)) 126)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [7,14,55] [] 0 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1146,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),Z1146,Z1146⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zb 11 0 (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,21,35] [] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1497,(zp true [35,47,55] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨(R Z747 u16 16),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1879,(zp false [29,53] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2755 u62 62),(R (R (zp false [20,27,33] [] 0 0 (by decide)) u28 28) u92 92),(R Z2755 u62 62),(R Z2755 u62 62)⟩,(zp true [11,55] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [28,59] [16] 1 0 (by decide)),Z160,Z160⟩,⟨(R Z1090 u87 87),(zp true [19,35,59] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,17,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨Z335,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u23 23) u87 87),Z335,Z335⟩,⟨(R (R Z1249 u87 87) u96 96),(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [9,17,27] [] 0 0 (by decide)) u28 28) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 14 5 (by decide))⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u32 Z1533 32),(zp false [5,9] [40] 1 0 (by decide)),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(m.conC 10 (by decide))⟩,⟨⟨Z812,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z812,Z812⟩,⟨Z1956,(zp false [3,6,39] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u127 Z2818 127),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u92 92),(R u127 Z2818 127),(R u127 Z2818 127)⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [14,55] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z933 u90 90),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R Z2046 u111 111),(zp false [3,20,23] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u64 Z2855 64),(R (R (zp false [24,27,57] [] 0 0 (by decide)) u28 28) u92 92),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z191,(zp true [41,55] [32] 0 1 (by decide)),Z191,Z191⟩,⟨Z1111,(zp true [21,28,38] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,23,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (R u127 (R (R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z378 u16 16),(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1324 26),(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2476,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩,(zb 26 0 (by decide))⟩,⟨⟨Z592,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),Z592,Z592⟩,⟨Z1731,(R (R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u28 28) u92 92),Z1731,Z1731⟩,⟨Z2662,(zp false [17,29,51] [] 0 0 (by decide)),Z2662,Z2662⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [21,41] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z995,(zp true [14,28,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z2062,(R (R (zp false [3,27,57] [] 0 0 (by decide)) u28 28) u92 92),Z2062,Z2062⟩,⟨(R Z2888 u128 128),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z247,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1134,(zp true [21,38,55] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk43.2.1.2.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zb 3 5 (by decide))⟩,⟨⟨Z394,(zp true [11,14,38] [] 0 0 (by decide)),Z394,Z394⟩,⟨(R Z1407 u92 92),(zp true [28,41,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [13,22,38] [] 0 0 (by decide)) u23 23) u78 78) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1849,(zp false [23,29] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zp true [7,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [26,41] [16] 1 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1034,(zp true [14,55,59] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z2094,(R (R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),Z2094,Z2094⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u32 Z1215 32),(R (R (R (zp true [22,28,37] [] 0 0 (by decide)) u23 23) u87 87) u102 102),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨bk45.1.2.2.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨(R u26 Z469 26),(zp true [11,21,55] [] 0 0 (by decide)),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1506,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1506,Z1506⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 41 2 (by decide))⟩,⟨⟨Z753,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),Z753,Z753⟩,⟨Z1884,(zp false [33,57] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R Z2759 u62 62),(zp false [20,29,33] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z164,(zp true [35,41] [32] 0 1 (by decide)),Z164,Z164⟩,⟨Z1095,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1095,Z1095⟩,⟨Z2177,(zp false [5,18,29] [] 0 0 (by decide)),Z2177,Z2177⟩,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128)⟩,⟨⟨(R Z350 u87 87),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1254,(R (R (zp true [22,38,55] [] 0 0 (by decide)) u23 23) u87 87),Z1254,Z1254⟩,⟨Z2329,(R (R (zp false [9,24,27] [] 0 0 (by decide)) u28 28) u92 92),Z2329,Z2329⟩,(zb 17 4 (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u32 Z1573 32),(zp false [5,24] [40] 1 0 (by decide)),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨bk113.2.1.2.1.1,(zp false [17,20,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 51 4 (by decide))⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1965,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨(R Z2836 u87 87),(zp false [23,29,33] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R (zp true [13,55] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z959 u23 23),(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2050,(zp false [3,20,39] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2863,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u92 92),Z2863,Z2863⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [47,59] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1115,(zp true [21,28,59] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [59,55,47] (by decide)) 64)⟩,⟨⟨Z382,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z382,Z382⟩,⟨(R (R u26 Z1329 26) u28 28),(zp true [26,38,59] [] 0 0 (by decide)),(R (R u26 Z1329 26) u28 28),(R (R u26 Z1329 26) u28 28)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,(zb 28 4 (by decide))⟩,⟨⟨Z609,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z609,Z609⟩,⟨Z1756,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1756,Z1756⟩,⟨Z2669,(zp false [17,39,53] [] 0 0 (by decide)),Z2669,Z2669⟩,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87) u102 102),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1002,(zp true [14,35,55] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z2066,(zp false [3,29,53] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨bk113.2.2.2.1.2.1,(zp false [29,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z261,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z261,Z261⟩,⟨Z1138,(zp true [21,41,59] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨bk43.2.2.1.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zb 6 0 (by decide))⟩,⟨⟨Z398,(zp true [11,14,59] [] 0 0 (by decide)),Z398,Z398⟩,⟨(R Z1411 u92 92),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk113.1.1.1.1.1,(R (R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z688,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u23 23) u78 78) u87 87),Z688,Z688⟩,⟨Z1858,(R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u92 92),Z1858,Z1858⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zp true [11,21] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [26,59] [16] 1 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1039 u92 92),(R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z2098 u102 102),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R Z2098 u102 102),(R Z2098 u102 102)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z309,(zp true [7,21,28] [] 0 0 (by decide)),Z309,Z309⟩,⟨(R u32 Z1219 32),(R (R (zp true [22,28,55] [] 0 0 (by decide)) u23 23) u87 87),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨bk45.1.2.2.1.1,(zp false [6,39,51] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u26 Z478 26),(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1518 u125 125),(zp true [38,47,59] [] 0 0 (by decide)),(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 42 0 (by decide))⟩,⟨⟨Z764,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1888,(zp false [3,5,20] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u126 Z2775 126),(zp false [20,29,54] [] 0 0 (by decide)),(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z174,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),Z174,Z174⟩,⟨Z1099,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),Z1099,Z1099⟩,⟨Z2202,(zp false [5,20,33] [] 0 0 (by decide)),Z2202,Z2202⟩,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128)⟩,⟨⟨Z354,(zp true [7,26,59] [] 0 0 (by decide)),Z354,Z354⟩,⟨Z1296,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u23 23) u87 87),Z1296,Z1296⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [9,27,39] [] 0 0 (by decide)) u28 28) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 18 2 (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1610,(zp false [5,39] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 53 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z2017,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2017,Z2017⟩,⟨Z2843,(zp false [23,29,54] [] 0 0 (by decide)),Z2843,Z2843⟩,(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z984 u87 87),(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2054,(zp false [3,23,33] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2872,(R (R (zp false [27,30,39] [] 0 0 (by decide)) u28 28) u92 92),Z2872,Z2872⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u23 23) u87 87),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1125,(zp true [21,35,47] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,29,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zb 0 1 (by decide))⟩,⟨⟨Z386,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z386,Z386⟩,⟨(R Z1381 u28 28),(zp true [28,35,41] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨(R Z616 u92 92),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1780 u102 102),(zp false [17,23] [40] 1 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2674,(zp false [18,23,29] [] 0 0 (by decide)),Z2674,Z2674⟩,(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1018,(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),Z1018,Z1018⟩,⟨Z2080,(zp false [5,6,23] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u26 Z2962 26),(zp false [39,51,53] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z269,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u87 87),Z269,Z269⟩,⟨Z1142,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87),Z1142,Z1142⟩,⟨bk107.2.1.2.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(zb 7 2 (by decide))⟩,⟨⟨Z405,(zp true [11,19,59] [] 0 0 (by decide)),Z405,Z405⟩,⟨Z1489,(zp true [35,38,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk49.1.2.2.1.1,(R (R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u28 28) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R Z695 u16 16),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1869,(R (R (zp false [27,51] [40] 1 0 (by decide)) u28 28) u92 92),Z1869,Z1869⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,23,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [28,41] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1076,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1076,Z1076⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(R u127 bk107.2.2.2.2.2.1 127)⟩,⟨⟨Z328,(zp true [7,21,41] [] 0 0 (by decide)),Z328,Z328⟩,⟨Z1240,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87),Z1240,Z1240⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 14 1 (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1522 32),(zp false [3,23] [40] 1 0 (by decide)),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨bk113.1.2.1.2.1,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 47 1 (by decide))⟩,⟨⟨(R Z775 u111 111),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,5,33] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R (R Z2809 u23 23) u63 63),(zp false [20,39,53] [] 0 0 (by decide)),(R (R Z2809 u23 23) u63 63),(R (R Z2809 u23 23) u63 63)⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨Z179,(R (zp true [37,59] [32] 0 1 (by decide)) u102 102),Z179,Z179⟩,⟨Z1103,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1103,Z1103⟩,⟨bk43.1.2.2.2.1.2,(zp false [5,20,54] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u126 (zu 61 1 [53,45,29] (by decide)) 126)⟩,⟨⟨Z360,(zp true [7,28,59] [] 0 0 (by decide)),Z360,Z360⟩,⟨(R Z1304 u90 90),(zp true [26,28,35] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp false [9,30,57] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,(zb 20 1 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,38,59] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1619 u87 87) u96 96),(R (R (zp false [6,27] [40] 1 0 (by decide)) u28 28) u92 92),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨Z2645,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u92 92),Z2645,Z2645⟩,(zb 55 3 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z2025,(zp false [3,17,23] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2847,(zp false [23,39,51] [] 0 0 (by decide)),Z2847,Z2847⟩,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
