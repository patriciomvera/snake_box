import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28513 : Store4 := (node (node (node (node (node (node (lf 5637) (lf 198949) (lf 5637) (lf 5637)) (node (lf 45437605) (lf 12528188943390) (lf 45437605) (lf 45437605)) (node (lf 16545311) (lf 8882978900992054) (lf 16545311) (lf 16545311)) (node (lf 29151847) (lf 31721576496) (lf 29151847) (lf 29151847))) (node (node (lf 20573393543) (lf 26221245475) (lf 20573393543) (lf 20573393543)) (node (lf 8175442375035016) (lf 6555171302161432) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 14114132549) (lf 14525347691532) (lf 14114132549) (lf 14114132549)) (node (lf 34020383467) (lf 17620147937322) (lf 34020383467) (lf 34020383467))) (node (node (lf 38084231) (lf 12528863702046) (lf 38084231) (lf 38084231)) (node (lf 63267501) (lf 8737290388000798) (lf 63267501) (lf 63267501)) (node (lf 7825252091006094) (lf 15350793537574) (lf 7825252091006094) (lf 7825252091006094)) (lf 9023792654438576)) (node (node (lf 7656975893) (lf 16517131430947) (lf 7656975893) (lf 7656975893)) (node (lf 94777) (lf 8457053701960744) (lf 94777) (lf 94777)) (node (lf 114397) (lf 16386432490600) (lf 114397) (lf 114397)) (lf 64123))) (node (node (node (lf 83595) (lf 198961) (lf 83595) (lf 83595)) (node (lf 48057991) (lf 16515260801064) (lf 48057991) (lf 48057991)) (node (lf 8740696625) (lf 8883529193680954) (lf 8740696625) (lf 8740696625)) (node (lf 16267922985) (lf 49839164) (lf 16267922985) (lf 16267922985))) (node (node (lf 7047339141565572) (lf 24465402915) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31856089771) (lf 12804947997720) (lf 31856089771) (lf 31856089771)) (node (lf 8177644761352328) (lf 15352397864974) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8882986311850156) (lf 16241715607602) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 23794622089) (lf 17343522076702) (lf 23794622089) (lf 23794622089)) (node (lf 32397157009) (lf 8456777481874462) (lf 32397157009) (lf 32397157009)) (node (lf 32401366733) (lf 16385210637354) (lf 32401366733) (lf 32401366733)) (lf 32830069)) (node (node (lf 7612489329617032) (lf 17067426214947) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25952611993) (lf 16517147189302) (lf 25952611993) (lf 25952611993)) (node (lf 129757) (lf 6203737748031496) (lf 129757) (lf 129757)) (lf 16809252924))) (node (node (node (lf 39129733) (lf 206149) (lf 39129733) (lf 39129733)) (node (lf 7663276581) (lf 14180677622838) (lf 7663276581) (lf 7663276581)) (node (lf 35395) (lf 8880644854684744) (lf 35395) (lf 35395)) (node (lf 33481411241) (lf 31193092176) (lf 33481411241) (lf 33481411241))) (node (node (lf 44899979) (lf 32250060867) (lf 44899979) (lf 44899979)) (node (lf 62743211) (lf 6768201681630232) (lf 62743211) (lf 62743211)) (node (lf 10891856397) (lf 58549298) (lf 10891856397) (lf 10891856397)) (node (lf 62770895) (lf 8177094309748804) (lf 62770895) (lf 62770895))) (node (node (lf 40708755) (lf 17343524698152) (lf 40708755) (lf 40708755)) (node (lf 48588437) (lf 7261745772531742) (lf 48588437) (lf 48588437)) (node (lf 108179) (lf 15349991373874) (lf 108179) (lf 108179)) (lf 31780407)) (node (node (lf 40446092) (lf 14045667956808) (lf 40446092) (lf 40446092)) (node (lf 8471737907) (lf 16519563108424) (lf 8471737907) (lf 8471737907)) (node (lf 120551) (lf 7329775639088140) (lf 120551) (lf 120551)) (lf 34560406209))) (node (node (node (lf 39654023) (lf 203117) (lf 39654023) (lf 39654023)) (node (lf 24874667657) (lf 17343115753536) (lf 24874667657) (lf 24874667657)) (node (lf 8036082504795268) (lf 15349980363784) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62773995) (lf 17615851380772) (lf 62773995) (lf 62773995))) (node (node (lf 23257750149) (lf 12802241360920) (lf 23257750149) (lf 23257750149)) (node (lf 62750351) (lf 8880226095370264) (lf 62750351) (lf 62750351)) (node (lf 8317833031813260) (lf 15348377084964) (lf 8317833031813260) (lf 8317833031813260)) (lf 32409246441)) (node (node (lf 6565383) (lf 27431622732) (lf 6565383) (lf 6565383)) (node (lf 7664854567) (lf 13767024873512) (lf 7664854567) (lf 7664854567)) (node (lf 108183) (lf 29985120316) (lf 108183) (lf 108183)) (lf 16270807096)) (node (node (lf 15281266963598) (lf 17074693664880) (lf 15281266963598) (lf 15281266963598)) (node (lf 8809174868251802) (lf 8879268049220662) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 28625477) (lf 67192868) (lf 28625477) (lf 28625477)) (lf 209815)))) (node (node (node (node (lf 34311) (lf 207141) (lf 34311) (lf 34311)) (node (lf 60119717) (lf 14040017442846) (lf 60119717) (lf 60119717)) (node (lf 25954186911) (lf 8457468434743354) (lf 25954186911) (lf 25954186911)) (node (lf 27037223) (lf 46692402) (lf 27037223) (lf 27037223))) (node (node (lf 27017941639) (lf 21917409304) (lf 27017941639) (lf 27017941639)) (node (lf 20492642436106) (lf 7258858749180952) (lf 20492642436106) (lf 20492642436106)) (node (lf 5507374417928) (lf 16385202773004) (lf 5507374417928) (lf 5507374417928)) (node (lf 34020383461) (lf 17617733581872) (lf 34020383461) (lf 34020383461))) (node (node (lf 54338191) (lf 13216058474526) (lf 54338191) (lf 54338191)) (node (lf 50684561) (lf 13217266434078) (lf 50684561) (lf 50684561)) (node (lf 107089) (lf 16385209588774) (lf 107089) (lf 107089)) (lf 9023792384942256)) (node (node (lf 7522757652) (lf 17068650459190) (lf 7522757652) (lf 7522757652)) (node (lf 7664849433) (lf 7190828614189096) (lf 7664849433) (lf 7664849433)) (node (lf 113307) (lf 16799286225004) (lf 113307) (lf 113307)) (lf 63083))) (node (node (node (lf 68101) (lf 207153) (lf 68101) (lf 68101)) (node (lf 8104935117636742) (lf 25009659962) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740433968) (lf 8739493974675520) (lf 8740433968) (lf 8740433968)) (node (lf 16270021161) (lf 64022588) (lf 16270021161) (lf 16270021161))) (node (node (lf 7048439728771716) (lf 25007300666) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 23801973389) (lf 14179337542680) (lf 23801973389) (lf 23801973389)) (node (lf 20748875) (lf 58533908) (lf 20748875) (lf 20748875)) (node (lf 29679211) (lf 7331843128985656) (lf 29679211) (lf 29679211))) (node (node (lf 28097979021) (lf 12529536101416) (lf 28097979021) (lf 28097979021)) (node (lf 10774259140674578) (lf 7049677465744414) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 32401366673) (lf 29976721456) (lf 32401366673) (lf 32401366673)) (lf 34022484723)) (node (node (lf 8140307) (lf 13769684058147) (lf 8140307) (lf 8140307)) (node (lf 33468804761) (lf 13768904970298) (lf 33468804761) (lf 33468804761)) (node (lf 54885) (lf 8174200038640648) (lf 54885) (lf 54885)) (lf 17626208790764))) (node (node (node (lf 43326085) (lf 200035) (lf 43326085) (lf 43326085)) (node (lf 14107824677) (lf 13219141812282) (lf 14107824677) (lf 14107824677)) (node (lf 102083) (lf 8882981853782092) (lf 102083) (lf 102083)) (node (lf 33481396905) (lf 67215440) (lf 33481396905) (lf 33481396905))) (node (node (lf 72205) (lf 33337188472) (lf 72205) (lf 72205)) (node (lf 50160271) (lf 8457051554477080) (lf 50160271) (lf 50160271)) (node (lf 7432461128716) (lf 58555454) (lf 7432461128716) (lf 7432461128716)) (node (lf 15195757137) (lf 17624986609732) (lf 15195757137) (lf 15195757137))) (node (node (lf 6564371) (lf 26220255286) (lf 6564371) (lf 6564371)) (node (lf 64317077) (lf 7262020650440734) (lf 64317077) (lf 64317077)) (node (lf 59412) (lf 29978818616) (lf 59412) (lf 59412)) (lf 65400563)) (node (node (lf 29568346252) (lf 16519569137736) (lf 29568346252) (lf 29568346252)) (node (lf 8471209515) (lf 16520099979340) (lf 8471209515) (lf 8471209515)) (node (lf 120515) (lf 7331012589678604) (lf 120515) (lf 120515)) (lf 17694793523392))) (node (node (node (lf 43851399) (lf 209263) (lf 43851399) (lf 43851399)) (node (lf 23800924809) (lf 17069311586376) (lf 23800924809) (lf 23800924809)) (node (lf 20746823) (lf 16385201724424) (lf 20746823) (lf 20746823)) (node (lf 65918635) (lf 17623367602212) (lf 65918635) (lf 65918635))) (node (node (lf 45423237) (lf 13765812719640) (lf 45423237) (lf 45423237)) (node (lf 16380783056014) (lf 8739900922829848) (lf 16380783056014) (lf 16380783056014)) (node (lf 106063) (lf 15350793013284) (lf 106063) (lf 106063)) (lf 32409244369)) (node (node (lf 40185491) (lf 33337202808) (lf 40185491) (lf 40185491)) (node (lf 4156024044669974) (lf 17065559781416) (lf 4156024044669974) (lf 4156024044669974)) (node (lf 126663) (lf 32807643196) (lf 126663) (lf 126663)) (lf 34559355577)) (node (node (lf 20003) (lf 10878116183064) (lf 20003) (lf 20003)) (node (lf 21732014455354) (lf 8457467897872438) (lf 21732014455354) (lf 21732014455354)) (node (lf 26511909) (lf 27960844326) (lf 26511909) (lf 26511909)) (lf 206089)))) (node (node (node (node (lf 69253) (lf 202023) (lf 69253) (lf 69253)) (node (lf 10351222039006754) (lf 17338552350750) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 50165431) (lf 8458018190561338) (lf 50165431) (lf 50165431)) (node (lf 61197991) (lf 48265272) (lf 61197991) (lf 61197991))) (node (node (lf 27015844485) (lf 21918982174) (lf 27015844485) (lf 27015844485)) (node (lf 61692587) (lf 11842338443288) (lf 61692587) (lf 61692587)) (node (lf 31327621829) (lf 15346492262414) (lf 31327621829) (lf 31327621829)) (node (lf 34020383405) (lf 8317829114798128) (lf 34020383405) (lf 34020383405))) (node (node (lf 41754247) (lf 13765120656926) (lf 41754247) (lf 41754247)) (node (lf 23801975441) (lf 16515801341982) (lf 23801975441) (lf 23801975441)) (node (lf 21274185) (lf 15348378657834) (lf 21274185) (lf 21274185)) (lf 8399644321330)) (node (node (lf 20574972553) (lf 13426116558906) (lf 20574972553) (lf 20574972553)) (node (lf 16257413673) (lf 8739490753450024) (lf 16257413673) (lf 16257413673)) (node (lf 128723) (lf 18826139656) (lf 128723) (lf 128723)) (lf 66451131))) (node (node (node (lf 18092549) (lf 202035) (lf 18092549) (lf 18092549)) (node (lf 5513169417) (lf 27694014542) (lf 5513169417) (lf 5513169417)) (node (lf 34544644785) (lf 8880506341988416) (lf 34544644785) (lf 34544644785)) (node (lf 6489131342348980264) (lf 31188373566) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 11278859) (lf 25807586880) (lf 11278859) (lf 11278859)) (node (lf 12117892221068) (lf 6556820569615384) (lf 12117892221068) (lf 12117892221068)) (node (lf 61709003) (lf 15348104454164) (lf 61709003) (lf 61709003)) (node (lf 29679183) (lf 16243326221372) (lf 29679183) (lf 29679183))) (node (node (lf 7330463521249416) (lf 13426111840296) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 48064147) (lf 8879264827995166) (lf 48064147) (lf 48064147)) (node (lf 32401363601) (lf 14527773057072) (lf 32401363601) (lf 32401363601)) (lf 66450165)) (node (node (lf 79507) (lf 14044585826368) (lf 79507) (lf 79507)) (node (lf 48583321) (lf 17067439878202) (lf 48583321) (lf 48583321)) (node (lf 54851) (lf 7331836686534664) (lf 54851) (lf 54851)) (lf 17626207213788))) (node (node (node (lf 51726981) (lf 209251) (lf 51726981) (lf 51726981)) (node (lf 14105727497) (lf 16517676720186) (lf 14105727497) (lf 14105727497)) (node (lf 13576213061) (lf 58527752) (lf 13576213061) (lf 13576213061)) (node (lf 8741766846058664) (lf 67230830) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 18427023725572) (lf 11222520970264) (lf 18427023725572) (lf 18427023725572)) (node (lf 44912271) (lf 7190826466705432) (lf 44912271) (lf 44912271)) (node (lf 29717011141) (lf 60931688) (lf 29717011141) (lf 29717011141)) (node (lf 15195742769) (lf 8601232533936208) (lf 15195742769) (lf 15195742769))) (node (node (lf 40184467) (lf 26221303866) (lf 40184467) (lf 40184467)) (node (lf 64309909) (lf 8739901728136222) (lf 64309909) (lf 64309909)) (node (lf 30968854) (lf 15972897443896) (lf 30968854) (lf 30968854)) (lf 64868023)) (node (node (lf 4167576590) (lf 17344202864712) (lf 4167576590) (lf 4167576590)) (node (lf 4296762070946842) (lf 17074687635568) (lf 4296762070946842) (lf 4296762070946842)) (node (lf 100003) (lf 27954552846) (lf 100003) (lf 100003)) (lf 17694793523392))) (node (node (node (lf 6977933276680327) (lf 203659) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31317117577) (lf 16520361074766) (lf 31317117577) (lf 31317117577)) (node (lf 52792967) (lf 58529804) (lf 52792967) (lf 52792967)) (node (lf 16805844557) (lf 8175441015762982) (lf 16805844557) (lf 16805844557))) (node (node (lf 73231) (lf 16514591809560) (lf 73231) (lf 73231)) (node (lf 15183667753) (lf 11842340016158) (lf 15183667753) (lf 15183667753)) (node (lf 14918913551) (lf 16797525927972) (lf 14918913551) (lf 14918913551)) (lf 32408720081)) (node (node (lf 41758355) (lf 33874073724) (lf 41758355) (lf 41758355)) (node (lf 24878337687) (lf 7049403930012712) (lf 24878337687) (lf 24878337687)) (node (lf 65385161) (lf 15972899016766) (lf 65385161) (lf 65385161)) (lf 34559341241)) (node (node (lf 85667) (lf 13214578409496) (lf 85667) (lf 85667)) (node (lf 8740697655) (lf 7261748993757238) (lf 8740697655) (lf 8740697655)) (node (lf 61196965) (lf 25545964586) (lf 61196965) (lf 61196965)) (lf 206093)))) (node (node (node (node (lf 99973) (lf 203051) (lf 99973) (lf 99973)) (node (lf 44387975) (lf 13216725893160) (lf 44387975) (lf 44387975)) (node (lf 13219823971486) (lf 8458430507424826) (lf 13219823971486) (lf 13219823971486)) (node (lf 8671741968485542) (lf 31186800696) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27017945737) (lf 22586361384) (lf 27017945737) (lf 27017945737)) (node (lf 61699755) (lf 7048439709847576) (lf 61699755) (lf 61699755)) (node (lf 31327621769) (lf 15349176627214) (lf 31327621769) (lf 31327621769)) (node (lf 34019318445) (lf 17623370747952) (lf 34019318445) (lf 34019318445))) (node (node (lf 7258857692533894) (lf 14182426123294) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32392960657) (lf 6767927609027614) (lf 32392960657) (lf 32392960657)) (node (lf 15187876425) (lf 15350794586154) (lf 15187876425) (lf 15187876425)) (lf 125557)) (node (node (lf 29173822101) (lf 13770116599866) (lf 29173822101) (lf 29173822101)) (node (lf 50688695) (lf 13218612281398) (lf 50688695) (lf 50688695)) (node (lf 128667) (lf 31174217736) (lf 128667) (lf 128667)) (lf 129661))) (node (node (node (lf 9710085) (lf 203069) (lf 9710085) (lf 9710085)) (node (lf 14105727527) (lf 12806288077878) (lf 14105727527) (lf 14105727527)) (node (lf 34410429616) (lf 8883529998987328) (lf 34410429616) (lf 34410429616)) (node (lf 33481412297) (lf 31189946436) (lf 33481412297) (lf 33481412297))) (node (node (lf 40704651) (lf 27431608396) (lf 40704651) (lf 40704651)) (node (lf 16241464264844) (lf 7260508016634904) (lf 16241464264844) (lf 16241464264844)) (node (lf 105037) (lf 58542116) (lf 105037) (lf 105037)) (node (lf 63299307) (lf 34421659708) (lf 63299307) (lf 63299307))) (node (node (lf 75283) (lf 16518890971176) (lf 75283) (lf 75283)) (node (lf 25146779283) (lf 8457464676646942) (lf 25146779283) (lf 25146779283)) (node (lf 16520780026000) (lf 16385212210224) (lf 16520780026000) (lf 16520780026000)) (lf 126583)) (node (node (lf 41760395) (lf 16518897262656) (lf 41760395) (lf 41760395)) (node (lf 33470902953) (lf 14182027140160) (lf 33470902953) (lf 33470902953)) (node (lf 120549) (lf 24732790796) (lf 120549) (lf 120549)) (lf 32037950))) (node (node (node (lf 18616839) (lf 207209) (lf 18616839) (lf 18616839)) (node (lf 31317118629) (lf 14044580845632) (lf 31317118629) (lf 31317118629)) (node (lf 5840188786643076100) (lf 15348101308424) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29153899) (lf 8174203796737060) (lf 29153899) (lf 29153899))) (node (node (lf 27552717451) (lf 12528862129176) (lf 27552717451) (lf 27552717451)) (node (lf 62740111) (lf 8879676339552280) (lf 62740111) (lf 62740111)) (node (lf 31863442061) (lf 131283) (lf 31863442061) (lf 31863442061)) (node (lf 15194169905) (lf 8601235755161704) (lf 15194169905) (lf 15194169905))) (node (node (lf 40184453) (lf 26222876736) (lf 40184453) (lf 40184453)) (node (lf 32795871380) (lf 8883525435584542) (lf 32795871380) (lf 32795871380)) (node (lf 126681) (lf 34415145016) (lf 126681) (lf 126681)) (lf 16271069753)) (node (node (lf 4264775134222) (lf 17344739735628) (lf 4264775134222) (lf 4264775134222)) (node (lf 17205419664554) (lf 7190418176373814) (lf 17205419664554) (lf 17205419664554)) (node (lf 30724709) (lf 31177363476) (lf 30724709) (lf 30724709)) (lf 201987))) (node (node (node (lf 5509485061) (lf 26212320792) (lf 5509485061) (lf 5509485061)) (node (lf 6486041818646664) (lf 17350631946360) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8106588688450694) (lf 15348102357004) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6561611630829422668) (lf 17623368126502) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 21378702987) (lf 17343520503832) (lf 21378702987) (lf 21378702987)) (node (lf 40831582257) (lf 7048440515153950) (lf 40831582257) (lf 40831582257)) (node (lf 7569900604430) (lf 15348377609254) (lf 7569900604430) (lf 7569900604430)) (lf 34557252305)) (node (node (lf 48049799) (lf 13426115510326) (lf 48049799) (lf 48049799)) (node (lf 8668436978558102) (lf 8738253802859560) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 63051) (lf 16247778498628) (lf 63051) (lf 63051)) (lf 8777846451450040)) (node (node (lf 20071465632772) (lf 17062869135384) (lf 20071465632772) (lf 20071465632772)) (node (lf 17071671) (lf 8458292531599414) (lf 17071671) (lf 17071671)) (node (lf 64342725) (lf 24742228016) (lf 64342725) (lf 64342725)) (lf 203023))))) (node (node (node (node (node (lf 9733) (lf 199973) (lf 9733) (lf 9733)) (node (lf 44386949) (lf 12803066852382) (lf 44386949) (lf 44386949)) (node (lf 16543263) (lf 8883528656810038) (lf 16543263) (lf 16543263)) (node (lf 27577927) (lf 31990012976) (lf 27577927) (lf 27577927))) (node (node (lf 22720877191) (lf 27700010019) (lf 22720877191) (lf 22720877191)) (node (lf 87595) (lf 6766277536267288) (lf 87595) (lf 87595)) (node (lf 10890807817) (lf 15349981412364) (lf 10890807817) (lf 10890807817)) (node (lf 32408721069) (lf 17623369175082) (lf 32408721069) (lf 32408721069))) (node (node (lf 27821153927) (lf 13424767036446) (lf 27821153927) (lf 27821153927)) (node (lf 50684585) (lf 8878027877404702) (lf 50684585) (lf 50684585)) (node (lf 8389164252632206) (lf 15352404156454) (lf 8389164252632206) (lf 8389164252632206)) (lf 8495820645179568)) (node (node (lf 7656975881) (lf 16517144830006) (lf 7656975881) (lf 7656975881)) (node (lf 8739122729) (lf 8738528680768552) (lf 8739122729) (lf 8739122729)) (node (lf 113363) (lf 16798749354088) (lf 113363) (lf 113363)) (lf 32831091))) (node (node (node (lf 99979) (lf 201009) (lf 99979) (lf 99979)) (node (lf 60649127) (lf 17065016619048) (lf 60649127) (lf 60649127)) (node (lf 8740172337) (lf 7191381591232576) (lf 8740172337) (lf 8740172337)) (node (lf 15194180169) (lf 51415100) (lf 15194180169) (lf 15194180169))) (node (node (lf 7048438653193348) (lf 24470429750) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 23264578189) (lf 13217264861208) (lf 23264578189) (lf 23264578189)) (node (lf 8177645701663880) (lf 15972886433806) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8882779749193900) (lf 8316592432643122) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 28089589385) (lf 23129572904) (lf 28089589385) (lf 28089589385)) (node (lf 8457467242565776) (lf 8738252460682270) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 28105874065) (lf 34418283562) (lf 28105874065) (lf 28105874065)) (lf 31779429)) (node (node (lf 14868143221896) (lf 17067426219578) (lf 14868143221896) (lf 14868143221896)) (node (lf 33470902967) (lf 17066903007286) (lf 33470902967) (lf 33470902967)) (node (lf 114383) (lf 8174062599686152) (lf 114383) (lf 114383)) (lf 34560407277))) (node (node (node (lf 43324037) (lf 209221) (lf 43324037) (lf 43324037)) (node (lf 6587435529) (lf 16517139849270) (lf 6587435529) (lf 6587435529)) (node (lf 36419) (lf 8882981316911176) (lf 36419) (lf 36419)) (node (lf 33483510473) (lf 31729965136) (lf 33483510473) (lf 33483510473))) (node (node (lf 44906123) (lf 32263446640) (lf 44906123) (lf 44906123)) (node (lf 50160295) (lf 7049676660438040) (lf 50160295) (lf 50160295)) (node (lf 14649952781) (lf 55406648) (lf 14649952781) (lf 14649952781)) (node (lf 16524813913294) (lf 17620154753092) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 47000211) (lf 24472742947) (lf 47000211) (lf 47000211)) (node (lf 64320179) (lf 8458014432464926) (lf 64320179) (lf 64320179)) (node (lf 30706197) (lf 15350796683314) (lf 30706197) (lf 30706197)) (lf 61043)) (node (node (lf 29568346252) (lf 14183098522696) (lf 29568346252) (lf 29568346252)) (node (lf 8471737899) (lf 17069318926408) (lf 8471737899) (lf 8471737899)) (node (lf 124647) (lf 17615039779852) (lf 124647) (lf 124647)) (lf 34560402113))) (node (node (node (lf 43848327) (lf 209261) (lf 43848327) (lf 43848327)) (node (lf 31321313959) (lf 14045654587464) (lf 31321313959) (lf 31321313959)) (node (lf 15694935983236) (lf 15352396292104) (lf 15694935983236) (lf 15694935983236)) (node (lf 62248651) (lf 8175440747327524) (lf 62248651) (lf 62248651))) (node (node (lf 45425293) (lf 13425302336536) (lf 45425293) (lf 45425293)) (node (lf 13080367549582) (lf 8458288505067544) (lf 13080367549582) (lf 13080367549582)) (node (lf 8318658068976780) (lf 15349182394404) (lf 8318658068976780) (lf 8318658068976780)) (lf 34557255405)) (node (node (lf 14430743) (lf 27700058190) (lf 14430743) (lf 14430743)) (node (lf 8470687271) (lf 14041902782504) (lf 8470687271) (lf 8470687271)) (node (lf 114375) (lf 31197024316) (lf 114375) (lf 114375)) (lf 34559356649)) (node (node (lf 15281266961550) (lf 17349563185264) (lf 15281266961550) (lf 15281266961550)) (node (lf 16794286651) (lf 7050093003833398) (lf 16794286651) (lf 16794286651)) (node (lf 28625445) (lf 23934297126) (lf 28625445) (lf 28625445)) (lf 198921)))) (node (node (node (node (lf 34315) (lf 208165) (lf 34315) (lf 34315)) (node (lf 8033879178167428) (lf 14177456397342) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 50691767) (lf 8738943413551162) (lf 50691767) (lf 50691767)) (node (lf 62771943) (lf 25548061746) (lf 62771943) (lf 62771943))) (node (node (lf 27022135943) (lf 20438877720) (lf 27022135943) (lf 27022135943)) (node (lf 10492234942923786) (lf 8455127409114136) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 7157582171144) (lf 16797519636492) (lf 7157582171144) (lf 7157582171144)) (node (lf 32408718029) (lf 7331842055243824) (lf 32408718029) (lf 32408718029))) (node (node (lf 41754251) (lf 13426109218846) (lf 41754251) (lf 41754251)) (node (lf 63275697) (lf 13767022252062) (lf 63275697) (lf 63275697)) (node (lf 10892384841) (lf 16797526452262) (lf 10892384841) (lf 10892384841)) (lf 124531)) (node (node (lf 3851651917832) (lf 17341778556982) (lf 3851651917832) (lf 3851651917832)) (node (lf 16255315497) (lf 8457466018824232) (lf 16255315497) (lf 16255315497)) (node (lf 114379) (lf 34421718636) (lf 114379) (lf 114379)) (lf 63035))) (node (node (node (lf 3412485) (lf 208177) (lf 3412485) (lf 3412485)) (node (lf 86569) (lf 25814966336) (lf 86569) (lf 86569)) (node (lf 8739909680) (lf 8880231464079424) (lf 8739909680) (lf 8739909680)) (node (lf 15194165801) (lf 131132) (lf 15194165801) (lf 15194165801))) (node (node (lf 71179) (lf 25002280506) (lf 71179) (lf 71179)) (node (lf 31856089765) (lf 16515799769112) (lf 31856089765) (lf 31856089765)) (node (lf 20223499) (lf 15346493835284) (lf 20223499) (lf 20223499)) (node (lf 15195756111) (lf 17618540988472) (lf 15195756111) (lf 15195756111))) (node (node (lf 28097979017) (lf 12529510935592) (lf 28097979017) (lf 28097979017)) (node (lf 10774259677545490) (lf 7190414955148318) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32401365705) (lf 15349990849584) (lf 32401365705) (lf 32401365705)) (lf 65399539)) (node (node (lf 8140299) (lf 13769707917376) (lf 8140299) (lf 8140299)) (node (lf 50688681) (lf 14043782879290) (lf 50688681) (lf 50688681)) (node (lf 58981) (lf 8174887233413128) (lf 58981) (lf 58981)) (lf 17626208790748))) (node (node (node (lf 51714693) (lf 202083) (lf 51714693) (lf 51714693)) (node (lf 14103628297) (lf 13768897630266) (lf 14103628297) (lf 14103628297)) (node (lf 104131) (lf 15343269451784) (lf 104131) (lf 104131)) (node (lf 8742248285587656) (lf 32004693096) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 35973764100) (lf 33860679747) (lf 35973764100) (lf 35973764100)) (node (lf 62750385) (lf 8738526533284888) (lf 62750385) (lf 62750385)) (node (lf 7432057686028) (lf 58558532) (lf 7432057686028) (lf 7432057686028)) (node (lf 15195757105) (lf 8319482677219408) (lf 15195757105) (lf 15195757105))) (node (node (lf 6564357) (lf 25009615907) (lf 6564357) (lf 6564357)) (node (lf 48581269) (lf 8458289310373918) (lf 48581269) (lf 48581269)) (node (lf 60999) (lf 15349992946744) (lf 60999) (lf 60999)) (lf 65400551)) (node (node (lf 57747596) (lf 17069316567112) (lf 57747596) (lf 57747596)) (node (lf 2185562170086426) (lf 17344733706316) (lf 2185562170086426) (lf 2185562170086426)) (node (lf 120483) (lf 17616918835212) (lf 120483) (lf 120483)) (lf 34560143552))) (node (node (node (lf 52240007) (lf 200053) (lf 52240007) (lf 52240007)) (node (lf 31319216805) (lf 17344189495368) (lf 31319216805) (lf 31319216805)) (node (lf 27041351) (lf 16797518587912) (lf 27041351) (lf 27041351)) (node (lf 8812479994762410) (lf 6486041387098150) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 53811845) (lf 13770107686936) (lf 53811845) (lf 53811845)) (node (lf 16380783053966) (lf 8742237385056280) (lf 16380783053966) (lf 16380783053966)) (node (lf 14919441935) (lf 15972892200996) (lf 14919441935) (lf 14919441935)) (lf 32409244337)) (node (node (lf 41759383) (lf 33868019747) (lf 41759383) (lf 41759383)) (node (lf 25684176563) (lf 17340437690408) (lf 25684176563) (lf 25684176563)) (node (lf 102039) (lf 67223100) (lf 102039) (lf 102039)) (lf 33484559033)) (node (node (lf 22051) (lf 23125368856) (lf 22051) (lf 22051)) (node (lf 42445339194) (lf 8738942876680246) (lf 42445339194) (lf 42445339194)) (node (lf 62247653) (lf 67193894) (lf 62247653) (lf 62247653)) (lf 198925)))) (node (node (node (node (lf 71301) (lf 208167) (lf 71301) (lf 71301)) (node (lf 10351220159693830) (lf 23129563176) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 25684700831) (lf 8739493169369146) (lf 25684700831) (lf 25684700831)) (node (lf 62770855) (lf 25549634616) (lf 62770855) (lf 62770855))) (node (node (lf 22722974341) (lf 21244184094) (lf 22722974341) (lf 22722974341)) (node (lf 25144153739) (lf 6415121007530008) (lf 25144153739) (lf 25144153739)) (node (lf 28104297097) (lf 15346760698894) (lf 28104297097) (lf 28104297097)) (node (lf 32408705709) (lf 8388197859500080) (lf 32408705709) (lf 32408705709))) (node (node (lf 27824823943) (lf 13770109259806) (lf 27824823943) (lf 27824823943)) (node (lf 32392960681) (lf 17065557159966) (lf 32392960681) (lf 32392960681)) (node (lf 15187877449) (lf 15349183967274) (lf 15187877449) (lf 15187877449)) (lf 64349875)) (node (node (lf 24870465173) (lf 13768878748707) (lf 24870465173) (lf 24870465173)) (node (lf 16257413657) (lf 8880228242853928) (lf 16257413657) (lf 16257413657)) (node (lf 108187) (lf 24731742216) (lf 108187) (lf 108187)) (lf 65922747))) (node (node (node (lf 5511685) (lf 201017) (lf 5511685) (lf 5511685)) (node (lf 14103629349) (lf 32257417328) (lf 14103629349) (lf 14103629349)) (node (lf 25953923248) (lf 8880643780942912) (lf 25953923248) (lf 25953923248)) (node (lf 33483510503) (lf 32798992446) (lf 33483510503) (lf 33483510503))) (node (node (lf 11279883) (lf 26222862400) (lf 11279883) (lf 11279883)) (node (lf 16241464267940) (lf 6767926803721240) (lf 16241464267940) (lf 16241464267940)) (node (lf 53843595) (lf 29969381396) (lf 53843595) (lf 53843595)) (node (lf 29152847) (lf 34409577532) (lf 29152847) (lf 29152847))) (node (node (lf 14317311564940) (lf 13770111881256) (lf 14317311564940) (lf 14317311564940)) (node (lf 63794867) (lf 7050089782607902) (lf 63794867) (lf 63794867)) (node (lf 16520780028104) (lf 15352406777904) (lf 16520780028104) (lf 16520780028104)) (lf 65399525)) (node (node (lf 79499) (lf 14044996081728) (lf 79499) (lf 79499)) (node (lf 65368745) (lf 17342317787194) (lf 65368745) (lf 65368745)) (node (lf 58947) (lf 17620139024392) (lf 58947) (lf 58947)) (lf 31252031))) (node (node (node (lf 69127) (lf 199017) (lf 69127) (lf 69127)) (node (lf 14107824649) (lf 17067432538170) (lf 14107824649) (lf 14107824649)) (node (lf 26513989) (lf 15346490689544) (lf 26513989) (lf 26513989)) (node (lf 8742248285573288) (lf 67233908) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 35990280708) (lf 10878095997976) (lf 35990280708) (lf 35990280708)) (node (lf 62740135) (lf 7261195211407384) (lf 62740135) (lf 62740135)) (node (lf 31864494789) (lf 61980268) (lf 31864494789) (lf 31864494789)) (node (lf 15195230801) (lf 17623916009552) (lf 15195230801) (lf 15195230801))) (node (node (lf 76435) (lf 25814925347) (lf 76435) (lf 76435)) (node (lf 24742807700) (lf 8880639217540126) (lf 24742807700) (lf 24742807700)) (node (lf 111315) (lf 16247775352888) (lf 111315) (lf 111315)) (lf 17075645566134)) (node (node (lf 8329638934) (lf 14183643782220) (lf 8329638934) (lf 8329638934)) (node (lf 25684698795) (lf 17350639286392) (lf 25684698795) (lf 25684698795)) (node (lf 8530729332999330) (lf 67181582) (lf 8530729332999330) (lf 8530729332999330)) (lf 197891))) (node (node (node (lf 70153) (lf 199555) (lf 70153) (lf 70153)) (node (lf 24876765833) (lf 17070116892750) (lf 24876765833) (lf 24876765833)) (node (lf 60661447) (lf 15346491738124) (lf 60661447) (lf 60661447)) (node (lf 16806894181) (lf 17616925650982) (lf 16806894181) (lf 16806894181))) (node (node (lf 10611334667) (lf 16518886776856) (lf 10611334667) (lf 10611334667)) (node (lf 40818991656) (lf 6415121812836382) (lf 40818991656) (lf 40818991656)) (node (lf 7569900606534) (lf 34418280484) (lf 7569900606534) (lf 7569900606534)) (lf 32408720049)) (node (node (lf 48049811) (lf 12806293058614) (lf 48049811) (lf 48049811)) (node (lf 25683650215) (lf 7190141419416616) (lf 25683650215) (lf 25683650215)) (node (lf 56988313) (lf 16247776925758) (lf 56988313) (lf 56988313)) (lf 9024343486091480)) (node (node (lf 87715) (lf 13764334227480) (lf 87715) (lf 87715)) (node (lf 8740697631) (lf 8458017653690422) (lf 8740697631) (lf 8740697631)) (node (lf 64346853) (lf 27961892906) (lf 64346853) (lf 64346853)) (lf 208141)))) (node (node (node (node (lf 71303) (lf 204075) (lf 71303) (lf 71303)) (node (lf 60641959) (lf 13766481711144) (lf 60641959) (lf 60641959)) (node (lf 98881) (lf 8739905486232634) (lf 98881) (lf 98881)) (node (lf 119401) (lf 31723673656) (lf 119401) (lf 119401))) (node (node (lf 27022140041) (lf 26216570920) (lf 27022140041) (lf 27022140041)) (node (lf 8245948021818506) (lf 8737289582694424) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8177645701663940) (lf 29967808526) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8882986311862476) (lf 8390122004863024) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 19499129481) (lf 16514593382430) (lf 19499129481) (lf 19499129481)) (node (lf 25950507665) (lf 7049402587835422) (lf 25950507665) (lf 25950507665)) (node (lf 29663821) (lf 15352405205034) (lf 29663821) (lf 29663821)) (lf 16808995443)) (node (node (lf 12664958429320) (lf 14044994508858) (lf 12664958429320) (lf 12664958429320)) (node (lf 48590505) (lf 13768368099382) (lf 48590505) (lf 48590505)) (node (lf 8811378329097370) (lf 31711090696) (lf 8811378329097370) (lf 8811378329097370)) (lf 16807942717))) (node (node (node (lf 18098693) (lf 205117) (lf 18098693) (lf 18098693)) (node (lf 7661178377) (lf 13218604941366) (lf 7661178377) (lf 7661178377)) (node (lf 17618139967664) (lf 7262026287585352) (lf 17618139967664) (lf 17618139967664)) (node (lf 33481412265) (lf 31726819396) (lf 33481412265) (lf 33481412265))) (node (node (lf 44898955) (lf 27686640707) (lf 44898955) (lf 44898955)) (node (lf 46487207) (lf 8456776676568088) (lf 46487207) (lf 46487207)) (node (lf 14649955909) (lf 58543142) (lf 14649955909) (lf 14649955909)) (node (lf 63299303) (lf 17618542561342) (lf 63299303) (lf 63299303))) (node (node (lf 13380115) (lf 17065021599784) (lf 13380115) (lf 13380115)) (node (lf 32664022707) (lf 8738939655454750) (lf 32664022707) (lf 32664022707)) (node (lf 16520779501712) (lf 16797529073712) (lf 16520779501712) (lf 16520779501712)) (lf 31780467)) (node (node (lf 49102491) (lf 17068653080640) (lf 49102491) (lf 49102491)) (node (lf 33470902937) (lf 16518489366592) (lf 33470902937) (lf 33470902937)) (node (lf 124645) (lf 25538100236) (lf 124645) (lf 124645)) (lf 30989374))) (node (node (node (lf 10231303) (lf 209257) (lf 10231303) (lf 10231303)) (node (lf 24876765863) (lf 14182019800128) (lf 24876765863) (lf 24876765863)) (node (lf 27567426181) (lf 15348369744904) (lf 27567426181) (lf 27567426181)) (node (lf 28628555) (lf 17614509198372) (lf 28628555) (lf 28628555))) (node (node (lf 45423243) (lf 13424765463576) (lf 45423243) (lf 45423243)) (node (lf 50155151) (lf 7261744967225368) (lf 50155151) (lf 50155151)) (node (lf 31867640461) (lf 131295) (lf 31867640461) (lf 31867640461)) (node (lf 7780093186128) (lf 17623922301032) (lf 7780093186128) (lf 7780093186128))) (node (node (lf 76421) (lf 26888671267) (lf 76421) (lf 76421)) (node (lf 32797444244) (lf 12530074283048) (lf 32797444244) (lf 32797444244)) (node (lf 111255) (lf 34418290744) (lf 111255) (lf 111255)) (lf 16271337576)) (node (node (lf 25677344399) (lf 16520374444110) (lf 25677344399) (lf 25677344399)) (node (lf 17205419664538) (lf 7260786921075766) (lf 17205419664538) (lf 17205419664538)) (node (lf 27576901) (lf 67184660) (lf 27576901) (lf 27576901)) (lf 203659))) (node (node (node (lf 9804452357) (lf 26213893662) (lf 9804452357) (lf 9804452357)) (node (lf 8175442375036068) (lf 5921852599843864) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 102985) (lf 15348370793484) (lf 102985) (lf 102985)) (node (lf 12815647716463716) (lf 8315766725174314) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 38084235) (lf 13422887981086) (lf 38084235) (lf 38084235)) (node (lf 46488233) (lf 7189178004557854) (lf 46488233) (lf 46488233)) (node (lf 7569765075982) (lf 15349182918694) (lf 7569765075982) (lf 7569765075982)) (lf 34557252273)) (node (node (lf 6414433838244998) (lf 13770115551286) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8668024526163094) (lf 8878991292263464) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 38427) (lf 16797534316612) (lf 38427) (lf 38427)) (lf 9024343482937528)) (node (node (lf 20079519484450) (lf 17337747044376) (lf 20079519484450) (lf 20079519484450)) (node (lf 17071647) (lf 8880504999811126) (lf 17071647) (lf 17071647)) (node (lf 64342693) (lf 46168112) (lf 64342693) (lf 64342693)) (lf 206095))))) (node (node (node (node (node (lf 5639) (lf 202021) (lf 5639) (lf 5639)) (node (lf 60117669) (lf 13215383715870) (lf 60117669) (lf 60117669)) (node (lf 25954186935) (lf 7050093540704314) (lf 25954186935) (lf 25954186935)) (node (lf 27577895) (lf 67199024) (lf 27577895) (lf 27577895))) (node (node (lf 27015844487) (lf 33874049059) (lf 27015844487) (lf 27015844487)) (node (lf 20486199985162) (lf 7047752515075096) (lf 20486199985162) (lf 20486199985162)) (node (lf 14112033289) (lf 15350786721804) (lf 14112033289) (lf 14112033289)) (node (lf 34019333837) (lf 8175442357940272) (lf 34019333837) (lf 34019333837))) (node (node (lf 41755279) (lf 12803741611038) (lf 41755279) (lf 41755279)) (node (lf 46486161) (lf 12530071661598) (lf 46486161) (lf 46486161)) (node (lf 8389164252630158) (lf 15972892725286) (lf 8389164252630158) (lf 8389164252630158)) (lf 9023792654426288)) (node (node (lf 7656974857) (lf 16517131437622) (lf 7656974857) (lf 7656974857)) (node (lf 8739122713) (lf 8879266170172456) (lf 8739122713) (lf 8739122713)) (node (lf 113355) (lf 34420670056) (lf 113355) (lf 113355)) (lf 32831035))) (node (node (node (lf 99987) (lf 203057) (lf 99987) (lf 99987)) (node (lf 60640903) (lf 17339894528040) (lf 60640903) (lf 60640903)) (node (lf 8740436024) (lf 7261750335934528) (lf 8740436024) (lf 8740436024)) (node (lf 16267921993) (lf 54566972) (lf 16267921993) (lf 16267921993))) (node (node (lf 7048439726935172) (lf 24465409590) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31855040165) (lf 13767020679192) (lf 31855040165) (lf 31855040165)) (node (lf 8177645701662856) (lf 16247764342798) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8882986310277292) (lf 17620150034482) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 23794621065) (lf 26217631784) (lf 23794621065) (lf 23794621065)) (node (lf 91699) (lf 8878989950086174) (lf 91699) (lf 91699)) (node (lf 32401366729) (lf 15348380230704) (lf 32401366729) (lf 32401366729)) (lf 32828005)) (node (node (lf 14868143220872) (lf 17068651507770) (lf 14868143220872) (lf 14868143220872)) (node (lf 24878338713) (lf 17341780916278) (lf 24878338713) (lf 24878338713)) (node (lf 114335) (lf 17614233421832) (lf 114335) (lf 114335)) (lf 34560404205))) (node (node (node (lf 51712645) (lf 207763) (lf 51712645) (lf 51712645)) (node (lf 14105727525) (lf 17066895667254) (lf 14105727525) (lf 14105727525)) (node (lf 38467) (lf 8883531072729160) (lf 38467) (lf 38467)) (node (lf 33483510441) (lf 31998401616) (lf 33483510441) (lf 33483510441))) (node (node (lf 53302923) (lf 33328799864) (lf 53302923) (lf 53302923)) (node (lf 46485135) (lf 7190414149841944) (lf 46485135) (lf 46485135)) (node (lf 7432461128772) (lf 58552376) (lf 7432461128772) (lf 7432461128772)) (node (lf 123505) (lf 17623375990852) (lf 123505) (lf 123505))) (node (node (lf 7400970914441363) (lf 24472798774) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 47008405) (lf 8739489411272734) (lf 47008405) (lf 47008405)) (node (lf 59460) (lf 15972895871026) (lf 59460) (lf 59460)) (lf 61031)) (node (node (lf 57750676) (lf 14183106911304) (lf 57750676) (lf 57750676)) (node (lf 8471737883) (lf 17344196835400) (lf 8471737883) (lf 8471737883)) (node (lf 118467) (lf 6486037897437196) (lf 118467) (lf 118467)) (lf 34559353537))) (node (node (node (lf 52236935) (lf 201071) (lf 52236935) (lf 52236935)) (node (lf 31317118601) (lf 14183093541960) (lf 31317118601) (lf 31317118601)) (node (lf 15695472854148) (lf 15972884860936) (lf 15695472854148) (lf 15695472854148)) (node (lf 62248619) (lf 17616925126692) (lf 62248619) (lf 62248619))) (node (node (lf 53813901) (lf 13216056901656) (lf 53813901) (lf 53813901)) (node (lf 16380783056038) (lf 8739763483875352) (lf 16380783056038) (lf 16380783056038)) (node (lf 8318657665534092) (lf 29973575716) (lf 8318657665534092) (lf 8318657665534092)) (lf 32409246417)) (node (node (lf 8138259) (lf 32257400867) (lf 8138259) (lf 8138259)) (node (lf 4156024044676118) (lf 14179341737000) (lf 4156024044676118) (lf 4156024044676118)) (node (lf 126687) (lf 31733897276) (lf 126687) (lf 126687)) (lf 34559356601)) (node (node (lf 7824008685366414) (lf 17349571573872) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 42429610554) (lf 7190830493237302) (lf 42429610554) (lf 42429610554)) (node (lf 30722629) (lf 24739606566) (lf 30722629) (lf 30722629)) (lf 200969)))) (node (node (node (node (lf 34323) (lf 197927) (lf 34323) (lf 34323)) (node (lf 85543) (lf 16513918623774) (lf 85543) (lf 85543)) (node (lf 25954184863) (lf 8879680902955066) (lf 25954184863) (lf 25954184863)) (node (lf 64869095) (lf 27963990066) (lf 64869095) (lf 64869095))) (node (node (lf 20573393541) (lf 26212376600) (lf 20573393541) (lf 20573393541)) (node (lf 49109675) (lf 8736602387921944) (lf 49109675) (lf 49109675)) (node (lf 7157582170120) (lf 34418268172) (lf 7157582170120) (lf 7157582170120)) (node (lf 32408717997) (lf 17618538891312) (lf 32408717997) (lf 32408717997))) (node (node (lf 27824823947) (lf 13765120640542) (lf 27824823947) (lf 27824823947)) (node (lf 63267473) (lf 14041900161054) (lf 63267473) (lf 63267473)) (node (lf 21274189) (lf 34418281510) (lf 21274189) (lf 21274189)) (lf 31255155)) (node (node (lf 7522757640) (lf 17343528368182) (lf 7522757640) (lf 7522757640)) (node (lf 16255315481) (lf 8738940997632040) (lf 16255315481) (lf 16255315481)) (node (lf 128735) (lf 34422242926) (lf 128735) (lf 128735)) (lf 66451187))) (node (node (node (lf 5509637) (lf 197939) (lf 5509637) (lf 5509637)) (node (lf 6587436581) (lf 26888708168) (lf 6587436581) (lf 6587436581)) (node (lf 34544647865) (lf 8458293873776704) (lf 34544647865) (lf 34544647865)) (node (lf 16267907625) (lf 26356516926) (lf 16267907625) (lf 16267907625))) (node (node (lf 3938827) (lf 26221289530) (lf 3938827) (lf 3938827)) (node (lf 31856089741) (lf 17065555587096) (lf 31856089741) (lf 31856089741)) (node (lf 28089931) (lf 15346762271764) (lf 28089931) (lf 28089931)) (node (lf 29679207) (lf 17623372845112) (lf 29679207) (lf 29679207))) (node (node (lf 12114126772360) (lf 13424769657896) (lf 12114126772360) (lf 12114126772360)) (node (lf 5516420955310408722) (lf 8457052359783454) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 28105347729) (lf 14526162438192) (lf 28105347729) (lf 28105347729)) (lf 66448115)) (node (node (lf 15482395) (lf 13769684059712) (lf 15482395) (lf 15482395)) (node (lf 50688665) (lf 14181221833786) (lf 50688665) (lf 50688665)) (node (lf 54887) (lf 17615844040712) (lf 54887) (lf 54887)) (lf 17626208786652))) (node (node (node (lf 43330181) (lf 204131) (lf 43330181) (lf 43330181)) (node (lf 7663276553) (lf 14043775539258) (lf 7663276553) (lf 7663276553)) (node (lf 100933) (lf 15343537888264) (lf 100933) (lf 100933)) (node (lf 8742248285587624) (lf 67227752) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 18427023725572) (lf 33874059388) (lf 18427023725572) (lf 18427023725572)) (node (lf 62743183) (lf 8879264022688792) (lf 62743183) (lf 62743183)) (node (lf 7432461125644) (lf 55418960) (lf 7432461125644) (lf 7432461125644)) (node (lf 15195755089) (lf 8389851421921360) (lf 15195755089) (lf 15195755089))) (node (node (lf 18969802318852) (lf 25009669690) (lf 18969802318852) (lf 18969802318852)) (node (lf 64320165) (lf 8739764289181726) (lf 64320165) (lf 64320165)) (node (lf 36375) (lf 15350798256184) (lf 36375) (lf 36375)) (lf 65400503)) (node (node (lf 81439) (lf 17069324955720) (lf 81439) (lf 81439)) (node (lf 4296762070950954) (lf 16520368414798) (lf 4296762070950954) (lf 4296762070950954)) (node (lf 124611) (lf 17623361310732) (lf 124611) (lf 124611)) (lf 34560139456))) (node (node (node (lf 43855495) (lf 202101) (lf 43855495) (lf 43855495)) (node (lf 24874666633) (lf 14183630412876) (lf 24874666633) (lf 24874666633)) (node (lf 54366919) (lf 34418266120) (lf 54366919) (lf 54366919)) (node (lf 121453) (lf 8174891259944998) (lf 121453) (lf 121453))) (node (node (lf 53828237) (lf 14044985595928) (lf 53828237) (lf 53828237)) (node (lf 16380781481102) (lf 8882974874460184) (lf 16380781481102) (lf 16380781481102)) (node (lf 10622897679) (lf 16247770109988) (lf 10622897679) (lf 10622897679)) (lf 34557255377)) (node (node (lf 40185479) (lf 33868039804) (lf 40185479) (lf 40185479)) (node (lf 25684176551) (lf 6556822717099048) (lf 25684176551) (lf 25684176551)) (node (lf 126615) (lf 15350799829054) (lf 126615) (lf 126615)) (lf 34559349465)) (node (node (lf 26147) (lf 12527383637016) (lf 26147) (lf 26147)) (node (lf 42445340733) (lf 8879680366084150) (lf 42445340733) (lf 42445340733)) (node (lf 64344805) (lf 23935345706) (lf 64344805) (lf 64344805)) (lf 199949)))) (node (node (node (node (lf 75397) (lf 197931) (lf 75397) (lf 75397)) (node (lf 10351222038742022) (lf 12529531120680) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 50165407) (lf 8880230658773050) (lf 50165407) (lf 50165407)) (node (lf 64868007) (lf 26354944056) (lf 64868007) (lf 64868007))) (node (node (lf 27017941637) (lf 26213949470) (lf 27017941637) (lf 27017941637)) (node (lf 31586604683) (lf 6555858496933912) (lf 31586604683) (lf 31586604683)) (node (lf 31325522569) (lf 15347297571854) (lf 31325522569) (lf 31325522569)) (node (lf 34019330765) (lf 8319478382252080) (lf 34019330765) (lf 34019330765))) (node (node (lf 54337159) (lf 14040692201502) (lf 54337159) (lf 54337159)) (node (lf 25950509713) (lf 17340435068958) (lf 25950509713) (lf 25950509713)) (node (lf 29663823) (lf 29975148586) (lf 29663823) (lf 29663823)) (lf 65922739)) (node (node (lf 24870465161) (lf 13768902611002) (lf 24870465161) (lf 24870465161)) (node (lf 16255308313) (lf 8880503120762920) (lf 16255308313) (lf 16255308313)) (node (lf 128715) (lf 35682312) (lf 128715) (lf 128715)) (lf 65918651))) (node (node (node (lf 9705989) (lf 198973) (lf 9705989) (lf 9705989)) (node (lf 7663276583) (lf 33331159160) (lf 7663276583) (lf 7663276583)) (node (lf 17618139967664) (lf 8742242753765440) (lf 17618139967664) (lf 17618139967664)) (node (lf 32407670473) (lf 67206206) (lf 32407670473) (lf 32407670473))) (node (node (lf 19682827) (lf 26894737480) (lf 19682827) (lf 19682827)) (node (lf 16241464267916) (lf 7049401782529048) (lf 16241464267916) (lf 16241464267916)) (node (lf 54367883) (lf 15350788818964) (lf 54367883) (lf 54367883)) (node (lf 29150799) (lf 34414305340) (lf 29150799) (lf 29150799))) (node (node (lf 14317311564936) (lf 14044989790248) (lf 14317311564936) (lf 14317311564936)) (node (lf 49112723) (lf 7190827272011806) (lf 49112723) (lf 49112723)) (node (lf 14390073069712) (lf 15972895346736) (lf 14390073069712) (lf 14390073069712)) (lf 66448101)) (node (node (lf 95899) (lf 14182435036224) (lf 95899) (lf 95899)) (node (lf 65368729) (lf 13769710276672) (lf 65368729) (lf 65368729)) (node (lf 6381115388755739682) (lf 17623360262152) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 32042094))) (node (node (node (lf 3936775) (lf 201065) (lf 3936775) (lf 3936775)) (node (lf 24874667685) (lf 17342310447162) (lf 24874667685) (lf 24874667685)) (node (lf 26516037) (lf 15346759126024) (lf 26516037) (lf 26516037)) (node (lf 8742248285049000) (lf 6203878945082404) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 38083211) (lf 13421544225816) (lf 38083211) (lf 38083211)) (node (lf 50157199) (lf 8457463871340568) (lf 50157199) (lf 50157199)) (node (lf 28105345677) (lf 62504558) (lf 28105345677) (lf 28105345677)) (node (lf 15195230769) (lf 17624184446032) (lf 15195230769) (lf 15195230769))) (node (node (lf 40184453) (lf 25814976064) (lf 40184453) (lf 40184453)) (node (lf 32797451428) (lf 8742238190362654) (lf 32797451428) (lf 32797451428)) (node (lf 114393) (lf 16385214307384) (lf 114393) (lf 114393)) (lf 127609)) (node (node (lf 8329638926) (lf 16520106008652) (lf 8329638926) (lf 8329638926)) (node (lf 33737762475) (lf 6768205708162102) (lf 33737762475) (lf 33737762475)) (node (lf 117349) (lf 38828052) (lf 117349) (lf 117349)) (lf 199555))) (node (node (node (lf 5509485063) (lf 201607) (lf 5509485063) (lf 5509485063)) (node (lf 31321318057) (lf 17074680295536) (lf 31321318057) (lf 31321318057)) (node (lf 54365831) (lf 15346760174604) (lf 54365831) (lf 54365831)) (node (lf 16806894157) (lf 15965226039334) (lf 16806894157) (lf 16806894157))) (node (node (lf 10611334663) (lf 17068642594840) (lf 10611334663) (lf 10611334663)) (node (lf 20905770115624) (lf 6555859302240286) (lf 20905770115624) (lf 20905770115624)) (node (lf 5508180773902) (lf 15347303863334) (lf 5508180773902) (lf 5508180773902)) (lf 34557254353)) (node (node (lf 41758343) (lf 13425310200886) (lf 41758343) (lf 41758343)) (node (lf 6697699689188502) (lf 7260510164118568) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 65385113) (lf 16385215880254) (lf 65385113) (lf 65385113)) (lf 9024343486091448)) (node (node (lf 91811) (lf 14176651090968) (lf 91811) (lf 91811)) (node (lf 17071675) (lf 8739492632498230) (lf 17071675) (lf 17071675)) (node (lf 62245573) (lf 67195946) (lf 62245573) (lf 62245573)) (lf 197903)))) (node (node (node (node (lf 75399) (lf 207147) (lf 75399) (lf 75399)) (node (lf 24606232199) (lf 14041359620136) (lf 24606232199) (lf 24606232199)) (node (lf 8740698681) (lf 8742241948459066) (lf 8740698681) (lf 8740698681)) (node (lf 15194181193) (lf 31992110136) (lf 15194181193) (lf 15194181193))) (node (node (lf 27022144137) (lf 45172368) (lf 27022144137) (lf 27022144137)) (node (lf 23801976485) (lf 8878027072098328) (lf 23801976485) (lf 23801976485)) (node (lf 7614145052117128) (lf 15349981936654) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8882986311862444) (lf 17623907620912) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 23794622093) (lf 16518888349726) (lf 23794622093) (lf 23794622093)) (node (lf 32397157033) (lf 7190140077239326) (lf 32397157033) (lf 32397157033)) (node (lf 29663817) (lf 15972893773866) (lf 29663817) (lf 29663817)) (lf 31779443)) (node (node (lf 14863981684872) (lf 14182433463354) (lf 14863981684872) (lf 14863981684872)) (node (lf 48590489) (lf 14043246008374) (lf 48590489) (lf 48590489)) (node (lf 66435789) (lf 67178504) (lf 66435789) (lf 66435789)) (lf 16809257068))) (node (node (node (lf 18106885) (lf 208189) (lf 18106885) (lf 18106885)) (node (lf 14107824679) (lf 13768360759350) (lf 14107824679) (lf 14107824679)) (node (lf 34410426544) (lf 8880507415730248) (lf 34410426544) (lf 34410426544)) (node (lf 33483510501) (lf 31995255876) (lf 33483510501) (lf 33483510501))) (node (node (lf 53287563) (lf 27700043854) (lf 53287563) (lf 53287563)) (node (lf 50160299) (lf 8738251655375896) (lf 50160299) (lf 50160299)) (node (lf 10354461197) (lf 58545194) (lf 10354461197) (lf 10354461197)) (node (lf 63299279) (lf 17623374417982) (lf 63299279) (lf 63299279))) (node (node (lf 3439469275155) (lf 17068646789160) (lf 3439469275155) (lf 3439469275155)) (node (lf 8527424342803602) (lf 8879677144858654) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 108227) (lf 34418286640) (lf 108227) (lf 108227)) (lf 62071)) (node (node (lf 49100435) (lf 17343120734272) (lf 49100435) (lf 49100435)) (node (lf 8738943295639704) (lf 17068245184576) (lf 8738943295639704) (lf 8738943295639704)) (node (lf 117443) (lf 27954028556) (lf 117443) (lf 117443)) (lf 16405552190))) (node (node (node (lf 18632199) (lf 199021) (lf 18632199) (lf 18632199)) (node (lf 23800925833) (lf 16518482026560) (lf 23800925833) (lf 23800925833)) (node (lf 15695473642178) (lf 15349175054344) (lf 15695473642178) (lf 15695473642178)) (node (lf 28628523) (lf 6486041118662692) (lf 28628523) (lf 28628523))) (node (node (lf 53811851) (lf 12802238989848) (lf 53811851) (lf 53811851)) (node (lf 62750375) (lf 8458013627158552) (lf 62750375) (lf 62750375)) (node (lf 8318658068976836) (lf 15346766466084) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 7780093173808) (lf 17624996046952) (lf 7780093173808) (lf 7780093173808))) (node (node (lf 77335) (lf 26894751816) (lf 77335) (lf 77335)) (node (lf 93751) (lf 12804952192040) (lf 93751) (lf 93751)) (node (lf 108231) (lf 29981968444) (lf 108231) (lf 108231)) (lf 16271337528)) (node (node (lf 15277104901262) (lf 17070130262094) (lf 15277104901262) (lf 15277104901262)) (node (lf 17205419660442) (lf 8457055581008950) (lf 17205419660442) (lf 17205419660442)) (node (lf 27576869) (lf 23933772836) (lf 27576869) (lf 27576869)) (lf 204035))) (node (node (node (lf 9808654857) (lf 26216517667) (lf 9808654857) (lf 9808654857)) (node (lf 8174891678910600) (lf 11840996260888) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 9816541705) (lf 15349176102924) (lf 9816541705) (lf 9816541705)) (node (lf 12814822679300172) (lf 16240641865770) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 27821153931) (lf 23128259614) (lf 27821153931) (lf 27821153931)) (node (lf 50684589) (lf 7259546749259806) (lf 50684589) (lf 50684589)) (node (lf 32132931215) (lf 29974100006) (lf 32132931215) (lf 32132931215)) (lf 32407659185)) (node (node (lf 78361) (lf 14044993460278) (lf 78361) (lf 78361)) (node (lf 8668436978551958) (lf 6768203829113896) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 63003) (lf 16247781644368) (lf 63003) (lf 63003)) (lf 9024343214502072)) (node (node (lf 10280713976038404) (lf 11566116261918) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8471211551) (lf 8880642438765622) (lf 8471211551) (lf 8471211551)) (node (lf 60132005) (lf 25547537456) (lf 60132005) (lf 60132005)) (lf 208143))))) (node (node (node (node (node (lf 17927) (lf 204069) (lf 17927) (lf 17927)) (node (lf 45435525) (lf 13765139533854) (lf 45435525) (lf 45435525)) (node (lf 50691771) (lf 7190831030108218) (lf 50691771) (lf 50691771)) (node (lf 29150759) (lf 24742752306) (lf 29150759) (lf 29150759))) (node (node (lf 22722974343) (lf 20438861336) (lf 22722974343) (lf 22722974343)) (node (lf 20492646372898) (lf 7188490004479000) (lf 20492646372898) (lf 20492646372898)) (node (lf 7157582171204) (lf 15972885909516) (lf 7157582171204) (lf 7157582171204)) (node (lf 34019333805) (lf 14317294483504) (lf 34019333805) (lf 34019333805))) (node (node (lf 27824824975) (lf 13425303909406) (lf 27824824975) (lf 27824824975)) (node (lf 63267497) (lf 12804949570590) (lf 63267497) (lf 63267497)) (node (lf 8389164117101710) (lf 16247770634278) (lf 8389164117101710) (lf 8389164117101710)) (lf 9023792653377712)) (node (node (lf 3361220616) (lf 16518894641206) (lf 3361220616) (lf 3361220616)) (node (lf 16257413687) (lf 7050091124785192) (lf 16257413687) (lf 16257413687)) (node (lf 128733) (lf 16386969361516) (lf 128733) (lf 128733)) (lf 63091))) (node (node (node (lf 6836920372497540) (lf 204081) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31052353159) (lf 24472789046) (lf 31052353159) (lf 31052353159)) (node (lf 8740436016) (lf 8458018995867712) (lf 8740436016) (lf 8740436016)) (node (lf 16270021193) (lf 60870716) (lf 16270021193) (lf 16270021193))) (node (node (lf 7048439728771718) (lf 26220240950) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 31855040141) (lf 14041898588184) (lf 31855040141) (lf 31855040141)) (node (lf 104011) (lf 16385203297294) (lf 104011) (lf 104011)) (node (lf 122479) (lf 34408003640) (lf 122479) (lf 122479))) (node (node (lf 28089588361) (lf 12529507520547) (lf 28089588361) (lf 28089588361)) (node (lf 10770410849977362) (lf 6768202486936606) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 28105872017) (lf 15349185540144) (lf 28105872017) (lf 28105872017)) (lf 13097123769017444)) (node (node (lf 79387) (lf 17343529416762) (lf 79387) (lf 79387)) (node (lf 33468804777) (lf 13219149152314) (lf 33468804777) (lf 33468804777)) (node (lf 52837) (lf 6203875186985992) (lf 52837) (lf 52837)) (lf 9024618900871388))) (node (node (node (lf 39131781) (lf 197987) (lf 39131781) (lf 39131781)) (node (lf 7661177353) (lf 17341773576246) (lf 7661177353) (lf 7661177353)) (node (lf 101059) (lf 8880645391555660) (lf 101059) (lf 101059)) (node (lf 32407655081) (lf 32803711056) (lf 32407655081) (lf 32407655081))) (node (node (lf 7118946179815563) (lf 33323806787) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 62743207) (lf 7260782894543896) (lf 62743207) (lf 62743207)) (node (lf 5507912337420) (lf 114236) (lf 5507912337420) (lf 5507912337420)) (node (lf 15195757161) (lf 17623912863812) (lf 15195757161) (lf 15195757161))) (node (node (lf 76309) (lf 24472749622) (lf 76309) (lf 76309)) (node (lf 64317093) (lf 8880226900676638) (lf 64317093) (lf 64317093)) (node (lf 34836) (lf 16385212734514) (lf 34836) (lf 34836)) (lf 60983)) (node (node (lf 57750668) (lf 16519560749128) (lf 57750668) (lf 57750668)) (node (lf 8202774059) (lf 14183637752908) (lf 8202774059) (lf 8202774059)) (node (lf 118435) (lf 17615845089292) (lf 118435) (lf 118435)) (lf 34560143600))) (node (node (node (lf 39657095) (lf 205711) (lf 39657095) (lf 39657095)) (node (lf 24876765861) (lf 16519555768392) (lf 24876765861) (lf 24876765861)) (node (lf 101959) (lf 16247762769928) (lf 101959) (lf 101959)) (node (lf 62772907) (lf 7331840444631076) (lf 62772907) (lf 62772907))) (node (node (lf 27560059533) (lf 13426107645976) (lf 27560059533) (lf 27560059533)) (node (lf 16378902432910) (lf 8880500973279256) (lf 16378902432910) (lf 16378902432910)) (node (lf 8318658068973708) (lf 15349987703844) (lf 8318658068973708) (lf 8318658068973708)) (lf 34557255401)) (node (node (lf 14433815) (lf 32263460976) (lf 14433815) (lf 14433815)) (node (lf 4155611592281110) (lf 16515803963432) (lf 4155611592281110) (lf 4155611592281110)) (node (lf 114327) (lf 32002333756) (lf 114327) (lf 114327)) (lf 34559355625)) (node (node (lf 18979) (lf 17350645315704) (lf 18979) (lf 18979)) (node (lf 21732014455354) (lf 7261199237939254) (lf 21732014455354) (lf 21732014455354)) (node (lf 30722597) (lf 25544916006) (lf 30722597) (lf 30722597)) (lf 201993)))) (node (node (node (node (lf 4650039322884967428) (lf 200999) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 10347921624810502) (lf 17063674441758) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 50691743) (lf 7261749530628154) (lf 50691743) (lf 50691743)) (node (lf 61198023) (lf 67200050) (lf 61198023) (lf 61198023))) (node (node (lf 22720877189) (lf 21244167710) (lf 22720877189) (lf 22720877189)) (node (lf 45438603) (lf 8877339877325848) (lf 45438603) (lf 45438603)) (node (lf 31325523593) (lf 58530830) (lf 31325523593) (lf 31325523593)) (node (lf 34020383437) (lf 8177091625394224) (lf 34020383437) (lf 34020383437))) (node (node (lf 54337163) (lf 13765814292510) (lf 54337163) (lf 54337163)) (node (lf 25950509737) (lf 14179339115550) (lf 25950509737) (lf 25950509737)) (node (lf 15187877453) (lf 15348110221354) (lf 15187877453) (lf 15187877453)) (lf 30729779)) (node (node (lf 7522756616) (lf 13219146793018) (lf 7522756616) (lf 7522756616)) (node (lf 8739115545) (lf 8879678487035944) (lf 8739115545) (lf 8739115545)) (node (lf 114331) (lf 34423815796) (lf 114331) (lf 114331)) (lf 66451179))) (node (node (node (lf 9703941) (lf 199987) (lf 9703941) (lf 9703941)) (node (lf 7661178405) (lf 27425579084) (lf 7661178405) (lf 7661178405)) (node (lf 34544647857) (lf 8739768852584512) (lf 34544647857) (lf 34544647857)) (node (lf 6489413298765219880) (lf 27967135806) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 7084555) (lf 25812607040) (lf 7084555) (lf 7084555)) (node (lf 31855037069) (lf 17340433496088) (lf 31855037069) (lf 31855037069)) (node (lf 54368971) (lf 15347299144724) (lf 54368971) (lf 54368971)) (node (lf 15195754063) (lf 17624983463992) (lf 15195754063) (lf 15195754063))) (node (node (lf 14313150027912) (lf 13425306530856) (lf 14313150027912) (lf 14313150027912)) (node (lf 49114803) (lf 8738527338591262) (lf 49114803) (lf 49114803)) (node (lf 32401365649) (lf 15350796159024) (lf 32401365649) (lf 32401365649)) (lf 34022484709)) (node (node (lf 81563) (lf 13770118172736) (lf 81563) (lf 81563)) (node (lf 65372857) (lf 16517684060218) (lf 65372857) (lf 65372857)) (node (lf 52803) (lf 34395420680) (lf 52803) (lf 52803)) (lf 17419646130396))) (node (node (node (lf 51718789) (lf 207203) (lf 51718789) (lf 51718789)) (node (lf 14107828777) (lf 14181214493754) (lf 14107828777) (lf 14107828777)) (node (lf 20222533) (lf 15344343197704) (lf 20222533) (lf 20222533)) (node (lf 8460291869348008) (lf 32005741676) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 35990280714) (lf 10878087609368) (lf 35990280714) (lf 35990280714)) (node (lf 50157223) (lf 7050088977301528) (lf 50157223) (lf 50157223)) (node (lf 31863445133) (lf 58564688) (lf 31863445133) (lf 31863445133)) (node (lf 15195755057) (lf 8390126299830352) (lf 15195755057) (lf 15195755057))) (node (node (lf 40184467) (lf 25009620538) (lf 40184467) (lf 40184467)) (node (lf 64320149) (lf 8880501778585630) (lf 64320149) (lf 64320149)) (node (lf 60951) (lf 14527775154232) (lf 60951) (lf 60951)) (lf 64874167)) (node (node (lf 8463857167) (lf 17344194476104) (lf 8463857167) (lf 8463857167)) (node (lf 4296762070950938) (lf 17345002141774) (lf 4296762070950938) (lf 4296762070950938)) (node (lf 124579) (lf 24733315086) (lf 124579) (lf 124579)) (lf 34559090880))) (node (node (node (lf 52252295) (lf 205173) (lf 52252295) (lf 52252295)) (node (lf 31321313957) (lf 16520092639308) (lf 31321313957) (lf 31321313957)) (node (lf 60658375) (lf 15343538936844) (lf 60658375) (lf 60658375)) (node (lf 15195231821) (lf 17615851905062) (lf 15195231821) (lf 15195231821))) (node (node (lf 7189451020506244) (lf 14182424550424) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 90673) (lf 8883524630278168) (lf 90673) (lf 90673)) (node (lf 14918915599) (lf 16385209064484) (lf 14918915599) (lf 14918915599)) (lf 34557254377)) (node (node (lf 48050839) (lf 33868019779) (lf 48050839) (lf 48050839)) (node (lf 25684176535) (lf 6767928951204904) (lf 25684176535) (lf 25684176535)) (node (lf 8670640303869078) (lf 15352410447934) (lf 8670640303869078) (lf 8670640303869078)) (lf 34559349433)) (node (node (lf 84643) (lf 12802261546008) (lf 84643) (lf 84643)) (node (lf 97855) (lf 7191380249055286) (lf 97855) (lf 97855)) (node (lf 61196997) (lf 24740655146) (lf 61196997) (lf 61196997)) (lf 203021)))) (node (node (node (node (lf 83589) (lf 199979) (lf 83589) (lf 83589)) (node (lf 48059047) (lf 12804409029672) (lf 48059047) (lf 48059047)) (node (lf 50163359) (lf 8739768047278138) (lf 50163359) (lf 50163359)) (node (lf 60657319) (lf 27965562936) (lf 60657319) (lf 60657319))) (node (node (lf 22722978441) (lf 22591381544) (lf 22722978441) (lf 22722978441)) (node (lf 49108619) (lf 6766964731039768) (lf 49108619) (lf 49108619)) (node (lf 29180138121) (lf 15348102881294) (lf 29180138121) (lf 29180138121)) (node (lf 34019330733) (lf 8389847126954032) (lf 34019330733) (lf 34019330733))) (node (node (lf 54345359) (lf 14044987168798) (lf 54345359) (lf 54345359)) (node (lf 32397157037) (lf 6556821374921758) (lf 32397157037) (lf 32397157037)) (node (lf 21273161) (lf 15349989276714) (lf 21273161) (lf 21273161)) (lf 8813030826419378)) (node (node (lf 24870464137) (lf 13768878753338) (lf 24870464137) (lf 24870464137)) (node (lf 10985779033828392) (lf 12806295417910) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 104091) (lf 27952979976) (lf 104091) (lf 104091)) (lf 17351060346042))) (node (node (node (lf 18094597) (lf 199997) (lf 18094597) (lf 18094597)) (node (lf 6587436553) (lf 33868030076) (lf 6587436553) (lf 6587436553)) (node (lf 34410429624) (lf 8882980243169344) (lf 34410429624) (lf 34410429624)) (node (lf 32407670441) (lf 27968708676) (lf 32407670441) (lf 32407670441))) (node (node (lf 37558923) (lf 27418204227) (lf 37558923) (lf 37558923)) (node (lf 16241060825228) (lf 7190139271932952) (lf 16241060825228) (lf 16241060825228)) (node (lf 8247326714725514) (lf 15972888006676) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 12885191691914318) (lf 34420609084) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 14317311563912) (lf 14182428744744) (lf 14317311563912) (lf 14317311563912)) (node (lf 63796915) (lf 7261196016713758) (lf 63796915) (lf 63796915)) (node (lf 16520780028048) (lf 16247773255728) (lf 16520780028048) (lf 16520780028048)) (lf 17350658483428)) (node (node (lf 41760403) (lf 16518487007296) (lf 41760403) (lf 41760403)) (node (lf 25952604825) (lf 14044588185664) (lf 25952604825) (lf 25952604825)) (node (lf 118501) (lf 17623897135112) (lf 118501) (lf 118501)) (lf 32042046))) (node (node (node (lf 10228231) (lf 202089) (lf 10228231) (lf 10228231)) (node (lf 22726658697) (lf 13769702936640) (lf 22726658697) (lf 22726658697)) (node (lf 20220421) (lf 15347295998984) (lf 20220421) (lf 20220421)) (node (lf 120427) (lf 6485353923890212) (lf 120427) (lf 120427))) (node (node (lf 23257750155) (lf 26217623576) (lf 23257750155) (lf 23257750155)) (node (lf 62750379) (lf 8738938850148376) (lf 62750379) (lf 62750379)) (node (lf 31864494733) (lf 64077428) (lf 31864494733) (lf 31864494733)) (node (lf 15195218481) (lf 8390129521055848) (lf 15195218481) (lf 15195218481))) (node (node (lf 78485) (lf 25814926912) (lf 78485) (lf 78485)) (node (lf 32797451412) (lf 8882975679766558) (lf 32797451412) (lf 32797451412)) (node (lf 111303) (lf 16797531170872) (lf 111303) (lf 111303)) (lf 16271600185)) (node (node (lf 8329636878) (lf 17069861826636) (lf 8329636878) (lf 8329636878)) (node (lf 13081846043802) (lf 7049680686969910) (lf 13081846043802) (lf 13081846043802)) (node (lf 28627557) (lf 27956125716) (lf 28627557) (lf 28627557)) (lf 199939))) (node (node (node (lf 9804452359) (lf 42803267) (lf 9804452359) (lf 9804452359)) (node (lf 31321313929) (lf 17349558204528) (lf 31321313929) (lf 31321313929)) (node (lf 60657287) (lf 15347297047564) (lf 60657287) (lf 60657287)) (node (lf 16805841485) (lf 7331840713066534) (lf 16805841485) (lf 16805841485))) (node (node (lf 18564731638790) (lf 17339225536536) (lf 18564731638790) (lf 18564731638790)) (node (lf 40831574568) (lf 6766965536346142) (lf 40831574568) (lf 40831574568)) (node (lf 7569900606478) (lf 15348109172774) (lf 7569900606478) (lf 7569900606478)) (lf 34557254321)) (node (node (lf 48053911) (lf 13218609922102) (lf 48053911) (lf 48053911)) (node (lf 8668436978558118) (lf 8456778824051752) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 33342984344) (lf 16797532743742) (lf 33342984344) (lf 33342984344)) (lf 9024343486083256)) (node (node (lf 84517) (lf 16513113317400) (lf 84517) (lf 84517)) (node (lf 8740695583) (lf 8880230121902134) (lf 8740695583) (lf 8740695583)) (node (lf 62245541) (lf 23936918576) (lf 62245541) (lf 62245541)) (lf 200975)))) (node (node (node (node (lf 99975) (lf 208171) (lf 99975) (lf 99975)) (node (lf 31052354215) (lf 14178798574632) (lf 31052354215) (lf 31052354215)) (node (lf 8740698673) (lf 8882979437862970) (lf 8740698673) (lf 8740698673)) (node (lf 16267923017) (lf 67203128) (lf 16267923017) (lf 16267923017))) (node (node (lf 5921439234722948) (lf 51206288) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 23801976461) (lf 12530070088728) (lf 23801976461) (lf 23801976461)) (node (lf 8177095005538440) (lf 15350787246094) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8460567284127916) (lf 17624981366832) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 28089589389) (lf 17068644167710) (lf 28089589389) (lf 28089589389)) (node (lf 32392958609) (lf 7260508821941278) (lf 32392958609) (lf 32392958609)) (node (lf 28105874121) (lf 16247771682858) (lf 28105874121) (lf 28105874121)) (lf 32828019)) (node (node (lf 14868143221908) (lf 16518895689786) (lf 14868143221908) (lf 14868143221908)) (node (lf 65368759) (lf 14180684962870) (lf 65368759) (lf 65368759)) (node (lf 113357) (lf 5851894024521736) (lf 113357) (lf 113357)) (lf 16809257020))) (node (node (node (lf 37032581) (lf 209815) (lf 37032581) (lf 37032581)) (node (lf 14103629321) (lf 14043238668342) (lf 14103629321) (lf 14103629321)) (node (lf 99907) (lf 8739907365280840) (lf 99907) (lf 99907)) (node (lf 32407669417) (lf 67209284) (lf 32407669417) (lf 32407669417))) (node (node (lf 40705675) (lf 32255058032) (lf 40705675) (lf 40705675)) (node (lf 46487183) (lf 8878989144779800) (lf 46487183) (lf 46487183)) (node (lf 14651005509) (lf 58548272) (lf 14651005509) (lf 14651005509)) (node (lf 62772943) (lf 17623911290942) (lf 62772943) (lf 62772943))) (node (node (lf 39660179) (lf 17339899508776) (lf 39660179) (lf 39660179)) (node (lf 48588453) (lf 7191377027829790) (lf 48588453) (lf 48588453)) (node (lf 124627) (lf 15349186064434) (lf 124627) (lf 124627)) (lf 31780455)) (node (node (lf 49100427) (lf 17343530989632) (lf 49100427) (lf 49100427)) (node (lf 95803) (lf 17343123093568) (lf 95803) (lf 95803)) (node (lf 117411) (lf 67180556) (lf 117411) (lf 117411)) (lf 34560406257))) (node (node (node (lf 37556871) (lf 200045) (lf 37556871) (lf 37556871)) (node (lf 31319216807) (lf 17068237844544) (lf 31319216807) (lf 31319216807)) (node (lf 14045668541572) (lf 29966235656) (lf 14045668541572) (lf 14045668541572)) (node (lf 29152811) (lf 8174890991509540) (lf 29152811) (lf 29152811))) (node (node (lf 38083205) (lf 12803740038168) (lf 38083205) (lf 38083205)) (node (lf 62738063) (lf 8739488605966360) (lf 62738063) (lf 62738063)) (node (lf 7754883078391948) (lf 15348108648484) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 7779823689776) (lf 17624997095532) (lf 7779823689776) (lf 7779823689776))) (node (node (lf 8139287) (lf 27425544227) (lf 8139287) (lf 8139287)) (node (lf 8470687283) (lf 13217269055528) (lf 8470687283) (lf 8470687283)) (node (lf 126675) (lf 28374507580) (lf 126675) (lf 126675)) (lf 16271331384)) (node (node (lf 15281266963606) (lf 17345008171086) (lf 15281266963606) (lf 15281266963606)) (node (lf 17205014647962) (lf 8738530559816758) (lf 17205014647962) (lf 17205014647962)) (node (lf 30726757) (lf 27960320036) (lf 30726757) (lf 30726757)) (lf 206083))) (node (node (node (lf 9293627404848132) (lf 26220194851) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8175442375036040) (lf 6414433812757528) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 14112034313) (lf 29967284236) (lf 14112034313) (lf 14112034313)) (node (lf 12815647313021004) (lf 8316591358901290) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 21378702983) (lf 26217626654) (lf 21378702983) (lf 21378702983)) (node (lf 46488209) (lf 8455815409192990) (lf 46488209) (lf 46488209)) (node (lf 8389164252632262) (lf 15349988228134) (lf 8389164252632262) (lf 8389164252632262)) (lf 34557239985)) (node (node (lf 3361483273) (lf 14182432414774) (lf 3361483273) (lf 3361483273)) (node (lf 8668436843023510) (lf 7049678807921704) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 32019482) (lf 16248993536104) (lf 32019482) (lf 32019482)) (lf 128635)) (node (node (lf 20079518696452) (lf 23126941726) (lf 20079518696452) (lf 20079518696452)) (node (lf 16545335) (lf 8742241411588150) (lf 16545335) (lf 16545335)) (node (lf 118375) (lf 27963465776) (lf 118375) (lf 118375)) (lf 202005))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d34c7b3198c7a3c68f557eddfb65af5feb2948a097eddc6270f9fea548870a5ad9fb657887f60af9f3271a88225ae5fb77189c3e7fa95221c296b620b9fb57fadc623b48aea3bb8ada3d3c2ae0cf4c7b31e8f4e2e95fe72a6830d5b2cb4a3a38f6e3da87de1ff8d625ae96ca0dd822e0f05fe3207886d7f7c89e71b4f4f3408f1e3d35dd72d288127755fdb0af83a57f5c65e3a688221bc5fd320a96b97f3c8267755fcb2019c65718c75e7185fc72cc8f557f0ccea76f5fbf3a58e922e95c677199f417eecb423c88f55718d6be71895e27ef87f67d69c672be8179718dfba3b78b4a5af87023b48eaa7f09dca0bb96b61fc9f5a7199c623c08f0e3c5884a2ec87d63939072436d0e24365fc320a96ba3c59f5a7efc73e5ad5fbb5af9fb620a96ba3c59f5a20b96b57edcb4a7729c6a0bb87f25ad5f0b2d2882a7c25fb30b187fa7cb5faf28d8a2e5b38c865b05fab0838a017e9c1ca2cf8a4625789bd7e8c2ce7cc5bfb70988466fe5f9f25389c97e6c73e3bb41530af9f31053c14e0088151788cc162f59e21395ce563998ba57e5c65e1eb5f9319787b57c9caea0cf4ed33b49f25206cb4a20682ee0ef4ed33b496ba38c9f7a5af8f163cf875e7e395e20d78f3a2a48a8a0a3838a2cf96c6227897633a96c22bf96ce2b88c861e28f8a3db8e723bd5f8f3c59f8b2009f870d69f217e0c1020469e197dfcaea7c65f7b1f19f0d580c2ea5805f730dc81f20ee4ed37c98ed25789f7238c8e667d996b62a4828e19792460da8c2e2c39f7720887b530bc39230b86a57d1df460c45f733b495e2398873e5b59f665ad5f6f2b88c863bd5f6b0b482da0135f673c09f417d8cb3a3478f597d7ce9a0bb865e1cf86f17d6ce8e1fc8f6d3b4c37638c8ed25b58b427d5ca927d1c28e0e24ed37d18b4a7c2952277582ee5ad8ed25af8e8e0dd83c23c0822e5b29f5621b88721a1857e1eb5f573e296ce7d4cd623da4ed31c287f271a8ed27095f473c09f457d3ce8e3db5f4b0ab83897d1c7de2098f6e3a396b57d0ce8e2018f6d7cfc5322e95f3b20982ee7755f370aa829e0135f331f99f2f0d683a57cacaea1dd9f1d7c9ce625b55f2378183a57c7c2d60cf5f1b0b7833d7c5c65e1bc5f133948e5e2e95f0f3c08f3d7c2c2d677543fb01e83f97c1c7260c6501b03f901a4398fc530bc0921054c2b30b8c2a2b740df0f88c2e0375f031488ba57bfcbd63265efb2f68c997bdcbd634f5ef3023804d7baccca05d854e14d50c717990c6401502f32f9ee92d3c0b60f3902e1098b4e2d683f67b69ee940bc3ce406901e43990ea400902e0fd8b527ba5eef43390757bac1661445ee73a69ee32b88c923bc5edf2d08f557b6d02a400508342290817b5de9640043ff0f383fd26dc99e26d8b357b4cf3633d5ecf3639ea17b2c8e2013500b0f381661429032438900a0ff5ebb0599eb9771ccbe7715ec740190c617a5ec30f38bce0fd5ebf05681957aec3ce1425e233708c9d037c0de1144efb0279e213baceea2ac8ef97add04a42bd0e242b437f0df837a0135e730f5878620f9e717acc84617a4fdb43a8fd93e9cfa60074faf3eb801d3ffcffe43890717abcc027aacd9e31748cb22389b22325ea741890e240c5ea332c8c0233d8b6a42e90e64234f533d48b0e3d85e9f0198195035c0d62b75e9b22388c9437d0ce4375e6f79b87cd431d0ea4114fc33f090c57a5d0e64065e9316f8e05408cc163b38c993edcfb640850a32da8fc24285e8f32e850d7a2d01a4399041113cba6013844e2e9804e3a89e870bc86f97a0d04217b5e7f407905b43a902d3eacfaa4165e7b09d864d3eacfaa41a87c979dc36a1ed5e7305887ca1429e6f40a906979ac60e18596bd799d02a3f55e6322380a22fe88c5108c3d2108502b4399029417d01e43a905d273ce9a1bd8ab63bc49c32738b0a2705e5f78683913f8d08a3f85e5b05881a1795c3de0288bfa1055e534389009793cbc601c83fd352cfb64258b69350cd422dc8d49792c7221c387265495e471c5872a5595e4302b8c0a10957875b48c565e15e3f10382b61ad418b0d9818a2cd5e3b3898bda39b5e371d5887978cce7a3af4cab32a95f25a28c525a1560307f9e2d32accaa5808c4e57f4cab3158c5a5aa4ca732a8b6e3295b4711c845a6d15e2f0d783b977dcb4677d5a5b6979a5a2b7590364099062b75e2b1ef9e273ca8f262e95de377883ca252c372013493f2528aae24f5e232238bf22325e1f2b98341786c3620d9804d785cae60d15e130dc818d783c9522635e0b25a8a0d781ca9e3db5e032d188da2578a3e2805dff3c89dfb14687b977dc8da2825df33c88f5d77bcb420e55deb1d48aea0d147b30d683a90d2cb1a3c78ade3a88ba50cdc34a2ad83351ebc7b22cc87ad779ccba33d5de30b8836e0f25ddf2e08b6e34ac1ca0718d3d342cd0a34a8ba5776cd0e34b8ba5775c3760ef5dd31c68eb9773c7ee05e5dcb0d783bd05ec2ce0e9417305c817a2cd5dc70f587861435dc30f383f9) (ReplayFast.packedGroup 6 0x413c07e04f434b0d2a1463b495465de872a41390765dfa0d2757504f5de95463b4904e5de90772d095464aa92b239e8c4258494560d78ab62aa96020e29f7281d4c430af9f8e578974e1f788060daa05a5cc434b3b495465dea1460d28c42413d77e8348fa1310d546851834a5de8f9e39e8d8a3cc8ed2551872a4a992ae3ae8ebe38e8e463109c221f6907241d90e243390964138b6a3c48f6a7a89c3637b85f26fc434b3b4977a1ca834a5dfa126757d77a3b497763149d5a5df8e427578bda39b8b863265fab2c28b3e7ea976e2869771849ced2834c72a3908a8a3ae8ec22268a9e30d831a039a12624f434b0d297796accf1683b8f6e5cc82ee834434b3b4872a0d297763d8cc5278c434b2d0872a4aa92b26ac8ada2af8ad239c8f623ae8e327ee8f565d38f1a0d29fb65cc5ab32d0872a6ad92aa4ac8e7a6ac8f623ae8e327ee8f565d3a10a7e39fb623796125cc82ee2b761475da977a551a0ce3b44f633448e6a3d861437fe838e0a982b606a804d84fcb462368add84ecf023e68f3e321a13738c8ef184cc33e0cd8ada0398ef230d89197dccb4a7dc491f2478add84bc89e5db612b2f88c9d7f5c76a0b79fd507fe0ce5da41f307c81fe01361272989455833c72a03e8c5a83361231c5a11f3a08eb9846c0fa0c66117288a0c9844ce623bb610f3168ebd842cf1e3c68ba5841cb12840cb323d760ff2e99f123a48ee583dcd1283d60fb03e9459833e0ce0c660f73408ba583cc2d604c8339418d0e24185f9b3a68e627e660ef3c5a0eb1ff9f4d839ce621da8ee97e7cdb62798cda7e75fab2d288da2939fa9838c716837ce823af60db0839771835ca1a316889e234890d834cb4a1f7820a0f160cf2a78ebd5e0cc523169781832c8d224560ab3d786aa1ab809a82a60c71788851830c89e2435e0328d8a3a28a976e5da9e025dc60bf1fda0bb39ea0b70af95e13efc01e4228fbd82cc2be0c460af1868a6209a60ab2fb8415829c82281660a30a38a91827ce723a08ade0b79731826cad60ce60973c88e623d560932ad8ada3bb608f39a8f5d822cb8a01360870b58b4a0ee83460cf81f28215f633df9f61821c2a281060832929df581fc7e6212607b20083a581dc2a681cc2b6013606f2d282ee0dd83c981acf861858869819c36a81656bb07583915adcf023db55e30e98afa3db4c2f30b86ae2fd86a5491c65e1bbc7ae15d86eb1ba8ada1bb4ed349196b67eb95e23b49f8e5ae4ed349196b63b4880a81987325b3886e1858f8d819d2460da96b6818c80a816cf227e45fcf2c38b121ed5f3b3908a915b4c95e29d56c32d29f395afc28e548c36a0e254273909f79491d6be7f395e249195220af94267cc96b9509dfce578924654882be5af8ed25b487265b0924b0da9f45491d6b6491924a1ce82ae81683360d983628109425817c2de1ce8f4d816d6c27d25fcf5ad8b4a0bb9fce77296ba3b496d2813c7de5b5ce7a5b1cf163db56c35af8ed25b48b422cf96d65b18e422a2889e5b0a04e548a0571c9a05339e8eb9813ced25b48e422a4828e5ad82de2b9873a0cf604b197873a1ab60430468102013603b3e19ff719088795ade04a5788ed25b496b63a0a03a8109ff580ed6b680e96d63b496d23a08b3e5b18e422a28a927748eba227828e54887025b0833604c9425812c35e3b496d25ad8e828129ff70e29ff60ab9dd2548604b3b496d280e96d65ad8e822cf96c63908a8a2a48eba774889e0a3870254896c20b58ae60cf60472278a897fde03a7fd96d580eced25b48b425ada03a57882ce810838a0a3a00280b9521810d6b6201834e05e603f1a7838980eced25b48b425ad835e808838a548a0370a3a0330b1a02f1c683117f4cb420ab875a7f4833609283957e0df820cd602b0aba0270da9ff9808cb420d79f49807c8d22a8601b19286c9805de561ad60130da8831803c28e0c4600b3908eb9801c36a7d260030ab9ff97ffc7c62125ffb2d083897fdced239096d17fcc80605e5fef1d683357f4c75a21e5fb73a08f167e2c7fe3db5c6308283c15b2cc4e3af4ed37ed8ed23e096d63c096ca5789c627d096b67e296ba5b3861250956cf20288655b2dfb63b48f825b58f023e296ce5b296b67ebc35e2065f3f2089f15777de2620887b61ee86767cf5c673088c9d3b4d6be7f495e21fd9c665ad9fee54882be3b48ab67cc96ba2088e9a7189f153b4dfd25789fee54882be7ed96be1fd9c665ad8e9a7188ed23bc9dde5b58f9a3c08df23218df65b083ae3db81e22a5942630d826609a81ca03996c67eb891578ac1720135ddf5af9fd257887f65099fb63df9c665ad8e9a7188ed23bc92464929dde5ae8f167e15ddf2d0836a3c8838e3d781ca7778bd634f8cca1979e297fbdfd257896be1fd9c665ad9c620ab9f7d7f4cb4a7f49fe30bb882e7725fd35af9c625ad87f27fb95221c29f5a7098f167f45fb77ed9c627f895e27fc96b67e3886e20296b97fcdfe27f295e17f8dfb67189fe17fbdc622ba82d6)) (q (ReplayFast.packedGroup 6 0x312e18a3f2a1825de81fe1159c2e6cb84ee13684e604d9c826ef9bfe5da8c4a01c8c4e7b19dc1864c95227a618f0d79ff9859cbba7704fcb860977a3f296120d7a166862d54607f9c2e0c482c61cd9731859d54607f828e70b87367fe9732858977d3f2e1825de954607f82be70b83121cd97323a0a1662a881ca06f80b25db8fca22788f622f9c6d861c2e20a261332a3889a22e840a5db976a2cf81ca7e989be84c825e5dc894e07889e9860c1fe1d99c2d85fcfbe424617b3af88fe2a8617710b86f97a1c43a7a15b6710b84fd337d77a5df8e422a2889e5da8a623e89b65235c8d64238cde3558db585cccce14d616f5de977e85ace4281461670a382be858977e2d083920d3836a0e987fa5d361633909dd1415d0a24155feb3138ec1743c95227950531a284b21bd4fcb551805a0af81fe11592ae4a99fea03f83563f28fd20e9906e41487fa1f285e61829d0d857c42e84ec65e1ba4ad32b48ef184dc20a7d5613323388d25dc820e2578a0184bc42e1ba48bb226889e5da840b324893d101c1fe1d9819a1408c922f788b9066c40a1019e9903bd5460af89722cf8a5a2918a5e5da97725dd80ee03d88d285281e60668a8e226890a3589f9d6e2c3527f6419b07f845655192ae4a9830a0a48fa61d98fd6410819a1799b89849c1927835b93551a1265da80f603b80e60af81fe25c81ca6e48a8e22688fa7e9977285281e218282616e4d5460af81fe4ab92a60c282921d99b920698fde3ec835605683a1849c0e655182be07f84564ab92a623d8ae2324a146251893e5dc88ce226a14a2a381e607a9feb016829203f8fae3f25e8f3538a0979ec0ca2b75e4f0b9804d791ccea2625e433cca139778caea84c4c433df8c416d1cb4a77847b320087b143acb467fa43fb2f483f9439c72279150e311b9b45435c3da79e50d311f9e4142fc3d67a350b70f39e4d107c3d2107465b0f68659194c3da19446570f68655193c3da19344270f4842510ac3d210a45130f58511142c3d6142450f0f5850d145c3d614548b322088b10fdc3ce0fd43f30f383f13ecd0e23ec4fcf4388fcd3eed0ea3ee4faf43a8fad427d0ea435506f43a906d401d0ea401509b43a90bd41fd07e434508b41f90b5421d07e4214ff74228ff53f4d08a3f4508f439908d3e9d0e63e94feb4398fe92dad09a2da508f4238b69424d09e2da4fbb4248b69007cfba0074fb33ec801d83cc35a81e606f0d79fe30b583bd774ce827745fab2b9a0f17dfc7527df502f0f5902d7b9c74e7b956032d2960178bcb4a78b5e0b2d19e0922ec88e22e48c722388c538bca7e38b428b2a08289105c3de10544530f8845125bc89625b48bf22388bd230c88e2304a032d18a0123cc89223c45370f98535281cb4628149ff2d189fd282cb462824a0f2d18a0d19ec3ea19e5deb0b79de90f1cb4a0f143bb2d283b90efcb4a0ef5f57209a06d7bac3e67ba5e5706f81aa780c04e7cd82d20ce5dcb7809775756c08a26f55e32b88c863bc4c2f072838d07fe12607f954630b945531ec2ee20b83cb2d283c9310cb423988c7a3ba4c2f310976a3b480fa5789c3e1c4973230b96122d2835e0bb83ba6ce820e09197722889c9130bced203e82be0c3828e30b9ccb7e3974d578ced2578977603e8f7e5df9cca0c6830e1c4828e5cc8c2e5d39f8e5849ce72d29fe130bd2aa0da865e1ab8c2e38c8b3e84b8a89732c2ba2a782be5ad96121f79c632d29dc9578c0fa28e8c56245891a234889a5dc9fa684b4c433b492aa2b88c423218a625788ef62b48e9a3a5894624d97320429e561c484527329d5a1199ce5578ca623218f7e5df8ae23b492aa4ac95e21c497323a68ef238c8e662a48a8a0a3889a24d893e238812278684161a9866201381aa0e055e33c08ae257896120d79c6270b97327ea8e9a84d9f55578cae20af95e20c697320398e9a24f8ef2226a0db38c8a89310cc425dd8ae23b49c3e1c497323a68eee3bd8e322f68c722a4830a85796122d2a0da0bb9c926ce824678b615f4aa92b27e3974e0da9ddd82ac7de7f64c435dda0aa5848b4a3e68c425cc82ee5b09e2e772974e08387de3c59772856cd623dc5c373508cea70d60ab4aa82be856977e2d09f8e5d38f225789732398865e82a55e33a38806578615b3cc8f99855ca5229797725db88d2854c89e244614f2d2960206a823601382e278b5c632d28e8e3db87de7185b6f2cfa14d6d9d7765df9b66296976e3508cea6db612707f9d5f757a125853c1ca0e161275df873e5cca126515614b0e88af627a61472368a4e2515e0328a9e020849771836ca2a8369e01849ce8e83b9f665ad974e58487de0dda0d32d29c6181dc95e2715f2f0af9f2d757dd5e5515ea37dc804d425d6c24255d5f1cf97325158c433a3a0ee310974e58490cf08283c30dd882a0d2cb4a0f041ff5518ed25de834a433977e07f872a390a0d25dd9ab33148ec1433c77a5de954639e8c425848b4a0bb94567728826425dab25d350771118c31) (ReplayFast.packedGroup 6 0x21a621f31da109886cf82825621714ba213110804d1bbc7321bb61f387c87c97c5cab62ac880a7c5605b0dda059883c42e13d60630daa06110cc43213c46ef202865e1bb8869882d09242088b1881c5321ee46cf0b183120c6828e03986ae13f864a10686cd862c35a8626203205886987fc7563b461fb3228ee987dc37208683b923cc8f22b761f3352907187bc7620cd61eb23689fd879caf226461e304c8335877c9522bf61db297a1dd875ce9238b61ab02588bd5decada0cf49c72cb89c55dbc8d274340ef86a80ed5dac206013574f2cf81ca7e9895e584c8c62fa89c5515c3ca4aac216088804d03bd2aa5da80ee515976e28b889e2a296125dea1d60cd80e62468c5a3ac8ed204988be70a57332d0a1d9584d61203b9f7e5cc8b425d361df07289c55d3e0ee548974d876e1027fe61d703b87621ce8ed25cc977f316a0e1584d2aa5da977e515976e22796122a25457515a1d30728b3e0e54eaf290895e3ab61cf2cf9e1a0e2561303b8e425de8aea7df876a0cf97320b59f6658461cb35e90e9871c12e0cd61c30b59f725809f3586fc67638b61bb3a396b586dcc822e961b338c9fb986bcbfa7a661a77209bd21199bbd78ec6a678e86b5827c2ae86952ab4aa9455780c7fa0d681794acc2da78052ab03b8ae64aa92b204ca1ae5dea09e5df8b4286a833a0b69e560e5609f39080ee7ce828e0ce83362b08ace2b587028278eb986bc0ee04ca1a686ac2ae03b61a71da8335868c89e783619f03184f5866c89e2a361973538f69862c8027f661833a38f6985bcd7a27f61570899e2d851c16e07761330bb882e0ef60a70bb9e2d7f9c91a2458a867f9607b2648af23ce401f7bb801d7d4ca9a0c65ec707883c97a1c36a3c88cc5793cf02772ce7a7d44cc73d68f562cd8be63318d3d757ce328285ccb33681922665c373c08f696e4c73685d5b3720ba1756c8ce9e1998e2d5ddcaf23da577305c81dd551c36a82952af3c092a739e8f691f6c08205042e70b987d93f2c1ba3f24ce73398f3903bc0ee515509739e8f6d419c71a83750572368a013f3c89e2b44fcb25989bd22dc2c61c68319102cc5e3ee90a907fc2f279340ef03b8a1207f88b618f840a5db8a2e286976a5dc81363f1c21209a4d430a38391337de9a2fa8bf23d7440b03b8cde5da8a225dc88b6102977a2848d413abcd7a2814d432578b3e0729fa6271889a3478ad25df4d173c08f39337c1fe22d863e102977a03b8a1204d8c8e24f889a2b4977e3478e063538e7a3da8a8a2ce8efe38c8f5d2b4ce422a248b777280ed102c1fe03b8ad25dd8a12102811e04d976a2888a2e5dc976e2578b3e0729fa62718d16231440b07f80ee2b4977618f8c8a284826e102977222d976a28b81ca5db4ad328e8a2a5da977204d8ae2324a14522dc1362b8a145102c0ee28481fe2888a1a5da976e04d840a2268a8e07f813603b8a123248ae225188e210288b64aa92b20a38b3e0729e5d235d0561794307580823e06a81be33742472e18e6d03bd54609190960c380e655180ee0c182460c4871a5cc8d422d088d6584835e0bb838e08f83b9235d54603b830609183120c381fe11592ae4a98ad25db8a922a38e3a3918eae3ac80622278aa25da80b22988a4e03f97765dc88d63f14d437ce977d091c0ee0c181fe09180e6041811e04d828e5da8eaa4aa92b27869b6e7fe88be5db8fce2278fa271f424755190960914cdf78b83a30b8804d091c28e55180ee09197320e896120d782ee7fe83be5df8c4b1f7840739e96b50e8c1fe0c1828e2b483a22d0952273243a35db95460c180ee3aa8cde0c2a16d091e1623f29ffa5df40ef5de83a2551830603b80e609184060c34ad32968a46072976a5dc88d285281e2182825903bd5460c181fe7578a922a38e32226872e5da889e5db8a4629797725dd8ad20c381ca0c181fe18280ee096820a5844ad30ae8a9e0af96127188d621f78f751cbcae23248ad225043a3551977a0e883020c2828e0c181fe11592aa4ac82963f397761cb81060478136786976a7fe9b6e5df976e35088be33a889e71d472f1cb8c4a2d09ffa548834e0d7974e81e96111cbc9726db81ca3f29b221cb81a63f690653f3ca628559769312d76e5df97763508cea6cd43a30c1954675783a26c9831a09184070ae82be78b96110e8d546757828e07f92aa4ac80e60bf84060d3835e3f296125cc83a60e88e9a1f781e27a1860a09681be7864407039830607f9b6e7fe8c4a3228a6218f9c325da84062429c293f2c34e0da835e5d38fca5844c4b5db977670d977d23ec0e60c348bb30d8ef11f6c6620a243075519ec622e9f3a31292a607f8a8e2a48eae3ac9c820c190721f69c490c1c4567948fce0fe9bbe13884b26cb9bd20c1806202b8aa223e80fd22ec8ba7b195460c390972a782c60af9732425961122ed77a07f80e67b18a8e22e976e84c9b925845ec731281fe55192aa4ac828e0c29b2e041811e04d9e1a5da9b6e5db88be7f74fcb1fe83a5))) (q (q (ReplayFast.packedGroup 6 0x3759a5663ca3fa1539a6e2f183f64009e9616a859e16b992e67b9a726b2c0b6904543f031804d375cb1e2c687de77ea3fa375997e14f98964009e9650f857615f98ea63780b6107543f1ae85f61ff943d691c80651c5a3f1ff8802579543f2d2943e57a4dd78fe909a37598f26948566687878663b90027a5902a7719a72143850a2d6800a059842664b85be67b58ef0f38ac62b28ace2aa83fa0fc9ec2696807269d89b23be9961375e3fa63b8dd564dc62e3e358970f383fa0fc83f60178bba2f1a42664a855a64282830a0989563bcb4a17d85fa33f98ee40083f62f19aca1e1a4025be592b63382826bc58ef32f9e9640a902e771851264d800a162a41267e4cff18085fa17f8b4663b855a68f8bc632c83f64058fc264a8cfe33d89723648a6e68d592b3cc8f9a6914dd78fe8dd66c3a36e68e8bba0fd90027a5859a64a858e8fd99e9908c0b6109636f8db81e22d3858e908855a63a64239088cba683636f8dba42a166994990ac55a16698dd909dafe156990d6b2daca15698fd8dbccda32e858e166a4216c3d9126909b026b3855a2ee87866c383f632ea36d375e3fa37599126909ace15687866c38cba2f1a4258dbe36e4004dd72d18c169078dd636185f6163859a2dc8cae326a42268f99ea64a8bc602d83f64009e9610786c66898ede6916423908994a64d8bc61e1a4271439eda0fd64230598b4e1449a0e40c8bc679483f5907cc162d18cc23708d85906cfb610964171ce8345904cc0e1095ed332f9ed1903d06e411640b0aba3e1901cd223e7620f1cda20d900c7f657a63ff79f902d8fed09a65c63f702d8c0a10954431cc86f950fc8065b6543b2d1943e50e8a2a34994418fcc6960e463ef2c78b020e463eb2c78b1a19787bd89ee27a6b963e702f823150ecb4650f8a1a50e63e32c7a3df2c083898f6cac62b28ace2aa98f26448596640627b6c385ba6835ed3059a27a17959a70aba3c1426c4021048b1e2c68b4a2c098e2151855e154997a669998e65fa3da662884642699aa7b48d8a36a99a266d8c163268ece66b8f5e3cd8f9a581a28e7e397097b4d97e663998a2118cba8f7509b32e8d9617a9042411902a426850e1e399821a399ae2ef9ed18f7c5ea410902a144850e059878664785c266463db66399a665e8b1e2c68b0219f869a66087be66b8f5e1e38f365c263d701a83f18f3e3ce6a89a4e12299c58f4caea3bd63cf8f39a6a12499bd8f3c48212799d50c8c3220bd627b89e85118f2c0b630285ee7a284258f1c81e83463c307183818efc8d228889e98eec22e7d563b7184886561dca3628a8a3a61d63b33308d350a0c92a2f7808a231417f0a0817e0135ecf2eb9ecd8ebcb3e07683918eaca2a3588f6a2a589e5320cc823bc63a70228bde24a88c1725dc9e7018daa7255b4f0728d3d6cfc64221c578728ba1a111fc47e12284721289b3d11fc47e12584666d3447f11f9b415e0ced25e097865e863a302081498e7c6b60a186798e6c23a0948a018e5c9ae29b639331392658e3cbee105638b8e2939228d93818e2ca3a28b93a98e1e25a3266383049810e013447f11f9ca98dfcc523af62b739ea2b58dec81e21c63772ad881e71863730da83918dbd02a143636b0da838d8d9caf227963630f18b2e2b58a0d8d7c952264635b2c38b121ee635714685658d4c43630c634f25a804d8d2ca0a2818ad62cb83c98d1c20209663430d7838d07ce30607c894b8c183c60d282ea252633f07d8202013633b0d983620e5c11e041804d0e0c3822c483958cdcf0a3cf6333099826a853c1be853632f04d82698caddc28c9cc6242290158c8c35e8c7cb3e0e2631b0dd83498c5cab62b589418b2c1368b263130719ded8c3ce8e1b2630b298826d861c36e86163070b89c618c0c35e0e250b334c8f5902ccc0602c8c6203f8fd242c49fb27e8a6d8bfc95227b62fb3488f598bdc51a1eb62f33c887b58bbcd623dd62970b1a2950e8c2ea0e862eb20388718b9c81e08283c58b8ccea8b7cf0a3d062db08b83498b5c89e71f62d307185718b3de523f762cb3238a6224f62c734885718b0c7fe201965d0bdc27e0bd62bf34885658aec09e7a662b73a395798acc2ce0b19519307c9e23de4c1b3078c1a2b762af28085c227f62ab16b8a0d896cbda8964a3f28f89bd88fe23e0c562a73478d2207762a30b183118a7db163cd9b1d8a6cebe2a783118a5c2be591629305985098a3c80e77e628b14685618a1c51a1ef6283187857189fc90a71f627b416904589dc7ee21262731ba868a13c626f39a8f5189ac7463a6a22d899cc663ba60fb83e8ed1898cae23218935897c182013625b2f58f51895c22e28344b320284b1894c7821f344b33a687467c5865e3bc86ea1ab86aa0268be212c8415893c81681a624b2908a05413c0c641362472d0a095890c8962cd623f039893d42bcc6242b907188ec89a26f62033e28746185a20188ddf8e51462337e3972d88bcf8a7db622b7e3975d889c75e21a6223185880e) (ReplayFast.packedGroup 6 0x2b28ace510593b6ab846a685592b3779a79642d92a64298c964ac4a21269aa1649d91a67b98b211899bd646d91a116846e629591b62a848666e591732c8cf9644cd6266a590b12784a262e59072c78b1a7e4590364084a612399d5640d8ca12498a563fda0e3cd9a1563ddafe3cd9b05637e29e6b558c763198de66e848a68258df11c845a67558c766f9a6a11999ed627cb1a2c0a2f9626da6637a9a7961dcb1e2c0a3f150ec162431c78e142903740d9eee1f2509b21699b52d4cb52694883a693508b20e9989420cd626c65043431a3d5404cb1e2c0838d3f4cb4a33fc7f61fc87ea58b4ccf8b381952ffcf4a3e640070018b022c781920e34b5b663997e211998927ec03e2e947a73c09f2116fc8061ff964d0fcc0ae904428320c85861bd416b1b1842103fd04617b40730598511001e3fa4268cfe177800605a805e0fc90024019e9640a904601c80fe15c9912907828264340ff426a3fa33f800605a805e0fc90027a5902a401904601c854e03f441b2c68b0210640ff2c68b0217985ee20d8d8a03f9b1a106cf9a3e78e623d7407303985de0f3856615887a610685be90784fa27e8cc29078b4617b8d8a3618bfe01c90d265d49fb90780e62d18ac62aa85ee36289fa073823e251987666749fb50e8b4a2d1816e08c80a63308d862ff842668189ae27e45bf2d29ace68480ae10784261ae8b5a143877e1e19aea20c8836179441b10685be16d85e66b3883e6ba441b2d2841a6b3994e7ae85e61df878e1e188366a39aea1b988311e9da2a690a41e68e90d267a85ba68b883e179416b0018cfe177a3fa426816a15985621e999a924acb462d289291e9cb462d2a41e1e99a3a6328cce24a9945333e41e6b18b4e68285ba1069ae2410878640a9eb91e9cbba0fd9002401902a41187a662b98be333989a2d39eba62a878616e98c1333ccce3628db26cb89ae08f89f9333c5ea20f85c263047a72ee83f640190462d18b4a1068cce1e9892b05b8929333cb4626b8dca0938a6d1e9cbba0fd900641185ee36c9a366508b4e681441b3308b46309989e361416b001a3fa05a854e644a41e6438bba0fd90027a582830a085a663a4283302842602d85b2637416b0018cfe8fe87a6401904617b87a64009e9666a80ff3628b4633385a636185b22ff8c1601c8daa652a4226834073682a422651400733fa3fa2d18b4a0a0908a001854e05d807205a80fe17a841a08c85aa02f98c220f98bd106e3fa33f82824228006153807205a80fe17a851a1068fd220f998d03fcd9603f98cd106c41a7b587a505ac16a17b8d966334fd3664859e65d441b35385de2d2841a3039aca10885d665286ba365883220d85e91e9c3ce0fe83f62ee8bc61e9416b093816903fcb463628d9636780fe29c89326bf4b5320f88426a449070a9838901cc54e422807205ac5ee03fcda23659af901cc05e0fc90123f4854e422807223d81da05a823e17b80fe36580aa652416b2d1989e29b407307698c5001e3fa33f828242285de426856600190024049e9640a90823f48dd601c8bd201e816a2d498f624198fe26b98c563fda366b08cbe40b9dc614499426b7800a90485b668158f722c897263185ee03f8da20029a3663bccbe14458c72d18a66627cd8a17b4b530398b462b18aaa23d893a25089ae3788a6e08f80fe02a991d05ac07201e8bd2336908a62788f62d48169627c5ee368989e26b81ce2d18b4a68d98c632f902e1449942055a3e5627cb462d28d8a3688a6668d98c632f902e1449942055892b08da3e505ac07223d88b224a8cbe144816a17b8da2264492b62b9a3a24c892901cc07232f9a31001c3f200183f5375cbea2d5c0962324b532ee8d9e300a3260fd492b68d8da217b407368c9aba40b8512771993e0029ada90485b668040072f38bba2f48b562d48baa0148002001805e01c8dd61449032418892a6ae996a6bd86926a1878e195492b26c88c224a8efa6c1a3a6635492b627892a65b508b0f3904a4109e5240a83fa0fc83f6000805e01c8baa2d48bba2f187a61538512375da3265789b28ae47a764a9afd0a0ccfe177a3fa426857215887a636285ee4129e520fc82820fd47a763f8ac62b28ace2d28aaa42283f63759006411991a179883620f88463e7990263e873e1e98831422cbba2f3990e645991a3b38f4a3e342832ee990e2f4990a0178281375c3f640390167bb90de422991a63d98fe37599161aa8e1e6258f323938eaa3e78836216a25264158973e3875e3e64dd73d28f8e3aa8ece7ab990d33fcac62b28ace2aa8dd663b8cfe14f857a6404cff8fe98ee625900240a8dd633f9b0e6498b4e6bc993a1669ae96bcc596164994d649daf26495b0f68b85966905af3059851232ea3da156a27933fd896400902a7a58cfe32f902e144800a90499276bc859216199256bcd93a16299fd63bcdd68fe909a63c9a566bc856668798ee4009e9640a9b0e69c85ba17099ee2d3992d6c3ccbe40b851264b800a16da41267b5af3)) (q (ReplayFast.packedGroup 6 0x10380563bc8ef61a386a23e2828a3859a526939a6a692847a12999ee62c80c62c586f269584521e086be30997b65ee8d6269c4e172b38b1e0a28aca20d8456771990a0318b166c386f21148c266be851e174892a4028e161278efb3be9a39385ce1663e4b170318b1e2c58ace205859e16d84527c99afa6ba818d015c0566a58006115864e4318816308993a1144e1769f943a68940576a58006115864e43188163088452031803e16d85ba167900a23284120f7871662c9a1e69c992e059902e40c903a4368fe2385855e63c80560654e173aa8b1a2c59a6e3358e562e99a763858f362ef8e4d64cc54a90785c9643cf3664a58a72548f028ea50c7219864d232c64e0018456232471719380061158716232e3ce68d8c2223280c6333845140dcdde7bf48cb232903666f848e62c5037126848262948cb69399c612198b91c5d98a232855e1c5a3ed3bede726434717001903611a849a12788ca1528efa4028b1a2c7864e8a3868a64f872a1c590c61f799321e1878268859338ed9471431cb1a2c7864e8a380061159932431878e902956164fc68a001903611a849a12788ca1528efa4028b1a2c7864e8a384562d2993e5ef964620099321e390c564fc68a001903611a849a12788ca1528efa4028b1a2c7864e8a38b4a8b080061c48b1a2c7864e8a3845664c90c61e3a40a56550c76a098b66a290c667c593368b98ae67a9a3a431c5b66b75037232855e15280063be900a193883668798f205890361a290c66925037232855e8fb48cb0018efa4028b1e19388362c099321a386a264f9a6e69288ca32e878e40d850d64fd93264f86a2104840e2c7a3ae7a6593f001864e0f784123be99321a8868e2b38b1e0a2993e1158ac62b38aaa219887a0cf859e15a9aea6428c223268ca237c893964fd9322c786a200184122c0839264f9dc6115854624a85ce3058c9a373995164fd93e11a846e62e593f67d849a62a5933001864e3be8b1a2c08f5e4028b1e8a3997e64f99326a199d26625a872d29a2b5f09f8e59259d32d287166109e025ac593f115993a114993d654dab611a9a1964ed98a64f849a03198a164cd9323cd9aa6127846a63d8c2268359336ab993a1278c2263d592b2d2992a5f08806598592b2d288021ff9649402c4566949a92127849a11a9ac662f9a1667e4efb1938ccf20588652f6cb1a2c58d7233548cb6809a1d1bfde6e42f464f0018b4a1bf9afe6b588ca69588321ae8efa3338bda884868e1a8859e16e864d2f6ccce2d28832115a3ce68d8bda111859e326992a1594efb6bf8b4a1bf88ca69588326b5800664ca3ce68d86e61aa8ece69e48cb6b59afe1bf800668a8efa64c88c93bee25200186fe6bf9ad668a8456654a3ce68d844616785b61b985661a986aa7bf8d263be99d24029971654e25200186fe6bf9ad668a86ba884859e16e86e619386a26a1464f6639952660997a66a82761e38cbe193850d894c6fe6645a2b2d2883268a9b0d64cdad62d69afe1bfa21264c9991884dad66a5d93e001593310483de2c68aca2aa8446110859e16d85ba64c8eee6c8a2122c68b162e98cd63419dda3e6593310383de2c78b1a2c586a20b9a212395804e335855e06348cb6b59afe1bf80068f39a3668a9a9616785b61b9856215986aa2f98ece67986a602388ca674900b1208bd201e9a92689993269f878e4025a976a584826735ad76bf86fe6b5a2526a1da8665a62532d2873e8945ad765f9afe1bf80062d2869a6b5873e3b588326b8848a6735ad71a6997e6bf86fe0018b4a6b5873a894c8326645ad7115877a6b586da6645ad765d845a65c4ccf6a19ad5056c06a0568cce0ff62132d29322822df8e4855f9315185cd68ac4562d288326959a9611a849a68a464f7a9864d771ddc667d84726a85dc711a849e6825b0f6a5849e6b85aff2c68b1e14687be6bf868a8f7593f64f997d6bfdb0e2c68b1e14687be19b83ea8fa877e00184568f385621599a362f59afe3088452008803e2e98cae23299d265c8bd201e83fe400902a1439a1e12198ad6c3cb1a2c7851a1ef86828f85b07628848665c5aff24a9add6becb8a112804d6bcd9be62c849669a5aeb01f80c604f845206ba0896b7e41e2d485ce30884516b6cac62aa8c22378893a3285ad73e59a792d4c0c602f85cd1bfcb1e2c687de77e8fd26b58b521f78b4a1bf87f61fa920d6b5cfd21f78aca2b39a5a1bf86fa1bc83e211086622c78b028f8838e0ad9a9b06d804d1bfcb1e2b28ace2c0a3e20e386820ad82a606d86fe0f8a2116a3c5221595a872c68b02699cf569018f5d696cb4a4c8880248559d32b18aca2b38aaa6749a5a1209a993f4cb4a3f485be3f48b4a58c9a4320097a942dde5242d5a3768d9a4e66f845e67b5a3768d99ba12099f568dc46a11699c568cdea61945a2b67f98c2685cc220318451681ccba1445a03151839165acf9666d595f12898a5653c06a0ff594b629847666e5947071838d650c85e66d593f65d846a6625443) (ReplayFast.packedGroup 6 0x193c64e1ed441b16185761ee43ef092904d06cc0063b4841a27e8dce1a1873e1da828240488ca19a81b20fb8ede69e41b30f88ac62aa807e1bf80c6052813e114824e2db9afa24d81b27a64dcf1a1873e10689fa65c848637383ee3b798d91a1c41a27e8fd20a088ca1a1865e3be9037373997d3bec8360fb8c2266d8b1a2c08f9640d8f5d0fbc3ee6bc48cb2c78b1a23249fb0a08b1e2c6867e232c7b616787bd106d012001841a01f80926498ed1106c0063f488ca1068fd22c78b023b798c61a58389106c0063b4828220d8b1a2c089fa3e78f9610698c63778f5e1a7a025106c67e1a5869a10649fb0018ed2232da1a69e845a11b847267998da1c59b091acc3e614d8b92013441b0018b1a2c08f5e1ac8d1210542831068b4a20d89fa20c82821cf87361b680062c78b1a2c099b63e58efa0e2a03e1a588ca3d74efb20d8b4a27e88320a0873e66d8f961068b1e2c68b0237b8df780f8f5d106cb4a20d89fa20c82821cf8f9e66d42832d2883627e88320a0845610b8df62d6859218399b61068f9a1b984d62d3d91e65d997a2d399712ffcbfe1064df727e857a2d6428300182823b447cf37d84191b9caca2aa8dee3d287cd0a0c83627e90120018b1a2b28b022aa8b5a0a085861b9903202484161a38bee3d78ef23be46e727e88362d682821f790120018ef61b94bdb2f6824a67d99c611898b940cd03241e99d61179a0941ec47a12499b940cd9f66a8846667150232fd841527ec9fa664500b024a38d27ec00627e4fdb42299913f4c0063b44b572ea8bd22f38bc66bd8b566c44efb20d99693bdcbe2385c0921054bdb68d824a652848e11798a91b9cb4a6649972662883211786e665d4b1716d84f127ecb4a1fd87ea58348cb37798c63b447172f887151f3cef23e74717138808610546ff1329a15193c57a1ef42832b28ace2d2828117cd90267198ba1259aa1091cb1a2c08f5e055caca2aa8f963e68df63bc405737b8f99001c00601585926478006015859615e997a66a902e00185fa18099b6106855a1558f9a3e78e6240c9e5263899ae65c8bce65340576648156015800617e86022b28ace3f486fa1bc866611183e266d841a3e69dda696998a20e998d055cb1e2c69df9015d9b600185fa1808b1e3e798961cf9dfe3f49991001c0060158246055869a09cdb0665f415765f824619380561d78732001845605582721c5857109ccb1e2c081568fc8055055c272091864e01587322c68b1e8a3883600188ca17c83de103841219f86961518b16128815611b99f267e99ea683878e63f86fd055caca2c68e2e19380561d7873200184560559ac63088452326803e2f68ba5055caca2c68e2e09c864e0158732001845605598de63d98963088bda27e8451055cace2c7828a09c864e015875e1cc8b1a8a38006115992a65e87ce0559aee2169b1d1f3dae62169b15055cbbe20d81561f3878e660415732e906a41e902a3f090be1449de61e381563629a8a6be8c992c5d8be63598ae63398b63cd878e1bf45f3646856616785f212198be63098d664398cd17cd9ca17c99cd232c24619380561d787320018456157871764683ee3088bd61148c9a0089ada3499e990fbc3ee632848667543ef122995d09cc0561938b022c68f562168f5e091875e001845665f82720fb871612898a11c5c2460018e1612198c90fbcc2240d4273015864e2c08b1a3d5885a3d78246001991a0fb9932385847212898a9091d97e66d82463cc8006115864e015873209c885a6258b161a5a3e1091c006115864e015873209c9a161c582462c68b0266d885a2328f5e64c9971232c64e01587322c68b1e8a3992a664427309c8056426864d09cc716091864e015875a1cc80061158b1e2b38e1611c8ef609c99ce23299fd3bdc64e015875a1cc80061158b1e2b399ca67e88cb0f7840e19f8696031828a1148ef61479af909cc716091864e01587322c68b1e8a38006115827224a85f217185d20318c2611445f32c68b02151854e6788f5e64399d909cc0060918716385847219380561cc88361158efa0f9851e40298c663980c616885a611499226778b8a36785f241290464188fda09c868223280667af427367886b2670808238787820138272195500b61d80553bec64e015875a1cc80061158b1e2b385620f7840e19f86960a28ef663a9e7267a4ef7031845204f8c266be81f61744e1719380561cc8b1a2c7a28e6759ac66b88e16152855e3be4e172c68b0263d8f5e64a4717001864e01587320fb8dcd091c246015869a1938732001871665f4dcf1159972116848a65d9a1666848cb1159956116848a6569a1665b4247015869a193875e1cc8006115885a2328f862c598c603184522db82452c5da163778dce15c892a17548cb015864e216869e2b38b1e1a1828a1a6875a1cc8006115989639a8f4a15985720f9892a6ba98c640885d51c5c456679845a1229a1a6859b09015cb1a2c7864e8a380061158b462b28ace2aa871623283de)))) (q (q (q (ReplayFast.packedGroup 6 0x8ea58771f1a2e15eddbfa20e883e6fc57832d09945510c35e8344b4f0d7a3c5160c6e62d08fda160838e8d0834e2d38f825ed50e33c59dc92d3cb42160838e2cca03a22388962e48b8a2de8b4e21e9ede3d686363988d3e8e189be296978272650430848a65217c2660968136299458380e8d2a43885823bf81ca0718fda1b9888e2e28b7a217839a4108a128e292a20d6944221986360928c9a24f50430e6889622490428e688661f794420d690964d250430e6a03a410825221994420d692a1410cb8a2e48d864109c89438cf82351ce623d4485f35185822cc81c63f6885e21987de8f190e1217c85e08e834a47f458380e8d2a3f68b421b98f5e39885820d3835e5ede3b6510c7de4389fda37d50e348f96d648345832d0889629e9ffa1608b353f6c61243845831a88581351c61221e46e7351a03a2e48b7a0ab9fd277b8f821b98fd9351c0322258b922e688922e28b7a0ab83820cda1e2871a3c2072824a08d824e1058d4621e8a021ad8e6e3e2a38a361909a4109d9d50ec6423e2887930bcb3e30b52c318aa2d1438c80e219509b42692e1328cb8a2de8ca21f38c99436cb922de903234e90d322388962cf81ca29789bd431cb420e350b73ce8af226481920e0509b4b08cea4b350332cf9031422c75a21950830ab9f7d41eca1e8d7504f1f78865410d2c635892cd241ca5a24150373cb8b3537dd1c63c58df540cc88e22581ca27250232d189f9404c2ae0e04fdb2258b922248b8a2de82ae1d69dee878833687181920728c9609382360928a0236189363f693ae4e6a1a24ee4fdb24d8fda4ea93925e193b53f6cfd2314a3913f4dd967478d967664f4f29689bd3bec4d21054df747a91c639e88023db4d2b2e48b7a34a4dcf3d58b320e24d732cc8f591f3ca62241447f11f87ce4389cb21219b512ffc88e2248ae62504bdb2a783a52d5cc8a13f4b4f18a88792c5c38e1a78ac72cc9edd2aac63a21e49fb2d0889629e836a3c88b3524dc9362868a2e4e249374e98a224e0492b286a35d241c88e22481322b98939232ca6204f47cf11f9b5672f8462736479b223889289847972ba9f991b9e3126d346b32ba8a7a2248e9a0b78add1a6c40218785011a1c7260c446477459cee11b845a6d8871673345f3146841215844bf1e68afa1e543ef31da1b509cc4be09c83ee01598e265c904265f44bf12f85822b38aaa3d3458316084be09185f219180062d193d61f7864e1a1869a7e39f222bda3aa5198f8a88894511a6df8e7f2975a202973d1a1c64e3db8e7a51a464f2be9fd9191c0062d293fd17cc3ee12f858200182723b4805617c864616785ba65f991e65e9ed266a46470fb84be00182723b4858217c824620384f201f810619181762d3464709c80062c78b022d389061ac45f324a8b15160c4be09183ee21944db2039ee912fc00609ca1fe091427309183ee09c9a36649873240d42730fb84be09c44d77f2974912fc24612f87320fb903512fc2460fba3ce33386fd12dc02200d81dd11dcd7635c8ba50fbc3ee65082450fbd992015800603b83ee1f7861211d84b651084be133c80269144bf1f784b6510861618180062d18b4a65e858212f95e658f96421338d622189a121359aa9133cb462d2963e420964112dc57665e44772c78b1a1f787ba15d8582641861618186120018b46133880612d99aa13696ea662997611d845e11e98a265c871666844db3589485135c476117847a63499de1c59b01133cb462d284ce12f963d133cb4a12f991259044bf12d998a1b1997512dc86266d43ef2c78b1a1f785061ee8246184998e1e1800651442832d1a395091c05600180ed06cc8c626f41570a9804d015c83606c8b5a66d80560a081b210683ee015845666d8b5a20d824605586e612f857a1648b4d106cfda66343ef01581b266d8b5a20d84d60fb82461b981550fbc05606c8b5a66d88360a0c60e2ff405706c99b62d6828240488360018fd2015824612d883606c8b5a66d800640482823f480561f382462b38aaa17c90320fb833e1a4864d015cb1e2c68dee01586461b98ef61068bd912dc09240844ab0fa83e61ef41b306c87660a0901220d8b1e2c68b0212aa03e0e299b602386823e78f961ef8f5e05da2a512ad9b640481ca06c84aa12d86961a6819a6599ad22a19ab912dc4aa20d81b21d98f963e78d8a40481be072845667284b63718dde3d28dea3449ace6b18b566b09e9a3009aba240807a8ca44b720d81b21d98f962c78b1a2c08df512ac83606c87663e58f323e7901206f81ca0a084b61df8b1a2c084ce12a8f5e69b869a1a787d666f996242d907112acd8a1158dc63778f4a344989a69c9a6a69d9e9a3008bb2697890231890a642a9e9640184aa66f807a77044ab12a84da67b98b213ac3d243444cf20d81b21d98f963cc8f9e3628282115877e17ba40e1f544b706c845613a84e612d84ce65d997262899a20f4805e2ee90d27b59dc1193cb1e2c6864d06cc28206c8b1e2c68b020e28682) (ReplayFast.packedGroup 6 0x7ee4c07292993d1bbc8f63909f3a2b488aa18786ee3c28f3e25d878a3db46ef0c09561187c77e3908ad222a83020a694fd0c0ceb63ae872a0c08aa23018c6242a906e1f29f0d0bac6ee0ba861e81b91e25f4835e800986e390a1225c5813a63551e320991e1187c2ae25c8eaa8638f8e0b59e2e1d69a0e0e09f1e21e823602f807e05b8ae6051861e077538f8709fa94dbe3c203b51e381398113ffca2e811889e7f989123ac9f510bac6ee0ba95aa0d78ffe5f491e252e96020a393724db991e7ce986d478c35e7fea16261b4fff1bb82ea4dc936e0d78ffe0a39f3a61b91e252e4fff1bb82ea0d78ffe7fe986d3ffc6ee0bb8ffd0bac2ea0d793c60a3a19a4e393927ce94ce47898854f1dfae25ca18e6768e8256e8a2e811889e39095da4f293c61c682c63af8aa253b99c60e088fe0c1a14e6d855bb7eba18e676988685895b9676d9da390980145fc81e61342eb0ba8e4268282b66859a1a2d0a3422d3917e461984e204a0ee5285a1b3a093ca4f194ee07c87de20496c660f5a177eb93064c398022d0a34239e984e1f788125b197b9613c35e6139c61682c2ea390a18e2d394ed613c34a05b827d0bac2ea492e0a286351e3580991d0badfae0ba95da77498010badfae2b4889a7ce828e3ff82ea0b883824928e827748eb647891e630da316555807e6a6524b4c1930e5d0998e6a64fff3129c611bbc6ee3ff986e49298d638c984e28b889e866828e5cc524b1bb96724928ffe61b9a0a0ab8ae60b78b424dc936e1ce834204a81127869e5e0b99a9a03b5a0b5f482ae780a0266044fff49286ee3ff9671635e0466134fff39082fa0a6cf022b499f63cf88ae25d9f3a0d487ca3ff8299492c6ee59c95aa492986e63597d239e9f8e82d98121f7a065635c6ee7f29671492c6ee59c8e427f297d239e9f8e1018eba60487de1c0872a197a12e5c546ef49286ee6359a0a5908e4281196862b9a05d684c132683c2ae7fb5a0b390a046848968604e95fd12ecae612e59e72faa2b9676e0465f958d73cc89723aa82ae1d683820cd99da8178ae6635a1aa3e3887a0928a7667944bb01f88661be824a12e80c605159db0ab83821d683363cc8eaa3e3887a09299d925dce4225d8a891bbc6ee68296424928f323aa87323e38e7a5ad87de21b5a0b545a16249259ef17e88691bbd9ee1bb924967fc42e89c59f72b48e4267d46ef1bb873267546ef3cc8eaa3e386ee67edf8e52859f70d68f0a25dcafe25d8f3967bd24a67699ee67cc28e7ce59ef648a3c28589555648e3c25d0524b49299225ab59eb3168919648dfca600873267594ed492d922492595f64a9e550cecae604c992a6578339678c3de1a959df28b94cd648d9de648874248e92360ab99e280059231d08b4225ca0068178ae667199e66488a75679df8e6088a2e7f759df677923a48d82ae800875a678c3360d883668109419677cb4280199dd675c8168ed59cf786991d492d9ce545924a5969fb65908e7a3c58f6e1f787328ed9419492d24a8189641492cb420b1871a49259cf67399d667399de39e9fca82d87de0da8f221ee851a5d059cf81899ce1cc8e7a7e3a0b61f7a3b652859cf81899cd677df8e7f297b9676dfca52159d77f29575674c8025b159cf7e39591672c5e251259470da9945671e1aa66088bd670c7c681f59bf3ee90c966ec36a3c8a28566bc36a2089dfd66ac7f621459a3208a13904ec2ae04e59930da9df9663c1d2660c2b60e0597f0d981b60e3597b1cd840213c47931e49cfe751878e75847931e49cfa1e09cf51e4c7921e19d4165dc89229e8add06bc1ae070804d65cc19a14052b32ad92b12f7c2021108bdd65bc66a65b464776086fe191596f0b4828965acaa62b0833d5decab25de596763a8451658cb0e2cc8385657c9462b9813206f9e562df8b8e7a68c9a8c54fc71868a523f1496b0d9896a063595b0fa83e21bd59572d08ca32cc838d2ffcaae8264bdf23880e1251c1323288bfd24ec94624e8bde7a6595302f807e051594f7409d4a1e39d69652c3620fa867a2e69e19650c2de905593f35ea1e91d2c2de04b874a0d1593b1d8a1c5389c6b61a98e2619e59330879e0964bc5e23b452074809206013592b0b681120ce592714b851a07759230ab8382093833504ec13a87b57335cc9cca0e0591f2d0a141646dffa0a99ef20e350b73909f3a0a390b5643c212415ca4e415590b38c9edd641cb427f19781640c7ea1fc947163dc61a10b98f563fca628cb427f0ba827e01358fb3148c4e54c58f732381361cd84fd63cc4728f2469b1d5869963ac3e26be45bf1fc85bd639cb3e87658e32fc88c5637cf027d643230308321636cb428da58d71cc9f153f2cb3e3f258d3209a0590fec3ce0fe58cf0b59dd5632cf161fa9095631cd628d98f71630cf0262fc7f67c84a072828a0623aa34d62eca3a36f58b728888d227958b33c2835a2bf58af1ad86a63898e6d62ac3762d28f222ce8b35628c2d60d19f72810589b254a3bd625cf16)) (q (ReplayFast.packedGroup 6 0x58489bd049c1260ac833513ac6523a0870e13a46572cfa00513ac7ee0b386ca13a9dce1b48ebe21483ae38d835202d8c0a11c86564178425194dfa20d687e61f186516d3ceaa3e55b1f1f19c556c1c8227f346533c29f7a62c9f321e883aa1e78f4238d8cb60b281666c186515dbc73a7c6496f2f483fd05cc17225b4a17285976d2aecaba2cd5b1713b9c811b2ce820b386c96c4c36a30b5b0f2cf9b0b076838d6c1dea614458f33a0870e1fb82ce1b48ebe21498f20eb4e132988e116c0dc0a6ce84866f05aff2089c696bec5e22155af7146a3596bcc7de2145aef286a1916bac70e89d5a432019a416b9c7626925ae35bf8c526085adf208842e18385d56b6c2ae8125ad71ef8b0e0e458d715198d56b4cb428dc5acf8c480ed6b1c2ae871433b0ce8a6224e592b64a9e560e05ac31fd883271a5a6b0ab992a795861a69a5abb0b7873a0d05ab739a8e5a2e959af56099ae03b5aaf28ca0c16a9c28e1ad5aa31fd840562bc82262b5a9b2249ec96a5ce425125a9355197c56a2c73610b99a16a1c98a7b3890d6a0c1b607f46cf23686cd680e0f2606536f0a3936d23ec28e23e597b17d9a01387c5f665e46873489df113ace821c38eb909dc7264199dd21a19f061b286d2387827613a597b10b997913ac65641784e962bc65e8bd4be71ad8be662b5a7f3908f3d038c0e20135a7b2cb839169dc82217542072939df5038c1fe10e810608188ea0385a172de8b8a3264b6f2db9a153a9cb8a2e68ea665d50372e68b92225903569ccb7a2e28c95176d9da17ea1461764b8f2df8b8e3264e171d69a19134c4d23855a6f16784f569ac1328c25a5f028a1ad68ec36a2d0a026636868268e5a5b1a79905695c0360d9991d694c28e5ccce325cc4ca724c8ca5693c36219e5a4b10086b5691e39e1aa5a3b3c887be1ed84da2168f5968bc3de0f9856168ac4021585a273e38879077e28e07746071818865687ccca34d5a172e08d355b3c80a49196cd333c5fa3335a0b2ac8ab61bc59ff02f813d385cbf61548e15676c53e635593f0259e99642c5fa21951e3390a11d318d95a810429b7f282990bfc2ce80b429b0bf82ea478829a318957e47b93da5dacf8653d51ef7e395610a6c2ea0bf91e25da829a1cc880a0a982b6197a0621eb86ea47c91ee88558d705d81dd5dad1e25da873289398d55dad1e20a641fb07e9769478c28e82c870247899f26428e7a82d87de3419a39642c28e82c872a1c0880a0a982b6197a0621eb86ea85783e64a0a215478c28e82c99f264291e264cc7de82e51e368a8f86478590b0af828e0c380e682c872a1c08e7a82da0f21f7861621a8f8667f97095a9c8163e19b3d56ecdea09954f72039b3d4e4c71a3a09dd21b28e3219286ad42bc8ea2834fff14685d1341c64221946cf64c8a0a187c22a01342ff0bf82ea3ff9fca1b38d061b3950a187951e3e1a046642a0ee3c89501187ce8254290ae390a1223ad94fa53d8c3618b861e1008f020748f3a336a28142bc7021d590ad1b3c6ce8588382064871a25c93928099066774968e671a19a2a1978628b8c5a5a99606294875675446cf7748e324198c361c68e821b3940e31693f93ffc2fe0ba9fca3ff95ba858993e4e4ddd238c939283b966164fc3820648a62548a0262c29dd20b1871a4198c3630196a664f8a1a783593f2268a8688f55bb0b1871a85890667748c3638c94223e18b423d58f522cc8cda0e4819237588b60c480e624f8a122a189994e4cf86373cb4237346cf18e87561b350af84394f50c0c3021404fff4f48d078f094f90bfc2fe0ba469b3418ba5187c69a100830386781410b9c3620b942ff18782fe19099da1cc9392219a03a1f79a2d0bfc30218793d239e940e8668ffe0bf830a85e461f0c0861e19090ae1909f8e31895ba1cca03a21987de68955bb68a9a1655850af809939239e8c6242b53931cc96cd42bd93e56ea0ce5fb461f1879a1e4e44c630a68fce42b461f25c9a0a39e861e69187023ae8e32318948d691c9726829a4664f8f868885a4739ea0b61f79a3b81a948d187ce7a7ce8fce1875a3738ca0450c0da1e0c05a2f42584063c59661689ce7a425840682d8f165665a1f1cc9a1d688c8025b55a1f2059a1b1858865682c73220297fa1cc880a1bb5a03100a20d42bce422b484063c09f0e22a89761e290ad635df8e56650af39e8f027c38eba3ad8f6a1f2872a30090ad5fec36a1979fce1eb9a021a946ef0da865e7f387ae1a9839205d809207743031bb83028f0960a5fe98d664f57fb6858a1a68297f9685c6423e19ffa21c834e82a57fb5fe9a2a5488b0a3015a0b3908ad225f8d150c0c6ee29888f68f08301676e3c258243037249bae3e1960a64f8e7a0c0593f55f829b39082990c0d74a39090b667d8cee0c058d77e3a0265585717185887156ed6f682d863a1d5904d1bbce7a1bb93c750093937e39471478c7021ca886a18e95e67e396d91bbc6ee500948e4f68c6282d8e321f78eba1c0a069318cf86) (ReplayFast.packedGroup 6 0x82c42f30af831a039a0f20de80b24c8931e5be971e83382f260250e70af872a83c96f9318d0e654b871a5b7491b2468a5a3185ac72869c916b0dbc21169bd569dcbc677058e338d9c3d47bc42e69d43f72f183f513fc0e613f437b6d398f60de4c3f39ea2ed246c1ca2d097828c48d322cb8f5e272809e63847b33e79c550dec0b20de891a1ec870e1c991ed1ecc37a1ec891a02ca0266c4828e82f8c3e39e96c930fe19a571437b1ec8c3e6d38eaa3e7837930fc7b26d38eaa3e7839a70f87366b047b36d38c3e1c09ac66d3863e30f870e1c987026478e3602c891a1ec91ef8099b120a3954673b47b36d3863e02c954a0e688321ec810647b971e7e391c547bdf8e46f4e3738d9c091ecc63e10b84fe13c8df20f7826a07882021ec91c65c74c3f02c8c3e80a9b4e30f812e18f839a1d8993a6fc9cce70988320b7874a10b8ab213f905213c4c3f47b8c3e24680b282f9fca8099b120a39cef866956d47bcc3e82f9fca47b4c3f2469e3230f9b4e18f8d8a1ae84561cd9bf210b9bca1089e967a05ccf20f9c21710d07e4095b570b7883103fcfba03f5b4f6d39b566698ed16fdcd4e3ffc8223ff5b57246872269a5b4f02c9b561c887266d39e496d5c91a02ca0be69a9fca5499b4f7e3954654a5a6b3169e31680db223428f5d5d3ca465d359eb22795890dedc56211860a70242a30a88379673ce722b7598317fa289650c8ae85f592b096826e0788a1227a4c630728b425e08d32271491b3aa891a0ce8c6163fc7f671a4bff17899a90cecae604c82ae553901204e8bfe0728339318c91a02c82ae8f08c627f29735318e0020d883660aba3c24ae8c614dec46e0fc4bdf2f7971d246d37a63f8919647c83a2109bf563fc0b20158eaa27e8f220da84aa647810a6c48b42651820282b8f9e66c9e854dec91a82f9379619c63e63f571f673954f06f99814dec0b26329379552d7b6710537b47191be695937a0a982b6013810a0bc9562773834e5e095414ded1c646f9a567fe83820d3836206f9dce01395622f7c10a0bcc2f22f7536f0fa83e61eb491b02ca0be18d8b42651954918ddf8e56140b31358636553986e4de9856313891a5f68e820b380b256c8eaa3e88a3a2a888d23af98661c0936e6188a46724537b18d84d602c95b22b981324de937e0ab9929553c4d618d891a5f680b256c954e615977e5c798f70ab9939606c212872554f02c84d618d95b22b981324de937e69a491b02c84d618d891a56c536f8668a2e227828e64e83365c780e667a491b4db98564de937e0ab873a64e9b560cd971e61880e63168a2e22789194dbc1322b9994123fc5fe09648b7071840218885710bfc4028d540b302c9b1213586360af9a0102cc4d618d9f8e60680b261b88b65f6936e0bf48b739e9cee8df9ccd02cc63613582be0be8eaa36298f65f69dd241982fe22d8e8238c8c362ec828e01680e68f080b22a888fe6158a6224f954e80540b31de84562a888fe02c58f718d84d67e3981a0af9b4e39e8aa21869c0a63d9cef1ca9ccf6a2971d63dc31a3af88fe128985663d971d6fec1ca40458336fe8a3a28898316fed81e28a982106cc1ca2cf9b6e0cd9b562cb811a2df81b16d5df826db463718d82ae6d586367338eaa1d69bfa6835ccf1d68c4a3415c630b98c616fec3820929a25318c73a0b783365de8c610a6c39a0a68cea28da0796ebcb3e2cb9d5a78658e72cb98e56d8cb2e0e35b0703999738cf82595ecc10a096554f04d8c8e8b2863e65c4637553a16a1c08eaa1c6872a5ec9b126c19b6271896e618d99322195b636c484d667d97c96c1d7b285a84d60e69b621ca871a1358eaa67d96de3f39f3a2b497c60c2889a6eb59f767c865e6c157b385a99f66d5871a1c099d66fe9cce7cb97b1733c7de8ed5b571359b5567de16a135839a6d8872a1358eaa67d8ad23f39f3a5be889a602830a6ebe2ca04d8fa26ce554f6eb99f25535ccb67c8381718c80a1cc8d063e3886d553e3c25535bfb390a0a28745baf135839a6d59b630a68a3633a90b56d5d36e7ce5b076c19521553c382072954d6d4c2be83c980d584c26609b81f602f804d141c50617346db297826d1b2c4028b444d758486ca6a888363aa8f961359c0a18286d9135ceaa20d8f961b284d61d88e3670f450f0af82ce55f44d76a896126d488360e687f63aa8f9671a88321df86ca11584d6100851a6f09bea7b09eda1435b538159fca55f450f1439eba32f9ba61709ca1584c7f63aa88363e59c6a1b2845610b9bd65849c0a15e85961649bea7289ba68ff9ac9584ceaa20d8f9638d961165bc1ca09956133aa88361b2873641746cb1b29aa265b8722584596f7f296f5584c6ca20d8eaa3e59c3e1de9aa21b69aa266984d50dec37a65b46db7f2948d1b2daa21b687221fd88363aa8f9671a9f8e1b246db1b699a9417cf9670f46db20d8eaa3e586da38dc84671546db1fd8eaa20d8f9671a9aa270f873a1b69bd638d847278c4e3782f95391b2c8225c24653))) (q (q (ReplayFast.packedGroup 6 0x4ac957682a87de7cba09982ae0aa8ed948582ad2b255d9486825964220d87021d7a0b25ff828e0ba838207297f1828c61221c609b20397b9825d48620793064c3954e07c5f272b8a13d4acd2b25215ef32cf9ef14acdbfa5fca0964c1930e1dd90120d1caea06a81be0d181028109f360b49f250d1d2b20d1609720d82ea5ff60870728b3e0d7a1c20e15b0b2cf9b0981fcb3e6d889c981ec3ea0f886e9002cc0e32f800981cce7a3dd606b2f58d35816d2aa16aa305815c2da8555de3227a19a0a39de1813d77a0a3a199799ce621d9a1f9068c1a27998511812c2d678b5b0b0da9b0980bc2ae87b47ef1f987ee5b64b370b69e7905cc1722cd4ac30b48ac17d7c8267d744bb0b7875a8179a0e4048ab212e60170b486797fbc28e8635fdf0ab901268384d21a948f32b69ed5139cd1289b432b04081320ca88f1090c32e02084e609099fd613d6025c743bf7438a963da427f0b786f1060c3760ef834a0ad984e09f838e060a3597f4c7326425fc7207971545fc2b645f5fab0ad984d7e6c81e2195f833e09f7717e887977fc37677f5f6b3488f7e3515f631d984020fb84f52ffc7222ff5dff20a9dfd7d4d0127b5998e06d9f697c7c2d67b5c2ae1da9f25310c73e3105ebb3dfa09526dcf220da89b66365e7320b9ed5785c81e81b41130b681127855c2339e9eb926dc9b679c591f3998bd63ba57b7220a209552d54a5ed991e7084cbb203853501cccba01c46e32ad86e27bf5f1b2e08c9d7c5ccba1455eff03784520368add379cde67bf5f0714d85cd645cd966454ff7059902e07b8ff640e400b109800a14447e31c287e17bdc70a8a8417f09b82660e38382048810a05f5ef3076a3417b6c81e8b6436f0db83b97b5c2ee08b83c57b4c2b607483917b2c82e81b5ec32b88a757afc80e6425ebb3138eb57a9c81e21d5e9b0b5a2e57a4c35a0b387fa0ec4a9b2a6891505ac46a05a5e8f3348535666d99a6678b357a1cb4a0d79ccd7a0c2aa06f8381731caea3bb5cbb72e9cc611c9cad0d2c35e0d246d33a386d179ccb423c88f5979bc35e5e05e57180847638049f320d80b127bc9f227b8a965dd42776328e7a0b187f209d4aab1dc8aa9792c7768f447e31f89ffd628c76a821836e6285e432cf95210eac35a1f983a978ac7f67735de70b78e9a7794c0b2cf8c09779c752656594b0da9949654ce9e86f423708d9951745c8ce2a5a1962834d0b1859d15258c7f63588bd912ac36a3c884aa2cf8abe2b28e963a48b3627e8d0a2589de5787d5465225de77c48f5d775cd262725dcf0ea83ae2be9e05772c1da349851a1808569771cd822834bdb3dc8f762be8bd9770cc5662e5d9b14685fe15a5d97225888e2725d833c08f41601dfca60150531cf90516d9cc8a6d9472f039872d75acf227d85d6325790ad756cbca018a17d719df6e2b89e41414ce9a1aa8eea3bb8be22ad8ae21bd90527195d53321893d752c0f60a5830d424ce3e3929091751cf8a1d1a221750c2be0eb5d173e2a225740c1e635aa17d73fca3687958d702498d573ec1e27a35cf7071a37173bcd3215b5ccf29ea241718c36a1979f756d4c28e8dc5aeb3138db5678c44266858f30fa99e1639c1127874c0b34c8f5d13ad8f21c387ee2149aea13a85e23a082ce78083ae1b48ebe1f580b6302a41a41c4a832a08a7e19e4abb2578aba28357fb34998e51bbd7fa1bb5b4f7f294716b3c52e81c5a93257a249187c21e1875a7b1ca8f6169acb3e34ca1028eb506f88e8a8d407d06e4075a5307f86f90b9c2a60b9593b3908eb564ccb3e2a28a92226828e64ada7a26f59072369819619c7421b990120ab81aa718577f1caa37d337d6f631498011d8cc4e62e40b30669bfa02c41271d881252b0cac20b69e290cec5fe3ff40b30ce819a02c837a5df8102337819a02c8a2e0ab889e5cca0455dfc19a0de977e0ab993a0cd97121c09a695dfc19a02c837a6198e825df98f6674a02a5be5867066837a866828e0cd87021ce8e7a3af8c5a64e96dd567c73a0ab8335337d3664d8971d323cc3636d4c63314a0e10cec19a02ca02a0de8eaa0668e7a0ce491b226828e2a3433b0ce99d2602463f06499290bcc0e682b419b0bc819a18f8d8a0de80b23aa891a39e99d23e795827ee9d5e809491b3aa8d8a3e780b26948c6204d9b3a0c28a9238c8eb27b799063d49c9a3c79ef5066c19a18fc0b20de8919066c2f20de993202c8b42553819a5689a225608f228098cde0a3a2ca866959d066d54e0de993218f9a5204da2ca6198c8e298819a66b9e9213e5a530de82be02c9a92694a0260a3a0b2551871a86697c9694db5228ba19a694a0456a4c0b20de9ace7f29a916b3e0f26025a532279a5166bcbea7a64c6331880b164cc2ea61650e70da84a9246cc2e2cc891a03b4c630dea0b20a39acd0bcc37a0bc8c623aa877a0de90e60de80b2809828e82c9fca55950e70e688326909c250bcc0b20de82f27e399ad0bcc37a02c82f2439993281942f302c82f2809828e) (ReplayFast.packedGroup 6 0xc804a011803e05487e2481472b1c79af9106cf22202405710691de1ca936a441887e2e48b9a01593be3c098de4bf917a48c926e4ee8e9a7d792de4ce8f2e2b887ea1f19f7a4e296b63dc884a2139d823928e3e2a58e8a1c78cb23658fba7a190aa2cf8c5e4e98936830526f1c9a16945ec0564ef872a4da98de4bf9f8e4ce98ae4b140571ca936a015933a10691de63293ba7e392323c587ea83b92fe7818b421cf926e1c7917949bc35e1069f4647740571ca936a01589f945edb3649b441b10693be45e92327e3a02a4ce517b106a0224ef441b10693ba1ca936a6a89232312a06d106c41a4ef872a4da917a4bf938f01586b145ec72a6379369106cb4210692322d2a06e7a186b21f78efe7d392fd106c72a4da9fca7e392fe4ce87521ac8822106480b2d28376733472b20291de45e92fe4e393ba1c6946e1ca93be27e9a3a662517b1ca93be818946d202d46e63392327f292fe20284b91cac72a1c0938e85a93b91cad38e4eea16a4e393ba51b836a390955e0a3838a2cf93a6811938a4ed917a4e393ba22386e68b291de1ca926d4edd46e0da938e4ee955e0a3838a2cf93a60e08e423cc8b9a2de8e6e2e493b66898d3628d8cea768825229b555f4e39f3a4ee546f51b92fe4ce938e7ed93b951bd33a7eb9f8e48c538f4e393be1d7858245e538f4e3933a1d79ebe4b1538f3c29f8e48c9fae83a92fd4c3ce9a4b7cb4a0bb997535cc7761b94123048826d346cb1235c469b34686994b6ce9a3e752d72cf838d14dcf8214d46cb1dd86c94a9cc4e64e4dc31598dc211f528b3589ca1396c7de86e4ab70f48c0e42845371d788790dcc81e1ae8b4a08290ce8f1a2e61848e5a2c983722ad8ada7bf8b8230985361744e5b08290ce8f1861217185d60dca171289c6120f983e2082881e171472f35883bd191ca2a35889ed0a4c35e30b420f083a0ee00790ce4a8929a613420f00797d24a4928a613419b2348a26358a3664a9411b1179d09016ce5a4c3401f0a480ee046955e0168ed21c7820e0079749016c20e5d286465e9805a0a4811a066946d191c6465d9829203b820e5d2811a557874e6cd815258a46470839a8a5d24293083974a0a49cd65d9437b296996d0a4c20e5d29fae7e39629083c20e7f29629083c20e83b9765083d0ce51b411b51b820e03b811a6199749046c37a5e2829258a820e03b811a5e9877609297966c49e025d9424b28b9a36778411b1ae837a5e2820e03b9a0e40498f604681ca093824a3b4979622f8c5a28b889e191437b0839a1203b42930839e9a03b420f0838836433962a02c97a64b892da5d0420f4b892da0a4962a0b5938e083a08663d872e5e2979e5e58ed283597a50a4c37a5d282ae0a4437b7e897650a4c8360de9f7e5e9401f007805b7399629007d2de4b582be1fd864e82c831a212805a0a49f227e39dce0d587d602a801d083c20e78b5e9f1d199d50f0c22e0f05e0f16685960d25ce32078349735c7325b35b370bb8e9a6cd5cc71859ea51f0c5321f05b87738848a7355b230ab98f1648c6168ba58a32a19c7d3bec0863be58037299c9a3ac9c3d5ffd2aa6d157f33a6a1755f9c5f615847db1fd8bd90e1c7da050807e0e157d3082a0a518fc8d2254863e78357bb3c58f715ddce8e5b156ef8ef8e7a2bc8f6d5b4c2d64c056431f1884d55dcb4a7398ea5521c2d608b9e2d4c3cf1a6c8530b5dd98b50b0c0aa0b0830d4c1c62a2194d477768d454acccda7604faf2ba876a0d04cc739c9cc5327cb3a2ae4acb5b48a0d2afcd4e3dc472f2ba98a11b2e04e73144ab3068c9d03ac6ca39c80ea60092b25f493064c38fae59087f61cb97fe7e397ba82d957652184aa3c8836a2b28abe2d099466368cc63b283454c0c20a78b46cb1b296423ebc0ea60093064c3984e521492b3988f527b7991e8878ee91b2c6ca1cb97fe03a98028919f8e5ee472f4ac80b252146cb4ac80ea6008f9e1b295767e3a02a5ee46cb4ac97d21fd80ea6008b421938e627e39f2278a97ba2bd83520d59df2336872e1c0871e5bb9ee25f9892a1b297f26c4948524ac0ea6009ad279081925fc8a2e264472f0af80ea600930a4c0a0b20c6828e0a580aa6b49e423eb81925fc8fee24a81ed03ac0ea52146cb1d9828e0ab95760af872d03adb8655d80ea5bb86ca5ee93064c39b1255397f27a7964207c87de3c0840678199217a7c6ca5ee9b125fc92b25f49b8655d80ea5bb8f320af84d6648d7fe1d9872e0a399211cbca928668a8e0c38e325f9889a1cb5b8703a98f65bb57430ab876a0d1838103ad48603aa0aa55d40eb52186ca5ee80ea433964103ad2b25f487f60af92b25f4871e52186ca5ee8f324c293023e69fda0d4835682c831a77380f203a8fbe3e99742146903a3f581c68a49e9e6e146cb521a0ae59086ca1f794411b2e09a5ff92b25f487c63c2a0ae5909f1e55d94863d08cda212884e1c785de5bb86ca5d060af52192b25f4a0aa054957582ad9a65d0609b4ac94265f452b38259642)) (q (ReplayFast.packedGroup 6 0x3589c39241c7ce03f80564ba90d209c933e4cc983223489bd1d2c7ce03f80561d28d724c8474b434933e241933228888d21d292ea26fc7f2631474b434933e0728aea4c3896222388962ba89061ac9dea1d292262c080e647d8a2226f8a5e48e8c568324d5f3a3921648e8c9b1fca2ed21dc77621d4a6f2258a7a62a9b0a436413f04f919203f934a1f3cb922de90d240c81ca6c298da34e413f46480fe4d2813e7c2923e1f3939a23c9fca4c447cf01591924eb80fe4d287ce4f08d6228547cf18688d2254a3be28581e235387ce4c489eb0b3895b3a38aa11f3cffe4b4413f47a919203f934a1f3937643391ea46480fe4d2923e0af813d251c24627e413f04f91ea0a39ef60c493121c79a8a49e47cf46480fe4d290ce48f861220388661c0a0b20a3813f8f092d103fc13e1f380fe7e3923e2d3919104fdf8e04f48a739093c91e4ce424e844bb20584b9181c75a1b9413f04f87ce39e8f1600c804a011803e3db87de1ff92067f491fd04fc13e1f386061859fae3c5881e219870239ea16a7e29319181c7ce176cf867f143b700c804a011803e31892061d086e644a413f015813e438923904fc946256877e0128b9a1f39fae19e835e2d280fe0158b922e28b7a00f8d863a9860632684520ed85da3cc8b428639e8680fa3421a587923d1886204f9e6e083413f00c803e04f847e49c8d62725479303f8b7a2e28c9a1df8056223803200f8f5234a9eea04fa31629c88a665345db1f39fae03f877e0128b9a19e835e2d28b9229e8b7a3e390362cf8d36176834a21c85fa15f909a1e445db20787cd0edcb8a18180fe2de8c9a2e683b63e38e6e60043b71f39fae03f8b4a2568ea617688660ed9ce1176c7ce160888e7eb80fe2d2895a3a98b7a2e28606326803e00c813e8c58a722d0a3427a184522e48d8622589ea0ed886e1768f4626e49eb73887cd181c7ce1d59fae03f8b4a2568ea673883b6181495b8dd87cd251de161f34273072827123ccae61d289451f3cece03f80561f38a2a28691924f090d24eb47cf03f895a0158a6e1f391ea054923e3c587ea3db8cf27d68a964f093120bb882e0f181e227a92d225488f24eb47cf33c93c21f3919129bc95a03f805629b8cf23574ecf6328959357d8ca4f04d570b5957529bc95a03f8a6e632939929bca6e015989a078895a03f98ca355a0ee4c44d577e3a0a648f4c3b0bb83c529bc95a03f8a6e45c80fe2568a6e23c913d29bd0d263293ad256d16603f9376256937639e8f163db87fe5f492f1256c0b248548f32cf888e22581da77548d77eba095183c0562e48b8a3628d623618a6e76a44af12b8d563578d9e352a11641280fa17944af28888d262d9f9e2568c5630e88d509cc88e2258b3e3d340ff03f8f1612b82724859ce683a92f109cc27203f84ae86291cd12bc032012804600f84ae83b84fe2d39e9e48144ff4539fae44a44d33e2875e73144af862827244682727a791b67808b4e46a4273183827212b82ae1dd877e0128b9a1ae867a0e083361a986ae1348ece21e44af18387761df804a2e682721ae867a13f8aea00c8b920118b8a2de803e23c8d867b58ada0b58ef208c9a0e0ab90121a99fde12b84527e4841512bcb92011840212b9f0523ccf8a23c9e49183c4fe03f916509cc4fe03f916613f860e09c48a72888a2a533427309c84fe45387760b797f109cc4fe45380322de86b2001841609c460f205914d13fc0fe35ca08a2ba930e83b92f103fc05613f80fe1839f8e49088a648e8cf31fa9179229c032012804600f8f7e83b8796481460f3c2860e1f99f85183c032012804600fa0ee4e3920503fc0fe13f9f8e46a44ff03f877e0158b922e684fe3cc8f0a3cb9f1e1fa835e7a18b3e4768a1a2549f4e3db923246d44ff2d280fe13f91f21aca0ee4c644ff03f8056223887e7c790f23c587ea7d38f6e46d8e8a3a1930e45e8f722b891e635991d63df882e75d889e22991da4238d1e42e8cf275f40ff015860e03f9f8e4b7871e1c08f0a1f191061fa8eaa21f90f647d96b67c38a9e3a28e8638c9ee63dc917a2139226359923a17792fe10b8c8a13f52df1fa9ffd03fc05603f860d4b1ca621e640ff1fa87c63c2887e1f896b67c38e8a3a18f7245e8f42212884e3598bbe1c792c643f80fd4b1c84a1c7884a1c0882e6cd944244d460f015877e2e48b9a0548f161fa860e4908f2e0d79e862cf93b228689527d38f6e4c692332a5882e27a82ee7b1460f1fa8f1605480563aa887e00c804a011803e4b190f63dc8f6e83b917a7818d6a3598e86481923a48c92264bf80e603e91f61d3860e6d952c74b792c683b9ce64bd52c70159ce64b152ff2348a224ce52c71fa8f162888f6e3a18f723598d6a781917a83b88d23aa887e4b190fe3df92fe4cee1160c689122ed871e10252ff22380fa4968c8a89f9c994b7cae24c387ea3c5805648c92c783b917a03a52332b8888e2248f7e32189420398f6e7818e720c687027db51df1d39b3545ecf168565107) (ReplayFast.packedGroup 6 0x3d91c680c9fae4ba419b04e81e606680fe4c891c603d827673992e9079c0fe04e819a03d80560b5a06e78b87de07881e65bb9331079c13a2b980f63aa8d55066c19a106824a079882a5109199079c80a3bf81e5092c82a5109165079c0f63908e7a1018f3e20ea009066cb4a27e8b0e2c080f62c384061f7a06e664a16a03b872646b413f4ec92fa85891d904ec0fe483813a04f804a00c803e011819a48181e62038e15079d2166378946490419b04f80fe48380f66b6819a27ea062091419b3aa8b9a2de8e6d04fc13a03d80fe483804a00c803e01191aa04f924285899f6481413f04f8f86251413f27e989e47f413b04e805648e8b9203d80fe4838b8a3618d626c689fa793924104ec05603d813e48e8eaa3e7819a0ed922604e91f504fc0fe483805648e80f63aa832a3e78f8e358a06227e91aa00c804a011803e481871a68e9aa903dc05604f84ae18380f607980fe223833a18f824a358933e4b193325f492ea1fca1ba4d38f7e8b5424b0928f761fc92ea4c38ae22ed463f01580fe286932218f824a3dd87de27b81e20d2463f2d28a7a2e28d4e358933e20786423e2820a8b99cc61758ada1dc86e10cec60e43380f5092ca1a2a59d0d079c0fe433933503dc60e12b813e01580f6079824a4ea89624d99fca7a792f9092c13e12b860e03d805607980fe2e48b8a361824a4cf833a4dc863e35c91e518fc33a4dc82be7a780ea2019ff23a383ae2be8c1e2a8433b1fd9e2a7f281e203a938e479833a49c860a47b433b1c788521778ffe4b3424b2e48b8a361805607980fe092863e2588a1a8bf81e24c89fca4bc833a03b463f3588055114c1c6766424b2e48b8a36181e60158a1a03f98a6358824a18489ee7f281e24c6934e3ff92e1092cf8272841e703f80562e48b8a48b920e48e824a36198a635892423e081e5092c04a00c803e011824a4818d5e015432b2e48b8a361424b2e48b8a48e805648b80fe4838d862868d6227b81e20ce91fd079db1a27e40f718384ae04f80fe0158032012804600f92c624d8d0a21d80f648b920e4898952234861a62681e207992063ff91fd079d2c648990f621f81e64859f5a6378329079c61a203845103dc05603f813e12b860e4b1893634288762568a1607980f64d792f223489e903dc4ae04f860e4b18936362805603d824a7f292f5092c7f601592c624d887e2349e2a7f289de4be91b643f861a0928a9e78196b60cacf0e2279a85092caea01588d22238a7a2e28aa239c889e09299960ca863d03dc7f63598d6a21f82be7f2864e4be90fe4bd8952234a0b678a98be3a181ea0d492fe03e80f5079d2c63628b5631181e636e9e2903dc9be03d890e2289d0136ec1e26b741e70af887e35a8d661fd864e78a98be82d81e207a81e627889de0d48e8636e926a49990fa26f92fe03da17e228890d36ec71e0c6885203e85de3ff92b9311c2be0be80322de803e4d788d2186a14a0789ade3ff9262052841603ea0ca0c6849e1249b412d5cb567f591cd2d5d38e1fd9dce18681e23ff91ad285d2c64cc93221868d6a3599fca4ba8a164e391c5285c7f64408d8a21f82be82d8e864bf80e603e925e10b874e2d5495b3e292c625694f64cc495b3e288d236e8d7247182be6cf881625692e921dd2c63118dfe3b386423e28f7a2348a16203887647682be2038f4e8524f7b19092c64e0880e8bf8f4f07884513b3cece1f6935d3b3ca161f6936537fd2c637f4d0b4b180fe0158d4e3118d0a37fd22e2859225342cd0a35387da36e9365342c0563428dbb3e294f5342cd4e4b18d0a35387d9342ca164d74c474cd8bb72859331183c4ae183813d2ebc6023ff4b0320a999200749bf1028bb62eb89891d2cae2250460f03f915a18391861d28f8a26f88125c549bf45c860e461874a015912a26f8d4e2c0914e3a3880605e8afa3de4b0389a8a1645a49bf18580fe456880e00f804608c84531758f8a2e2803e8889d461dc84511d2c0fe456804600f91661d2912a08c913e1809fca1f69bf6453474b03f915a4598b4a2c0874727e9199183c05645c860e6299199183c05645c8a1a03f915a18387463e091651d1cd621f6913e77f912912bc13e01584ae26f8c4644a8746466874a4599d6a342474b12b87464668b3a88689bd1d1c4ae31189be015874644a874a7d9914d1d2c822459912a342874a45a8a221fd9c5e71a8dfe1cf9549342c962461474712b8c4644a89be7d9914e1d196cd311c9be12b80562258a7a62a919a31191663c088127d7914e1e68d0a4614c472258a7a62a919a2c0df5e637914d295ce8e24149bf12b884303f91591e6cd62860474b295879912bd0d21f380fe12b82724cc44af01580fe1f3933e210874a47190323368b3e07288d23588a2a20d9102223887e2419f9e36e8e8631184ad210c7ce03f88424c849073589309210c9061f380fe434827260c80fe01589be09c9332234903233690d24cf8d62631884236e49bf03f90d24cf80562e48b8a1cf8d86))))) (q (ReplayFast.packedGroup 4 0x15813e3909cd67f2931904fc13e47c9cd6774931904fc8367359f3a0a38382064829a04f41df181823a03f836a01580f600c80464669f3a0a395220e08b0e077423b19580fd079c13a03d81e602c9165079c05604e84d603d405703f8056079823a03b8b42651916508ecf8666d89f9079c83625180fd015c13a03d8eaa0158b922e28d8607988363e780b24a29185079c1e608e80f603f82ea1f393a908ed186079cb922e28d8603f805664489f903fc0f603f8e7a08e81e604e8eaa0158b922e29fca4ba824a3e1933e3618a2a358915a27b88161848906078933217588f210b91c65df925d092c0fe03d813a08e9fca4ba934e10187de1cc990a4a841e7079823b04e80f602c8841079c84207980fe015823a4cc8a624349ac64cd423b07980fe0158a222239c9271f8a5e2279335079c0fe4cf80f6015884218488721f78c3d066c5a284e413b04e819a78581e60dda3c6079823a03d8b4a390874508ec1e62048b4a03d80327eb89fa8c6824a47c91b63a0832a7ce8eba0a387025488382219a35a08e99d90caca6e446424b07980f67eb83762a4828e5489dd22c3a28e4a441e703d80fe47181e6492934e7eba1624ba41e703f80f6390934e7fb80fe) (ReplayFast.packedGroup 0 0x15c05603f80f604e8b3e6c495220a39f3a466413b03d813a07780fe)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,114349),(2,10505161318092839),(7,66148476),(21,54101697),(22,66447031),(28,40025478671),(44,25807876639),(53,4439367835568381575),(55,26757124263),(56,979322498721404693058692),(58,32260022326),(59,50419776),(68,27026076295),(70,2143143161478819106341),(72,7332185669703813),(73,44380805),(83,13766483845257),(84,8739634713),(85,6836920775150724),(86,13431479821),(90,10351223251427879),(92,1182753896725525078029453),(94,8335932954),(95,2032895928412056134284),(96,6838850027077269),(98,8811378329081483),(102,6697905983149711),(104,3734771896423428),(107,3500891359399975558),(108,1922161385590969673873),(121,54101696),(124,6838846670840452),(126,3735817411837107844),(127,6838365632402564),(129,16383071298190),(131,23127204476),(141,13766481484425),(144,12736898866825),(145,114368),(156,27567425169),(157,16257412633),(159,8668436978558105),(160,8460565802721421),(162,12252775786643),(164,53821073),(168,49099411),(176,3360693767),(185,93843),(186,16508944161344),(188,16588409740297),(189,6414433838246534),(191,16242941450921),(192,1097437019286539520254084),(193,7366887130079885),(200,12528190827145),(205,24736245896),(209,4492423663213421197),(210,49888910),(219,21380015758),(220,6802426153476663),(222,14114516705934),(223,6838640511356036),(224,75916),(225,3970215149742133894),(229,3500750621911618697),(232,6836922120737924),(234,8739634702),(238,21381065870),(239,8398561123917),(240,54359711),(241,25543126158),(242,13078081645710),(251,4494115958587740834),(252,20218434833929),(253,39220170789),(254,39209685029),(255,39217809924),(257,32830014),(258,290681581417453893118873634),(261,15691170269828),(263,20210784423430),(264,20217230544935),(265,20217226874374),(266,20217230544390),(268,6486041818108039),(275,300148345282963164646997562500),(276,31724493457),(285,8531211577296034),(287,8174891275718697),(298,1135521116681964424876182),(300,8777702155579052),(301,14041896524423),(302,50687641),(303,4268676113450),(307,12806288080415),(308,33483489951),(310,16312470165133),(313,34426184421),(314,16257412639),(319,13426239761438),(321,16378901371947),(322,40012109322),(323,8878989144768023),(324,40024692234),(325,20492646372874),(333,34022458032),(352,17412250759313),(367,13219145481783),(374,34020360863),(380,15761905113740),(391,7296518382493316),(397,7049676660424216),(401,29662734),(403,16525049369),(404,3970500136137726084),(405,53835417),(406,10774259678340626),(414,16655125669522),(417,8918446095038125),(422,4367980190405057186),(428,17140997254809),(434,4620463720573999689),(435,2198916836665126888580),(436,4268138187798),(438,8493544826542216),(441,13426250298001),(442,13081444705446),(443,3681635201917462672),(447,31320526473),(453,31317904009),(458,7774040773145),(459,8398963777101),(466,8776878598490248),(472,8330251637296),(484,8880231865969224),(485,17626208497305),(486,16404225591),(489,16793484826),(491,25550480554),(492,33349009468),(496,8812267649721498),(502,28869151),(504,8598674239001),(507,3357093232096595999),(518,25952075418),(535,2217327444667354389644),(553,8882980645038704),(556,11406618723912196),(557,31720821393),(558,8777846447239273),(559,27432946308),(560,15695473642116),(561,30654171780),(562,2226604753794581728388),(565,16518620176438),(574,20034368022),(575,11907968342152),(582,101013),(583,2273154701721233337481),(586,4620604801802130082),(590,3898442473245577348),(591,15970888681608),(594,6838846670838916),(600,15187345951),(602,14247785994379),(603,39209683460),(605,8606340913690),(621,9024615133846203),(624,16245767637132),(625,8318658068952716),(627,4494186183313417382),(635,14784962062),(636,19493323295),(639,16383207118022),(640,14321487285390),(641,2198916836179791387780),(642,16383207115918),(643,16383071587470),(649,25946832529),(655,3970464951765928076),(661,15187350071),(672,28368792755),(678,7157582147080),(682,17625669534377),(685,7335878853892539431),(686,2310138262135676155022),(687,62714942),(688,1182643179314186465122948),(689,34426185883),(690,2217904083475996680334),(692,32830020),(709,9024614858828428),(717,4439367835569164935),(723,50675345),(724,16378902418055),(726,29978878017),(730,7173748923172946978),(731,17349582638796),(739,17074703650979),(747,8495814055647886),(758,28867615),(759,8915484839593105),(761,8883536054536340),(767,8330240348703),(769,32400839881),(770,17419646114477),(774,8213862748890262),(778,8142874722520726),(779,53818513),(782,25549422222),(784,8918789685604002),(786,50133625),(792,16269995561),(798,24603604110),(800,4494257382739767465),(803,16026833573968),(806,8124085600823),(807,2338025114115746641038),(808,65910924),(809,8742248280051849),(810,4476028846138249758),(814,8246431608559242),(817,9024343201886839),(819,25952349869),(823,2328619624046946210358),(825,8606339621477),(828,15187345979),(831,12806291751487),(833,16587347816593),(837,32827500),(838,34426181787),(842,16524535210637),(848,29568342037),(849,2365749661827406060194),(850,7155734524663464994),(880,1140297884921131462365225),(883,34426185876),(885,62229133),(889,8742042127131304),(893,8739149580353048),(900,4620181701088600209),(903,24607281800),(905,6556962062936210),(907,17212950832818),(909,34405909049),(917,8777776389260450),(918,50133559),(937,8741009044106390),(939,32400841358),(948,45174824),(954,17625670340792),(957,16034767653517),(958,15691842407049),(980,34426185964),(984,16269996073),(1001,7009925527627107332),(1002,41221651002),(1003,17131724417160),(1004,7154040715702963204),(1005,203559),(1006,7083676930625537058),(1007,7298155903778819076),(1008,208749),(1009,32400810632),(1010,27971127435),(1011,16808974921),(1012,2199422119911302156368),(1014,25953136785),(1016,207629),(1018,199439),(1021,7638342180358),(1023,8386755707361934),(1025,201509),(1026,16309645560461),(1028,78476),(1030,10384342939601924),(1031,162599),(1032,34011449019),(1034,199467),(1035,40026002959),(1040,8458639104877199),(1043,25952346175),(1044,4620463726890149013),(1045,14252096430734),(1046,201515),(1047,17350644559928),(1048,203571),(1049,16267636249),(1051,7754883078363156),(1053,8671741968485559),(1054,7779817134604),(1055,208751),(1056,65367705),(1057,208709),(1058,25953919129),(1059,7011619336587609122),(1060,7282223098774455330),(1061,32043582),(1062,8882981872425069),(1063,201589),(1064,7335878509758284834),(1067,16383071558791),(1068,9024618894564013),(1069,8606203289677),(1071,40025486379),(1073,66401420),(1075,49102481),(1077,21035958691349),(1079,204661),(1081,65631907),(1082,8495816743920270),(1119,6839052829272717),(1143,33468273311),(1144,16808964151),(1147,8386755707359886),(1153,1681505132091699915806),(1169,13081847623345),(1179,16808968729),(1193,8606205928009),(1194,6836922119429764),(1195,32830062),(1196,62192188),(1200,16243745966225),(1205,53818508),(1206,17694120313015),(1207,16794285624),(1216,41757841),(1217,13288408701585),(1219,17140191948447),(1243,49903267),(1246,20218437193225),(1252,3319864936206447126),(1265,12806291791926),(1289,16808968763),(1294,17143546867857),(1295,3500680253165605508),(1296,49888913),(1301,1792762621682012202116),(1313,54345369),(1352,57767572),(1361,66418359),(1362,25549692993),(1363,74373),(1383,48050824),(1390,4638196160786668684),(1400,8777846453801656),(1408,41755271),(1412,1921962380578309609604),(1424,8598675027504),(1449,17418424774289),(1453,32828478),(1454,15145839962245),(1455,57767445),(1456,49114783),(1457,30964795),(1458,8330924036664),(1460,41759377),(1461,31751227),(1479,17412108395142),(1484,8911832345516612),(1491,14252498821764),(1498,17418424776337),(1499,29039080084),(1500,1182643179880025184868996),(1501,16283191),(1502,33200091796),(1503,8330924020249),(1504,34002515089),(1505,10623422988),(1516,7084172916627591),(1517,539329297475363698656260),(1518,28867643),(1529,11911330875532),(1534,16588953958033),(1535,1792762621681474276484),(1537,8883528656810015),(1542,32400837777),(1555,17412108402321),(1561,25952072337),(1565,8605121413691),(1573,15187350587),(1576,34411178517),(1577,16806878797),(1579,49114797),(1580,16796644895),(1582,7779823686192),(1583,16391618074),(1584,16794271258),(1585,7776059034686),(1586,31752763),(1587,25953123993),(1588,34006199967),(1589,14041767813261),(1590,66418316),(1591,32801335),(1592,34408063041),(1593,7084723748284551),(1594,15896651830404),(1595,40026002954),(1596,48318100),(1598,3608801138037805592),(1599,34409579039),(1600,12806288081471),(1601,32400839313),(1603,27836125841),(1605,12814753958238257),(1606,4565396738120684678),(1607,17625668504248),(1608,34423014075),(1609,7190485437323908),(1610,7754883076794508),(1611,11842328232497),(1612,27971098740),(1613,9059734271648429),(1615,30655220365),(1616,141381939357399650059785081862),(1617,29577009809),(1618,12531010440324),(1620,17212682106551),(1621,66451084),(1622,16929735394966),(1623,1021888558582964276238984),(1624,65874060),(1625,3284542999021292676),(1626,28368253588),(1628,1792510419208315670660),(1630,31186573993),(1631,57760395),(1632,12873804882572),(1635,88709),(1638,8811239277409360),(1640,25147043494),(1641,45429393),(1642,8738856991),(1643,31863179908),(1646,34006197421),(1647,6615302569379005474),(1648,8598674239519),(1649,53579973),(1650,4545549311177687601),(1651,7825802248399991),(1652,30963231),(1653,25952349841),(1655,8458012553421389),(1656,25147043463),(1657,31863179925),(1658,3681492044319323160),(1659,17618139967661),(1660,39123577),(1662,16517676720159),(1663,5921439236297348),(1664,1197068966796021677518498),(1665,40025478666),(1666,14937676148402),(1667,50672264),(1669,17074703664808),(1670,32397163704),(1671,8882986310277291),(1672,31749663),(1674,12117892223628),(1675,23667754636),(1676,20562438546962),(1678,34007774905),(1679,6415121815205416),(1680,6768205708164639),(1681,8601641915870372),(1682,16792293823124),(1683,16655125669531),(1684,1163494918183321801921668),(1685,17412108395147),(1686,9024610158062225),(1687,53578405),(1689,4566455991158276269),(1690,17418830568084),(1691,4186073337319740068),(1692,17074703667395),(1693,20080727443972),(1694,16269988377),(1695,16809259580),(1696,3501243961184164484),(1699,16249383901860),(1700,16593392081550),(1701,8878025997609512),(1702,7085755747341444),(1704,16808968735),(1705,32797444117),(1707,7779279737414),(1708,8330655592489),(1709,8918513877615778),(1710,14868009003144),(1712,17614509204009),(1714,20218434833935),(1715,3501384561233044614),(1716,34006182028),(1717,6591732504930444),(1718,32798240409),(1720,2217218724401391112250),(1721,16790816371348),(1722,4265089115922505),(1723,10623421454),(1724,25652654128),(1725,29712021165),(1727,34408853054),(1728,17615851425833),(1729,1792510419208315668489),(1730,53835437),(1731,53828250),(1732,53835409),(1733,7331085216436304),(1735,34392539707),(1736,48318105),(1743,17624583208081),(1745,1792762621681473227908),(1747,12806288077855),(1748,29576992789),(1749,6768549867106967),(1752,57775756),(1755,27555080337),(1761,2143143165740500405285),(1762,8329638419),(1764,16930540704406),(1771,1922161172281818157702),(1790,53818001),(1800,16270811721),(1805,32828526),(1808,188199),(1816,65631927),(1817,2301059672482278079036),(1838,2143143165754999853604),(1842,36764281),(1845,50689719),(1849,93855),(1851,8915756895520908),(1853,15143429023889),(1854,14321486192143),(1855,8467690592780),(1856,72393752322609996223789972327428),(1861,14252080952391),(1872,8329638414),(1874,9804459013),(1876,8777498014091400),(1878,145115121196138077561203200518),(1879,125589),(1880,16383072345223),(1888,32823356),(1893,16247378249356),(1894,16242940650124),(1904,7779815546921),(1905,15902035250318),(1906,32400307885),(1910,4566173758381447842),(1911,4151347050742367386),(1913,33468270233),(1915,66398348),(1916,17418838718651),(1917,16383207117454),(1918,17205419661978),(1919,34006194847),(1920,15494687),(1921,32013335),(1922,16383070510219),(1923,62743199),(1924,7118946850904203),(1925,50675353),(1926,13353362459780),(1927,8918713705230390),(1928,16455825723560),(1929,8847113526539938),(1930,17055246),(1931,41757838),(1932,31772728),(1933,34410422441),(1934,8883535517665428),(1935,32797448837),(1936,53835412),(1937,4405822569616452),(1940,203557),(1941,1211162225437074199763618),(1942,18427031591428),(1943,3970004592727493764),(1944,52529829),(1945,17626208527017),(1946,16585195552808),(1947,34002517649),(1948,54357663),(1949,33604335282),(1950,4439367835568378503),(1951,153383),(1952,40182405),(1953,33612203679),(1954,156455),(1955,17273598334602),(1956,7933279758),(1957,199463),(1960,1792258112351080090756),(1962,3322579573783420494376),(1963,6489413230045192744),(1964,10703753898648104),(1965,185137),(1966,17419511118011),(1967,25953136813),(1968,8777430504675472),(1970,48053913),(1971,2237804076113101858),(1972,29573330053),(1973,65352342),(1974,27833745050),(1975,34426189044),(1976,8777846443307177),(1977,17143951617705),(1979,204605),(1980,53828255),(1981,8738583060),(1982,8742592823282856),(1984,4367592538999445154),(1986,49102489),(1987,32827452),(1988,4566420599288202402),(1989,20493049026058),(1990,8460429710954664),(1991,65355417),(1992,16390831642),(1993,8777841881485974),(1994,17137095488148),(1995,8336981529),(1996,8739634710),(1997,6836921314907270),(1998,32829972),(1999,16930138320534),(2000,32009759),(2002,57750681),(2003,32013367),(2004,17137233380505),(2005,25146769038),(2006,32014903),(2007,33469329055),(2008,1178105532474597809933474),(2009,32796191),(2010,34022482605),(2012,21380014731),(2013,34410426541),(2014,16807658043),(2016,17419498516653),(2019,30239),(2021,25550483114),(2022,25952346271),(2025,27836909713),(2026,6838846670842509),(2027,50687647),(2028,7933279769),(2030,34426185915),(2031,8777913827689634),(2032,4620287239821255245),(2034,28191),(2035,29712021170),(2038,8329638937),(2040,25543128217),(2041,4123729116541448),(2042,8330655601208),(2045,17624583205009),(2046,66401428),(2047,8598675027512),(2048,66401433),(2049,57767577),(2050,16808995896),(2051,20013134358),(2052,13219822910619),(2053,8527424342798999),(2054,6306119838363158),(2055,15858438678),(2056,66403993),(2057,66418324),(2058,66418329),(2059,44380808),(2061,20030189081),(2062,17418424774801),(2063,32941109914),(2064,3500503712831706249),(2065,30448201),(2066,41759374),(2068,31778872),(2069,27824829063),(2070,6837541000781444),(2071,56716953),(2072,34007774903),(2073,34006988471),(2074,8882986311865036),(2075,49888921),(2076,31775806),(2077,8318658069502604),(2078,25549696675),(2079,31729223820),(2080,16593392079502),(2083,17419644029660),(2084,17625670316183),(2087,65352328),(2088,34410429585),(2092,7524332052),(2093,15853960729),(2094,16256613913),(2095,16257400345),(2096,7157583221318),(2097,7774041305129),(2099,16259502617),(2102,125508),(2103,16267636791),(2105,17626208522393),(2107,30263),(2109,4566174034208326818),(2110,7048716754104841),(2111,620167079206041196209210530),(2113,34021169307),(2114,8918925657080994),(2116,9024618767167672),(2118,5024048755222),(2119,16270782519),(2121,9700204386884),(2122,8460291861991589),(2123,13081444705449),(2124,48053914),(2125,25146769041),(2126,13081847623334),(2132,5507912076296),(2133,27824827527),(2136,16808963609),(2137,20080190573060),(2138,32830008),(2139,16589365548230),(2143,276136600307031751799606276),(2145,23932512403),(2146,15482393),(2147,66403988),(2150,20222484),(2153,8177090298945577),(2156,34426156661),(2158,32799799),(2163,7226149638835332),(2165,17213353486002),(2167,16395311642),(2168,13837351069841),(2172,539329297474675428062242),(2173,27824827531),(2176,33483489975),(2177,17211460253338),(2186,16517684060191),(2187,8777846040658616),(2188,12806295415839),(2189,25009659935),(2193,34426188475),(2197,16383071587487),(2198,34426180325),(2199,3500820990655270020),(2201,9024343216869048),(2211,17205822315162),(2212,40012109327),(2213,8738252460667415),(2214,8329030021652),(2217,4566138562452722820),(2218,7297072981956238),(2219,14321487285439),(2220,8736602387934743),(2221,17066897763864),(2223,8918231200126116),(2225,8918231200123020),(2226,16588423123601),(2231,16805558331),(2236,17411578094746),(2237,25550480557),(2240,57753236),(2241,49888915),(2243,4268138193942),(2244,34002512017),(2247,53818516),(2248,53821076),(2252,3753832774570418830),(2253,16807655483),(2254,6837403560780425),(2255,6836920374337156),(2256,57753228),(2257,12114126246023),(2258,8388202041261710),(2260,8671741968485545),(2262,29712021162),(2264,8388131031955086),(2266,57767564),(2268,29576997004),(2270,34410422431),(2271,8330924027945),(2272,3500750622851404937),(2280,7048439730082438),(2281,31326309001),(2282,16404225610),(2283,27560064148),(2284,8882986581084364),(2285,25953923217),(2286,27832184479),(2288,45426833),(2293,39202081293),(2301,20217629527567)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28513,get4 s28513 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28513 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd049872619d1940ddbb66289ca533fce9a0b787521bd429b33f8299124c2ee40d41a783b80e900bd95a50f81a5008c1ca6db802e2cb8022124402f6db8b2e6eb802e12450db3dc8f763c08f163a397c125ac51e25a50d7360a351434d7ca1c4971142cd71a02c95ed427d50602c95ad16fd5ee20096f90a6c29a16f494b8c1894916fc5be58c43bb5839aa25d842270bb995a08983b930fcc3e4fc508733a9d8123fc20a23f503720b9b9140cc1e2750500b53480fa4fc49af26b8a75347cd1e402436f2cf99290b8c2e20db50230d7a011280c8922258a01402cb425dc4fe70328a0d3b9cee630c4fab0d790c52c4c0c279e49c72c489c53deca727588a753b0c6a23ba4b370e89e2d0f2c3a20f241ff3b08501069c1fe1bd419f0b68b363eb40d7067800206940cf08c80ce0354efb051814e2ba8b35033c0ce08c4ee72ab8ee5002d02a00244431108ef9230c8f62304f4f01a9e59068c162068432f0cba3a1079c1e653745ef7ad85ed3bec2e60134dd34de9c4237448772fb85563be460701b89861818875305cc16138a129304cc1228d99dd3d2cb0a6d84c135378a3a53144271a5867e6b540bb30480ba109415755381553cfc51e1314f271fd8f253cbd40a20094913acceb24f84f271fa94053c3cf0e59c87ea5964f0f1fd88026044ef71fd88026034cd33348f2d3b3d87202c96793b0c07e0c0424b3a8824921bd93621b4eb350c80fa52b4e9f207930538bc81e7b6822e8d8486b18b8f8a21a4e173d29a8e6ad49673e59d11009c026259424f294824d37fd56a227956d2adcab6409496725986510efca1a0ef4dd33038d6d281c23e281424f08b824d2cecf7e2ce49371c88935125c8921254877261887526fcf2626f48433a4884111ac1ea11a41834db818124ac76624a4ac32b38ac11b3c23e1b34dbb0f9a059327cb463274c3f4fd9aa24f447c31c3872653f46eb19aa185125cb7a2e68c3d0dfc892225849508ec82281e823a20899a21ba84460df865e66888220f887c135ce04265c4d6b3df9e65357ce9a1cf8ef1280ca020154d573198e0d342c0568cf4cbb2c48b326994be32f886a931fc7ea1fd965d080c2b210386a506bc2028cf81ae103998131bca2e8304c473a58e921a64c3f11d889689580551bccd6635a90a109fce9a09f466320b86f21be866211097fd307cbca07b8e4e4278fed19bcf223a4866e2104be710386b511cc70a11c4be375786a52edc5f668a4bb3100851a5f948bb22e8dbd2d5c37620a9df92d2c43e13d4b176ea9c462a19c51089e1f6089804d172c42e180873665ea12e31b8c7e1998ba614885c92c0ce3222e4ab33a786f11afc6be15947c378987c22e949ff36a9c8126acdea15c47771d794391bbcb2a2cba28d16ec81e68644e72f88bf63bc44972838055122c77650e448726a857111cc7f22124467208873e0b986ea1bb9ace7e5445b09a807e099424f20a8d7a8d241772c487bd024cb4a1908f8627f817602484e678d841505dcf8605d89fe2ac86423b484721169d321198496737824e6d6445b190848a121845a6da824e73c44731909cd273084a211c9b4a72d824f093887216e8e0d2accf861d59ff527fc3823e18b422c5a0391bfcaae2ac8c31137cf221ef44c72c28b1206341773e1864205d84c61c5887a137826d172c47617244c780e8f865a986421d58ed22b686fe6c0423f224889627f805505dc6423e18b56093887a1378b022d586423e1887a08f8dd205d84c617344df1378ef52d5cde23e18d1a43144db22488960158a5285b418735d8c6a38341772d28f862d0976a0618d1a3d6817643141873e1864221c8b4a34084da32e81864314b4b3e18d22346978111dcd7a01584752cece628994b036c08ed12b6dac2702494b4aa894905dc1767a34abb3199f112aac6c27054a9f0da87b929ec33e0b48e2529bdc320c29b31288c6a6389838a00e9949285db0e27ecb322c490b127ac2da63946eb19784421ba49bf19b8e2d1b6c6421b6476f1dba3820cd495b2a18f390ede0360ed49473648da270049371c7870655e490f2d09df1241c2ee20b945523cc35e0e8a1560ca48b36ada10a7b748a32ba876a84448772f0806e22c43f305884620fc48433948e2d202ca2a72447cf0f883e6172478300a81451dcd9ca53b47474088055182c60a140471b7c7960d1b8c7ea21246bf1ad8f4a2f9463f3008bb21278eb27aa460f2f383fd108cc0e10841a332f81a1181d0863f981a5135c6be1e08faa43544af02299ad124cb3e19443f332f83f279f8511011cf8a2aa40430118041120c75a6c8447b157900911acd66740444f88b9c65106cb3a68043b70b193910cee07a113432b2d099190bfcb462ae40430109a550a6c7f6690424b11186f908ecf26654411b08e811a72e846a11e9cbd08ec23a6e184821249cd908edcae72a849e72c411b116846604641e728694e1077c5ea7a2842104fd67a390967504ec5f60bf40ff1009e39015c05607940f73908ec1) (ReplayFast.packedGroup 6 0x12a80f621e8f8e422901206d81da68384820ab81ce0bd802a00e88a100ac2ae81282d602f802900ec2d20338112051803a38985462d48d4e35e947251f94823c583bd0b4c0c665982d200a41133a087de033814600e8e261518b523538f75033d77a65a80062b981120cf80ce17082d229286cd044cae60448a7a0cf85460b485ce0138d7a01544cf33a8f3912ac4021af80fe69b43ab1ad82861aa437b0de8ad623a9b450dede0a2838b2e0f2434b03d8ec50ccc0f6333432724784a90c5c86e21942f77af80f71d787560d280f68f09a5a0d2862a071a3c203d8b4265f9a2e5e08b1e0d88b261eb83261338b2e79b873221680921c0883655383320bd8aee64380565c7a33e5ec42f70c5803e0bd8ea50c5c28e5c7a33e09680e60c8810a03180ca1758ade3538e720c5837a0ea9a3e82e8caa78c43ab0ea95e90c5e2960c5437b0de8f163da437b2698ebd0ccc37a8cf8332096826624b8aed0decdf646a43335c7a33e096832204280ca2b78e720cc91b663e9e310ccd51a6748d450c9c7427a083320c98ea635c434b1d780f61f385da1d587ce03d8faa074a18e1fe869e0d2a18e1a78faa2d09e863d5837a216912e7ea434b0d28f52156a3790d2c0f686386960a98faa074885a2188f460d285660f98f291fede161f3c0f62d087ce3e18d223d48d1a80f47cf1d787561f387024fe941e3d894191f3c7ae1cc9f8e6d344cf03d8d320768a166c39dee218a10611fc6a215c41cf07482aa0e040f70738b4e1d580f618b81ce11f8f8a8de447f073998e13387ce11f44cf0739fae1eb80f666384ce1f387fa494925a25247fb1ff849625292763a096b51f3c0f60739e16663862e125881e252834a0f883de0f987ce67f8dc1133c70285a94a50eadfca5b641cf1cc875a1d781ce1eb83aa598a0ee59243ab13387fa7ec83a91feda2257744cf7f297c1073c732073a3c20a387ae1c084ce1fe894e7ce9645253c7fe86e47fb85a965d133c1ce1d6a3c20a387ae1c084ce82c87fa7ce95791fec7fa86e44cf82c9f3a56541cf1d781ce53c81ce50881ce39e87ae67494a9073c1ce1eb84ce14cdf8e50744cf1cc84ce83b9401133c732133840507ec69615c41cf1cc875a1eb81ce5298e7a50184ce82d41cf5409fca55840f71d781ce66380f62d3918a464894903dc0f607381fa1d5998e11fd27e4a0894907ec0f60739ef220d81fa07380f62d38c527eb8702837948d03dc1ce2d381ce1d580f67eb870250a9a96847437b115869621688620d29faa67f83e22e3847d03dc1ce2d381ce7bc883603d82ea53740f71c080f5073c73207341fb0ba989105fcb3e296817d073c75a1d587ae1c085322b4862a8f0954e1a592c2336828e073957a82c9645073c28e32d82a62b481c668ba2b2073923e5469b060c541cf0a981c668b835a7ec953657795d63c299d22a581ce62c9e9225381e209680e607e8c5656f837a41595ca87795d107ec1e236d891635389de56f820657441cf47a8a2a07381fa5744cb7565a0b25974ad3529948a780941d14cc75a1d587ae1c085328f0828e2b49f3a55f8cde8a64ad32b48cb67ec9f3a43f4cb77ce953a5768c528374ad33a09f3a5c2983e5df959914cd1ce03a9472500948e0d68f0a39085328029f3a2b489763398afe6ac8f3a7fa8e7639f829632d924e5ed51cf3a091ce4789e0250851cf80294a9361c94e6434d47351965d269c45636141af084805606b448726984851ebc80e146a35a1eb868254851c70daa00e8eb51b70ba95c5441c36a44151af0af831945ec2be0c34d873169ae1330ccc236151073c8a28d228c8a27e38d477f297bd228d65e83b96451e5dfca5d1478315c856a1049f0100ec03a1e0467b1e58e622288e926918e968248ab21ab8fae19e87160128d45323ce323cd8c8e3bc50ff5ab964a5ac8c625814ec720399ed169c68a15842b30ac80860cd4533549957e03dcc5203d408702180821ad4447203875e84e98ae7e5844616984b216885320df8e55384c8aa3918a89339ce4a339402b00a83352acc3ea0f786a9247cec6247494b20789491b0dc3e70786c26f5402b0cf8ae6051802a0218e25289cd8e74949ab3218e11070ca26070445b1998ab1070c496207862e43f894a08281c210389aa116510338c9aa543fc81e8284a1f529a0ee522472f287872d3cbcf263cb4a03280a33109fc75209f44972e88495210cf1a21050fb1a08381288d5222884663656866129ed76e29e44d720e84d53f1c9be0fb8ef13cac22e01592a921ccf2a881445b280845a07c41cf2848a3609981ce57247e721988721d78f8d04acae604a47a31fd884d1e7ca2e52b43ab862964906ce1e229781b1048ca62186812258442cb294981a0848fc611688ea052417b4a7929635240731f9835a3c2817a8cd8e3e7cc83aa1e8879e3d082ca68c8071383df8e6329625309cc2638350f72cf96b9048ca6204850f30848205438c0fa28e8c567f949876e3898674e412b1ce82de0ac812a)) (q (ReplayFast.packedGroup 6 0x3f6402705e801e01180265d19f6612240270119fae009417b0118f32083861214d962605ea0627e3976105ecf32083879658940470088e7a5b287028ed802239e92a60078b425b287027088e3a3918e3220d87de3db96c63dd8efe3c48d5a3d788163f6817a336972e412876231885e5008c4b201180220248642007810339e81021c0a009008c0224ff9fca7e3944e7359451008c0224f580460d7881a12c883651390663168ed279a875621e88663e187de0cc404723d84b200881b208d8f8a011814e4f5a0fa6ce423706c9469009c02658941b306c8236122cb4e58942371dd84b106cc4b2024801e0098f8a88099227d9a231009df8e1e59cd65d840231d684b2009809200780223f681b27d9848a619974506cc6e6024801e7ce8e420a3a04606c9a225d541034138405009c022009946244f913a23d82ae4049a0e1d6996a5de819201f97865178b3e195a1ce0e294520438b1e20096d63be9469009c8f62d19a0e1d682ae65a977a404807e009946a44f913a040863a043887a8738f865178fce007410301f82360518eae12d40270118ef9008de1623d93fe47e91fe024801e008961a8118e3239096263e286c9008cb3e29781ca1b680260409f3600844b312c828e176962286697920a49465176c4b20a3a19a5e49f8e5d79b1251944b317e97a217697928118e3218a96227f29f8e03a84b25d7462b17e97a20d788d67ca8e8e55582c68079eda5e645db2cf95225d785da588a0ee23545db2cf85d917ec5fa5889fca7e380ea735975d17ec5fa083946517ec5fa58899f220d82ea8c8979117ec8360ba97922cf9f3a0a385db548a229170c82a06045bb55396020bb82e67a845a71d48aea0b782ae3eb858238c8e627de801d160c6b61c58d5d0cfc812060a18d038c2e655380420384333101801d0c8c7663f142f738c8f3622e41c386e82c61c284721b4a0ee214831a1f5901e4de4157800801d00ac5de00a8039048c1da73b40f703d9d1e74a8d9274b40f703d8da63669d3503dca26748403b3f48da236b9dad00acd9e36c9d9d001c0f600a99d6055800600a80f634187de669862a21e8f8a8f0828e0719a2e03382a6024812216e81c23f6803a5b59661048c1c647c95ce8668122570415700a80f6675802a001a3c203d8d061f799a618a887a3e2828e07181c205585ba101a1ba59141578ad96b5033c1c65fe92d5001c3320bd85da033802a18a80f600185a6160887a2d081c68f09e6e65f838e55382a63e0886668b8d460558b268cf87de096832204280ca5b18aee67342f700a80f667585a60018eaa033802a18a80f61608b42071a3c279ba3b60cf82f665f838e68b87de35385c20558b2609680ca0c8810a2bb8ade39c8f75176d10603345a700a80ce0718b420e3836218a9a2e65f80f61609e8235c40cf00a80f63a780cd0bdc02a0718f4a18a9a2e8f0954e0a98272099825a05f837e0bd81563f98a650bdca4e0428056055417f3cf997d033c2f617e80ce00a862a03d88661f7a3c20a381c6675817e16e96625dd964905fd59a5dd957d033c02a18a80f621987de8f0828e0719a2e03382f617e954e0a9817e67582720998a1216985ba3c08f6e86e8a9603a963a631a19a58f8a4e58d45a70998f0217685a656480ea3a399d254545a728498a63c0a19a2a48f6e39c8e8e55c956a169908505fc02a8f0954e18a80f621987de0a381c668b817e5d399d618b85ba3c0a1ba3dc80ea358963d18bcf0286e8f7203a8d6255c45fb6698029176df4e55b45bb0af830e039903209645a72b882063538c8d09cc212342417f09c817d12ac88e7e9805511fc9fa8eb434b3d48ac615690c5073d14e7f29129044cb222c68c1a842402b00a80f67e0811203d85fa33381ce7af8866500941e50187de3a096c5044c02a0d28f82044434b03d8cce0d243b77f280e90d2c0f60d29ebe287434b03d8e7a7af9fca67494710cfcb420768d326559dee11f8f5d029e07a029431781e81d206d831611086f90c5c1d26a0427b06d8969029c442694402b0cc81ce0c5948e0c5802a0298f8a0d293c5029c33e03a8f0217e8836500914a450914e4519f8e0af94720da880e8a3851a8bd9b0a2c3864a51f8a3633a90863ce866a09e9ed21f280a641a433f4f6914e4519f510c5c1ce0c59fca50843177f2802a073833e0c583b683b94050efc28e41b43b7506912a44882c63c08e8e0da83b650498a620386ee8bd94166bd866a2a89ed21879d150edc2c607691c61c48bb24fe433f4f4912244a9f510c5c0f6396886909ec5a68dc40a706481b6266899201388ae2a18af625580a609e8fa50b4e046440a199073c0f6073402b03d802a073c5fa7e6402b00a948a00e9f66507402b00a80f616e80cf03d8f8e7dd402b00a80f603381123e3862e21987de312a0ba59240cf03d81ce1f783b500ac02a03d80ce53f9f8e7af9561033c02a0338c4a073c0f60c5411303d9f75033dfca547403b60196b100ac5fa0ab80f6422887a) (ReplayFast.packedGroup 6 0xb3406301d8026018802203b94fa070960a024801e49b962602ac73e20883b1024c06200880ee01d94fa070960a551802501dc02601da02a007407701d806200880ee0249626420833201d80620249626420a1ba582409301d8026018802203b8e42195961a81196162b9a05e0cc840501ddf0a009c02602a80920d7807683ba1325d140ab01d802263280ed024c02203b80760098e0d01dc06200880ee583835e02480265d88e7a018960e0d79fe21f796b60554027018802203b807683b80267c785a6582402701d80aa009835e00880ee040820e84c8179040cf321f180e33e69c55009c02203ba0ee01891fe47e960a04080aa5888cf258793fe0388026007987658640ab02a8ed20ac810383b806253e810258242b300880ee1fa8f16781a0ee0d782b21c786e20c487c60a39ffa00742b30d7a13254f40ab362802203b87ea3c58f6e3a28eaa1158d6a322801e1f19f7a2139c4e39285ee3174077018802203b960e0d78076024d542070a1325cb40771c6806300880ee1f69f8e3539fca78a81e20df82b2018972e4a682f231082f200880ee1fd80763db8e863a28a9662f83520d59f8e018929e4a59fca5cb82b278a81e21f68d4e007873e4209542024830a5d6846a3928a8a02a8f390c2e0826a497525d599c628ba19a2279c2a0c28911024c02203b87f601d9e067e39fca018972e0ac9d4a0a580925d442f300880ee1fd80763db8e863a29f8e018929e4a59fca5cb82b278a87da5d78d520bc801e3e68ce671a90a21cf903e70fa29238d857a6fa42f300880ee1f68d521fd80763db8e863a298be0d483560d39f8e018929e4a59fca5cb82b278a90827fe9542064c28e45e82c22a49d5a2a340770ac802203b9f8e01887f62be864e0e995420ae9ed5018c2b200880ee7f287da353836a0188f02007a026636828e0648a9238c890e7ee8cda3df95463c0801e3bf9e2a07880ea2589cfe5cf8c9e5ce40630ee802203b87f678182b278a81e27f280621c087661da88523b4953e64b804646b944e03a82f25cd40630ee802203b87f63db8e720cf807638c8e8662f83520d58af60ac9fca018a0265488b3e5ce83ce69786b50f3c382064801e38c90362c58f9a3cd95e2265889e5cd406300880ee7f2928e78a87da0a382ae2a3953e2f282c245e806211a8fb23fc81ed0eec07638c802203b87f63db8e720ac87da3539e2a078837e1cf865e1ab82b608e43b3491954908ec73e19786aa208823a68284e50cfc2b200880ee7f283d20f583da4a1873e1979c0e6f19bda704884615d9bed01dc02203b87f63db8e863a28a9662f83520d5836a78a9fca1f68a922a2828e01da0260078f3a0e0838a2c38b3e02a83ce0f692864af865e227897e13387be6ee9c1a4ad92ca29898d502accb22f0888285f846a3ee80aa4328d6e3648d8e13389165ed42b300880ee1fd82b238c8a920a3833e809801e3e59aa271a88221e5433f0089f8e5d880b251442b300880ee7f29f8e1fd839a0cf972e5d883ba82f80b2425801e5508efe2d09012091a05e1ce8f563d78aa60ac8d1e3e7433f00880ee7f2833e0ec953e82f87950ecd54600880ee1fd8f966bf433f00880ee7e3a02a0079aa20cf87950dcc8220929ddd0cfc2de6b6873a0ab97622ba85823eb43331fd87f258242cf00880ee51381c31fc8e8e0708f7508dca2e85441b31c787f20b186d2214846e0c6417b83b944d040c02203b9f8e632962647e91fe1fa8ed21c786e221487c664b801e3109621024c02203b8a920c48e321c78091011c71e846402301187320089f8e73599d651440230119fae00893fd024dee63b440230119fae008961647e91fe0248bde00740933cc804618488161f980467eb8612880810258940470118e8e06c82360249f6686e9c361f78d4e43c817a35882ce1909b3e34181023e287560dc96250b3cb4e588417b2d3961d024c17a08d9b1206c8046007820e024a026636828e0648a9238c890e33682ce586962228d907a2648d8658742cf3a382ce2019f422a88f762be8d4e0ec81e227882065e39cfe5e642370119fca4ff817a08d801e1d1833d08dc17a63380463a39c36353823638b955235895561348616040955908dc0463a39c368588d4e38b946a51884d2358946506cc02251680460088b4e7f29615011d44e01180ea024864200781021dd9745011c04605e9b125ce80225cd81b20079a3a3f641b36299c365cf8d4e43c404705e8e7a011974505ec17a513817a88c8b4e582417b83b817a00794522d39f66583417b83b929a4a88b427f2960e8d0917e863402707283822469fa5008c02205e8026513a0ee514402300980220da81b208d9f6629593fe7b6946108dc17a009944d06cc026008801e809828e2a4880e36288f60da801e4318e3224389ae809808e3c88b4228e87ba649899e666417b7359fae00993fe88d8027008817a0098d8a18488161f94027009817a00780223628b4e06ca1ba1f786121f941b3582a232011c75e))) (q (q (ReplayFast.packedGroup 6 0x18cc6320074627189801d180c6020074713349801d15cc57200746ef34b801d104c4120074563158801d188c6220074527149801d1b9cc0a00746db34c801d1b3c3ea0f782ae1da86a5187c61e00746cb6478e621259edd1afcf2a17f46b377f801d1a6c7f28c34347404876a0d14123048801d198c3a659c42ab669801d0a7c2aa0a78f29194cb4265f46430fb85a63bc463b0ab8e626b9462f402944518ad83a7e396a90b2cb423d7400b7a5800903bd9060b2403300c80ed08ec03208e437300c837116ec03216e411300c8111029c032029431700c8315187c0321e0461700c861d0dec0320de432300c832100bc03200b422700c8225184c03283f444300c844117fc0322cd43cb00c83c917ec03238545f700c8c4517bc03219845cb00c85c9179c0322ae446700c8465176c03223c45c300c88b1169c0327ef458300c890515bc032515456b00c8699159c03283d439700c839514dc03224a43a300c83a1146c03236e434700c834513fc0322b044e700c8c41136c03261344d300c9f61060c03206044b700c9e55106c03210644b300ca33912ac0327ea432b00c83290fbc0320fb41f300c81f10c1c0320c1449700ca109122c032395448300c9f350cec0320ce446f00c9e5d114c032786441700c9e250f6c03277643d700c8ba5013c0320134253272825226e43cf146801d0efc0ea5f68cea5f243b32ba8ef10dfc5a209641e70798a2a28d94d90cbcd2200742f38af801d0b3db0a00742b368b801d08fc56600741fb3c890e5071d97e00741a3071801d050e312007405700c83e6897403f8f0801d001c0321d680062d090128009a0e0ab84822cc83660d8807e288876e105847a8234033050803e01588960e98032068937e4dd9366390a0464d78c0605083a6068937e00f937639080324d98b9a2de8e6e2e48d363e89fc24dc41a306881fa08f8e42015889260683cd08fc03e05083a62e68b7a39b8f9672941fb068803e07e93c26a8923a0bc926e47941fb00f83a60508fa22de80322e48d360688b9a39b805622581fa08f9d3e76f8daa33a9dba45c990e69c423f07e801e00f83a60508fa22de80322e48d3606882b233a823d0acc03e39093ad08fdd3a75c85e21f1823e22d813a456423f44d845249741fb00781a200c8b7a0508b9234d8b9a00f8e6e17d85fe685913646491723148cea3909db1076c5f600741a3050803e0e980324ec81a22de8b9234d8fa24f281da466888e07e81c617f8985076c142178801e46688b64a041a305080324ec910a00f93ce015888e21f88963018d7a4e8823e811889e38e9c7e71e8dea37c9c767b39c7100cc2b22e48b7a05083b234e8cda25c805622380322259fa62cf81da0b3865206883ce2e6803e2de814239b8b8a32583a63e89dba0cb93724f294262a49b524cf432f3139169068ca122de8b8a00f8c960e981423e8888e0cb83ce0ef879275b9d8a6e6806e62e9aea35381a20df9d0616a9d7a20f8e424df43cf00f91910ecc3b200743bf0508c4e1e4432f050803e22993c107ed3ca2e48b7a34e805622384aa42693b27638a362279da629393a1066c19a7e541430e98746050803e07e923e48598ca48341fb0e987467e393220ef87d9050c142073de6e00741431d1839a00f919245696d61fa87fe13f916500fc14200f804b17f801d00fcba200c81420128272225805664381fa0f381ce34a803e0e0825a0f683d655287660cb43db05081ce07e8d2a2e8803201282720968382225805664383ce12a8b922de8d3e34d9e6e1d183a62d1803e158869655288321ac8bb605243cf05081ce12a8b922de8d3e34d9e6e1d183a648593222e881420158032225804a224827228388023c58abd07ec14200781c615a83820a381fa0f3954a0f5c05600c88960128ba222482728aa43cf0e9814212a80562259366866990e4d741fb050801e07181fa0e041cf136814305081ce0e991660f3849644a43d37da801d0f3c7f61938f720efcd4e0df81e278a41cf0739119050c1ce05091190ecc1da0ec414305083a645983ce456815244a930e0ef43cf0e991660ee83bf070914d0eed8ae00742cf015888e2258b3e0768a3d050c01e2238ae2461916a28e814245c82ce7b0a046227828e38c90e276191363b89a49050cae245a91860e99166073803200f814200781da0e0828e2a49ef6438914e38791350eccb3e76543a7001801d0cfc56a007433320c8f9a0a69c690c2c1da00741cf0bc81cd0bdc76a0ab8e621ab42f300c804a2e88f2a81241cf0158b461ac81cd0b3d17286691690acc0562908d7a08f420f15b801d05ec31e039815709c825904ccb422268a8e2a2828e38c838a0e08dd684141032cf81ca2968f4a0ef838103bcae604c995d024ce6613986b501dc2f613340632089f95009c1ca81f40232989d51007c02601896c200880ee00780760709292170407700980625b0807600880ee54f98de08393d5007c026809801e00880ee63780625b0807654f90ce) (ReplayFast.packedGroup 6 0x3369e2a76087c6501427f0ab82de3eb82e61d48e9a09f8cfe00b859e16d836606d84c60e443730bf84060b7941e4629f8e63082ae1ce94a60d386a60dc9ad90bfc3ba3c940ab03d93d27e393de3cc8c3e7d980aa4f640f703d82fe63793d90bfe06e1f7840686e9f1e52240f73cc883603d8f960ee82fe6c794a50bfc3ba10198ca1f7a06e4f740f77d78e9a3c080127c793de44387c61fa86e21cf9f0e2138e3e3928f425ad8a963a28f7232c8d963ee8d4a11e90aa430844e18f93e6006cc6e33e40173988ab214d401303d80122209fca7e3914a455a0da6b6401344584e6005801211181ee3fe907e3fb905a3fc9062078917603d9fca4528b662d88b5e00688822229f8e455865a145882255191963c08afe0e78bda3538d6e36282fe45b88fe79142ff0da8b3e0bf9c161ea9be1111c0f67f2914a43b88861ee8e7a4639e2a7e3916211191551eec2be2a844e703d9f8e45584e60789fca45287ba3538d6220391811eec0f67f2914a0af888622287da2a889e64588e7a28a918e8809181139c0f6221888a27d82be2a88f6675040f7221888a44980f645d83a645884e64658f028ea918222d9156637914a7d581e26bb87ba45b48b724788b6445491f0e9916213991961f187ea3c0912611c90967ff914a463871e477913122dc3a645891266329f1e46344e703d917643b88b6463892a455a0ee452891e1399181247ca2a247492b1ac912522dc3a645888b6445912624a915609d98d2452492b0e998ca45848b7808912503dd1260d780f67b6916103dc9d2449892a46588b603d948644540f779c914a3a3a0ee1c282c603d915522dc7ea1fc88b524ac9d2449892a63787ea22d492b86e9e72452491f221888a35889e50dccbf60dc491b09c8261127c49e7ac491706d804d244c2a609c444b1128c31241c10a2bb8b1123fca120799df630448b31b18aa921ec3824b58082114407f01f808e0cd481337e8de215c456722c85663198d7621e881122cce5239788b211d8d55159cf561598f5123cc7f221445e738c868512dcb423df832e3d48f5a3978e523c785e612d40f780680f5235c71e1b841ab06a81be08285fd0e1c0be0e148cb33a8cb233b99be35b4793012879122ece8e32648b74559126452a3ba45d442b2ad842921acb9e21a403b2ac803905fc1b605f48133a58ee5061cf7e061474f31d874d1eace2a1ea47b701e896d09ec21e09e4677208936e10587b621c86760f546cb3988f7e3d48b3a2ac86c9186c3a620440ef18680ed110c3e211045ef0bb85ed159cf1a15948b315984963d648a70ee94a5225c28e00f461f15a8602187487f21f856105dcb0e05d489308885fd223c40215c487f37b820d21ecc22309486f5bf97261f1970d1eac7aa334405702f805521ac48a26f48670ad82a601348631978779216c2a60ad805502bc0ae40693791a9c65e1ce86a50ecce9a0ec474f1d38b49207c082232a3a1206d04229d46435038a3a506461328a94b5061c61a2b88c8629889aa0618d1234086110a2c28a01343773c88a9d03dc37620aa2f100ecaa629f864100ac0f600a8daa00e46530828a0112ec51e063435b19484ba55183591ebc19e2a444bb56484ba7e395150d6c4ba54583a656a95da1eb95920d698c11ebc3ba194c0ea12e9fca54544bb11e959243393ed11fc30a201447b0d7a13206943eb0d787e50c9cb423989df10bdc3a602c419f0a387ad001c19e00184ba067c47e3e7819e0fa82f5067c65211f8f9e2ba8b4209182f60ab8e621da863a1ad880210483262a0881a3bc881e3d7847a067846d207ce2a8058111206ce923a5867b12583da3d7432739882ae1da86b62ba8b420b79aba35781120c98f5e2c9847a0e446530ab847e3e7876a2d0836a0e48e6277c855e1ad447f194847e0ba867a7ee881a55180ea1c38e32814481b19e9f0a5aa86af55183b519ee0223c39c6a20c9012800873a3469c3e1568e350bad85a0ba986911fc2ae11f465389182ae839876a19e423b1cf8e9a19786ae1aa809a08e401f194801d18ec63a007427b09e801d05fc17e007447f11f801d0d2c34a00740cf033801d0c5c3160074487121801d205c8fe00745fb17e801d204ccba00746871a1801d080c202007480f2eb801d201cbb200745f717d801d200cbe600747ff2d5801d06bc1ae00745cb172801d1feded200747e76c3801d1f3da4a00740ff03f801d15ac56a00744d3134801d12dc4b600747cb766801d1eeddca00747af73d801d1e5d98200747933ff801d1e0da6a00747776bd801d1dbe2f6007413b04e801d1d8ce1e007475f65e801d1d6d9ba0074757651801d1d1d98e00747435e0801d17cc5f200747338b1801d1c6de3e00743db0f6801d1c5cd0e007455f157801d155c556007440f103801d151c5460074553154801d156c55a007454f153801d074c1d2007454b152801d14ec53a0074543150801d14fc53e0074523148801d147c51e007452b14a801d06dc1b60074403100801d)) (q (ReplayFast.packedGroup 6 0x1f188463cd95620da9b1237f8ae206388666a6810a24e89420088a1230d8dbe03a418f46c852606b818d050c3a60aa819e00c9b266709c3e558803e6c481a20a3956e6dc8a8e260814237f419f037871e46b414370b810a2078f9904cd4fe1c788960c7404301098f27578ab1010c04204c808208285ed04cc1aa205404306a838100cc042808804206780326fe963900cc04206792020ab901200c96368118a2e2279731010c3a6081819e037804208d877a55381420a382a60738b4248094fe481831e03980fa58d81322b888e22508ede1b94207081819e037871e46c84da53f423708183a60738b421d5804a20c9549081c3a606792ee1369631067c0de2d083060679f8e0d0820608d87f621487021c783261b28cda03a87da7708d62353956a43c865908dc5e27ae80e9081c3a60e692e6558829a1c78206214419f0c183420e99f8e5ea8306037819e08d80e9067c3a66c497ca5598b4228d819e82c917a2a4849a1298e3236f8cda24343070e9830602c97d50c1df8e03783a62d080b25ef836a80083a602c957a24d819e82c420717884b603a40df50a80de5bd8b42494820657981aa8d042070e9942a06196de03a80de5bd9f8e5b69b1280996e60a387da78a896235381e25ba820686696e1061c3a650a80de5bd8b4249486020c195e602c96f23df818615996e22979f8e5b996da86ca0450c1e3420c18651037d42a0e987aa1e896de11395e66a896f21c1879a54996b63a18e721f69d427f68352193836a06883ce03784261e547a31e887ab0e996de11395e66a896f25b687ee7cb879a54947a30e980ea5b7844e5799aa25bc924e49582ce5b98cea28d87f61e98d161e68af60d483561f69e2a5498d523568992262909201b8a860b08fbd113d25200696da20a81f250a401b0e996de1f18f0a0069a7e5bc401b0e996de1f1924e4958eaa8b7a3362ef8e3e1b887ea5ee884e1c096b632c8d9639c8a963a2840a03a844e42396e242e80191e6c34250a40df35381a218c81e20af924e49587ca0f38cda1738f3a0378e3239290ea57896ea5b89d4a11a47070e987f65b746f71ce95491baca662cb881a28340171d980151b9e25a3b58c721258f551b3cb0e32846ab2dc9f191a9d4d686e9479199ca6e6ec465b1c7870655c45bf5be95ee7cb952d14ac5be1fd852918fc8e643546130e98f9117bc17e17f40370e98035079cf9e30481e63b29f25174d85e02c966916dd652609a0be56143431b383450b6c2da2c48341167cb862dd84961b945771cf848a19986a90bfcb7e2e58d360bf41f355381f115bd67a7f297d914dd5ee7f296dd0ecc7520ec437f15d837d14ac7ea57a42d70b59b55111d2da1bd43e72cf84450f2c13e59aa04659943a30e8856d0dec04a05542ff0f783e608f41c71d987cd00dc03651d9fca502835e83b94923a382fe530a1ba70d87de35381c61dd87f9071d15e07182160888f2a21986e9071c35e457837a0f294b614b852a18085d100dc53600d873e739940a0719f8e38c94922a4865e0a38be254883822cf98d605d45370ee8536524452b52e8d6227494c23c0861227ba3aa62981e227694b21e698c651d87de14a8c3a502452b7e382ce52441c707194927e394090cac61642b804d071c23a00dd4be071832a00d41c752f81c60dc94be5309ce685894750cadce6071c372502a18a52481c67f2865e51d41c750283720daa0ba1f79fce8bc852a0e240372d094764579fca502835e3ea838a02381c600d8891071dfca502915e0d78b42071832914ddf8e83b940a7b294750bfc536524915e3c59f8e50282fe73987de7d3947514dd15e55194767f2940a20a82fd14ad9f2530450701683d9075c61628141bb07581ba11044e76589e75053c14e3ac9b2d131c3721c7870a50a44bf0dc82c60af9401111c30a272439f1c685ed0dcc16e0e993e105bc16e01d93f50bfc35e2d08faa12a838908dcf7e891416f44483a64f882364f695464f787ea0bf816e0d684b65b593f10bfc2364f695464f79f8e4f4427f076888d08ddfca4f486b283b93dd05bc35e79c8c7a4fa80f7078864502ac16e01f833602f804d01dc0f602a807609f9f8e08d9f6651c427f637940108dc2ae79088361fd9aa263083520d59f661f69e2a51f948a5ad8e8a3a18a9639c876a2ba823609f947a8118b0231b427f0788d4e4508f0200495e28208e325208f3a2a28d6607a8cee65042373cc8f9a08d9f6603a42373c08cea3ce9fca38c948a5ad876a33140770dc82ae0ee875201d871a04a840e38c9f7a501949663082d20d3a31e52640770dc82ae0ee82fe3c08f7235382de3eb80e62ba87523a680920b988360919de609f864a199839e01da31e2c98b1211440773c08f7235396b62a58aea11184be501949a01d85ce147804e27a823652540775268f0217786021e894a223f807512fc7c659084be1778505111c1e21859e2a5059aee504439f031845201381b60e499622c18b0a30a83d614a84c633581e2) (ReplayFast.packedGroup 6 0x638840269b887d07fc39a322876610081a207f8aea0ab8a790e6c0b20689436535949601d83871f188d50dece9a1cf824b0bb995a092433702980e90c5cd9676041bb322875d029c8224db806301880a61cf99a206e8465092c82e0c5824a116861d0b5df8e60a423b15d83d508dc82e75941f30be80b200b85b67e39689066c8fa1d8414f0ee97e903bc3ba03a40b30e980ee61580b24d584da52b40ef0e9935a4d48f0203b8b3e611814e614840639e92ae7ce8e423849a7e81489763ce8eb6135878a3388c02388a1f1053c3a603b8b3e61180b24d59f1e066980a83b97c616e8e9a1e7814d06fccee3928d15053c3a679c849229a814d066c24e02c40ef0e980b20d793560e3838a12a87de0e980b286e80ed02cc3a652b83a659980b20e993567e39fca60297c6029ce9a2089f961cf806214b81be02940b30e980b261440ef73997c501fc02e80a9f0a08e83ba58d807e1fd83421a9407f5a29fca5fa402f066802e27c96d208d968e2d098ca801965100bc1f25039aa253583a63aa802e3628f9e07c940e0c787f671a819a80a82ae404a00220c976e2cb8d1a2ab89ae8ab402f00b8232535402f07c819a00180ee00b98ca594402f066800603b81f27f28e7a404a0020d9838601fa2a68418e323ad8c360e9a0028418e6a0d983620ab98f2404807e013977a0cd86020de954a0b5883200b805a1a3847606085f90e1c73a51e437b0cb8d190c7cd8a06d8a72202419b0e998ca3aa819a0c785b603b8f9e66d837a82f816d0dec3a63aa80ee3e799b21908236724968e26d8a750c7c19a07cd8ca0939495066c3a663280b20669586474950a84d84da07c956a39695c1066d8ca066823282f982a4e7968e20a81f1066e0be63281ce06696510c1c4da52540ab0ee80aa093823a51e82a300881a2201424f20a936e20a836a1ff876e1dd8b2a19a87fa00f83a108ed8de7f2968d02ac0ee2d09eba02a40ef03b8eaa1ac8239086e04a815a302086848103bc2323aa80ee535423b03b80aa093823608e968d093c3a603b80aa6a89fca1fd823a3e59afe5fb423b0b398da809808e2d0836a64984de1a4868503bc3a602a80ee09380b208d968e80a950a066c276551963503bc0aa43383a639e80b208e968e2d0a02a54287261798eb902ac0aa5a280ee7f297ea20886021bd40ef5a295be1fd864e3dc8d4e7f297ea5349e2a078879102ac0aa03b95be11c97ea84d9f56209819a0e9836a819865e3e59fce75383861cd862e6d7419b1c0819903bc3a6715a0223e540ab0c180ee21187024e5831e56fa04a40482ae0a880a90c7c3a61c2871e5fa9722209a06618989650c1c7f25faa13653440ef0e986b23e5885217794d203b98e10aec64a1db429f0748915018c65e1cf882201899e2139852e219423b0a796360ae83a608e8f32038423b0a7823206d940e58d823a0aec7c60ee965108ed68a58d83425428f02362921a4889f0e7608e322ef8e3e08e96521fa86e23db8f721c78e8a35986f257c840a4098c8a10b842273a429f503823206d968a0a7967e2cf81ca8da96521f88342542429f5a28a1a0a283425429ef60a38a8684983810a2c8962a4423710187ea1fc96520ee963508cce421019f0e20ea051081c2e60d787fa16041b74e181b65a0820613694c9085e04a0a7a301081d882081981e06d968243394c9081c3a661287c6081987e390a335081c3a661287c606d96827c795b61f8a3365f88e321cf8e9a0e741b706d9fca0ee97e106ddf8e60741af1c288f106ac1da638419f0da9a4d063c48a3ba407306d8071060c8ee112414310da35218f85ce13e80ca08c41330c28571040cbba7ab90a642a902a40198ee000a16501cc51e1584043114828900fc1b608580331479e11008c0320aa802200f80421c08131010c3a655f95661c099c255881a201c403f0e982aa00f94fe00891b207c87de5598702037804283180e9010c3a60aa802200f94fe46c81f21f7803255f95661c09ffe03b956100fc02200c80de0e9870201080ea040803e4c597da07c85e26bc403f05085e21ca885200f87c61f781f206092e5040c3a603a8702592963217888561f18852068962e1f7879619f876d010c702010954e58081a200f86320a382a60ac8312040804d050c3a658092ee00f828e2198312040c2ba7dc40ef5539602068803e18c875643e82a60ac8176149804d010c70259281a2010962e01cc7960f3869619f81768dc40430e992de58c40230e980420aa807258c956602c82be5f5813205097c604097ca0088a3628680ea03b97cd008c3a60aa956600c810203788960c38a8e039849a129889a00880ea0ef8dbd050c3a60aa956603780fa225917901cc07203981a20e0828e2a48e322ac954e0a9837904cc89682c407303780320aa804204c8072143957e1c7831901cc0de0aa804204c819e050803e0a382a62a3954e6a8957a46c81a23d281aa6ca8072558836a6c48dfe063810a21941ab06882a62a3889a2a491b2)))) (q (q (q (ReplayFast.packedGroup 6 0x336872a61d801a51f81da100813102bc21e739842602587c60939471025c09606a948e108812a01080ae06c876651241ab04a80421cf80ad04ac096108812a09d948d04ac422025a0be5088eaa0be80ae1cd98ca52a8502209876d025c0ae108837206a8042025812a1ce948d06ac37202b875206b948d025c42202b870281b87de21485de3aa9e3281496d681c82d630d8e3252a8d4e36782ae404903619594ee02599ae38040af06a80ae01084221399ce61c3948d06ac0ae10881aa180822f0b598e106ad42202b804210894ee2ff944a18481a902bc22e52a80ae7e3942102bc42208b94aa1fa80ae08da0ee52342370d78e9a0bb91de20b8c7a1be87720a8858a744422f029948e7f2824e50840af02b948e3a6824a02b948e5089f8e02994a902bc42202b944a06c81af0dc9fca83b94227c294a902bc4563a384221fc8d8a7f294227c79f5a3dd83723c4870a0b181ae7bd831a1b48aa20a580ae2348dd108ac8da00b422308c9421087c2d6715421b2d08205085d42e7e393f904ac4ea5084043010941e04a9fca522412b2298532010d18a01094f22d08216529a0ee04a421701086b253c404310d80421f1824e5294043462804253c8b4208682160dc421b01094f22d0918a10d847204ac206522404301094ea462812a522821a52988267d59d8233686020f3876e088833e19c829d086c12a5228f3210d82d61fa823504ac43611c8075010cd8a01040f70ab812a0e2404310d804201d94f22d0837246294ea03d94e6086941e7e39fca78794a503dc21e50780f6812421f35887da10d404353a84360be856601094e633c864652981e27d58962507404309182fa10d82ba01087f608b941d010c2fa09182ba15a85664629e72087822a5079c6a70fa0b21b586de0a3807e010456b091843615a9c6a1648e3515ac43620e848908bc1e253a864608b94e5159c37210d81c252242bb159856a52282ba15b9fca507456f20aa0ee52942bb0dc82c610da0ee1a682ba529456b10d856a30e98fe507456b0dc87de79c88225079f2e529456710d83721c2948a15987de20b837210d870a522941e7cb88a5159dc6a20e9c5514dc5b216685610e9c3a617441e70e981e514bc3a616f43cb0e983c9111c3a6111452b0e9856d149c3a614d450f0e98f2d140c3a621842eb0e982e913fc3a642c44e70e9905d136c3a643444d70e9909d0a6c3a60a644b70e9852912ac3a640844a70e98f0d126c3a63b344930e98ef504fc3a604f448b0e987b1120c3a6484447b0e991c9119c3a65f6445b0e99669113c3a65f2444b0e9936110dc3a652f44270e99475108c3a653044070e995a50fac3a659b43d70e997cd0efc3a661b43a30e998610e7c3a6568439b0e995b10e1c3a655943470e998150ccc3a65be431f0e995810c1c3a64c742d70e98f950a8c3a63e642470e98f9d089c3a659d42030e9964d07fc3a659e41f30e99505073c3a620c41b70e997d5067c3a661a41930e99811061c3a6091417b38c9ee600b416f0e9802e3ac80fa05b414f10087361ad412b0ab9b2227a845204a819e08041277269c922409c7d043d5ba15c40e3100850102cc626100856a08f40ab2b28a09021c33e1588bee34d407f0748381013df4a80b8126043845100bc0b2038807e362802e0218cf206d87ea7e397ba83b921e35396361d1801e0b98616075804e23a8f7a2838b2e1d0408701f8b42038808602c80aa4c9932e59487f619387da7c88f6e3548d5a0d383520d59e2a3a181920e2402f01f80aa00b932a0c1402f01f80b202180e200b8e6233c81b61fa8f162d0835e0e2828e3ea808e781831200787022ac85d900bc3a60388d8a02c808600b80aa01f93963e781f21d1801e07385da0c740e302c802e01f80e24e5814e13694d1053c0e202180aa07c40e303880aa6089f8e11e9685038c3d201f408703880b200b807e2d0814e808921e5a2a09e7b5a002404876a2cc8e6202184fd053c0e201f91d254284da0dc40e302a863602c802e02a9f8e6099fca42097ad02ac24e01f8b421d580aa5519fca51e40ab01f8b421d5940d01fc0e202c802e02a807e56f81c205340ab05e80b206198de0e980e202a8f9a0b380ea5f78a3672482a229d418702980e102ac0e202a80b105ed39e02c802e62294d60d195c205e81c25fb417b4e780b200b988a01880e305e80b200b80e206181fe60a98863c587460b5968e0d783ea83b987a5fb872e3a682e61cf822606d41ff0e980b200b80e2061817a3e687c607f958607097ae1cf98e270f871e07696fd07fc3a602c802e038818605e9f1e4208331061c0b262287c660940e30e980e205ec1861808179061c3a602c802e3e5988a6c7982505ec1fe404839a05e943602c94d652583860dc417b0e082b60a9828e0ac8f4a40480b2061839e561871e05e439f7e3839e542803e1af439f02c9f8e1fa81c21c780227ff85ba5a341870e980b25bf886e54c9f8e11c95f216e81850e6c1fe02c8c8a1d9954a) (ReplayFast.packedGroup 6 0x39801a0a381166388131045c01a0b540cb09980320e082ae01580aa039801a0a392d60458a62032822e04cc4d645e83c9032c0aa0e082660ab811620780ca03180560ac80c204c813a15c88123728cca17d8c32063413b0e080561b382b21a8868a3baa1d6319861d04cc382015826604580c202a82ae20780c600c810e3768df21a8868a27385d60f381cd045d2d609983820ab805602a80820068f4a04c811604e82a23ba413b24c86aa0528a6681a80ca2838c1615c4133099838202a92d600c805600682b23d2861263882ea04684ba219411b18498e212683a633a84fe32980c6032810a010802e29984123158a0e8ec9db500cc38202a80820ac8f4a00c85fd045ce661a88115044c26600440570e0869615880aa02082a6015811a1a7813200480aa0e080820a98696158805615c801a044826504cdba66df80120429bc20568baa2f38bd22319d91046c3821a585620ac851e219411337a82a103dc1768da40f316a8561036c26e00440c30cf856237a8de23b040ab02a82b2004808e0e081f621940ab8d18011006d0c60d8801a10380966368382006868a43182b210384520318b322d086a23d582ca0cb8696030844602f854a3ea80a902cdc2622c9bcd02ac1ce171401b43183620d98faa0ac8f4a0e0857215887320068cca1bb8746219809603180be0328012099810a1ba8a6678885ae77183da1708246210805a43e954a0468525025c2b20558011023c25a004404304698e213f40370df801301080123c89c6200d80420048096013403701080122d0a36a025890e15686867ee82ce00d80aa02380b22b382822d681e6667408f00d80420048b428da8096243855e15686867ee82ce0da838a0238ae22ba8ee23b69ec230483021319c2d02cc0420048b428da81fa0da838a025890e15384de0a1829e3c887160b380aa05c88ea02386161bb85a61568ade03685ce360886a0f640ab0048042025890e1bb81fa1c585a600d836a2d0a36a15384de0e28aa61a0a0020c884c6661409700480421d680420da80122d0815d024c90a00b407731c8749013dfba243832e091404300d80761fa8f16004804e0108e6202487662aca0ee3db8e727b8802e025840269182d2167947d025c04e024807600d8f161fa804278187660048e6218e87ce066837101dc012013804239880921d98ab235a803652880765019fca1f69e2a25893c635381e25278e9a7b980aa00b8aae23388e63208d5e1258c361069aae5264077013804200d8012398a0220dc81c201d9471013c09600d8092013837282f940645480122d081c202c404f45480122d0804d025d8ca00d4093024804200d98ca024804200d8012025a0220dc8b42454827602cc20651c4097024804200d8012025940650ba0be1c883728148e32186a001025c50e02496d6010409302480964f1a0ee7f29405025c09200d801280884c60dc990221483d2070942a17880e9024c0963a680360048b42061873e01686ca2ac80b208580f204c82de2ba83b20ab80920449aba1ad878203d871a3d7814621d813904cc036178850e0dc871e7099bf2161857a16585926f29bde70e9b9e02d8d623fd40f367e941902cc09601dc73e2ac8075025ce6200440770868011006c30a1b68571004c14204c80f2450801a50080760be84be00d8096004816e7f683ae0d496b61f68e8a3a180b238c8a923458a8a0a582ce2f0846a232947d05bc13203c801a06b9401050c13200680f2500807600d815251c40b302c807700d8076025413b0b689ea29d8c126989abe2119a9d045c572687856102cc2fa04c8036025813a1f181ae02c80f251c81421c084c610083aa1ad828e045847e51f411704c9146100880607681160a7414300da0be0108132451814251fa0c650a8766100880607683aa1ad829e0a381178668432045802d050c13200d830a201a0c650a40f300d98de02540b300d809663781ae0af82fa04c80360068096004914245180ea51ca0be0da80421f998c25ad87da51f835239c8e8635381be78a89be07883ce05f80b2131942a0c6816e03ca08211a948102cc602322840205080b104ec17a06b813a06a41af1fd803506ac84a00d413b00d82fa04c80961c284c651c92b204e417b0548035057c6920e2413304c90820dc815e029801a44780360258eaa004850e5019ffe59096b65ee87c68cda2de1c783163a28e863928cb24fe941a1028c8a713415f00d809600681324208372054817a06a850e05781ba52841ab029813105ec13242083721cf80a60af803600682161c780460c699aa70fa0b200b80e612882a20a38c86199415f10090820dc873e7f6864e0d387e652684ce0b4817904cc04200d80966a8801a088412b22b897a065815e2bf40af3c18e3e133401b00d8096637824e739842602580ae7c783723aa914200494721f1a2de8cd8bbe38c8e3e00680ea64090da1b8884e5ad8cb21c0871e39c8a963a295e21028d4a00b90c231b9915006c4261f1a2de)) (q (ReplayFast.packedGroup 6 0x2a68045022c08a04c4067040814a02b959639e831e05e95620b9806656291be6a896b667c95021f7835e0bb83c643d8f2902bc31e063950202b80060f4959a019958a2cf817a55891c246e87f663087da78a96b60d3835235381e23a18e8a6a4958e35989d607a830a053839264c828e0ad8e4a2a3846a10a889a01b9b823f28441063c0ae001831e05e837a5584067019814b56680ae00183d2565832e2d0831e05e956246f814a38c82ca3bf90961fd8206540414b0c7817a55882e602b80060f4959639e832e46fa0523ad87021c88c3654a840218984f615c843a0a7406706391c246e831e1fd98c22bd83521f681be5ad8e8678a814a275846a22b8a8e019898d052c31e6a895961fd80ae00196b63a28e861f6817a558873e0b991be47091ba5638d7a2328d1638c871a05181d502bc31e02b958e00f896254040af0c7817a55880ae79c950102bc192566831e052958a47091ba02b412b08a80ea28240af02b8cea28d98c21f68f0206f8af63548d5a352898a2648fde04a41930c7819a08a819254080ea78a9cfa1f6419b0c78192540814a5628a3667aa19a2a2828e38c9ffa0d3a106336898a2bc98bd064c31e05e9e72558414b064895e066959a1b683e62268149066c31e05e9562064895e2cf91be0b99e7254087f61f687a6353834e09e87fa0ca41935638d620c787da063c03e540414b2cf814a0c295022a3835e350414b052830a1b68b420c7a076063414b0c7814a063c9625634183009857105fc026025c3820ad82a60128095038c1da038417b0409fca00f81c2540401b012801905dc6020014173009804a008416f0098381057c8660418431056c03e598403310082d200c811a3bc400700f8005004c25e004415709a801103bc0ee00440eb03a8011029c0a6004414f2978011052ca4600441472948011050c256004411f047801104ec2120044107041801100fc03e004413723d88c504cc8f622f402f248802d04bc92600b40ef296802d03aca4e00b40a704d802d026cc6a00b4077237802d00ccae200b4007001807600c809a198819e0baa0ba7ce8b3e5af84a5026c00600c809a6a887f618aa1ba03b409b001803202640770d6800600c8076198819e0ba9f8e7ce8b3e5af819101dc00600c8076026c2325aa40776a887f65ada1ba7e38e7203a983a0b7873a7cf400700182a20ef96ae7f287f603a9c6a2089f8e60f403300182a201d8032029809a59640a700196ae6378335026c0066c796ad00cc3b6042835a1cf807600182a202984a6054983e00c8e9a0af809a38c8eee1ad8ae20a3802e0c3804603987625c0409b0a2801100cc15219382be004803269781a210097021c7a11a82c9d566e58606256407700183be1989f667e380ea0298191001c0760019fca03a95467e38191001c0061ab8075001c076001835a0af8b4204b84a600481a219382467f280ea7e39f220d383920a3a0b20c3871e039809a5c0412f04b80060d68076373834a0a38e3682c412f00480760bd8b4238c8e621eb862901dc662001835a07080ea55180060d6866259684a65ee965a0698d4e129965a01d98ca5aa407704b805a2d092361cf8e623c59e060c68312039828e05386b61e095fe1049a5e03e867a00b88de01d412f48d87021c9871e5aa95fe3989ee604b840200b85060b4a1061f99695026c73e100860a188809a13c412f2e18b820fb843e1bf8d5d012c04a004411b324802d045c12e004410f00ba2ca004410b0d08011040c2aa00440cf0988011024c93e02440cb1cd98e1031c42e076840203184d21d38575031c52202a403f0688f4a0a4820a51093022b5803e03280ce283403f08282e20688f4a18080c60ac808e00f8395033cfaa16b8d7e7838085032c20a01281a20a4885e031c1a200840c3158867e1ef40b36ff9c8a7209be60409bbd02ac026158409b30883e215885723328bd608e40837219c8a3659bfd00cc08207280323d28a5a2cf85567988251020c1ca015c4020084043219846d00cc1ca01089c20db809a00c83de155891209840430728b3e01089c60e480a200c83de0a9804a24640431008556072802100cc3de0728c2e12c803221d802100cc3de30b84b207289c60958021009c1a200440230e080aa02082b20a982ae008827267f40230048032015838202a808200682b23d28266032845202c802218498e20098a4604682e9009c0ca00c801a02c8022184805602a838202082b211480c60998ca6010810a79882ae2c98186241836a299802615285c60738b523a88cc1008c0b202a838202082b20328452031803201580c203386a21a290521b08021033c05663880aa0e080820ac8452031836a0ab8ada12d852d030c0b200682a102cc0aa0e080820ac80ca11480c60da826600c805603380c20438df21a8868a27384aa008829a02c40c30e0805609980ce03080ca02a80820ac845204e85722048dca33285f6060818d033c0ca03380aa0e080820ac845204280320ab8056) (ReplayFast.packedGroup 6 0x116417b017969905dc05e48a4173017844d05ac05e112416728c8005058ca36001415b0179691055c05e0e8414f01795f5034c05e0e740a3017950d027c0a2001409b0278005023c05e5a7407301780ca5a74067019852501adf8e01d40570259c69001c17605280260e080560018072219400705d8572008806a041800602680d202340570098176015400b0028021052c0260ac406300f8111010c06201040c30308041013c04e01040873628085051cd8a0bf413719d804104cc326010412f7188041049c3c2010412307e8041046c87201041131df8299043c77e12440ff201804103ec66e01040f78da804103cdf0a01040ef362a069038d1ee01040db3628b6d033dad201040cb551804102fc5f201040bb636804102de02601040b3105804102bcf220104007378800502ac36a01040a336282a1027cd8a09140972088041020c77e073405f0c2804a00882b2017830a025405f041887900dc54200d809900bc08204b805e009802e05c81da00d856100bc05e020812e00b8026012809b13e8021020c04a020408b2688131020c026017848615c8bea230809e0e0407b2cb83620ca406b04180d9017da5e0c284020288bfa00887e6155813603b89c5014c056158402b0f38041004c04a02b80260e082b2036811202f80a621e808a04984e22168561002c0a60364003724802a0149be600280660178002400902a01a9c2e004a1a61638026722838240b82426e8401301a9c2e0048ede091406b000900240a800a019802a0149bbe6f9845e6f4858e722858a40b9ba1000c0526ef80021ed9c6d017c00a019845600480526ef800271b807a6cb8082118848e6f49c2e3088ede3799efa7219c8e026860d002c01200a9be6712800a1f7878601083760a8400b0179bfe717800a1659c89002c0526ef800271b802a0fe90026f9800a1619bd1017c05200a85de02a4013014802a180806608f82f20049c9237180b23aa82d5004c05200a860208f8dde7244003014802a000801208f89b21584013000830a004903a3f8800225c80526ef802a6f98f4e6de4013000802a6f99c4a00489b26de8162144850a32f878602d9c89004c06a7214003000802a0149bbe8e99b2e017801208f9c862f183fe026d00240a806b00a9be67129a0642f81661e19ba21649c5d004c0028e99b2e00a80526ef9be601a855a6de80126e8858a6f483f21669c8901ac02a0148069000c02a014800208f806b3758561000c0526ef9c822ee802a6f99c4a18080020839b7a2fa816201a809a0ff9002403902a7bb80ba1e19c5e12b80121649ba102ec5161f58cae3cc8d35026c05200a860204882a27244003180802a0149c9200081220a84003180855a72180067208d8e722993e00a80526ef9be67128bf27238f361659c5e1e187d641c906a794902a18380027c54053014855202640b71659c5d026c02a71283821a2809a024c0f601040837209b2e0249c6d014c40202b402b01480b60208006180811203680ae16c802902dc04a0149bbe6de9c4a0199bfe04480da03c80ae14d85a2717a3d67229bd220f90024018c0e7a5904605a85ea70b8d9e6c540130788011020c05214e854a6ff80da72180ae13880c900ac54a1388029014c0e26ff80661539c861519bbe02e805269d900641180b616c808203340bb0389bfe153854601980b60f385b216885aa1469c8a0209bd27178c0e02e81de1ae8299038c57e02dc53e6e880666ff815602b85461539bbe72183f640090067a590460389bd202d9aca8fd841e7229c8213b9c2e1b185ae71740e371284c21329c2e72080ca12740cf01983ce02e85e9032cdae27f40bb010823e0199c4a6ef9c8620f87c62f19c5e0fd90163f08cf632c85ae722409b6f9878e706408302089467018dae72740770ee8041019c45602b402b00a8e06001404305c80420c2817e04181da0ac8879010c02601980420e0828e01d917a039817d01dc03e8669655010c04204680a61d980e1010c03e01d80060108346019820282e829a180809a02bc026008409b019a0ba1f78306172407702b80420d18e7a0198d8a091803e08082be82e848a0a687d241c977e3ed8aa20cc80ba10b9bd5010c0ae019803e00980ca82f815a2d0920a05e962e39e8726016804a01095ea03384128339a7a001861e11d8ea201d809a41d40cf1cca37e00140430128026100876201c811e0418041032d842597806631f864e05e97be7c8834e7fe828e82c917a1c780e61d8970502bc03e03e8f320b580ae001823259787da35380ca180814e1c48e09032c0fa01980ae001823260b8c7e5ad8e865979b8a78a87da180802606f80ca1c0871e5c1840203385720b482b666b810d033c0ae00180fa3cc8232019965e1f69e2a31f9b8a5ad8e8600980ca1c797061c088a203f875d032c60207893424d1806682c91ae0a580e611a80ce051983502bcf32362861201980fa07080ae5ef802601280ca00840fb0d180af0099cc9011c0fa28e8c56))) (q (q (ReplayFast.packedGroup 5 0x6c006004839a0738405004c03e004801a00781fe14aa18a00980aa00a401f001801e07383e9007c01e0069f8e7f2802602a802a0f5401f0738005004c01a001809e004802e71f889e03a401b009801a43183827578619006c03e013801a8628481006ce6200f804e00990c684186ee0e081ca1c583620078746015805a1cf833a0208019015c0060d38f1612a81127169b7625e8afd013c01e2d080f602d8122074813203e80ca0a9871615683da63a84d2019400701a8006055803e05f81020349fca05c80ca0439f2d001c03e015806a013805e1fd9fca19381a23dc8d4e069819204e812a001819a05481da038405f009804e015806a1fda0be193a0b63dc8e860699f8e7c880ce0d5828e78a8a8e2a482c2307404f01b805e2a48e3201a808e05e98ca013406f017805601a808e070818e05d80ca1fa8f167818312031871e053405f015806a0238026070818e05d828e0339ffa1fa8f1607896d60d98f72056817a353873e398880201e40570159f8e0284057017806a01580720634057024806a02781a21fd8055017c05e0099e0201b405f02a805d024c02602e405f0178026431405f01a9fca023402b012802a025811a0174083031808101acf32027802601a801200b9c7e71587c60e09b7e0358fde79487b66f0868a024853a1a598e1028c02601bd012028406b009806a05c803e05f816a0e0828e0a982ae03480be7ec917a1c081d6039806d02fc03e82c817d01ac03e01a817d01bc40203f81da10c829d003c00e7e380c1003c0be003806e01d81b501bdfca030400f03087f6058819e07398c278a96b61f68d162bd83563a28e1a06b898a264888201b8bca0658fde3f58d4a3fa800e07b40c300f819e3cc80c23c281ba04f8f39030c02602a80c23cc802a012805e3128119030cf3200f822606e802a012802602a80860178f027d680da2dc813659140bf058819e42d40b3044808271a408b06e802602a804a00a814602180be03080da02c403715c803615840872238021011c00200980e600f814205280220e080a6045811e041828e114838e0229c7e227817e45e80d1001c046001405f017808600141e333c8005051c0060178145077c8ba00141d701784d9043c05e04341cf6298005072c05e67940ef01780ee00140db001805e03641bf625800506ed87600141b35b2800506bcd5200141ab1788005069cd6200141a301797f5067ccea001419b0179729064c05e623418f017963905fc05e) (ReplayFast.packedGroup 4 0xf800202c8091000c03e00680768628012011800a3c596c67818e72007816e0a380422a483120008e321c096a200195f9007c01a007802a016401b00d810200f801a0129511006c02200d803e040801a5468e7a00b80ae04b804e06c800100bc00a00d803e040801a5b59519006c02200f8036040804a5448eaa468827a01494fe032800a5b197ba3a18e8a35381ae006828e7fe807e01e401b00d810200f91a64678a8e2a4802e2da90de0064053008a0ee024404b008803e040803600480ae04b805653f40370089f8e0244033024802300880260e0828e010402301280220098051008c022152854602140230608cca15380ee00880a61538035001c032001400f070800d016c8520034057077800d013c7c20034047632800d010e19a001402f22a800500ac71e003401f06a800d006c01a393400b1fa800d000c0ea01280260018002002401b01280060038f32022809e63840030598001003c026404800d004c00625481bd003c03e00481f27e3801a03c800e02481fe001801a024809e0588046567800e024801d003c01a042800d006c01200680920e6401b004800e00a83863cc801a7f281f1006c126006402b11e8041003c00e001401f7f28465)) (ReplayFast.packedGroup 1 0x6800e00c8006000806200780de1d98022076814a0098b420618e620058402071827e15886ee1c58f4600e818a05740070268022))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1469:=zu 28 0 [29,30,12] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2634:=zu 51 0 [50,55,35] (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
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
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  intro h8 h16 h22 h42 h48 h63 h64 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u106 := (R u42 (m.sepC 41 (by decide)) 42)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u44 := (R u48 (R u43 (R u42 (zu 43 0 [42,41,47] (by decide)) 42) 43) 48)
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u46 := (R u48 (R u45 (R u42 (zu 45 0 [44,47,41] (by decide)) 42) 45) 48)
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u112 := (R u48 (m.sepC 47 (by decide)) 48)
  have u176 := (R (R u48 (R (R (R (R (zl 47 0 [46,45,43,63,15] (by decide)) u16 16) u44 44) u46 46) u47 47) 48) u64 64)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u206 := (R u176 (zb 47 0 (by decide)) 176)
  have u208 := (R u176 (zb 47 1 (by decide)) 176)
  have u210 := (R u176 (zb 47 2 (by decide)) 176)
  have u213 := (R u176 (zb 47 4 (by decide)) 176)
  have u214 := (R u213 (m.conC 10 (by decide)) 213)
  have u184 := (R (zb 55 4 (by decide)) u214 214)
  have u185 := (R (zb 56 4 (by decide)) u214 214)
  have u209 := (R u210 (m.conC 8 (by decide)) 210)
  have u188 := (R (zb 59 4 (by decide)) u214 214)
  have u207 := (R u208 (m.conC 7 (by decide)) 208)
  have u190 := (R (zb 61 4 (by decide)) u214 214)
  have u205 := (R u206 (m.conC 6 (by decide)) 206)
  have u191 := (R (zb 62 4 (by decide)) u214 214)
  have u41 := (R u45 (R u43 (R u42 (zu 40 0 [41,42,44] (by decide)) 42) 43) 45)
  have u137 := (R (zb 8 0 (by decide)) u205 205)
  have u140 := (R (zb 11 2 (by decide)) u209 209)
  have u143 := (R (zb 14 0 (by decide)) u205 205)
  have u155 := (R (zb 26 0 (by decide)) u205 205)
  have u157 := (R (zb 28 0 (by decide)) u205 205)
  have u160 := (R (zb 31 4 (by decide)) u214 214)
  have u164 := (R (zb 35 2 (by decide)) u209 209)
  have u166 := (R (zb 37 1 (by decide)) u207 207)
  have u167 := (R (zb 38 0 (by decide)) u205 205)
  have u170 := (R (zb 41 1 (by decide)) u207 207)
  have u171 := (R (zb 42 0 (by decide)) u205 205)
  have u173 := (R (zb 44 0 (by decide)) u205 205)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28513 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u90 Z920 90),(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u63 Z1588 63),(zp true [26,55,61] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z172,(zp true [28] [16,32] 0 1 (by decide)),Z172,Z172⟩,⟨Z1041,(zp true [11,14,28] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1849,(zp false [5,30] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨Z2762,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u87 Z332 87),(zp true [14,26] [16] 1 0 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1231 87),(zp true [14,19,59] [] 0 0 (by decide)),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2044,(zp false [18,33] [46] 0 1 (by decide)),Z2044,Z2044⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨Z568,(zp true [26,55] [16] 0 0 (by decide)),Z568,Z568⟩,⟨Z1413,(zp true [19,28,55] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk109.1.2.2.2.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u63 bk45.2.2.2.2.1.1 63)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u87 Z979 87),(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1630,(zp true [28,59,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨Z2637,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2637,Z2637⟩⟩,⟨⟨Z189,(R (zp true [7,26] [16] 0 0 (by decide)) u8 8),Z189,Z189⟩,⟨Z1125,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Z1125,Z1125⟩,⟨Z1887,(zp false [6,39] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨Z2784,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2784,Z2784⟩⟩,⟨⟨Z385,(zp true [14,61] [32] 0 1 (by decide)),Z385,Z385⟩,⟨Z1247,(zp true [14,26,55] [] 0 0 (by decide)),Z1247,Z1247⟩,⟨Z2078,(zp false [20,54] [46] 0 1 (by decide)),Z2078,Z2078⟩,(R u42 (zu 57 0 [59,61,41] (by decide)) 42)⟩,⟨⟨Z615,(zp true [28,59] [16] 0 0 (by decide)),Z615,Z615⟩,⟨Z1445,(R (zp true [21,26,55] [] 0 0 (by decide)) u22 22),Z1445,Z1445⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R (R (zl 61 0 [60,63,53,45,29] (by decide)) u46 46) u64 64) u190 190)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 33 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1000,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z1000,Z1000⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [35,38,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2669,(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,55] [32] 0 0 (by decide)) u8 8),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1178 87),(zp true [11,28,31] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1956,(R (R (zp false [15,24] [46] 0 1 (by decide)) u16 16) u80 80),Z1956,Z1956⟩,⟨(R u87 Z2832 87),(zp false [33,39,51] [] 0 0 (by decide)),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [19,61] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u90 Z1336 90),(zp true [14,35,38] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [24,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(zp true [35,37] [32] 0 1 (by decide)),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1467,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),Z1467,Z1467⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,18,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 53 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1023,(R (zp true [7,31,61] [] 0 0 (by decide)) u8 8),Z1023,Z1023⟩,⟨Z1780,(zp false [3,30] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z285,(zp true [11,28] [32] 0 0 (by decide)),Z285,Z285⟩,⟨(R u87 Z1194 87),(zp true [11,35,61] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1992,(zp false [17,24] [46] 0 1 (by decide)),Z1992,Z1992⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1362,(R (zp true [19,21,35] [] 0 0 (by decide)) u22 22),Z1362,Z1362⟩,⟨bk107.1.2.2.1.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R (R (zl 59 0 [57,63,51,43,27] (by decide)) u44 44) u64 64) u188 188)⟩,⟨⟨(R Z774 u80 80),(zp true [55,59] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1518,(zp true [26,28,61] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk49.1.2.2.1.2.2,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 17 4 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u90 Z927 90),(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1601,(zp true [28,31,55] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk49.2.1.1.1.1,(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z176,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z176,Z176⟩,⟨(R (R Z1065 u22 22) u23 23),(zp true [11,14,38] [] 0 0 (by decide)),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z1859 u44 44) u164 164),(zp false [5,54] [46] 0 1 (by decide)),(R (R Z1859 u44 44) u164 164),(R (R Z1859 u44 44) u164 164)⟩,⟨Z2771,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z336 87),(zp true [14,31] [16] 1 0 (by decide)),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1235 87),(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2049,(zp false [18,54] [46] 0 1 (by decide)),Z2049,Z2049⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R (R (R Z588 u16 16) u44 44) u140 140),(zp true [26,59] [32] 0 1 (by decide)),(R (R (R Z588 u16 16) u44 44) u140 140),(R (R (R Z588 u16 16) u44 44) u140 140)⟩,⟨Z1421,(zp true [19,31,37] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk109.1.2.2.1.2,(zp false [53,57] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(R u63 bk45.2.2.2.2.2.1 63)⟩⟩,⟨⟨⟨Z35,(zb 23 4 (by decide)),Z35,Z35⟩,⟨Z986,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u22 22),Z986,Z986⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),(zp true [31,35,59] [] 0 0 (by decide)),(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨Z2646,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z193,(R (zp true [7,28] [16] 1 0 (by decide)) u8 8),Z193,Z193⟩,⟨Z1133,(R (zp true [11,21,38] [] 0 0 (by decide)) u22 22),Z1133,Z1133⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [9,15] [46] 0 1 (by decide)) u16 16) u80 80),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u63 Z2789 63),(zp false [27,33,39] [] 0 0 (by decide)),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z395,(zp true [19,26] [16] 1 0 (by decide)),Z395,Z395⟩,⟨(R Z1278 u26 26),(zp true [14,28,35] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2085,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2085,Z2085⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨bk45.1.1.2.1.1,(zp true [31,35] [16] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1449,(R (zp true [21,28,35] [] 0 0 (by decide)) u22 22),Z1449,Z1449⟩,⟨bk49.1.1.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 48 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1004,(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),Z1004,Z1004⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [37,55,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2674,(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2674,Z2674⟩⟩,⟨⟨Z247,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),Z247,Z247⟩,⟨(R u87 Z1182 87),(zp true [11,28,55] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R Z1967 u46 46) u166 166),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),(R (R Z1967 u46 46) u166 166),(R (R Z1967 u46 46) u166 166)⟩,⟨Z2843,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u42 Z463 42),(R (zp true [21,26] [32] 0 1 (by decide)) u22 22),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u90 Z1343 90),(zp true [14,37,38] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170)⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R (R u78 Z722 78) u94 94),(zp true [35,55] [32] 0 1 (by decide)),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1477,(R (zp true [21,37,55] [] 0 0 (by decide)) u22 22),Z1477,Z1477⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,27,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 54 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1027,(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,54] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z290 78),(zp true [11,35] [16] 1 0 (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1198 87),(zp true [11,38,59] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1996,(zp false [17,33] [46] 0 1 (by decide)),Z1996,Z1996⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1385 u155 155),(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),(R Z1385 u155 155),(R Z1385 u155 155)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [57,63,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1543 u14 14) u22 22),(zp true [26,31,55] [] 0 0 (by decide)),(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [15,18,39] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R Z958 u23 23),(R (zp true [7,14,61] [] 0 0 (by decide)) u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1609 87),(zp true [28,35,55] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk113.2.1.2.1.1,(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z180,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),Z180,Z180⟩,⟨(R u87 Z1072 87),(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1875,(zp false [6,17] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2775,(zp false [23,39,53] [] 0 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨(R u87 Z343 87),(zp true [14,35] [32] 0 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1239,(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),Z1239,Z1239⟩,⟨(R u48 Z2054 48),(zp false [20,24] [46] 0 1 (by decide)),(R u48 Z2054 48),(R u48 Z2054 48)⟩,(R (R (zl 56 0 [57,58,60,40,24] (by decide)) u41 41) u185 185)⟩,⟨⟨Z593,(zp true [28,31] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1431,(zp true [19,35,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,bk109.2.2.1.2.2.2⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 24 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z992,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u22 22),Z992,Z992⟩,⟨Z1669,(zp true [31,37,61] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨Z2651,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1142 u94 94),(zp true [11,26,28] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨bk109.1.1.2.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u63 Z2795 63),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z402,(zp true [19,31] [32] 0 1 (by decide)),Z402,Z402⟩,⟨(R u90 Z1283 90),(zp true [14,28,61] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,(zp false [23,39] [40] 1 0 (by decide)),Z2094,Z2094⟩,(R u90 (zu 57 1 [59,61,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [31,37] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1453 90),(R (zp true [21,28,59] [] 0 0 (by decide)) u22 22),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 48 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1008,(R (zp true [7,28,55] [] 0 0 (by decide)) u8 8),Z1008,Z1008⟩,⟨Z1743,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),Z1743,Z1743⟩,⟨Z2678,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2678,Z2678⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(zp true [11,14] [16] 1 0 (by decide)),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1186 87),(zp true [11,31,37] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1980,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),Z1980,Z1980⟩,⟨Z2850,(zp false [39,53,57] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨(R u90 Z488 90),(R (zp true [21,28] [32] 0 1 (by decide)) u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1353 90),(zp true [14,38,59] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171),(zp false [27,51] [46] 0 1 (by decide)),(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171),(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R (R (R Z746 u16 16) u47 47) u143 143),(zp true [35,61] [32] 0 1 (by decide)),(R (R (R Z746 u16 16) u47 47) u143 143),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨(R Z1490 u157 157),(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),(R Z1490 u157 157),(R Z1490 u157 157)⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112)⟩⟩,⟨⟨⟨Z139,(m.conC 2 (by decide)),Z139,Z139⟩,⟨Z1031,(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),Z1031,Z1031⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2742,(zp false [18,27,51] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨Z300,(zp true [11,55] [16] 1 0 (by decide)),Z300,Z300⟩,⟨Z1219,(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),Z1219,Z1219⟩,⟨Z2015,(zp false [17,57] [46] 0 1 (by decide)),Z2015,Z2015⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1394,(zp true [19,26,35] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.2.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zu 59 1 [63,43,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1573,(zp true [26,35,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u87 Z968 87),(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1621 u127 127),(zp true [28,38,55] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2626,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z185,(R (zp true [7,19] [32] 0 0 (by decide)) u8 8),Z185,Z185⟩,⟨(R u87 Z1083 87),(zp true [11,19,35] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,(zp false [6,27] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨Z2780,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z2780,Z2780⟩⟩,⟨⟨Z348,(zp true [14,38] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1243,(zp true [14,26,31] [] 0 0 (by decide)),Z1243,Z1243⟩,⟨Z2061,(zp false [20,33] [46] 0 1 (by decide)),Z2061,Z2061⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z607,(zp true [28,35] [32] 0 1 (by decide)),Z607,Z607⟩,⟨(R u90 Z1440 90),(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 29 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z996,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),Z996,Z996⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [31,59,61] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2662,(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z2662,Z2662⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1147 u94 94),(zp true [11,26,38] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1943,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),Z1943,Z1943⟩,⟨(R u87 Z2817 87),(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z406,(zp true [19,55] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1292,(zp true [14,31,55] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R Z2100 u112 112),(zp false [23,54] [46] 0 1 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(m.sepC 58 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(zp true [31,55] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1457,(R (zp true [21,31,38] [] 0 0 (by decide)) u22 22),Z1457,Z1457⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (R u63 (R (zl 62 0 [63,60,54,46,30] (by decide)) u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 51 4 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1019,(R (zp true [7,31,37] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨Z1754,(zp false [3,23] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z277,(zp true [11,26] [16] 1 0 (by decide)),Z277,Z277⟩,⟨(R u87 Z1190 87),(zp true [11,31,61] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1988,(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u80 80),Z1988,Z1988⟩,⟨Z2859,(zp false [51,53,57] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z499 90),(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,59,61] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk107.2.1.1.1.1,(R (zp false [27,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨(R (R Z750 u47 47) u143 143),(zp true [37,61] [32] 0 1 (by decide)),(R (R Z750 u47 47) u143 143),(R (R Z750 u47 47) u143 143)⟩,⟨(R Z1514 u94 94),(zp true [26,28,37] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 0 2 (by decide))⟩⟩,⟨⟨⟨Z155,(zp true [11] [16,32] 0 1 (by decide)),Z155,Z155⟩,⟨Z1036,(R (zp true [7,59,61] [] 0 0 (by decide)) u8 8),Z1036,Z1036⟩,⟨Z1833,(zp false [5,23] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨Z2755,(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),Z2755,Z2755⟩⟩,⟨⟨Z328,(zp true [11,61] [32] 0 1 (by decide)),Z328,Z328⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(zp true [14,19,35] [] 0 0 (by decide)),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2021 u47 47) u167 167),(zp false [18,24] [46] 0 1 (by decide)),(R (R Z2021 u47 47) u167 167),(R (R Z2021 u47 47) u167 167)⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1409,(zp true [19,26,59] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk45.1.2.1.2.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u63 Z1579 63),(zp true [26,37,55] [] 0 0 (by decide)),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u90 Z923 90),(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u63 Z1591 63),(zp true [26,59,61] [] 0 0 (by decide)),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk49.2.1.2.1.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z173,(zp true [38] [16,32] 0 1 (by decide)),Z173,Z173⟩,⟨Z1042,(zp true [11,14,31] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1850,(zp false [5,30] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨Z2764,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),Z2764,Z2764⟩⟩,⟨⟨Z333,(zp true [14,26] [32] 0 1 (by decide)),Z333,Z333⟩,⟨(R u87 Z1232 87),(zp true [14,19,61] [] 0 0 (by decide)),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2046,(zp false [18,39] [46] 0 1 (by decide)),Z2046,Z2046⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨Z573,(zp true [26,55] [16] 1 0 (by decide)),Z573,Z573⟩,⟨Z1418,(zp true [19,28,59] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.1.2.2.2.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,bk45.2.2.2.1.2.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u87 Z980 87),(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1636,(zp true [31,35,37] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨Z2640,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2640,Z2640⟩⟩,⟨⟨Z190,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),Z190,Z190⟩,⟨Z1127,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Z1127,Z1127⟩,⟨Z1888,(zp false [6,51] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨Z2785,(zp false [24,30,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z386,(R (zp true [19,21] [16] 1 0 (by decide)) u22 22),Z386,Z386⟩,⟨Z1253,(zp true [14,26,59] [] 0 0 (by decide)),Z1253,Z1253⟩,⟨Z2079,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2079,Z2079⟩,(R u42 (zu 57 0 [59,49,41] (by decide)) 42)⟩,⟨⟨(R Z616 u80 80),(zp true [28,59] [32] 0 0 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1446,(R (zp true [21,26,59] [] 0 0 (by decide)) u22 22),Z1446,Z1446⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 33 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1001,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [35,55,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2671,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1179 87),(zp true [11,28,35] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1962,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2834 u127 127),(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [21,26] [16] 0 0 (by decide)) u22 22),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1337 90),(zp true [14,35,55] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u42 Z2175 42),(zp false [24,33] [46] 0 1 (by decide)),(R u42 Z2175 42),(R u42 Z2175 42)⟩,(R u63 bk43.2.2.2.1.1 63)⟩,⟨⟨(R (R u78 Z719 78) u80 80),(zp true [35,38] [16] 1 0 (by decide)),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1468,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zu 63 1 [61,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 53 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1024,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z1024,Z1024⟩,⟨(R Z1781 u106 106),(zp false [3,39] [46] 0 1 (by decide)),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z287 78),(zp true [11,28] [32] 0 1 (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1195 87),(zp true [11,37,55] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1993,(zp false [17,27] [46] 0 1 (by decide)),Z1993,Z1993⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,38] [32] 0 1 (by decide)) u22 22),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1365,(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),Z1365,Z1365⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R Z775 u80 80),(zp true [55,61] [16] 1 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1523,(zp true [26,31,35] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 17 5 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z932,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z932,Z932⟩,⟨(R u87 Z1603 87),(zp true [28,31,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z177,(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),Z177,Z177⟩,⟨(R Z1068 u23 23),(zp true [11,14,55] [] 0 0 (by decide)),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1862 u44 44) u164 164),(zp false [5,57] [46] 0 1 (by decide)),(R (R Z1862 u44 44) u164 164),(R (R Z1862 u44 44) u164 164)⟩,⟨Z2772,(zp false [23,33,39] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u87 Z340 87),(zp true [14,31] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1236 87),(R (zp true [14,21,35] [] 0 0 (by decide)) u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2050,(zp false [18,57] [46] 0 1 (by decide)),Z2050,Z2050⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R (R Z589 u44 44) u140 140),(zp true [26,61] [16] 1 0 (by decide)),(R (R Z589 u44 44) u140 140),(R (R Z589 u44 44) u140 140)⟩,⟨Z1422,(zp true [19,31,55] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.1.2.1,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 23 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z989,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u22 22),Z989,Z989⟩,⟨(R (R (R Z1651 u16 16) u64 64) u160 160),(zp true [31,35,61] [] 0 0 (by decide)),(R (R (R Z1651 u16 16) u64 64) u160 160),(R (R (R Z1651 u16 16) u64 64) u160 160)⟩,⟨Z2647,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z194,(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),Z194,Z194⟩,⟨Z1134,(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),Z1134,Z1134⟩,⟨bk45.1.1.2.2.2.1,(zp false [9,17] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2790,(R (zp false [27,33,63] [] 0 0 (by decide)) u64 64),Z2790,Z2790⟩⟩,⟨⟨Z398,(zp true [19,26] [32] 0 0 (by decide)),Z398,Z398⟩,⟨(R Z1279 u26 26),(zp true [14,28,37] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,(zp false [23,30] [46] 0 1 (by decide)),Z2087,Z2087⟩,(R u90 (zu 57 1 [56,59,25] (by decide)) 90)⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [31,35] [16] 1 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u90 Z1450 90),(R (zp true [21,28,37] [] 0 0 (by decide)) u22 22),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 48 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1005,(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),Z1005,Z1005⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,5] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2675,(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R (zp true [7,61] [32] 0 0 (by decide)) u8 8),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1183 87),(zp true [11,28,59] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R (R Z1968 u46 46) u166 166),(R (R (zp false [15,33] [46] 0 1 (by decide)) u16 16) u80 80),(R (R Z1968 u46 46) u166 166),(R (R Z1968 u46 46) u166 166)⟩,⟨Z2844,(zp false [39,51,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u42 Z474 42),(R (zp true [21,28] [16] 0 0 (by decide)) u22 22),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u90 Z1347 90),(zp true [14,37,55] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.1.2.1.2.2.2,(zp false [27,30] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(zp true [35,59] [16] 1 0 (by decide)),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1487 u157 157),(R (zp true [21,37,61] [] 0 0 (by decide)) u22 22),(R Z1487 u157 157),(R Z1487 u157 157)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 57 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1028,(R (zp true [7,35,61] [] 0 0 (by decide)) u8 8),Z1028,Z1028⟩,⟨bk43.1.1.2.2.2.2,(zp false [3,57] [46] 0 1 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2731,(zp false [18,23,27] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z291 78),(zp true [11,35] [32] 0 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1199 87),(zp true [11,55,59] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2006,(zp false [17,51] [46] 0 1 (by decide)),Z2006,Z2006⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [21,61] [16] 0 0 (by decide)) u22 22),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1387,(R (zp true [19,21,61] [] 0 0 (by decide)) u22 22),Z1387,Z1387⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 1 [57,51,27] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u22 22),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(zp true [26,31,59] [] 0 0 (by decide)),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨bk113.1.2.2.1.1,(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R Z959 u23 23),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1610,(zp true [28,35,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z181,(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),Z181,Z181⟩,⟨Z1076,(zp true [11,19,26] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1876,(zp false [6,18] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2776,(zp false [23,39,54] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z344,(zp true [14,35] [32] 0 1 (by decide)),Z344,Z344⟩,⟨Z1240,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1240,Z1240⟩,⟨Z2055,(zp false [20,27] [46] 0 1 (by decide)),Z2055,Z2055⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z594,(zp true [28,35] [16] 0 0 (by decide)),Z594,Z594⟩,⟨Z1432,(zp true [19,35,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 27 1 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z993,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u8 8) u22 22),Z993,Z993⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [31,38,61] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2659,(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1143 u94 94),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨bk109.1.1.2.1.2,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u63 Z2801 63),(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z403 u80 80),(zp true [19,35] [32] 0 1 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1284 90),(zp true [14,31,35] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2096 u112 112),(zp false [23,39] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u90 (zu 57 1 [59,49,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [31,37] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1454 90),(R (zp true [21,28,61] [] 0 0 (by decide)) u22 22),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(R u63 (zu 62 0 [58,54,30] (by decide)) 63)⟩⟩,⟨⟨⟨Z88,(zb 51 0 (by decide)),Z88,Z88⟩,⟨Z1009,(R (zp true [7,28,59] [] 0 0 (by decide)) u8 8),Z1009,Z1009⟩,⟨(R u42 Z1745 42),(zp false [3,17] [46] 0 1 (by decide)),(R u42 Z1745 42),(R u42 Z1745 42)⟩,⟨Z2679,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),(zp true [11,14] [32] 0 0 (by decide)),(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1187 87),(zp true [11,31,38] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1981,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z1981,Z1981⟩,⟨Z2852,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [21,31] [16] 0 0 (by decide)) u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [14,38,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk107.1.2.2.2.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u127 127)⟩,⟨⟨(R (R (R Z747 u16 16) u47 47) u143 143),(zp true [37,38] [32] 0 1 (by decide)),(R (R (R Z747 u16 16) u47 47) u143 143),(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨Z1503,(R (zp true [21,59,61] [] 0 0 (by decide)) u22 22),Z1503,Z1503⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨Z141,(m.conC 0 (by decide)),Z141,Z141⟩,⟨Z1032,(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),Z1032,Z1032⟩,⟨bk107.1.1.2.2.2.2,(zp false [5,17] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2745,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z2745,Z2745⟩⟩,⟨⟨Z315,(zp true [11,55] [32] 0 1 (by decide)),Z315,Z315⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),(zp true [14,19,26] [] 0 0 (by decide)),(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2017 u47 47) u167 167),(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,28] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1397,(zp true [19,26,37] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1575,(zp true [26,35,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u87 Z969 87),(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1625,(zp true [28,38,59] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨Z2628,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z186,(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),Z186,Z186⟩,⟨Z1093,(zp true [11,19,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1884,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1884,Z1884⟩,⟨Z2781,(zp false [23,53,54] [] 0 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨Z380,(zp true [14,55] [16] 1 0 (by decide)),Z380,Z380⟩,⟨Z1244,(zp true [14,26,35] [] 0 0 (by decide)),Z1244,Z1244⟩,⟨(R u48 Z2063 48),(zp false [20,39] [46] 0 1 (by decide)),(R u48 Z2063 48),(R u48 Z2063 48)⟩,(zu 57 0 [56,59,61] (by decide))⟩,⟨⟨(R Z612 u80 80),(zp true [28,37] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1441 90),(R (zp true [21,26,35] [] 0 0 (by decide)) u22 22),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2328 109),(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 29 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z997,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨(R Z1676 u80 80),(zp true [35,37,38] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2663,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z2663,Z2663⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1175 87),(zp true [11,26,55] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1949,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),Z1949,Z1949⟩,⟨(R u87 Z2820 87),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [19,59] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1293,(zp true [14,31,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R Z2101 u112 112),(zp false [23,57] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,bk43.2.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,59] [32] 0 1 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1458,(R (zp true [21,31,55] [] 0 0 (by decide)) u22 22),Z1458,Z1458⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (R (R u63 (R (zl 62 0 [63,58,54,46,30] (by decide)) u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 51 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1020,(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),Z1020,Z1020⟩,⟨Z1770,(zp false [3,24] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk49.2.2.1.1.1,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z281 78),(zp true [11,26] [32] 0 1 (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1191 87),(zp true [11,35,38] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1989,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),Z1989,Z1989⟩,⟨(R (R Z2861 u64 64) u184 184),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),(R (R Z2861 u64 64) u184 184),(R (R Z2861 u64 64) u184 184)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [21,35] [16] 0 0 (by decide)) u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (R (R (zl 59 0 [58,57,63,51,43] (by decide)) u44 44) u64 64) u188 188)⟩,⟨⟨Z767,(zp true [38,55] [32] 0 1 (by decide)),Z767,Z767⟩,⟨(R Z1515 u94 94),(zp true [26,28,38] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk49.1.2.1.2.2.1,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨Z156,(zp true [14] [16,32] 0 1 (by decide)),Z156,Z156⟩,⟨Z1037,(zp true [11,14,19] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1837,(zp false [5,24] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R Z2756 u22 22),(zp false [20,24,53] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [14,19] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1228 87),(zp true [14,19,37] [] 0 0 (by decide)),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R Z2022 u47 47) u167 167),(zp false [18,27] [46] 0 1 (by decide)),(R (R Z2022 u47 47) u167 167),(R (R Z2022 u47 47) u167 167)⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨Z559,(zp true [26,35] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1410,(zp true [19,26,61] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk45.1.2.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zl 59 1 [58,63,51,43,27] (by decide))⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R (zp true [7,11,61] [] 0 0 (by decide)) u8 8),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u63 Z1582 63),(zp true [26,37,61] [] 0 0 (by decide)),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk113.1.2.2.2.2.2,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u90 Z924 90),(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1599,(zp true [28,31,35] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.2.1.1.2.2.2,(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z174,(zp true [61] [16,32] 0 1 (by decide)),Z174,Z174⟩,⟨(R (R Z1063 u22 22) u23 23),(zp true [11,14,35] [] 0 0 (by decide)),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1853,(zp false [5,33] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2768,(zp false [23,27,51] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z334 87),(zp true [14,28] [16] 1 0 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1233 87),(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2047,(zp false [18,51] [46] 0 1 (by decide)),Z2047,Z2047⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨Z579,(zp true [26,55] [32] 0 0 (by decide)),Z579,Z579⟩,⟨Z1419,(zp true [19,28,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u87 Z981 87),(R (zp true [7,19,61] [] 0 0 (by decide)) u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R (R Z1648 u16 16) u64 64) u160 160),(zp true [31,35,38] [] 0 0 (by decide)),(R (R (R Z1648 u16 16) u64 64) u160 160),(R (R (R Z1648 u16 16) u64 64) u160 160)⟩,⟨Z2642,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2642,Z2642⟩⟩,⟨⟨Z191,(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),Z191,Z191⟩,⟨Z1128,(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),Z1128,Z1128⟩,⟨Z1889,(zp false [6,53] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2786,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z2786,Z2786⟩⟩,⟨⟨Z391,(R (zp true [19,21] [32] 0 1 (by decide)) u22 22),Z391,Z391⟩,⟨Z1254,(zp true [14,26,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2081,(zp false [23,24] [46] 0 1 (by decide)),Z2081,Z2081⟩,(R u42 (zu 57 0 [61,49,41] (by decide)) 42)⟩,⟨⟨(R Z617 u80 80),(zp true [28,59] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R (zp true [21,26,61] [] 0 0 (by decide)) u22 22),Z1447,Z1447⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1002,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [35,59,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2672,(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1180 87),(zp true [11,28,37] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z1964 u46 46) u166 166),(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),(R (R Z1964 u46 46) u166 166),(R (R Z1964 u46 46) u166 166)⟩,⟨Z2840,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z2840,Z2840⟩⟩,⟨⟨Z455,(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),Z455,Z455⟩,⟨(R u90 Z1341 90),(zp true [14,35,59] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170),(zp false [24,51] [46] 0 1 (by decide)),(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170)⟩,(R u63 bk43.2.2.2.2.2.2 63)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [35,38] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1469,(R (zp true [21,35,61] [] 0 0 (by decide)) u22 22),Z1469,Z1469⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,23,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zu 63 1 [59,55,31] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 54 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1025,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z1025,Z1025⟩,⟨(R Z1782 u106 106),(zp false [3,51] [46] 0 1 (by decide)),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z288 78),(zp true [11,31] [16] 1 0 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1196 87),(zp true [11,37,59] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1994,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1994,Z1994⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [21,55] [16] 0 0 (by decide)) u22 22),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R Z1383 u155 155),(R (zp true [19,21,38] [] 0 0 (by decide)) u22 22),(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 59 1 [58,63,27] (by decide))⟩,⟨⟨Z776,(zp true [55,61] [32] 0 1 (by decide)),Z776,Z776⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(zp true [26,31,37] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 18 0 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z936,(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),Z936,Z936⟩,⟨Z1604,(zp true [28,31,61] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z178,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),Z178,Z178⟩,⟨(R u87 Z1070 87),(zp true [11,14,59] [] 0 0 (by decide)),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R (R Z1863 u44 44) u164 164),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R (R Z1863 u44 44) u164 164),(R (R Z1863 u44 44) u164 164)⟩,⟨Z2773,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z2773,Z2773⟩⟩,⟨⟨Z341,(zp true [14,35] [16] 0 0 (by decide)),Z341,Z341⟩,⟨(R u87 Z1237 87),(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u48 Z2051 48),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R u48 Z2051 48),(R u48 Z2051 48)⟩,bk49.2.2.2.1.2.1⟩,⟨⟨(R (R (R Z590 u16 16) u44 44) u140 140),(zp true [26,61] [32] 0 1 (by decide)),(R (R (R Z590 u16 16) u44 44) u140 140),(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨Z1423,(zp true [19,31,59] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,bk109.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z990,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u22 22),Z990,Z990⟩,⟨Z1658,(zp true [31,37,55] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨Z2648,(R (R (zp false [15,30,33] [] 0 0 (by decide)) u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1137,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),Z1137,Z1137⟩,⟨bk45.1.2.1.1.2.1,(zp false [9,18] [46] 0 1 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u63 Z2792 63),(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z400 u80 80),(zp true [19,26] [32] 0 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1280,(zp true [14,28,55] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2088,(zp false [23,33] [40] 1 0 (by decide)),Z2088,Z2088⟩,(R u90 (zu 57 1 [56,61,25] (by decide)) 90)⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,35] [32] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u90 Z1451 90),(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 48 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1006,(R (zp true [7,28,37] [] 0 0 (by decide)) u8 8),Z1006,Z1006⟩,⟨Z1731,(zp false [3,6] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨Z2676,(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (zp true [7,61] [32] 0 1 (by decide)) u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1184 87),(zp true [11,28,61] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z1969 u46 46) u166 166),(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u80 80),(R (R Z1969 u46 46) u166 166),(R (R Z1969 u46 46) u166 166)⟩,⟨Z2846,(zp false [39,51,54] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [21,28] [16] 1 0 (by decide)) u22 22),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1348 90),(zp true [14,37,59] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.1.2.1.2.2.1,(zp false [27,33] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk107.2.2.2.1.2.1⟩,⟨⟨Z724,(zp true [35,59] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1488 u157 157),(R (zp true [21,38,55] [] 0 0 (by decide)) u22 22),(R Z1488 u157 157),(R Z1488 u157 157)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 57 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1029,(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),Z1029,Z1029⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2734,(zp false [18,23,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z293 78),(zp true [11,37] [32] 0 1 (by decide)),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1200 87),(zp true [11,55,61] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2009,(zp false [17,53] [46] 0 1 (by decide)),Z2009,Z2009⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [21,61] [16] 1 0 (by decide)) u22 22),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1391,(zp true [19,26,28] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.1.2.1.2,(zp false [30,33] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(zp true [26,31,61] [] 0 0 (by decide)),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z962 u23 23),(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1612 87),(zp true [28,35,61] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z182,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),Z182,Z182⟩,⟨Z1078,(zp true [11,19,28] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨Z1879,(zp false [6,20] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨Z2777,(zp false [23,51,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u87 Z345 87),(zp true [14,37] [16] 1 0 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1241,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1241,Z1241⟩,⟨(R u48 Z2057 48),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R u48 Z2057 48),(R u48 Z2057 48)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z599,(zp true [28,35] [16] 1 0 (by decide)),Z599,Z599⟩,⟨Z1433,(zp true [19,37,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.1.2.1.2.1,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 29 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z994,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u22 22),Z994,Z994⟩,⟨(R Z1673 u94 94),(zp true [31,55,59] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2660,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R Z1145 u94 94),(zp true [11,26,35] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨bk109.1.1.2.2.2.1,(zp false [9,33] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u63 Z2804 63),(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z404 u80 80),(zp true [19,37] [32] 0 1 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1286 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2097 u112 112),(zp false [23,51] [46] 0 1 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u90 (zu 57 1 [61,49,25] (by decide)) 90)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [31,38] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1455 90),(R (zp true [21,31,35] [] 0 0 (by decide)) u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2505 49),(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R u63 (R (zl 62 0 [63,60,58,54,46] (by decide)) u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 51 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1017,(R (zp true [7,28,61] [] 0 0 (by decide)) u8 8),Z1017,Z1017⟩,⟨(R u42 Z1748 42),(zp false [3,18] [46] 0 1 (by decide)),(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨Z2680,(zp false [17,18,23] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z275 78),(zp true [11,14] [32] 0 1 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1188 87),(zp true [11,31,55] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1982,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),Z1982,Z1982⟩,⟨Z2853,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(R (zp true [21,31] [16] 1 0 (by decide)) u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,55,59] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk107.1.2.2.2.2.2,(zp false [27,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R (R (R Z748 u16 16) u47 47) u143 143),(zp true [37,55] [32] 0 1 (by decide)),(R (R (R Z748 u16 16) u47 47) u143 143),(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨Z1510,(zp true [26,28,31] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2522,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2522,Z2522⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z149,(m.conC 1 (by decide)),Z149,Z149⟩,⟨Z1033,(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),Z1033,Z1033⟩,⟨bk107.1.1.2.2.2.1,(zp false [5,18] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2748,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z318,(zp true [11,59] [32] 0 1 (by decide)),Z318,Z318⟩,⟨(R (R Z1223 u22 22) u23 23),(zp true [14,19,28] [] 0 0 (by decide)),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R (R Z2018 u47 47) u167 167),(zp false [18,20] [46] 0 1 (by decide)),(R (R Z2018 u47 47) u167 167),(R (R Z2018 u47 47) u167 167)⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,28] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1407,(zp true [19,26,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.2.1.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(zl 59 1 [58,57,63,51,27] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u63 Z1576 63),(zp true [26,35,59] [] 0 0 (by decide)),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk113.1.2.2.2.1,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z970,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1626,(zp true [28,55,59] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨Z2634,(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u80 80),Z2634,Z2634⟩⟩,⟨⟨Z187,(R (R (zp true [7,21] [16] 1 0 (by decide)) u8 8) u22 22),Z187,Z187⟩,⟨Z1122,(zp true [11,19,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1885,(zp false [6,30] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨Z2782,(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),Z2782,Z2782⟩⟩,⟨⟨Z382,(zp true [14,55] [32] 0 1 (by decide)),Z382,Z382⟩,⟨Z1245,(zp true [14,26,37] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨(R u48 Z2066 48),(zp false [20,51] [46] 0 1 (by decide)),(R u48 Z2066 48),(R u48 Z2066 48)⟩,(R u42 (zu 57 0 [56,59,41] (by decide)) 42)⟩,⟨⟨(R Z613 u80 80),(zp true [28,38] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1442 90),(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk109.2.1.2.1.2,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(R (R (R (zl 61 0 [60,63,57,53,45] (by decide)) u46 46) u64 64) u190 190)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 29 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z998,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z998,Z998⟩,⟨(R (R Z1677 u80 80) u94 94),(zp true [35,37,61] [] 0 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2665,(R (R (zp false [15,33,54] [] 0 0 (by decide)) u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1176 87),(zp true [11,26,59] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1950,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Z1950,Z1950⟩,⟨(R u87 Z2823 87),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z429 u41 41) u137 137),(zp true [19,59] [32] 0 1 (by decide)),(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,⟨Z1306,(zp true [14,31,61] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u63 bk43.2.2.2.2.1.2 63)⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,61] [16] 1 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1464,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Z1464,Z1464⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (R u63 (R (zl 62 0 [60,58,54,46,30] (by decide)) u47 47) 63) u191 191)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 53 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1021,(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨(R Z1778 u106 106),(zp false [3,27] [46] 0 1 (by decide)),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,23,27] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zp true [11,28] [16] 0 0 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1192 87),(zp true [11,35,55] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1990,(zp false [17,18] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R (R Z2864 u64 64) u184 184),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨Z512,(R (zp true [21,35] [32] 0 1 (by decide)) u22 22),Z512,Z512⟩,⟨Z1360,(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),Z1360,Z1360⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (R (R (zl 59 0 [58,57,63,43,27] (by decide)) u44 44) u64 64) u188 188)⟩,⟨⟨(R Z772 u80 80),(zp true [38,59] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1516 u94 94),(zp true [26,28,55] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 0 3 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [19] [16,32] 0 1 (by decide)),Z161,Z161⟩,⟨Z1038,(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),Z1038,Z1038⟩,⟨Z1841,(zp false [5,27] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨(R Z2757 u22 22),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z330,(R (zp true [14,21] [16] 1 0 (by decide)) u22 22),Z330,Z330⟩,⟨(R u87 Z1229 87),(zp true [14,19,38] [] 0 0 (by decide)),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2032,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2032,Z2032⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨Z565,(zp true [26,37] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1411,(zp true [19,28,31] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk45.2.1.1.2.2.2,(zp false [39,53] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zl 59 1 [57,63,51,43,27] (by decide))⟩,⟨⟨(R Z906 u22 22),(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1584,(zp true [26,38,61] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.2,(zb 17 3 (by decide)),bk1.1.1.1.2.2.2,bk1.1.1.1.2.2.2⟩,⟨(R u90 Z926 90),(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1600 87),(zp true [28,31,37] [] 0 0 (by decide)),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z175,(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),Z175,Z175⟩,⟨(R (R Z1064 u22 22) u23 23),(zp true [11,14,37] [] 0 0 (by decide)),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R (R Z1858 u44 44) u164 164),(zp false [5,51] [46] 0 1 (by decide)),(R (R Z1858 u44 44) u164 164),(R (R Z1858 u44 44) u164 164)⟩,⟨Z2769,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z335,(zp true [14,28] [32] 0 1 (by decide)),Z335,Z335⟩,⟨(R u87 Z1234 87),(R (zp true [14,21,28] [] 0 0 (by decide)) u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2048,(zp false [18,53] [46] 0 1 (by decide)),Z2048,Z2048⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),(zp true [26,55] [32] 0 1 (by decide)),(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨Z1420,(zp true [19,31,35] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.2.1.1.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u63 bk45.2.2.2.2.2.2 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 23 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22),Z982,Z982⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),(zp true [31,35,55] [] 0 0 (by decide)),(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,⟨Z2645,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z192,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),Z192,Z192⟩,⟨Z1131,(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),Z1131,Z1131⟩,⟨Z1890,(zp false [6,54] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2787,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z392,(zp true [19,26] [16] 0 0 (by decide)),Z392,Z392⟩,⟨(R Z1275 u26 26),(zp true [14,28,31] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2082,(zp false [23,27] [46] 0 1 (by decide)),Z2082,Z2082⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨Z618,(zp true [28,61] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1448,(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),Z1448,Z1448⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 48 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1003,(R (zp true [7,26,61] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [37,38,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2673,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z244,(R (zp true [7,59] [32] 0 0 (by decide)) u8 8),Z244,Z244⟩,⟨(R u87 Z1181 87),(zp true [11,28,38] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z1965 u46 46) u166 166),(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),(R (R Z1965 u46 46) u166 166),(R (R Z1965 u46 46) u166 166)⟩,⟨Z2841,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z2841,Z2841⟩⟩,⟨⟨Z459,(R (zp true [21,26] [32] 0 0 (by decide)) u22 22),Z459,Z459⟩,⟨(R u90 Z1342 90),(zp true [14,35,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170),(zp false [24,54] [46] 0 1 (by decide)),(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170)⟩,(R u63 bk43.2.2.2.2.2.1 63)⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(zp true [35,55] [16] 1 0 (by decide)),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1471,(R (zp true [21,37,38] [] 0 0 (by decide)) u22 22),Z1471,Z1471⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1026,(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),Z1026,Z1026⟩,⟨Z1784,(zp false [3,53] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.1,(zp false [17,33,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z289,(zp true [11,31] [32] 0 1 (by decide)),Z289,Z289⟩,⟨(R u87 Z1197 87),(zp true [11,37,61] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1995,(zp false [17,30] [46] 0 1 (by decide)),Z1995,Z1995⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [21,55] [32] 0 1 (by decide)) u22 22),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1384 u155 155),(R (zp true [19,21,55] [] 0 0 (by decide)) u22 22),(R Z1384 u155 155),(R Z1384 u155 155)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [59,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1541 u22 22) u26 26),(zp true [26,31,38] [] 0 0 (by decide)),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u23 23),(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1606 87),(zp true [28,35,38] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨bk113.2.1.2.1.2.1,(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z179,(R (zp true [7,14] [16] 0 0 (by decide)) u8 8),Z179,Z179⟩,⟨(R u87 Z1071 87),(zp true [11,14,61] [] 0 0 (by decide)),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1873,(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),Z1873,Z1873⟩,⟨Z2774,(zp false [23,39,51] [] 0 0 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R u87 Z342 87),(zp true [14,35] [16] 1 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1238,(R (zp true [14,21,38] [] 0 0 (by decide)) u22 22),Z1238,Z1238⟩,⟨Z2052,(zp false [20,23] [46] 0 1 (by decide)),Z2052,Z2052⟩,bk49.2.2.2.1.1⟩,⟨⟨(R (R (R Z591 u16 16) u44 44) u140 140),(zp true [28,31] [16] 1 0 (by decide)),(R (R (R Z591 u16 16) u44 44) u140 140),(R (R (R Z591 u16 16) u44 44) u140 140)⟩,⟨Z1430,(zp true [19,31,61] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.2.1.1.1.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,bk109.2.2.2.1.1⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z991,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u22 22),Z991,Z991⟩,⟨Z1660,(zp true [31,37,59] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨Z2650,(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1140,(R (zp true [11,21,61] [] 0 0 (by decide)) u22 22),Z1140,Z1140⟩,⟨bk109.1.1.2.1.1,(zp false [9,20] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2793,(R (zp false [27,57,63] [] 0 0 (by decide)) u64 64),Z2793,Z2793⟩⟩,⟨⟨(R Z401 u80 80),(zp true [19,28] [32] 0 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1281 90),(zp true [14,28,59] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2091,(zp false [23,33] [46] 0 1 (by decide)),Z2091,Z2091⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [31,35] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),(R (zp true [21,28,55] [] 0 0 (by decide)) u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk49.1.1.2.1.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 48 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1007,(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨(R u42 Z1742 42),(zp false [3,9] [46] 0 1 (by decide)),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨Z2677,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(zp true [11,14] [16] 0 0 (by decide)),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1185 87),(zp true [11,31,35] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1979,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),Z1979,Z1979⟩,⟨Z2847,(zp false [39,53,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [21,28] [32] 0 0 (by decide)) u22 22),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1349 90),(zp true [14,37,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.2.1.1.2.1.2,(zp false [27,39] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z738,(zp true [35,61] [16] 1 0 (by decide)),Z738,Z738⟩,⟨(R Z1489 u157 157),(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),(R Z1489 u157 157),(R Z1489 u157 157)⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u127 127)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1030,(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),Z1030,Z1030⟩,⟨bk107.1.1.2.2.1.2,(zp false [5,6] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2737,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z2737,Z2737⟩⟩,⟨⟨Z296,(zp true [11,38] [32] 0 1 (by decide)),Z296,Z296⟩,⟨Z1201,(zp true [11,59,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2012,(zp false [17,54] [46] 0 1 (by decide)),Z2012,Z2012⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [21,61] [32] 0 0 (by decide)) u22 22),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1392,(zp true [19,26,31] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u107 Z2241 107),(zp false [30,39] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 1 [63,51,27] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1572,(zp true [26,35,37] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 Z967 87),(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1615 87),(zp true [28,37,59] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z184,(R (zp true [7,19] [16] 1 0 (by decide)) u8 8),Z184,Z184⟩,⟨(R u87 Z1082 87),(zp true [11,19,31] [] 0 0 (by decide)),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1881,(zp false [6,23] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨Z2778,(zp false [23,51,54] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z346 87),(zp true [14,37] [32] 0 1 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1242,(zp true [14,26,28] [] 0 0 (by decide)),Z1242,Z1242⟩,⟨(R u48 Z2060 48),(zp false [20,30] [46] 0 1 (by decide)),(R u48 Z2060 48),(R u48 Z2060 48)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z605,(zp true [28,35] [32] 0 0 (by decide)),Z605,Z605⟩,⟨(R Z1435 u26 26),(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 29 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z995,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u8 8) u22 22),Z995,Z995⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [31,55,61] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2661,(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,37] [32] 0 0 (by decide)) u8 8),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1146 u94 94),(zp true [11,26,37] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1939,(zp false [9,51] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨(R Z2810 u23 23),(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [19,38] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1287 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2099 u112 112),(zp false [23,53] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u106 106)⟩,⟨⟨bk109.1.1.1.2.1,(zp true [31,55] [16] 1 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1456,(R (zp true [21,31,37] [] 0 0 (by decide)) u22 22),Z1456,Z1456⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (R (R u63 (R (zl 62 0 [63,60,58,46,30] (by decide)) u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 51 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1018,(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),Z1018,Z1018⟩,⟨(R u42 Z1749 42),(zp false [3,20] [46] 0 1 (by decide)),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨Z2681,(zp false [17,18,27] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z276,(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),Z276,Z276⟩,⟨(R u87 Z1189 87),(zp true [11,31,59] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1985,(R (R (zp false [15,57] [46] 0 1 (by decide)) u16 16) u80 80),Z1985,Z1985⟩,⟨Z2856,(zp false [51,53,54] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (zp true [21,31] [32] 0 0 (by decide)) u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,55,61] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk107.1.2.2.2.1.2,(zp false [27,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zu 59 0 [58,57,27] (by decide))⟩,⟨⟨(R (R (R Z749 u16 16) u47 47) u143 143),(zp true [37,59] [32] 0 1 (by decide)),(R (R (R Z749 u16 16) u47 47) u143 143),(R (R (R Z749 u16 16) u47 47) u143 143)⟩,⟨(R Z1513 u94 94),(zp true [26,28,35] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨Z150,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),Z150,Z150⟩,⟨Z1035,(R (zp true [7,55,61] [] 0 0 (by decide)) u8 8),Z1035,Z1035⟩,⟨bk107.1.2.1.1.1,(zp false [5,20] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2751,(zp false [18,33,39] [] 0 0 (by decide)),Z2751,Z2751⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(zp true [11,61] [16] 1 0 (by decide)),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),(zp true [14,19,31] [] 0 0 (by decide)),(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2020 u47 47) u167 167),(zp false [18,23] [46] 0 1 (by decide)),(R (R Z2020 u47 47) u167 167),(R (R Z2020 u47 47) u167 167)⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1408,(zp true [19,26,55] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R (R Z2294 u106 106) u112 112),(zp false [30,57] [46] 0 1 (by decide)),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(zl 59 1 [58,57,63,43,27] (by decide))⟩,⟨⟨Z883,(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),Z883,Z883⟩,⟨Z1578,(zp true [26,35,61] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 20 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z971,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z971,Z971⟩,⟨Z1627,(zp true [28,55,61] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2636,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2636,Z2636⟩⟩,⟨⟨Z188,(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u22 22),Z188,Z188⟩,⟨Z1124,(R (zp true [11,21,26] [] 0 0 (by decide)) u22 22),Z1124,Z1124⟩,⟨Z1886,(zp false [6,33] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2783,(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),Z2783,Z2783⟩⟩,⟨⟨Z383,(zp true [14,59] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1246,(zp true [14,26,38] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨Z2076,(zp false [20,53] [46] 0 1 (by decide)),Z2076,Z2076⟩,(R u42 (zu 57 0 [56,61,41] (by decide)) 42)⟩,⟨⟨(R Z614 u80 80),(zp true [28,55] [32] 0 1 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1443 90),(R (zp true [21,26,38] [] 0 0 (by decide)) u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,18] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R (R (zl 61 0 [60,63,57,45,29] (by decide)) u46 46) u64 64) u190 190)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z999,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z999,Z999⟩,⟨Z1678,(zp true [35,38,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨Z2667,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2667,Z2667⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1177 87),(zp true [11,26,61] [] 0 0 (by decide)),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1955,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),Z1955,Z1955⟩,⟨(R u87 Z2829 87),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [19,61] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1335 90),(zp true [14,35,37] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [24,27] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,bk43.2.2.2.1.2.2⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,61] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1466,(R (zp true [21,31,61] [] 0 0 (by decide)) u22 22),Z1466,Z1466⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zu 63 1 [61,59,55] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 53 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1022,(R (zp true [7,31,59] [] 0 0 (by decide)) u8 8),Z1022,Z1022⟩,⟨(R Z1779 u106 106),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨bk49.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z284 78),(zp true [11,28] [16] 1 0 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1193 87),(zp true [11,35,59] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1991,(zp false [17,23] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R (R Z2866 u64 64) u184 184),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2866 u64 64) u184 184),(R (R Z2866 u64 64) u184 184)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,37] [16] 0 0 (by decide)) u22 22),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1361,(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),Z1361,Z1361⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (R (zl 59 0 [58,63,51,43,27] (by decide)) u44 44) u64 64) u188 188)⟩,⟨⟨(R Z773 u80 80),(zp true [38,61] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1517 u94 94),(zp true [26,28,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [26] [16,32] 0 1 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1040,(zp true [11,14,26] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1847,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1847,Z1847⟩,⟨(R Z2759 u22 22),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z331,(R (zp true [14,21] [32] 0 1 (by decide)) u22 22),Z331,Z331⟩,⟨(R u87 Z1230 87),(zp true [14,19,55] [] 0 0 (by decide)),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2043,(zp false [18,30] [46] 0 1 (by decide)),Z2043,Z2043⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨Z567,(zp true [26,38] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1412,(zp true [19,28,35] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173),(zp false [51,53] [46] 0 1 (by decide)),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173)⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u63 Z1585 63),(zp true [26,55,59] [] 0 0 (by decide)),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2575,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),Z2575,Z2575⟩,(zb 9 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
