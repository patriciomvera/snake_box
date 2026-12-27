import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s38628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227907) (lf 9003083062545895768114) (lf 57349)) (node (lf 8412526040113757855906) (lf 16912449571) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 918826688061112360) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 8560036922513145774088) (lf 6778560549) (lf 6778560549))) (node (node (lf 79791760605869319544422404) (lf 3277107) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1351139264859291684) (lf 1008898681950502928) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 131405532717199) (lf 116561923440716) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 8707691942095406694412) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898509) (lf 3228003) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685058227) (lf 138548666662936) (lf 12685058227) (lf 12685058227)) (node (lf 581655) (lf 8855355999663247949896) (lf 581655) (lf 581655)) (node (lf 132507192074449) (lf 828755800662409258) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946378251) (lf 286748) (lf 1946378251) (lf 1946378251)) (node (lf 69823216705567) (lf 113254932676636) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369933) (lf 950363986388828202) (lf 8389369933) (lf 8389369933)) (node (lf 1108019664322756792) (lf 882808892064038948) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1204363) (lf 3326223) (lf 936853188714823742) (lf 1204363)) (node (lf 22542605918217) (lf 131952334995520) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 7527172396562072010796) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 1044938476770623496) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 15906218125) (lf 16107044880) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412305) (lf 139653010145376) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823949) (lf 801728704132038670) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295670931) (lf 3408241) (lf 14295670931) (lf 14295670931)) (node (lf 35737953542185) (lf 837756396002066460) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 9298239993616737894484) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 1044936279357980728) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960965571011592206) (lf 10603749406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1614019) (lf 1144027563506122780) (lf 1614019) (lf 1614019)) (node (lf 2089183) (lf 1098994319904112696) (lf 2089183) (lf 2089183)) (node (lf 2072701) (lf 9003074047650059616292) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 1071986466303623276) (lf 13221568645)) (node (lf 15637749927) (lf 1144037461594194016) (lf 15637749927) (lf 15637749927)) (node (lf 100344827939109294114947140) (lf 8264979113515059462196) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960349040680) (lf 747685508469276684) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740152582155) (lf 3375437) (lf 24740152582155) (lf 24740152582155)) (node (lf 11476983951) (lf 1080973869248479248) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573321) (lf 8855364999165921312826) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826572574823) (lf 7674674275065304383502) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2080563207) (lf 3416479) (lf 2080563207) (lf 2080563207)) (node (lf 105016045559987) (lf 1144006672784883740) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564270233) (lf 116011094360078) (lf 14564270233) (lf 14564270233)) (node (lf 16980549861) (lf 1044949473497514064) (lf 16980549861) (lf 16980549861))) (node (node (lf 123156108132504) (lf 13087637548) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670172896167502018) (lf 113260301500446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942181) (lf 720652915320127496) (lf 942181) (lf 942181)) (node (lf 16980484317) (lf 8781695105466144456742) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 11208351879) (lf 11208351879)) (node (lf 10994520700901422022666) (lf 123151744991248) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886822541) (lf 139650460008506) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 6789149493632830849036) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918828891447050372) (lf 3539285) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133603213615283) (lf 1143997876691763224) (lf 133603213615283) (lf 133603213615283)) (node (lf 102762974726248130400632900) (lf 1008919572671742016) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16040911055) (lf 882795697656070180) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393367) (lf 1597456) (lf 12416393367) (lf 12416393367)) (node (lf 9224218816401005428890) (lf 13690830876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826971) (lf 134155385176180) (lf 1826971) (lf 1826971)) (node (lf 2023655) (lf 7674611236765148987428) (lf 2023655) (lf 2023655))) (node (node (lf 55528357437477) (lf 13691543628) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 8265042151815214858270) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 1044923083607834632) (lf 1925315) (lf 1925315)) (node (lf 17114783983) (lf 1071960076816597034) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 1044938479991849016) (lf 90119)) (node (lf 1368103) (lf 17046986878) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 98967589650476) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 846770197561163784) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 3359035) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992683) (lf 1144008871808172048) (lf 12684992683) (lf 12684992683)) (node (lf 8781650092566125297806) (lf 139651667968076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 936852085981970444) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10035389073414974177288) (lf 3178857) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103916265447589) (lf 918817891968090136) (lf 103916265447589) (lf 103916265447589)) (node (lf 1827033) (lf 9371954905720602493000) (lf 1827033) (lf 1827033)) (node (lf 16175177961) (lf 1044928582776586282) (lf 16175177961) (lf 16175177961))) (node (node (lf 10671579275) (lf 102265520603164) (lf 10671579275) (lf 10671579275)) (node (lf 140200551866527) (lf 138546787123228) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 1062965521945559082) (lf 15101305037) (lf 15101305037)) (node (lf 8389615675) (lf 1071960076413943844) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3457297) (lf 1098982775300456510) (lf 1597587)) (node (lf 57727112241161) (lf 927851487487967304) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 9298239971626505338924) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 7674701293364533772296) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 3260741) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884109) (lf 927843783054671888) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388905489) (lf 918836583665762362) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 936836692953399310) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295670917) (lf 3506545) (lf 14295670917) (lf 14295670917)) (node (lf 11511056563710483300376) (lf 927828389891653660) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385241) (lf 950352988990685192) (lf 5973385241) (lf 5973385241)) (node (lf 68727329415253) (lf 107764757299268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88521357615255) (lf 900827138461597726) (lf 88521357615255) (lf 88521357615255)) (node (lf 46734412161093) (lf 1135039055815114780) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 116012436914256) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756252) (lf 7674674288259443916838) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1351813) (lf 3408159) (lf 1351813) (lf 1351813)) (node (lf 12416524453) (lf 1144052856904466556) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323595) (lf 8855364995867386429492) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282160193960214593576) (lf 103364831576076) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 42334217707533) (lf 3359055) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176328683662) (lf 1135019264605519888) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 132506252353737) (lf 927851479636181056) (lf 132506252353737) (lf 132506252353737)) (node (lf 69826438291535) (lf 1062952875682791438) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (node (lf 103916399648923) (lf 1080958476085461020) (lf 103916399648923) (lf 103916399648923)) (node (lf 761883) (lf 116009618112550) (lf 761883) (lf 761883)) (node (lf 16443547829) (lf 1099005863165591656) (lf 16443547829) (lf 16443547829))) (node (node (lf 15033704600) (lf 12080021539) (lf 15033704600) (lf 15033704600)) (node (lf 8412670172895966150788) (lf 138549069316126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942187) (lf 7674476113383164837896) (lf 942187) (lf 942187)) (node (lf 139104664395965) (lf 9002812842170206535722) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7305658333200028598407) (lf 3326247) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 10603446288) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707800064226900869260) (lf 14227767360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 6789167508031340363788) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961376916589078724614) (lf 3490139) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8929061900174174208146) (lf 92369177608216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832804037) (lf 1008922871206674496) (lf 14832804037) (lf 14832804037)) (node (lf 62129856946281) (lf 1071946882005975076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416458905) (lf 10939990040) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 16107044892) (lf 139100906021037) (lf 139100906021037)) (node (lf 2056395) (lf 950360687451242532) (lf 2056395) (lf 2056395)) (node (lf 16577896681) (lf 7231925407792333471780) (lf 16577896681) (lf 16577896681))) (node (node (lf 88255274414894044227608610) (lf 14227767331) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99135754527527676485877828) (lf 94569274638376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 6125057697579801018376) (lf 1597603) (lf 1597603)) (node (lf 17114833137) (lf 846777896961245234) (lf 17114833137) (lf 17114833137))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 7674701319752812838968) (lf 1138821)) (node (lf 10847144904496058220550) (lf 918841538850160698) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547845) (lf 9002812823478508863496) (lf 16443547845) (lf 16443547845))) (node (node (lf 756688309476966532) (lf 3309887) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 95119232770189) (lf 1144013269854748688) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523156041) (lf 138552290541646) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792233005) (lf 1098981672567603212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1204243) (lf 3342697) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 1134990677303099416) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728711) (lf 8855446073854818779212) (lf 1728711) (lf 1728711)) (node (lf 16175177937) (lf 103366039699506) (lf 16175177937) (lf 16175177937))) (node (node (lf 837756402512576650) (lf 113260637044764) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028280) (lf 1144024264971190300) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353229) (lf 1004403883919212594) (lf 16980353229) (lf 16980353229)) (node (lf 16980599019) (lf 9002866882067200196644) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 1071964476071067716) (lf 2483101701)) (node (lf 57728185999369) (lf 1135019269370642508) (lf 57728185999369) (lf 57728185999369)) (node (lf 13893197963) (lf 112162266251316) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 8707800026287440527368) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 3408201) (lf 10403045515) (lf 10403045515)) (node (lf 1400975) (lf 112155286831120) (lf 1400975) (lf 1400975)) (node (lf 62128917192777) (lf 1080966172667019322) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167116) (lf 846766899428884494) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954862087250788484) (lf 3277173) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622745) (lf 1144001175226662940) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 1004417075240370184) (lf 15101272277) (lf 15101272277)) (node (lf 68727329169461) (lf 130854501482606) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 105014166282383) (lf 1134996726899245086) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 7527028273677414498334) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 129757338894444) (lf 15101305041) (lf 15101305041)) (node (lf 16980599029) (lf 936852087726800934) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160357) (lf 92361661317136) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871693) (lf 12482773050) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 1062937482385784844) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 3539279) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174653609) (lf 1135039055815114768) (lf 16174653609) (lf 16174653609)) (node (lf 1080987069898670280) (lf 1135017065582231616) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194343) (lf 8707800029585975410702) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759301641) (lf 3473791) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015911276715) (lf 837768490630152220) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 14161510560) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 6789149506826970382372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 417827) (lf 12482723875) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 918821190502973470) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 738678308946083848) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 8560118005998136262698) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 22541129293829) (lf 3244331) (lf 22541129293829) (lf 22541129293829)) (node (lf 12550758539) (lf 927828389891653648) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 17046683712) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 6789203536828359393292) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955787) (lf 3408225) (lf 113810124955787) (lf 113810124955787)) (node (lf 64325255864371) (lf 102264782405656) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 1080987063388209216) (lf 729171) (lf 729171)) (node (lf 13577312605488510992464) (lf 828753601639153702) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14564139161) (lf 107212584779800) (lf 14564139161) (lf 14564139161)) (node (lf 138551150198964) (lf 900822184887795740) (lf 138551150198964) (lf 138551150198964)) (node (lf 1810525) (lf 1098994318561935396) (lf 1810525) (lf 1810525)) (node (lf 2007273) (lf 8781451909986754379812) (lf 2007273) (lf 2007273))) (node (node (lf 99517413531813) (lf 15033172003) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 109962437656616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852597349) (lf 7010501413119470108680) (lf 7852597349) (lf 7852597349)) (node (lf 2072817) (lf 1044938479589195826) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 8560226100085774745656) (lf 1138823)) (node (lf 15503515783) (lf 112161125400640) (lf 15503515783) (lf 15503515783)) (node (lf 8560262138234951729288) (lf 123156845821996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 8707691939896383438856) (lf 7449944167) (lf 7449944167))) (node (node (lf 900812294652502150) (lf 3440961) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11611185293) (lf 13690830864) (lf 11611185293) (lf 11611185293)) (node (lf 53331750412361) (lf 138552693194836) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873069) (lf 9003074034455920082956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 3162479) (lf 12013723795) (lf 12013723795)) (node (lf 16443220149) (lf 9372080980121890029592) (lf 16443220149) (lf 16443220149)) (node (lf 2023647) (lf 8855446074954330406990) (lf 2023647) (lf 2023647)) (node (lf 1974481) (lf 1098976176351641650) (lf 1974481) (lf 1974481))) (node (node (lf 1279072873654468620) (lf 138551552344092) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 21475369016) (lf 1135019264605519900) (lf 21475369016) (lf 21475369016)) (node (lf 1040479) (lf 1099000916571226162) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 9002947946860493013028) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630814725) (lf 3522841) (lf 1098992670905106512) (lf 4630814725)) (node (lf 101716168335525) (lf 1080980466318344259) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 131953475846196) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129454227529) (lf 8781695088973470040072) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624500363) (lf 3539273) (lf 13624500363) (lf 13624500363)) (node (lf 1958055) (lf 138546787123216) (lf 1958055) (lf 1958055)) (node (lf 101553901283135817486237712) (lf 8265042167208377647162) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9298226494919463764140) (lf 846770197963816974) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (node (lf 34638576115755) (lf 900812289282998300) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 950367282910494732) (lf 15101272265) (lf 15101272265)) (node (lf 112434676543674628493180980) (lf 936856485370658884) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 8191210140627843072142) (lf 92369916002344) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 102265185058846) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 1062965523690389572) (lf 15101206689) (lf 15101206689)) (node (lf 139105067245757) (lf 8560226090190170095654) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10134560903) (lf 3260709) (lf 10134560903) (lf 10134560903)) (node (lf 15637749897) (lf 4295196688) (lf 15637749897) (lf 15637749897)) (node (lf 121510062301325) (lf 116560715481146) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108474212521) (lf 846766899294666764) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 94567463469188) (lf 3391829) (lf 94567463469188) (lf 94567463469188)) (node (lf 11289668610479358230546) (lf 918817891967795224) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1728707) (lf 1080976068271767616) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 801730904363253796) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832560988168) (lf 107212584452112) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010609527555859234970) (lf 1144013269854748700) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056413) (lf 122609506451536) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 8781397866791225835556) (lf 8523800679) (lf 8523800679))) (node (node (lf 1466531) (lf 1335360) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 1080950779504230430) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 828750301493657608) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 882808892466692138) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40134926082057) (lf 3457325) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 1144001175226662928) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 131954818023496) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 846777894411108364) (lf 16846282987) (lf 16846282987))) (node (node (lf 13892706439) (lf 3514795) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740197) (lf 113259898847256) (lf 101716973740197) (lf 101716973740197)) (node (lf 974931) (lf 1144052852273938496) (lf 974931) (lf 974931)) (node (lf 1657386792527921232) (lf 1044926383753330726) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 7969822190145161576584) (lf 1080971123154092056) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1564735) (lf 1135009369000722460) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 950373881725190182) (lf 6510321693) (lf 6510321693)) (node (lf 1908953) (lf 7674674287159932289060) (lf 1908953) (lf 1908953))) (node (node (lf 125906229502117) (lf 16107044899) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 131952670539816) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 8781388844198808289288) (lf 7315693637) (lf 7315693637)) (node (lf 139654890127584) (lf 7674701316454277955634) (lf 139654890127584) (lf 139654890127584)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 855787295641944120) (lf 90117)) (node (lf 8412490009117514285188) (lf 16912769148) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 1008898681950699560) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 8707610875103090622472) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325703) (lf 3178809) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351139264859291660) (lf 1080956277062172688) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 131405532684431) (lf 123158993305676) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 9002839847275296391180) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 3260771) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170917) (lf 139648178307096) (lf 12148170917) (lf 12148170917)) (node (lf 974871) (lf 9298077857433082495048) (lf 974871) (lf 974871)) (node (lf 16175194345) (lf 103365502828586) (lf 16175194345) (lf 16175194345))) (node (node (lf 3959660571) (lf 1335324) (lf 3959660571) (lf 3959660571)) (node (lf 1432213954964701214) (lf 116553870213148) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 6241755165) (lf 950367284923760682) (lf 6241755165) (lf 6241755165)) (node (lf 2056315) (lf 936852087592583204) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335435) (lf 3375377) (lf 1044939579771912254) (lf 1335435)) (node (lf 57727112241189) (lf 138549404860480) (lf 57727112241189) (lf 57727112241189)) (node (lf 7181295691) (lf 9298077842039919706156) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 1062952875280138248) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3178821) (lf 5033271307) (lf 5033271307)) (node (lf 103915460010125) (lf 16912449552) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434513) (lf 138554572243056) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091597) (lf 828750301896310798) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12147957893) (lf 3441009) (lf 12147957893) (lf 12147957893)) (node (lf 35737953542169) (lf 86865713807388) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 9372026969911710318676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 1062950677867495480) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 13087522846) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630403) (lf 1135023662652096540) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 1099000916973879352) (lf 1826975) (lf 1826975)) (node (lf 68727732084845) (lf 6789167522324991524902) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1155205) (lf 3490077) (lf 1099008064067895404) (lf 1155205)) (node (lf 101716168335497) (lf 1135039060579942512) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 927840484519837748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 765699906978791436) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 15944059559941) (lf 3391821) (lf 15944059559941) (lf 15944059559941)) (node (lf 16040419471) (lf 927853678659469328) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 9371900854828492554298) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856897103) (lf 882808890587643918) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268893331) (lf 3441021) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 11543085084) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777817) (lf 122608164126734) (lf 1777817) (lf 1777817)) (node (lf 16980549845) (lf 1062963872007028816) (lf 16980549845) (lf 16980549845))) (node (node (lf 123156108132504) (lf 918841537910636588) (lf 123156108132504) (lf 123156108132504)) (node (lf 7822338331541218279556) (lf 116558836432926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 827459) (lf 6789032397843495747592) (lf 827459) (lf 827459)) (node (lf 16980484285) (lf 6789203553321033809962) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 13355835527) (lf 3227943) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380184383522) (lf 131948911755280) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960629901) (lf 13422362688) (lf 130306960629901) (lf 130306960629901)) (node (lf 1925227) (lf 846767998806310924) (lf 1925227) (lf 1925227))) (node (node (lf 112161729912964) (lf 3359063) (lf 112161729912964) (lf 112161729912964)) (node (lf 837768498751226002) (lf 86871619387416) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12544200349672429731908) (lf 1080977167783411776) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 17114718415) (lf 936838893184614436) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954929289) (lf 10939269136) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227823600260169882) (lf 13825064988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728715) (lf 950352990869733412) (lf 1728715) (lf 1728715)) (node (lf 17114783987) (lf 9002776810074652622884) (lf 17114783987) (lf 17114783987))) (node (node (lf 55528088969221) (lf 13691805772) (lf 55528088969221) (lf 55528088969221)) (node (lf 44535120437257) (lf 8855337962174994251806) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 1062937482117349384) (lf 1925283) (lf 1925283)) (node (lf 17114718399) (lf 1098981674580869162) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 1062952878501363768) (lf 155655)) (node (lf 1324080283297005574) (lf 17046683715) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128107668971721) (lf 7527082324569524437036) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443613413) (lf 7674611221371986198536) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234445) (lf 12080021520) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125265038) (lf 116562057658446) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 1044938477039058956) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1225023080250851340) (lf 3211625) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12685090997) (lf 927825091357048856) (lf 12685090997) (lf 12685090997)) (node (lf 1777863) (lf 9372081006510169096264) (lf 1777863) (lf 1777863)) (node (lf 16175177961) (lf 1062942981286101034) (lf 16175177961) (lf 16175177961))) (node (node (lf 12550660251) (lf 10939269148) (lf 12550660251) (lf 12550660251)) (node (lf 17114325151) (lf 139646432968732) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 1071972721200316458) (lf 16980386013) (lf 16980386013)) (node (lf 8523833403) (lf 1098981674178215972) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7158066364012550996100) (lf 3490065) (lf 936856487249707076) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 1135017070347386952) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 102266661453876) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 8560145008904202862600) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403029131) (lf 3293509) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 1135009369000722448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 927843783054721082) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 1062937482520002574) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 98966248243332) (lf 3539313) (lf 98966248243332) (lf 98966248243332)) (node (lf 1405154423310975000) (lf 954849988058529820) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510288969) (lf 116011094310920) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 114361827065936) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 88521357615247) (lf 918841536971112478) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 1144052852273938460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 122609506680912) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1711436586065690716) (lf 8560118003799113007142) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1613957) (lf 3440927) (lf 1613957) (lf 1613957)) (node (lf 11342749833) (lf 83564762955792) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082829) (lf 8855392017465150701620) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145191) (lf 882793497290637324) (lf 16175145191) (lf 16175145191))) (node (node (lf 42334217805837) (lf 3408207) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417385) (lf 1008919572671741968) (lf 1417385) (lf 1417385)) (node (lf 8855446076609906966728) (lf 954873077803057216) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13503521126143666995278) (lf 1071960074937548814) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671546503) (lf 3359103) (lf 10671546503) (lf 10671546503)) (node (lf 138001394393267) (lf 1135001672419213340) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 116009886548010) (lf 1007691) (lf 1007691)) (node (lf 16443416757) (lf 1099008062188847212) (lf 16443416757) (lf 16443416757))) (node (node (lf 303139) (lf 12080930868) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 139648580960286) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 720654014831771656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104127525053) (lf 846777896424374314) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1122313) (lf 3424553) (lf 1122313) (lf 1122313)) (node (lf 12550774955) (lf 837756396002066448) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132620) (lf 15033172032) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960523) (lf 846770197829599244) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1089973376418857106) (lf 756688304577249304) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443482325) (lf 1080980466318344256) (lf 16443482325) (lf 16443482325)) (node (lf 62129856946257) (lf 1098968479770247204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563942553) (lf 10201096216) (lf 14563942553) (lf 14563942553)) (node (lf 139100905971885) (lf 16912449564) (lf 139100905971885) (lf 139100905971885)) (node (lf 1663131) (lf 1004403882979688484) (lf 1663131) (lf 1663131)) (node (lf 2023657) (lf 7674647265562168016932) (lf 2023657) (lf 2023657))) (node (node (lf 88255274378863047984037892) (lf 14228414548) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135164195684672269221896) (lf 98967321215016) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 6567779555349635563528) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2089201) (lf 7010591508201761865778) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 9002866893062316474424) (lf 1204357)) (node (lf 1324114368157466630) (lf 1080971125435793466) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262142083443769540) (lf 112161729380396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547813) (lf 846777894142672904) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 3350935) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915460059277) (lf 12482723856) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 139651802185806) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 8560226075896518934540) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237139) (lf 3178861) (lf 1237139) (lf 1237139)) (node (lf 16443187381) (lf 1143997876692058136) (lf 16443187381) (lf 16443187381)) (node (lf 2023635) (lf 9298239989218691383372) (lf 2023635) (lf 2023635)) (node (lf 16175145169) (lf 936846589766008882) (lf 16175145169) (lf 16175145169))) (node (node (lf 156132597514252) (lf 116559171977244) (lf 156132597514252) (lf 156132597514252)) (node (lf 175926223028280) (lf 954875276826345500) (lf 175926223028280) (lf 175926223028280)) (node (lf 1135030266232471756) (lf 116011094655026) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980598971) (lf 8560226089090658467876) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 1044949475376562256) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 1144026468625399884) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634004080183119200394) (lf 113261777895476) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1908841) (lf 8781587002582412951560) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3424585) (lf 11476787339) (lf 11476787339)) (node (lf 1958059) (lf 113254932676624) (lf 1958059) (lf 1958059)) (node (lf 53331750363153) (lf 1135009369000771642) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368016167084) (lf 7674584203072756809742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116560313335940) (lf 3252619) (lf 116560313335940) (lf 116560313335940)) (node (lf 12416524441) (lf 11274616860) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 950352989259120652) (lf 14564368585) (lf 14564368585)) (node (lf 64328208916533) (lf 134153036365940) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 8191075032088930599054) (lf 1135014319085289502) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 94568603549726) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101304993) (lf 130856045215854) (lf 15101304993) (lf 15101304993)) (node (lf 16980599021) (lf 1044938478783889446) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 2617319431) (lf 2617319431)) (node (lf 128104447385737) (lf 94560953008144) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323589) (lf 109963645616186) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 1098966279404814348) (lf 16175145189) (lf 16175145189))) (node (node (lf 81000834017453136196747268) (lf 3211601) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16107536552) (lf 1144052852273938448) (lf 16107536552) (lf 16107536552)) (node (lf 1080987069898653896) (lf 1144024264971190336) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114734831) (lf 8781587005880947834894) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261038683667218440) (lf 3506559) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 138001528610995) (lf 98960341893148) (lf 138001528610995) (lf 138001528610995)) (node (lf 1827037) (lf 14966816928) (lf 1827037) (lf 1827037)) (node (lf 9298262528114529304756) (lf 846768000416923684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351843) (lf 12483584058) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 927828389891932190) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 747685508200841224) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902398014) (lf 8707691958588081111082) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 22541666230281) (lf 3260715) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772115115) (lf 1008893184392282128) (lf 15772115115) (lf 15772115115)) (node (lf 61028331806735) (lf 112163608428616) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 846774595876175884) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 3440993) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 10201071640) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 1135030259721961536) (lf 729159) (lf 729159)) (node (lf 1657386792662171752) (lf 103365234393126) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 101715631349897) (lf 918841536568459288) (lf 101715631349897) (lf 101715631349897)) (node (lf 138551150198956) (lf 918836583665713180) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321749) (lf 1099000915631702052) (lf 6510321749) (lf 6510321749)) (node (lf 2007225) (lf 9002812838871671652388) (lf 2007225) (lf 2007225))) (node (node (lf 95119098552453) (lf 15033720928) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912455614661) (lf 112161460944936) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258181) (lf 7231862342004387381256) (lf 7047258181) (lf 7047258181)) (node (lf 2072801) (lf 1062952878098710578) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 8707800052675719594040) (lf 1204359)) (node (lf 1035920284480454790) (lf 112163272884288) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769480) (lf 131952938975276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 855787292420718600) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812294652502148) (lf 3473729) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 15906218149) (lf 13825064976) (lf 15906218149) (lf 15906218149)) (node (lf 62127843434569) (lf 139652204838996) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 738678309348737038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (node (lf 16443154597) (lf 756691601501437980) (lf 16443154597) (lf 16443154597)) (node (lf 1826967) (lf 9371954909019137376334) (lf 1826967) (lf 1826967)) (node (lf 1990771) (lf 103366442352696) (lf 1990771) (lf 1990771))) (node (node (lf 1279072873654468620) (lf 139651063988252) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1597507) (lf 1144026463994478620) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 116011094704184) (lf 778271) (lf 778271)) (node (lf 16846315707) (lf 8707908128071660404772) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 1062977068025610344) (lf 9463472261)) (node (lf 92919941079177) (lf 1080980471888609364) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227497) (lf 846754804666581004) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564815) (lf 139646432968720) (lf 1564815) (lf 1564815)) (node (lf 114912858317001) (lf 8855337977568157040698) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007367613317292) (lf 846774596010393614) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957909018) (lf 927833887449874460) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843417) (lf 950373879980359692) (lf 1843417) (lf 1843417)) (node (lf 16980549875) (lf 1044942876427747396) (lf 16980549875) (lf 16980549875))) (node (node (lf 8191210140077751713934) (lf 11543085091) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907571875973) (lf 10603724830) (lf 125907571875973) (lf 125907571875973)) (node (lf 8302034753247350751392) (lf 1044951125986181200) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139105067180221) (lf 8707800042780114944038) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208302727) (lf 3309861) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 109955994845200) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323533) (lf 123157785346106) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175145161) (lf 7231862344203410636812) (lf 16175145161) (lf 16175145161))) (node (node (lf 112159649513604) (lf 3424597) (lf 112159649513604) (lf 112159649513604)) (node (lf 11289920815357093109794) (lf 927825091356753944) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1990867) (lf 1135019264605519936) (lf 1990867) (lf 1990867)) (node (lf 16040943823) (lf 828752502127525924) (lf 16040943823) (lf 16040943823))) (node (node (lf 1261056277933662216) (lf 286736) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 9224227824150620029098) (lf 12482723868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810587) (lf 127557510103144) (lf 1810587) (lf 1810587)) (node (lf 1684415537856004198) (lf 6567806592340562624548) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 1351717) (lf 1597504) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1134993975837982750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 103364831543304) (lf 1892547) (lf 1892547)) (node (lf 17114816759) (lf 936852087995236394) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 79790579942186610048679940) (lf 3162419) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964965) (lf 11274616848) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929432590) (lf 138551887888456) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 7231952416195958210572) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892837519) (lf 3539297) (lf 13892837519) (lf 13892837519)) (node (lf 12416622771) (lf 116558433779736) (lf 12416622771) (lf 12416622771)) (node (lf 679959) (lf 7600977402648716738632) (lf 679959) (lf 679959)) (node (lf 132507192107241) (lf 1062940782262845478) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 1269787) (lf 1269787)) (node (lf 35738356244511) (lf 1144016568389681180) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 950357389318963242) (lf 6241820749) (lf 6241820749)) (node (lf 1908921) (lf 8560118002699601379364) (lf 1908921) (lf 1908921))) (node (node (lf 125905692565637) (lf 16107462768) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 138549740404776) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 6789149491433807593480) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 9002893911361545863218) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 882808893406216248) (lf 155653)) (node (lf 8412526037914533249156) (lf 16913031292) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668906181) (lf 1134999473396121640) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 8781397851398063046664) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 3211577) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351139264859242508) (lf 11543085072) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 8781650092566125297862) (lf 131955086458956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930667) (lf 855787292689154060) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361882121) (lf 3309923) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322573477) (lf 837753097870065688) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038938879508502) (lf 8265069196502723313736) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1974511) (lf 882798996190953514) (lf 1974511) (lf 1974511))) (node (node (lf 3959676955) (lf 548892) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 123151745286172) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 950373881993625642) (lf 8389369885) (lf 8389369885)) (node (lf 8523849851) (lf 1044938478649671716) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597579) (lf 3408145) (lf 1062953978281427006) (lf 1597579)) (node (lf 31338833174537) (lf 139648916504640) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 9298086849239174463532) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1071960074534895624) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3195205) (lf 2885804043) (lf 2885804043)) (node (lf 130304812884133) (lf 17046683664) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 139654083887216) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 103364831592462) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441541) (lf 3457393) (lf 14295441541) (lf 14295441541)) (node (lf 31339638497305) (lf 900806791724777500) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 9372081019704308629600) (lf 6510288981) (lf 6510288981)) (node (lf 9224480056519836713138) (lf 1098979474886524984) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399822) (lf 878304192522305566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1663171) (lf 1144030862041055260) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 116011228954686) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675347548) (lf 846770199574429734) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 9002947961154144174142) (lf 11074117765)) (node (lf 128105521160359) (lf 1144046257687216240) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 1080962874132135988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282128667113555558440) (lf 801728703997820940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 3457357) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040386703) (lf 1008918473160097808) (lf 16040386703) (lf 16040386703)) (node (lf 123709085556937) (lf 8855446063959214129210) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 936852086116188174) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 3473789) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 918828887084204060) (lf 138001528627387) (lf 138001528627387)) (node (lf 761931) (lf 116009483894820) (lf 761931) (lf 761931)) (node (lf 16980549813) (lf 1098992669026058320) (lf 16980549813) (lf 16980549813))) (node (node (lf 15033704606) (lf 954857689941966892) (lf 15033704606) (lf 15033704606)) (node (lf 8412634141899923931268) (lf 123155906297886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 846753704886501384) (lf 876647) (lf 876647)) (node (lf 16980353213) (lf 846774597889441834) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 11208417415) (lf 3260711) (lf 11208417415) (lf 11208417415)) (node (lf 10994736873683535806474) (lf 138546786828304) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132676) (lf 13690830912) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 7674593209172499939340) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 1089973376486105250) (lf 711652308303462424) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 12544308438262711230546) (lf 1135020364117164096) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9372026984762366017742) (lf 1044925284241702948) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094462601) (lf 107212584484888) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916399665325) (lf 14227767324) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056403) (lf 950357388916310052) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 6789203550022498926628) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894341157) (lf 13825761358) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259970569) (lf 8265069173412979130398) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1071944681372106760) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 8707800044979138199594) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178761) (lf 1071960077756121144) (lf 77978150488493595035746308)) (node (lf 1324114368224616482) (lf 17047249022) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 119311039013001) (lf 102266124582956) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676933) (lf 846774595607740424) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 3162431) (lf 110512261111941) (lf 110512261111941)) (node (lf 15906218155) (lf 837768490630152208) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 1062952875548573708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250851336) (lf 3228009) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 134702859493557) (lf 954846689523925016) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023641) (lf 8265069198701746569292) (lf 2023641) (lf 2023641)) (node (lf 16175177937) (lf 1098971778305130538) (lf 16175177937) (lf 16175177937))) (node (node (lf 12550627475) (lf 112161125400604) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044446) (lf 918844280247222300) (lf 139650796044446) (lf 139650796044446)) (node (lf 14832804045) (lf 1098994318964588586) (lf 14832804045) (lf 14832804045)) (node (lf 17114833147) (lf 7674701308757696561188) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1089541) (lf 3522833) (lf 1044942878306795588) (lf 1089541)) (node (lf 57728185999397) (lf 927853686511222860) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 12080119860) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 7674728314962298044424) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3342661) (lf 11476770955) (lf 11476770955)) (node (lf 1400999) (lf 1144016568389681168) (lf 1400999) (lf 1400999)) (node (lf 53331750395921) (lf 954865381221597242) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 1098966279539032078) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 116558434287748) (lf 3178869) (lf 116558434287748) (lf 116558434287748)) (node (lf 101716973658265) (lf 1008893184392282140) (lf 101716973658265) (lf 101716973658265)) (node (lf 6510288921) (lf 122608164077576) (lf 6510288921) (lf 6510288921)) (node (lf 64329148440629) (lf 127555966599272) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 105014166282395) (lf 954870333990141982) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115941660810297348) (lf 92369580261406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 127557510332520) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050675347548) (lf 8707691956389057855526) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 13221798021) (lf 13221798021)) (node (lf 15637749925) (lf 10200743952) (lf 15637749925) (lf 15637749925)) (node (lf 130305886871749) (lf 9298167918430513791028) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638257865) (lf 936836692819181580) (lf 15638257865) (lf 15638257865))) (node (node (lf 80999653353768227677749252) (lf 3440975) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1974445) (lf 1080977167783411728) (lf 1974445) (lf 1974445)) (node (lf 1080978823360118984) (lf 1008916274136809536) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175194347) (lf 1098981672701820942) (lf 16175194347) (lf 16175194347))) (node (node (lf 711652314142883974) (lf 3383707) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916399583387) (lf 1144008871808172060) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 122606956314666) (lf 614427) (lf 614427)) (node (lf 139104664461525) (lf 6272640672762163413028) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 319523) (lf 12080144436) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 837756396404949022) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 846754804398145544) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 7231952432688632627242) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13745036271623) (lf 3162411) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611234443) (lf 86865713807376) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 16107044928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 7674611223571009454092) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593097067773902854) (lf 3318163) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 94568200896536) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1135023662652096576) (lf 16443416773) (lf 16443416773)) (node (lf 62129856913489) (lf 765703206855852070) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12416393353) (lf 13087473688) (lf 12416393353) (lf 12416393353)) (node (lf 103916332548268) (lf 17046683676) (lf 103916332548268) (lf 103916332548268)) (node (lf 2056347) (lf 116011094540324) (lf 2056347) (lf 2056347)) (node (lf 2023609) (lf 8560090981101837107236) (lf 2023609) (lf 2023609))) (node (node (lf 88255274414891845003001860) (lf 14227767363) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754491495030974873608) (lf 102265856147496) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876069) (lf 6789140484234552836104) (lf 1876069) (lf 1876069)) (node (lf 2089185) (lf 855787295239290930) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7674728341350577111096) (lf 1335429)) (node (lf 11342766215) (lf 1135014320964337722) (lf 11342766215) (lf 11342766215)) (node (lf 7969930299079227113608) (lf 113261241024556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15369543845) (lf 7674674271766769500168) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812293645844612) (lf 3375425) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884139) (lf 524304) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843434573) (lf 123159530176596) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 8707800028486463782924) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1269907) (lf 3309933) (lf 1269907) (lf 1269907)) (node (lf 12685058213) (lf 9371846792941266337816) (lf 12685058213) (lf 12685058213)) (node (lf 1728663) (lf 9372081008709192351820) (lf 1728663) (lf 1728663)) (node (lf 1974505) (lf 1044932980823097394) (lf 1974505) (lf 1974505))) (node (node (lf 1279072873654468620) (lf 116561319460892) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 21475369022) (lf 1008918473160097820) (lf 21475369022) (lf 21475369022)) (node (lf 794719) (lf 1062965522482430002) (lf 794719) (lf 794719)) (node (lf 17114816755) (lf 8707800041680603316260) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3473689) (lf 1062963873886077008) (lf 2483134469)) (node (lf 10920940896786378424328) (lf 1008922877850550356) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1679437) (lf 116560312827956) (lf 1679437) (lf 1679437)) (node (lf 62129454243913) (lf 9002947931467330224136) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624270987) (lf 3457353) (lf 13624270987) (lf 13624270987)) (node (lf 1564839) (lf 123151745286160) (lf 1564839) (lf 1564839)) (node (lf 62127843385361) (lf 1144016568389730362) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855504637150434525356) (lf 846767998940528654) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313385092) (lf 3277175) (lf 116560313385092) (lf 116560313385092)) (node (lf 101716906541208) (lf 837761893560287260) (lf 101716906541208) (lf 101716906541208)) (node (lf 1777877) (lf 116011094343692) (lf 1777877) (lf 1777877)) (node (lf 13724936101522781798452) (lf 936853186835775550) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8191210140627843104918) (lf 1144021518340046878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 98966650126366) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 134154580099188) (lf 15101272273) (lf 15101272273)) (node (lf 16980598973) (lf 1062952877293404198) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 2617368583) (lf 2617368583)) (node (lf 12416524425) (lf 229392) (lf 12416524425) (lf 12416524425)) (node (lf 114912724033677) (lf 112162668904506) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 6567779557548658819084) (lf 15638241481) (lf 15638241481))) (node (node (lf 112711552835723) (lf 3244369) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 711652306021744664) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 927853678659469376) (lf 696403) (lf 696403)) (node (lf 16175194319) (lf 747687708834709540) (lf 16175194319) (lf 16175194319))) (node (node (lf 1261056275853262856) (lf 3539327) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 102816351084699) (lf 918833285130780700) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 122608298491966) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 7674593222366639472676) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 12482797626) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 954849988058808350) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 765699906710355976) (lf 1876131) (lf 1876131)) (node (lf 14093884496544365527102) (lf 9002839863767970807850) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 40133852274697) (lf 3309867) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633913990596238000266) (lf 1080950779503951888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 113263120072776) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 8707664920497642422284) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 3473761) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 109961363914776) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 1135039055815114816) (lf 974937) (lf 974937)) (node (lf 1657386792662171728) (lf 882796797167697958) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 119307817394313) (lf 954870333587488792) (lf 119307817394313) (lf 119307817394313)) (node (lf 1135011022429913260) (lf 927843783054671900) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510321741) (lf 950352991003951142) (lf 6510321741) (lf 6510321741)) (node (lf 16443580633) (lf 846777896021721124) (lf 16443580633) (lf 16443580633))) (node (node (lf 125905692598437) (lf 15033172035) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 116559507521576) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 7674584199774221926408) (lf 7047258149) (lf 7047258149)) (node (lf 16980517089) (lf 1071960077353467954) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 8707908139066776682552) (lf 1335431)) (node (lf 1384489) (lf 113260637044800) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 138550008840236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 882808890184990728) (lf 7986864231) (lf 7986864231))) (node (node (lf 1138699) (lf 3506497) (lf 1138699) (lf 1138699)) (node (lf 12684992653) (lf 14227767312) (lf 12684992653) (lf 12684992653)) (node (lf 44535523123217) (lf 131956428636256) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639725) (lf 747685508603494414) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12147957907) (lf 3342703) (lf 12147957907) (lf 12147957907)) (node (lf 9002857885867424759972) (lf 810734797835190300) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2023623) (lf 9372081009808703979598) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 855785095008075832) (lf 7852679219) (lf 7852679219))) (node (node (lf 156136825397260) (lf 10603487262) (lf 156136825397260) (lf 156136825397260)) (node (lf 565315) (lf 1008919572671741980) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 950373882933149752) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 8781695104366632828964) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122437) (lf 3391773) (lf 1071984267280367720) (lf 1122437)) (node (lf 12416524455) (lf 1144030866671910996) (lf 12416524455) (lf 12416524455)) (node (lf 59928820162573) (lf 139650057355316) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 8781289767206029213708) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1155085) (lf 3293515) (lf 1155085) (lf 1155085)) (node (lf 1958079) (lf 918844280247222288) (lf 1958079) (lf 1958079)) (node (lf 123709085573325) (lf 9371864826031473524794) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 9002812826777043746830) (lf 1957999) (lf 1957999))) (node (node (lf 1677910023) (lf 3375485) (lf 1677910023) (lf 1677910023)) (node (lf 11585104751532957843482) (lf 954855485616750620) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272217) (lf 1062965519932293132) (lf 15101272217) (lf 15101272217)) (node (lf 16443662549) (lf 1062957274937262148) (lf 16443662549) (lf 16443662549))) (node (node (lf 123705863954585) (lf 11544059948) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377247941) (lf 109961766567966) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1062965524495695952) (lf 843877) (lf 843877)) (node (lf 16980549869) (lf 8781587019075087368230) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355786375) (lf 3326245) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 112155286536208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130306960629957) (lf 131953878499386) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145129) (lf 7674584201973245181964) (lf 16175145129) (lf 16175145129))) (node (node (lf 918828891447050372) (lf 3473749) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11289920812058490978322) (lf 1008889885857382424) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728659) (lf 1144026463994478656) (lf 1728659) (lf 1728659)) (node (lf 140203773452495) (lf 103365100175396) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805780631) (lf 1335312) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029082) (lf 524316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827019) (lf 129756533358700) (lf 1827019) (lf 1827019)) (node (lf 2023667) (lf 6789167521225479897124) (lf 2023667) (lf 2023667))) (node (node (lf 29140078370853) (lf 13423108168) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1144001175226941470) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 882793497022201864) (lf 1892515) (lf 1892515)) (node (lf 17114816751) (lf 1044938479052324906) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 79791760533807327459983364) (lf 3195187) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 92363272028176) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644899552838074382) (lf 139651399532616) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250155) (lf 7674674273965792755724) (lf 16846250155) (lf 16846250155))) (node (node (lf 927828394254614662) (lf 3162467) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702591025331) (lf 123155503644696) (lf 134702591025331) (lf 134702591025331)) (node (lf 778263) (lf 7822338331533634011208) (lf 778263) (lf 778263)) (node (lf 132507192107217) (lf 1098969579281874982) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080612379) (lf 1144021517937393688) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956091) (lf 109955995140124) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 950360687853895722) (lf 8389369941) (lf 8389369941)) (node (lf 1777849) (lf 8707691955289546227748) (lf 1777849) (lf 1777849))) (node (node (lf 125906229436549) (lf 16107044931) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147913) (lf 139649252048936) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 846767998537875464) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 9002947954557074407474) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 936852088934760504) (lf 548869)) (node (lf 8412526040113556504708) (lf 17046683683) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502109321) (lf 9372080988917983051816) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241477) (lf 6789167505832317108232) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261111943) (lf 3277113) (lf 110512261111943) (lf 110512261111943)) (node (lf 11611234469) (lf 1135001672419213328) (lf 11611234469) (lf 11611234469)) (node (lf 8191291231262545068174) (lf 138552156323916) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478765) (lf 882808890453426188) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1224988445433233416) (lf 3342691) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 16443154611) (lf 8855274908481676066840) (lf 16443154611) (lf 16443154611)) (node (lf 1777875) (lf 8855446071655795523656) (lf 1777875) (lf 1777875)) (node (lf 16175194321) (lf 936842191719497770) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671579283) (lf 1597468) (lf 10671579283) (lf 10671579283)) (node (lf 17114325179) (lf 131948912050204) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 1044951123436044330) (lf 15101305045) (lf 15101305045)) (node (lf 8389615723) (lf 1062952877159186468) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335443) (lf 3440913) (lf 1071961177536184382) (lf 1335443)) (node (lf 57728185999399) (lf 918844288233209928) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 9371954890327439704108) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257831) (lf 1098981672299167752) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033517067) (lf 3227973) (lf 5033517067) (lf 5033517067)) (node (lf 130303739076749) (lf 102258876825616) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418185) (lf 139654889193596) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 882793497424855054) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295670937) (lf 3482023) (lf 14295670937) (lf 14295670937)) (node (lf 35737953443865) (lf 918821190502694940) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385289) (lf 116009215262728) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 104466222415934) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 89620801388574) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1613893) (lf 1144037459110920220) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 116011631607876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1711436586065756268) (lf 846777896155938854) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 9003074065242245660740) (lf 13221601413)) (node (lf 128104447402121) (lf 1144052854756982908) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 9371846808334429126708) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282160193960348811304) (lf 828750301762093068) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 42333143965709) (lf 3490125) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583311) (lf 1080976068271767568) (lf 16040583311) (lf 16040583311)) (node (lf 132505178579145) (lf 918844280247222336) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438324303) (lf 1044938477173276686) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893319) (lf 3506557) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 927836086473162780) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007709) (lf 122606553661476) (lf 1007709) (lf 1007709)) (node (lf 16443547861) (lf 1062977066146562152) (lf 16443547861) (lf 16443547861))) (node (node (lf 123156108132504) (lf 1080971124496269356) (lf 123156108132504) (lf 123156108132504)) (node (lf 8412670170696942895236) (lf 131951999451166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942183) (lf 7231754255613330292744) (lf 942183) (lf 942183)) (node (lf 139104664527037) (lf 8707664936990316838954) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13356032135) (lf 3309863) (lf 13356032135) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 139646432673808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8117504253868195217548) (lf 13825065024) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 6567806579146423091212) (lf 7315742795) (lf 7315742795))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 7600770210677578252312) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564368581) (lf 1144027563506122816) (lf 14564368581) (lf 14564368581)) (node (lf 1974385) (lf 1062939682751217700) (lf 1974385) (lf 1974385))) (node (node (lf 10805780617) (lf 10200834072) (lf 10805780617) (lf 10805780617)) (node (lf 139100906021045) (lf 15033171996) (lf 139100906021045) (lf 139100906021045)) (node (lf 1728667) (lf 1004400584444756004) (lf 1728667) (lf 1728667)) (node (lf 2023669) (lf 846774597486788644) (lf 2023669) (lf 2023669))) (node (node (lf 88253503491431971867082756) (lf 13826023502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874249) (lf 8855392005370522796062) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 1098966279136378888) (lf 1990819) (lf 1990819)) (node (lf 2089213) (lf 9003074050948594499626) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 1098981675520393272) (lf 1106053)) (node (lf 10847144904496058220550) (lf 102265520652346) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 11543248940) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 7674647250169005228040) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059301) (lf 98960341893136) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 131955220676686) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 1071960074803331084) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023080250834952) (lf 3309929) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12416622757) (lf 1008889885857677336) (lf 12416622757) (lf 12416622757)) (node (lf 1777815) (lf 8855365009061525962828) (lf 1777815) (lf 1777815)) (node (lf 1974509) (lf 828760198708920370) (lf 1974509) (lf 1974509))) (node (node (lf 12550627467) (lf 112163272884252) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 1135017065582231580) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 950360688390766642) (lf 16980353237) (lf 16980353237)) (node (lf 16980599027) (lf 8560145024297365651492) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 872488965) (lf 3375385) (lf 1062957276816310340) (lf 872488965)) (node (lf 57727112224777) (lf 1080976073842098252) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 109963242962996) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 8560226073697495678984) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3375433) (lf 13624254603) (lf 13624254603)) (node (lf 1564843) (lf 109955995140112) (lf 1564843) (lf 1564843)) (node (lf 62127843418129) (lf 1008908577555349562) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104127393965) (lf 6567779558648170446862) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313385106) (lf 3195253) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416622761) (lf 1134993975837704220) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 950373879711924232) (lf 5973286937) (lf 5973286937)) (node (lf 68727329300565) (lf 129754989854828) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88521357582479) (lf 1080971123556745246) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681115943859833552900) (lf 756691603112132638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 129756533588076) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1711436585663037532) (lf 882808892198256678) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 1105927) (lf 3490079) (lf 1105927) (lf 1105927)) (node (lf 101716168319113) (lf 86863432089616) (lf 101716168319113) (lf 101716168319113)) (node (lf 112713566560397) (lf 9372080995515052818484) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 1044923083876270092) (lf 15638257833) (lf 15638257833))) (node (node (lf 81000833945388945089052676) (lf 3457359) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1974441) (lf 1080987063388209168) (lf 1974441) (lf 1974441)) (node (lf 1080987069898670284) (lf 1080973869248479296) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192058063) (lf 8560226076996030562318) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 3408255) (lf 1253401) (lf 1253401)) (node (lf 138001394393259) (lf 12080021532) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 122607895838776) (lf 1007643) (lf 1007643)) (node (lf 139104664461493) (lf 6567788577942053109796) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 352291) (lf 98966985769012) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 9371783745845017919518) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 7674674290458467172394) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 13745036271621) (lf 13745036271621)) (node (lf 129205167038635) (lf 900806791724777488) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 16912449600) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7181262891) (lf 9002776796880513089548) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671480971) (lf 3375457) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 98966247473176) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 1144030862041055296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695761) (lf 801732003874881574) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563877001) (lf 89620398735384) (lf 14563877001) (lf 14563877001)) (node (lf 1135011022429913260) (lf 102258876825628) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956932425629850) (lf 950373881590972452) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577798329) (lf 8707664933691781955620) (lf 16577798329) (lf 16577798329))) (node (node (lf 88255274414894044026257412) (lf 14228676692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135754527527676485877768) (lf 11274813480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 846766899026231304) (lf 7315726437) (lf 7315726437)) (node (lf 17114734817) (lf 882808893003563058) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 8707746009480191049784) (lf 1597573)) (node (lf 15503532199) (lf 109962102112320) (lf 15503532199) (lf 15503532199)) (node (lf 8560226109437932765320) (lf 116559775957036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9003074085041038983332) (lf 8560117987306438590472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793297612932) (lf 3408193) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12684992677) (lf 13422362640) (lf 12684992677) (lf 12684992677)) (node (lf 44535523155985) (lf 131955623329876) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057873101) (lf 8781587004781436207116) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1466515) (lf 3342701) (lf 1466515) (lf 1466515)) (node (lf 134702859460773) (lf 9371954879332323426328) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827015) (lf 8855392031758801862734) (lf 1827015) (lf 1827015)) (node (lf 16175145169) (lf 1062947379332612146) (lf 16175145169) (lf 16175145169))) (node (node (lf 156136825397274) (lf 123158389325852) (lf 156136825397274) (lf 156136825397274)) (node (lf 175926223028280) (lf 1080976068271767580) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 1098994319501459506) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 8781587017975575740452) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 1071971073140834384) (lf 4630618117)) (node (lf 11342766245) (lf 1080980466318344227) (lf 11342766245) (lf 11342766245)) (node (lf 59928551710733) (lf 123157382692916) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129454243881) (lf 8707908112678497615880) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476885643) (lf 3490121) (lf 11476885643) (lf 11476885643)) (node (lf 1368207) (lf 131948912050192) (lf 1368207) (lf 1368207)) (node (lf 62128917192721) (lf 7600959380553625829434) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007368015970476) (lf 7674593210272011567118) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 3449251) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 92363272028188) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 122608164110348) (lf 14564368537) (lf 14564368537)) (node (lf 13724904574675183108148) (lf 1062953976402378814) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8191210140627843104910) (lf 13087604776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 6862999530218191224862) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272225) (lf 950373883738456132) (lf 15101272225) (lf 15101272225)) (node (lf 139105067245805) (lf 1071960076548161574) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9597689991) (lf 3227941) (lf 9597689991) (lf 9597689991)) (node (lf 15637881001) (lf 102258473926672) (lf 15637881001) (lf 15637881001)) (node (lf 130306960662733) (lf 113262180548666) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241449) (lf 6789140486433576091660) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552835717) (lf 3375445) (lf 112711552835717) (lf 112711552835717)) (node (lf 63225878437907) (lf 10200776728) (lf 63225878437907) (lf 63225878437907)) (node (lf 1745107) (lf 1008918473160097856) (lf 1745107) (lf 1745107)) (node (lf 140203773485263) (lf 765702107344224292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1261056277933662230) (lf 1597475) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 138001260109995) (lf 1135006070465789980) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 116012436684880) (lf 1810635) (lf 1810635)) (node (lf 8523800691) (lf 8560036937906308562980) (lf 8523800691) (lf 8523800691))) (node (node (lf 1400995) (lf 13087752250) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 1008893184392560670) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 801728703729385480) (lf 1925351) (lf 1925351)) (node (lf 14093884494345342271550) (lf 855787294702420010) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 40134926016521) (lf 3326251) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 1134993975837704208) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 123158724870216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 9002812825677532119052) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124955783) (lf 3490145) (lf 113810124955783) (lf 113810124955783)) (node (lf 103916265447603) (lf 112160387203096) (lf 103916265447603) (lf 103916265447603)) (node (lf 729111) (lf 1144046255204073536) (lf 729111) (lf 729111)) (node (lf 1657386792662138960) (lf 936839992696242214) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 119309428007049) (lf 1008913529116033048) (lf 119309428007049) (lf 119309428007049)) (node (lf 138551150149804) (lf 954865381221548060) (lf 138551150149804) (lf 138551150149804)) (node (lf 8389402717) (lf 116011094556710) (lf 8389402717) (lf 8389402717)) (node (lf 16443580601) (lf 7010591500505180471332) (lf 16443580601) (lf 16443580601))) (node (node (lf 99517413499013) (lf 15033983072) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 123156577386536) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (node (lf 1974497) (lf 1098981675117740082) (lf 1974497) (lf 1974497))))) (node (node (node (node (lf 1597575) (lf 3293455) (lf 882809993186279486) (lf 1597575)) (node (lf 31338833174565) (lf 116559171977280) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 139649520484396) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 936852085713534984) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3522881) (lf 1006739467) (lf 1006739467)) (node (lf 15906349229) (lf 15033171984) (lf 15906349229) (lf 15906349229)) (node (lf 62128917192783) (lf 138553498501216) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307900154029) (lf 765699907113009166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295441555) (lf 3375473) (lf 14295441555) (lf 14295441555)) (node (lf 1515577) (lf 10603446300) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 9371954912317672259668) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 936849888300892216) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 10940039198) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 1135020364117164060) (lf 614467) (lf 614467)) (node (lf 1827023) (lf 1062965522885083192) (lf 1827023) (lf 1827023)) (node (lf 9372081034555501134010) (lf 8781713118765142343716) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 1099005865044639848) (lf 11074084997)) (node (lf 11342766217) (lf 1135030264486920288) (lf 11342766217) (lf 11342766217)) (node (lf 59928551661581) (lf 7600896326860307644468) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960349040712) (lf 738678309214519308) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 15944059559947) (lf 3342667) (lf 15944059559947) (lf 15944059559947)) (node (lf 1958031) (lf 1008916274136809488) (lf 1958031) (lf 1958031)) (node (lf 132505178595533) (lf 8265069188806141919290) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574827) (lf 846777894545326094) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 2080563219) (lf 3391869) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124557991190806554) (lf 1008898681950502940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1777865) (lf 950352989393338382) (lf 1777865) (lf 1777865)) (node (lf 16443662517) (lf 1098986071956291652) (lf 16443662517) (lf 16443662517))) (node (node (lf 10805821592) (lf 11543273516) (lf 10805821592) (lf 10805821592)) (node (lf 117111747289221) (lf 112160789856286) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 1099008065611399276) (lf 876645) (lf 876645)) (node (lf 16980549821) (lf 8707908129171172032550) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 113254932381712) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 138550948364346) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638012073) (lf 9002749775282748817420) (lf 15638012073) (lf 15638012073))) (node (node (lf 112161729912970) (lf 3490133) (lf 112161729912970) (lf 112161729912970)) (node (lf 102816485367955) (lf 1134990677302804504) (lf 102816485367955) (lf 102816485367955)) (node (lf 1744981) (lf 954876376337989696) (lf 1744981) (lf 1744981)) (node (lf 17114718439) (lf 855774099891798052) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893321) (lf 548880) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150619963546) (lf 13422362652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056415) (lf 129757338665068) (lf 2056415) (lf 2056415)) (node (lf 2089207) (lf 846770199440212004) (lf 2089207) (lf 2089207))) (node (node (lf 24741763391493) (lf 13423370312) (lf 24741763391493) (lf 24741763391493)) (node (lf 40136939708425) (lf 7600959365160463040542) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 936836692550746120) (lf 1990891) (lf 1990891)) (node (lf 17114816703) (lf 1062952877561839658) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 79791760605864921497911300) (lf 3227955) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 927833887449874448) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405666967695) (lf 113263388508236) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 8560117989505461846028) (lf 15772246187) (lf 15772246187))) (node (node (lf 9346855575561) (lf 3195235) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996995749) (lf 131951596797976) (lf 103915996995749) (lf 103915996995749)) (node (lf 974919) (lf 8265060189303468556360) (lf 974919) (lf 974919)) (node (lf 16175194349) (lf 801734202898137130) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946378259) (lf 107213926793244) (lf 1946378259) (lf 1946378259)) (node (lf 69823350956063) (lf 112155286831132) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820701) (lf 116011094589482) (lf 6241820701) (lf 6241820701)) (node (lf 15638143161) (lf 855787294299766820) (lf 15638143161) (lf 15638143161))) (node (node (lf 6641602578041397330052) (lf 16107724912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119311039013061) (lf 900812289283194920) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564517) (lf 7674593206973476683784) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 9003074055346641010738) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p38628 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbec72d87231c3e0bec1a483770266163c89bc56f209a44ea436c11705fa07646978d31226e21b417682e71c3e1c8c021813302560ddc0b8858f0ade4134277913b889e0382436c46f1bea045c17e8e350bfe200c0e581ef216a214c49c886d226a38c42378df510060cdc0e58262a26f44dc40151399816214a89bc3491c3d0bf60ec82fd0e3e0b9a89ace1f05ee0a7c3e18376915723b4455513388de37d413c90b4a26343cc429445188a2118c2b7512f87a2106a896c7c706ed200e0ec88030ffb045c17140678cd202843fe8066a257045c893c04302554486227856ea23b186c322511b84ee0db470f511587a600aa885c37b1769245e0ec8e5a8793182c2378df5005a00e401a8e2d1b920e8427683c890070bdc70f46999c66187c336910a80cf02842378df50396019c1328669223a38c2033c871100621fc0338dff10a611bc6fa8035223a38c42fd8df3043e088c70a877b1c5d1706299852280cf228c429846f1bea00d47148d2f1a62075488a8e2f0c4e1704707869905da446c6f9821d224238b448b8e31224e38d417a8e150436396c03280670e421dfc29151279c5a087438f870b224d44a63bb8e14a24f180c1ce86610eea0f7420a83ad0746137c82d8752922f0e742378df510a600d46f9821d1226228c3348917087e43bc37383ab1c6a0f743028660a24b045c891c04b09da04ca890c60705da189c0ea8d2f1a62086c72d82cd00ca1c8488fc4050cc1447614f8e1ea2370bb42378df50bda17ec2ff86011c6238d4716871f0742416c27687528d33189c0ea846f1bea072c6978d3103de079c2f685fb0bfe180410e8e311c6a38b438f83a10bd61a643308769080a019410d45c190a611bc6fa803503960ce488d81ef0b820b6a88dd1151c5e11bc6fa82ef05e6385488cc7771c694456489885308de37d401a81cb0bea37cc0f7821d045a385470f829f1c62445437482b91c65445633482ed03aa34bc6988693122e10d471691151c1e0cd42a18e5b02c21db42ec8523222f019c10d511588de37d41798e352227012c84b51118e3e396a486c9331219443e33886b2a21b063c0c6802aa217073c42f886d041e0024132510990e243a485651078cda38ca3fdc7fb00191ffe0e682da8f971ffc00647bb8f961eec826492f925e24ec485510587420f2623083c8a207074c0248315040d440622e844d0add21ee49c887a90730564405c80b107143fe2b4846aa1fb172c489893911f943ee3b58522a1f30e841e450f780ce148a87ac6210cc124c648d89308547074c02282a303fd245e33481cf014210fc34989130ffb1ff443682649013202448b50f39272217a878c1d3009a185410250ef8bee0e7401b843f075e1cc434a50ed8ee238ba875c9130d25436e86d885ea1d3200c43150e784c619a443b90e58b96202448350e382d2377a870c3a300c6120c31583daa16b42d470542638cd2098a86fc6b121bb19cc33a856ea1b71ff44848640a1b3218486bc93b10dd435605082690cc619b43348e331c621bfc869c7c70d65434633b870f0d65433e43d8939110543366058816a1970e840268615078943261d0804d0c2a0f1a862c1cd0419302e49c886c88df43140e9804908de38c43078c0b040d431e43090b3927621f2237cc0b08dd10760e88227083911be2378dc9009243140e982070c2a1a0c06c80e3004202bc099858d08c911be3418049218a074c05e846f1c16302c10390b30c2a38b4234843f1861107620e800b05b942f6287878088df09f42378c0b862a387a237c0bd0d06012486290bd1c2a074c10385d10c2a184c7168e35087e11a460582f11cb6383a234c46f0aae11a2862c2971c3d430e34a80d3122a206e476881aa1832064453c933114d42fe38f82e8a17b012412481d303fe0c2470f50bb83a6013430a8202a17324cc42b50b78cfe02e413a50b5868e387a859c04903fe081c12485d10c26385471a82f11c3e383c1a3811705d142c640189010b9542be2c385310b751ade35b85cf0d7542b60e78055041d42ae4a68846a153014c20e48b5924e22d2853c59d09ae14c429150a58b3a12f42148486a147167c83a4f4d839a072c0e78f4ca14302b414580d8880b10141fa8522a13f19ec372509d8f3a1e6c2f5509ba0c206ec84cc1890055107630d8210882f10742858416a12f0e842768611079119ee33d86790add4256217856f0cf21232849c54102f14246478864992822362323c6490b7a191a847c189017542362bf84e3032a422e46d9089926e20fa843c579032a16a4842c83d2107250447850818842110a83fc431091941f62d085230fb615ba27ec50309fa1f4a83dc59f079e10a425d8486a0f31e4c135836906bd41de2ce84c120eb0f3c2455073879e41c62ce84c1090d41be3c987cca0db0e14582506b85860d7a834c54302f1419e3e9884f909e23e44a9506583060cea469c34d016e09d21adc8a51276234a1acc35b0ada0d62831c6190cda1b2a830c149030e06ea82fc69b0d5217aa82ec4af018e042a82dc69d0d5617aa82cc18b0369415e28e850d011e106282ac6ed0dd640ea829c5950a4a15cc2d550518b2a12dc29685aea09f15d42ca84ad0a5a169a826c0ab015e15ba825c5e30b9e01241034e5b822e0b9a6f9c1cb03d5371e6f980350062371a6f9ce5b005e37ca824c04301b5) (ReplayFast.packedGroup 6 0x17264a6883a8b87051482c43c98b3a42ba1b7c3cd07d50c4e0c481b483d700e40f542fd886241ca17bc07f10be24e440642d98c5e18b4291429583aa18bc88b42638bbe178c08d82e8841b010c07041ef91f220da071c6030d69001e0038e2900ce383c2378df50396083471a82f30bfe1c7407183370672382c70f82b1055a0acc6e78dff1c66015430f821310be218449c893b10a621f416e800503de07b410f8e150616446a071c0671c1e083471a871d08de37d417981cb04c6382c0718dff056e0b646e780a504d221c4499887f05b5038e1318e0b00ce383c1068e350e3a11bc6fa82f303960b6c440891b10ca21cc14a8dcf057e38cc336861f01c50a56052805505fa09a2131c0671c1e083471a871d08de37d417981cb05620ab41598dcf1bfe38cc02a861f05b6431c109420d88de37d4131820d0bea43b2131c0071c52019c707846f1bea072c33185c505b237fc14a8e3305660afc1318e0b1b9e38c419c8055014a182c37f821310c224ec437826104ee434c70f42958cda19947058e3105ee0cdc70f831905290bde2378df503960b646ff85c500ce383c3368e0b0562373c02a821310c224ec43e86651c620a342e482db05da44b470f42d9855a0ae48838e0a841b08340038e2900ce383c2378df503960b6471982b305720afc7058dff1b9e0ce430d8055014a38bc13488711266218c105821f22510b662e380071c52019c707846f1bea072c30f86191bfe38bc15682b71c16373c19c80a504d221c4499887f06260b6a106c20d1c62098c16c8e3284c7001c71480671c1e11bc6fa81cb05660ae415f8e0b1bfe373c131805510e243a410942d9841a38c40038e2900ce383c2378df505ee24ec42a886f10fa098c70582d9066e387c3df828906e50b6616c82771c3e1efc18c837685b3019c707846f1bea0b641768e1f0f7e0a241bb42d983960b6400281ee84c7072c19c827b04c50bde876890b041a38c4374846f1bea1dcc320822d1c2908360038e2900ce383c2378df503960f2430582f71c5e387c14f87c721a2382c19c820d1bfe0adc6e780a504d221c4499885706de08b43b98e1486df11bc6fa81cb03da0bb41bb420d800e38a40338e0f0c160bdc7178e1f053e1f1c8688e0b067211bc6fa81cb04460834430893b10de43541348dc9013a078217bce1f0e16182c1e480071c52019c707846f1bea072c14f87c70d6619dc705833905ee372413c90d510e224cc42b81ef06270bbc89442f7853e1c2c30587c70d6619cc35b8d2f1a62118c0f1d04d03c3010c06c40e384260024134400788de37d40e580e3055e382c003827704f609e40f08e311c3e372415a82bb057a37fc6e78e33043e088c052866d0c3e3854717870b05ee09a4438893312021ddc0338e0f08de37d40e58e3503c61c742e542f788de37d41578e0b000e09ec71880e3056a37fc1118e2f0e160af4719861f0cda0aec6e7805504f2372470f81e104ee019c70781cb066e0c4c71a871d03c6172c483889310d2084a0f1c6031a5e34c41ce8e2d08c2011c35d87bb01c1001e003893310e20bda003c0e300ce383c2378df510ae24040f182b5057a37fc719821f044619b430f8e151c5e44640e582f30e3a001c0f741e39002078a189c7c701c611bc6fa82b5053e37fc1b7821f061a38520f1c46f1bea17fc71a85fb1c62180471680e303c6170c0e5804b09da425c2308dc901420ad415d8dff1b9e087c02a8e15001a0c4c088813281c7038c2378df503960abc70586991c6217ec334827b222224cc4388265000600240f59131041544460e5885710c607ac000820a8d33387c1578e0b08de37d40e58699066e0aec15e8dcf1c660294336861f221209a234cc0671c1e11bc6fa91330d320bb41798e350f8e0dc234cc2af1c1611bc6fa9111041e214c6e78939058e1a62899c2af1c16019c707846f1bea072c13b82bb057a373c719866d0c3e42b442f8861127224ec42988ff226644ec71a85ff0e3a07b4003c0070b9544ee3e38372a267019c707846f1bea0bb4179836f0f8e38d214ac2950f8e0dba888c46f1bea072c0f381e9005a00e401a85fb0bfe38b46e48e311c6a118484b48038c3e200a228c0b70add0bde15e910708de37d40e582bb2275038e15a8dfe80cf44f417b91331b92019c2378df51a5e34c470f834706960d24705827b1c62114406fc0df0022038a17bc06705ee0c0470f42f785ee38540ec846f1bea302417a91111c69450e3df8376a27b44f470f51418a8644fe3af8780a27b019c180836ca27742d46e7513590be24e4441832a80cf019c70f50e383b2438a436c66d2169019e89a8dff10da382c15a8066a26b21b4705827705ee38542378df5043e44d415d8dcf041e0bb417a8e350e3e245a107c055039644ec10785bd0b8a07a489c90b4a277072c42f8861127224ec429886f03d216fc85a51359c3e019e13b846f1bea072c14f829d1c62019c6e4405f80be148a871c117060e42fa85ac0a504c9396e29f865f0f0121b61448e1e9007072c10f820c85fb171410942f7900611bc6fa91351c620bdc13d90b485ef44d4718846f1bea045c17e8e350bfe200c19b81cb10da372401a8e1f05ee0d1c70586690142099c438893310ae07ac10e90e3066921b6436829d1c3d21b608b880303b211bc6fa8d2f1a6221b401680391c5a)) (q (ReplayFast.packedGroup 6 0x8422d3c5950b4d068e2cd81a2a43314b42d4c5950b51485e01082e8a42b0464173515b8a6616348ad51fd828a06d23ebc5990fad46ae2c791aaa0eb130c83a43138b460c4a3fec1d90ff921b60e7886ca17f076485f507f8b3e41fa103c1d3040d08160e9820487830e841e043c787420f1a392c4db0e49234e0eb88d28403074c100420383a6080a0ffc1d303fd086e0ea821a8b7716742dd4433874a10ca1e1c3a107850f161d083c4890f167c24343db87460f6a13ac1d704e912262cf8488890b167c242448b8b3e122a246c59f09191f962d087e49beb11bc6fa4e0f80ce383a174c1d905d10bae0ec82ea85cf076417342e383b20b8a172c1d905c906e62d181b88367168c0d950598b4641620dac5a3036906de2d181b6a2bf14e48fe47638ec6457a85bc1d7216d41862d19060a427010404852118a7e196c3c041bb8b4606ea907c3d10a4548360d0854d08ed482e214846a907320e447d5209807602428d5c4d70e9a46aa903c59f079e148a902c7cf0f0a1fe43d4865b0e4e1e02901c2291ea548061fe8522a3ff02f41d3868308d138c63988e30a3fb16742c484c50b7547c62c2914ea39f1cc48f848b38dee473c45951fb928e231e47c88c69c6313542c28e30a3f3237c4a351f782fa065a8fac6090cc147ce3c285850f5121ce2ca88729c6338c43d450d18b2a4342369c6d322b947c62c2887ca3df05148c345ab8b2a16aa8f6c4290b1212f4232493f928224fc3d451eb86160cd28f1c59b0276068a450c57f229d22060e98880913f16543c5837d23c60e5427a889f0fa622844aa51e98f221e3c2f551e78ab615b43e651e5926e22ca8b8d17102a521164508844a0eb1b5483a494b929a16644a587d2a3c715e42ca85ab23c323c441ec941107a453a43fc93310fd477e2bc878b03060e0488bd11723bb13dc27a9066a3b7031c72650758b4603ec83a44e389aa138a277c4ef22b60edc35a51d9a36a0e628ebc837112d475648f86f6a3a715fc0cb51d1879a0fba8ccc5832331473e49b8922a39b074c18e51c1a3820c72402c00d11da20128bbc57902fa166c8bb51cb8276055a0c7c18f239310b42b751c7950a031c60944e589aa13928e2c8f12387250441e8198a383012410151bf906e20928d6c5832359237e47c88de905b22844164e05a2de209a6fcce391bf2088c70251bd905e23264a688c8a377306c25184af182a10a460951b9807603620add1b90ded054e0ad84f702a5170e2ce81bd0b8546e6869891ea36f153c2a38196a36b055c8d9d16f113146c625085790b2a10848d788231052253449388c911ea11dc27985a8a2b7135c8ad51af818e125c0854925924e24928d6c0c7033946ae1db84eea35305ec0cb51a78a52055a47bc8f711f222741cc48018b3620028d2c0ff03311f1e1bd813b07261f1c71a51a3a106225a8d0c585032e467e8a68156a1130e04833c59920cd20ce41990890329431e2cc90c6a33b04a4090802aa337163c3e65199818e06528cbc4290add46562b5846ca1ab16542bb878521a9464e42188f9128d419e83381a291c710a426947bb8f760e52445c9411115138626a83a909c114164a688e30a0946463b187650bd5463e450889ea31b2544467c927119d462e2a6819882b301d40ac5189818e394286ac7d321aa16aa8c3c5a3071241622d3c52b0962169a8c2c4db0add460e3138660a30301d4003517fa09a00aa8bec8870b96246c481517b80ea0552440c609040117260be87850702065c2e48880a2f3061c015513d8a5612cc2d450d18af24342423c895113a253447c884711ee44f40d15177a1a204ec47d81a310a3228442851759e363ccc17a8edca2e715e429690d102ae45c6479916f926e20ca8b6c7610eba17aa8b5c941127e1eaa8b4c895113a253447c884711ee068c2a485aa900320040d147bb8f76252a8b3c5a3070a41628a8c5990af245428b2c5a30b870e142e15119a232211a8b1c7970f2a17aa8b0c04302560084070515f89b61e54392515d8b421e641c487e4a2b70ec427751598c061aca8abc41f08d9455626b84eea2a723e447b51518a5a441c2d5514f8306065a8a6c83710611a660be813b0d32068a8a5c31f073145261bc83948137052c1e9852281330264007809aa28f211c4a69145912a0e5289ec4f70b5544ee39e874722671b6436f85eaa25b01d41f551298e7e1d242f5487d89aa21f288dc7890f51445e2cc9116a233253447748818b32220288bc5ab11de2534440c84712962202857c599215d24062c2890091b314a426a88d8a223414c883c39321db23dc47c889c9a5f15cc69750d591de434e4a6894a92030dfc48050d18a5a16aa863c7d31296253444a8392a15f15dc35d8907127e13d44a088f10b55425e1e7841aa107250449f4e358b360dec0c281a29c63250c46d84e49c5323c48294e0b91be23e44a387a89bff031c3458e509b931ea4437905291b724dc46d4d318afe34be26a852509ca424482949078b321e1435d87d3127e25044a748d989ca055c46c8941106124062cc87850d7624fc4a08849129e22060d185030fa521f627288db126e20fc0cb48738f5216ac437d083127d218e26b87470cf617aa42fc54f0f511d0639d87410bd5215e8428196906f250441e480187261f1e42387bb929a225235dc7850f511a660cb862f908e) (q (ReplayFast.packedGroup 6 0x13929b1c6910f554d86089814ca6bf01249aec613040d4d6e02590f8a50701d494153598a8e16aa205c40b07f2148a9abc6250c46148a163c487058e12129a7d34f1e654d5630782a7040d4d4e1d484e2a3f347e435d53518e42245a130c0a504c14d3e78882f31db94d36135835e84df09bc2f5534b830616140cc5349896e16b29a3c57923ed4d160c18198a687302c1325341a2de469a99fc94b11dd4cf641b8e28826b16443518464825f04d4009812ea67712b40638918a67303ec83d5337a54611ea99ac53f0cb6104a98cc57f2632414a999c8931075237629388dca663031c05f800d875622b4006532f808a0362059c0b300554cb6043802a917742c445d532b81f61232994c87704c94c9e3458444a64b11fc26853238f0a38c2990d1f1263f4214868531d8afe4c6e868931991e220dc8fb53178afe05f460c885721a14c5602d9208a6270e942b7531180d6105a987c07702194c3647d882d02194c2e2b985a8a6131cc488d53078c661bda982c42908d94c0e29081baa60306141c0878b222d196602282068ca3194432c85eaa5ff23a445583aaa5fb10a415f8484a5f719641d98412a5f31e641ae529781ce4a5c23c52f784e60d7a97ac0e703414bce3458b44a5e318341e252ef831203c40d952ed8d8a1e1486992930faa03941bc81b8a5d705f40d152e987b6148a973c18901de06ca972c683074e11b2971c83b2156232494fd29f03414b8682680d8a5bf0f5c07c90a4a5bb018c1ed52db885a11b296cc37920b14b5e8fb92d5a10a16aa969d1530b553aa60738ea8a5a302a406c52cf8f321f92966c3cf09094b2e93188f0a59323c4919c837210648ca963c54b08894b164a391530b594b0e2108892a5831d7439252bf808e0f0a95ec56b08d5356e1e692049a9335146a482231ab54aee2b98525094a0ea491e52b9878e183423552b783764ad607780f500554ace25f842924854ac693f87cca55f1e4c1b387cca1d723ac87552ad8cce224a10ac21500d14aae32b85eaa55310a424652a78c2a43e277bcf411dee088c77152a58a4205e2951c8cf11e94a860a28178a53f140423b529d8926481294dc3a708314a66362847b08f2140494bc54d03414a561e784cea527434c46487850d8a1f4427f847aa52319c435a5263818e498a947c3a722a94a362b487cca5171af43e85289808e0f12943c723122d1e968fc87a4a50b11d48c687d0a50704ec0738155109745bc4255281a3ca0faa93fc56908d949f62998747076e455293dc0e5037549e622292779186210293ac65f0cae0f12939c09324e3006c095526f919e2132936d1e90add49ae39384e4a4d31e143e85267808200ec2345265808e0f1a931c583106e22fc0ca854d088549862a587d0a4bf153c3e9525d84e20d7a92dd04d01b949660c581ba927700f404948cd804204aa425c84b119a24ea92bc5350e8645540aa83a724ab14041f552538d061bd2240c67b090210ca928c3cd08ed493e02083c2a49b03ec243524b871606ea924c60b0d65491e215856ea48b04ec0be81a0a4871b5424452418af216ac0be88ef2156068291fc4e30c9223c42d548dd8752138c22088c311b948f6271864911e216a291dc115036548e60a4802aa46f1e143e952358ad61232919d1b70f5148c634586f4a27b14fc32f913d083148be4a187a8a45b18cc3c0522b9c1e0bbc6fa522988521212913c54d08ed48962fa8df2a12316a484884e4a4470de40dd5221900a23a2033c06708de0c7290fc607078948762c2911aa4330cdc1b9520d809a18541035205884211d28b9c579243145a632f841b227b14743c050e7a2aa04a41e250b58f020e9c31983e8a15311042a587aaa13720ec0cb5095889215ba846c4750eb715340cb45cb8eb6172a843c3cf0825372602e8522929b0ef48aa49418f424812431c73d10c524ee2cb920c89df135c27749398646476249bc1cf21cd24d62bb8dc88b9316142e449338b2a45ca493c59522d11a662cd869890fb15fc43e48478b2a211a48ec5a32135246e26a908c9233165484349118b0a065a482c59f2129240e2ca913c83d718040f5409b8b46026a47cc1cd2169239e11490a8834b166c0d2420b839a082a2d7c5950b5d0b760e882dc85b7074416d4213839a084a132c1cf04c909860e7826084cf073c1334269839e09a21d5c39d07550eb61ce83ac875f0e741d741e9839607a223bc59708ed16b62ca85ac8fa716643e941a18b3606820d3c59b034d1f562cc87d48fa316643e847d98b321f6223ec59708f911ee2cb847a88eb165c23a44798b2e11e20f6c1cb03d9079e0e581e691cb23e4472482b91f220aa421c8f9108522de47c88b6902324cc40848c59276239a3e5c93b0f95229649d88a490ab24ec42a48c3924e231243cc92710f120a6493882890d724dc43548bd928222f245fc9411185224e4a688be9113253444448079126201a47fc893123923b64498910915b224c456442791da109a40fc8ed103d204e47688128eb7246c3ad48879236221a475c93911d51fee49c87fa91fb24e448c488d927222323adc9350eb5172e48185ca91d723f42e548e9920a172a473c8ff0b951546475855091cb23a42a848bf91ca154245ec8e70aa1109e45e8426917722ec2134807917e109a006c807001942263c581852111486e30d8211839a) (ReplayFast.packedGroup 6 0x523e15c82b50fc908561e98214a8ff0deca3f4acb8c0e43e24cac4af09561254565499393262654015548d930e260c015548b8daa4b32a44c0f320fd521e4cf89a3005526c64d889b3005552161c2937ea90714e426085baa9030df45b653538af64d4aa3fc37d1795236639888d8a6d316049b449358e6224d2a2dc67728b508660ea8218a7c3127c9f053bf807a4efa3ffc2f10ffd42462b99090884f0e7c2134807873e201a480c17d120151a62d09468a55718449555315847e4c52847c431211d39d601f8e7483d7072c0f5523d8a4a15cc91e547d86364d7a8d5c533235551ee1708762a7471b149d187d4a8f31e141bf9116a8ef451c0d25391891612241eb9390a8eb169c25888f528e7249437c45c189ae1702240c499079a11d205ac56f016a1202a38c05d07ee0f6aa37d1cf0a9e38c2a36c18b0b461e4c2c8856ea8d710849f2546989b20e8c2a194678ebe148a7acc5210f01382e805904305ea3e1a4e3c7311c15270e4e1868b0d22271a4e1ca2f0d1a270a71cc5310b0e45526fcce391bf208a41178f588f3f1e7c2b74fc182be148a7cec24b040538e671c8fc104423e72a32d37d21254f369e68fdaa8c70e04516c7d31453140c0d14a2783b64ed209ac48f266a04d45138493094a28a2513ca2d0932289a09ac3a1074a04d299ac3a107464cd2a30c24d2381517e126944ea8bb47848b9545b851a1ad27facff5201a0bbc7c4545986ca515e0f8831c8f4b15f43d284e4a46312bc91850878986421a955c4ed078d21f632792aa8f5f14a443e47a78f4e151c3d751058d1a1bd2368c0470c1a4412366c6d10d9a17aa9e0c59f0b3a4f02a1ac30306b95056a0a9434a8a707640eb8360a89b1a042f55415a82a0d9ca29944ca8ab00e40f648e7839a239aa29c59d0b4607141858d52a8a34e0c320544f8c1250760228202a82b5054a0e47098e121e02a26c3192881512e32e87f8a89318241299447807e080aa15c247285551161578360a887175c35a45538abe154c3e694418a3216842ce85090ff21c543c0543f84b250f638b82d2a87716842ce87190ff150e62d0859d0e1e1fe2a1bc70b05a550d69f88d529aab50546aa5433881e025210cc5db043200aaa18c62704352ab653c837b15595056a0a85a10b4650be5dd8c71285b0e04628541d8b42168c1c6941ca857189c02d821aa85319a413253438cda4d0aa13c6650d25418e2399062a84b16742d181c2a84700f404a542181fe014403d541fa2625002a0ed3f11aa9506e2958ccaa83317fc38e8734a82b168ca0a941786fe0df45dc54158b42168c630837b1795504e87490c4a8230dec5f6540f908e0e52a06c05327f5502e9f88d4ca8130ce416d540780a60842a02c3e70c85500e3368264a80301549fd53ff80aa082a9fed0f304154fee30f8210a7ef16742d193f6a7f31a7c2f553f7838a351a9fac05524354fce0be857903294c2e292930aa7e316742d181c4a7df084489cc6431f1f23b44344e2ba27209926f8cdf1045a08ac7154df19f1e08c46f853ed806e0eac86080cea7d700c46f953e9806a37ca9f3c40321954f961e6849908ed4f8e38f82e6a74b00ec9d24cfb895633ea9f0c495093633fa67dc49f096233ea04bc05902be025a9efc5350b1e1d0c8aa46cf8d9e4f761ea8484a7b7163421484bf0d420ef4232508f81e2423a936c59124d94f66204860700820f1a9ebc52b093216a288cc115016200aa7d5c52b0b5d3d5e27985010b5244640d14953893e1b144a987d109ea13fc2d492a308e9254e4a88953119e454c23a84f30b51385e32b87808fff1c743ff4e018082181c20483c49bef38047bd8f57044a37da700ce17043e08ac7004e179c2e08847d553d58b1e164487c4023802a008c06c53d39bc23be41108ee4812f00f404b53d182da04ba9e7cf671f8a09e473953cd9f0609e474453cb822e0baa9dad3cb276a39ac13d8e58a76b09f49da53cb9d1a3e1c13c8fdea79309f481a53c78022008409653c5801e006c09653c3a04a3f5c13e8e84a783116c26753bf82ce0242848c5252121471e8e38b42a77b408c19c8fdca77720b447d53b9818e043a9dbc0cb018a2a629dac27f1ebd4ece02281fe9f8f4c7c8a74e75849607fa733ce671f8e09ec13c8e749f8f3dbc13e8e549ccf3f1c7ad827f1ccd467e296919ea763008409953af8c1e08020cec0430265066e2c180cb0335064e0c9854903394eb623c85450b514eae2ba85a8a75315d425585a8a74f03dc078802aa74b02a406d51c39092031c2c191c2a747152c23a53a18a62161c9ced39d22a94e7e8aa8117273b012c095539b8ab2156c1af5399842e18c29cbc3cf08fe106a9cad061272606ec48e856b07ae121a9c9c51f0296121c9c8c43100554e3e24584890a3e4e362b581baa71714cc20d528786be4a1c1ac5099a6f606e40db814b21314d560229354a64f12bc99353898a9a11e29c3c5d105c94e16321938391da21729c0c56908c94dfe0c581b6a6fb143c28f8418a6f7061c0a481b4a6f31cc4697533181864cc29bbc64300fe204c487537591e243428cfc579233e453a9b9c47f099d4dc601d80daa6df062c83c518ba31611129b6c26b06b148e60a59238a6d704ec58f53698d164d9e3c487aaa6cb177c35a4433886615ba472c8e5128d23662be88d8a5070f349414e0b9c16)))) (q (q (ReplayFast.packedGroup 6 0x1d4a945c3cb09fe4a2c24655df8aee565aa31c18521a642ac3c59462a4a7042c05e9252abbb0dfc64d526f81ce1284ae785af0a92151427981a524de5322aa4c4f72a91576e2a485acaa93039caa48478abb31d7caebc6e32b8d4a5e07384a12b9e16b41bc88ef0fca42ac46486bd252d54cea9988faabab01dc8e855d3834a069c2a784fcaba30c841cc55cf894216b491388eeab9b0f4420955cb8dc21232915d22b1c29572643e825cab8f0e1c96755c5893e4412ae1c31f245924fe49f8896a6b3252c44a4a29a156434c3ea87d70a9e28a2493c37f112a227449390d322a64d6427e55c1863e1e02adfc79b0f3a21f484e87610f0156f61d283a108d956ee3c287aaab73137426d82e6ab6f249488255b58b421e64989846b08ce18348c255b3925a1cd29d1c7d709fe4e8a910c6c50d8e27e491055b18f0a1f52ad7c42d04e202eaac1d07b057e56129f9c429296d333eac193f3199d560e2589582928314fc4a048e98e521cbc4745227919242ac07381a7034a140491355ad8e521cbc91055ab896e43b42d75507808a541aad4c42d01754c4e26c9312ab4f12dc2d755a5955e33262508cc8ab3f567c55784b7199d568e236846908521342ad0c4b309322acaacfc4b309622adaacec5770d75566e2148488ab331abc3e6528d88d211ac276928cab2f21bc3d555278852549c24655958f12564e34687aaab2312dc2508c8ea7b712fc36783a324511b3e26b859f085212fc36793daa32f167c8cb529f919242ac2a7854b253d562635e83cb25514a660739298a96703cca595297ab124a5aac7c8a51215563634186f0a52f128494b558b81ce562a929c4290976561423586bd24a5562e94b95898a0211eaac3c07707dd561621484bb2599540603a810ca7b74f6ca8051858bd642748c2557b88424f5e073929ea75b213485588cf11de4eb2940c49925024f5a9f9c4b12af538be7178f9304423ee296ac57925aa4fcaac1c49f199145fe28a814722fd56061ea8522a5af15e496b52a58a1a4a9292ed10d24ba00aaabfc6c5170155f600a8027025555ee24c8ce2aaf3183487c557784f63c0aabac0310bf607b2aadd55b072555ce08b9571809204caab7d0f3042155b62a28474a557012c955556ba31e0e62ab4cb6507522d82ab3c4b10b5d559647f88689f570f347d588ef11924a72969d2d31139558e1bd837f16f5558602481feaabf225c1cc555d86fe2db2890c58f09ae1e4c3df834922424552aadc897106e46daaacd05316c9505e1bf9416aaaf211c1c95555a20e16baaa9c17d100155460ec81d706b1466e3a8919aaa9f23c441b9346916b22d48e8554d8c1a182c8aa554b808604b2aa4c8d110a20682aa3c68b18c955162c28691033633068c987aa9977175c3594cb7996e12c424c8cc0996f32dc24f8cba8bc7178c35949c78afa271a02fc06300bd550e38786b6a3af0e548eb8198aa8304ec580553f806207b25d1cba3171e0ea45cc52b9a572119aa9ec1972a77475c1ca55398a8a0662a9bc365183954d622a92be925b23ac496550d86ca5432a99d18f072947264fd89ff239252a2a98c6910d16306aa97c3872a5554b60628198a2d745ac44b552b86ca4db28a3d147034554a63458585018e12bc0cc92c7908221144618949258d356e2488d5aa4ef108493b8442aa4f14442b755258762105aa91c789293e1ea2a90c0e728ed472688691c8aa3f12f42dd551d8a7a16eaa8dc3bd1c714a0694088f2aa3317ac34b9517885609cc34055158aee16aaa89c37b18bd42a62c090a8aa2324944a252e381ce10849718198a5370f2c94d550fa1c2148a93cc0c724f24662a86c26b2735542e1bd8c2aaa131084a7e5507852252ea92dc27724b54a563199294878318341e054a1a9420e429b1c58126c5541628181a6903343a440c5503892e4202a80d09d0add53fe35e92cea9fb125c23b54fb8a720f3c2608414a22b0e8c88a512d895244b2a7cc4af01921a3c22254f7874e1c9c71c54f58f0a1e2465a54f386fe3282a78c8e700a60bdaa77c393100253b644b854f22d553ae24a9204a9d30f6431854e7808a52e2a72c5630919538e16c821aa9971734a65479f8bca17841d2879ea54f01349534e059c0a0432a70c30f29bf012410254dd8c16516a19fc1cf03a20cfaa6dc04929794f2e9e5831ca9b317542f186b4a9af1b8ca4453658ba24d92a6ad0b70add534e33b8274a8e751cc4a2521f8802487aa68c6152205533e08b82fb05cd533630686750d61532e2eb86b0a993039c23b54c780ae0242a62c61305325072284c5090add530e2e885df0d6153062578f42a97f124c9d554bd8c1e081aa5dc0ad01b952e63098204a96f0f5c24654b58b3e0f3c2e054b381f200aaa58cc7b00ea2a8aa57cc5300ea2a4aa56c86f223552ae1e88630a9171a4406484448987130ca4554a993f627fc015529588324a5420b54a78c1a4d6aa52c23f00b60252a51c489091a0f3c2694ac1894a2b02277c7cd0a6613baa50c9251135422609d9088a82f0dec6304bcfa82e51fc5e7549fa3460e52a4ec5390982425aa4dcf270b72408278ecf1d0b724042a4ad4951e354b1e96387aaa92f525c79752c78a8e4b1a996c6510a7213041e784130836010499654998d161e9aa4bc5b9206952562dc9006a92740947ef83391fe552461d184d90a45) (q (ReplayFast.packedGroup 6 0x13748c2802b0766022c20a46d7ac4e16b223cd6a1028a5b1462e838924b20394550818b16d21fb464e85790b4202f40638c8526de328c3af8543259e5b4c35e88ef11e2232484186d7236e065c3d5854d0d0611e464784832c4a155429146d793f612ccac88c7908521b5c36e92070aaa56d29b7caa116d203149b78c1aad8b5b54b6256d781ca45240dd56d596d21fb464e96a1028a1d7c2a196212da75454af490530a56325c63c84d7240e564455052e382fa031c24b92e2ad435a843f68c9cad431d7c5e38c6d2da65a8455056d396d215e40be8197107620dc85588f125d613dca8a96c58fce328ab50cb690af20de4b5092cf0f325b12b68c57902fa503ab67c0e5020d5b360aa84e500ea1c9c72d8c78ad9759c464756c980b2017487d56c78f421adca988f2eacd359a444b56c5a52e1b8c64756c3a27a2fe2b60c82b11395afe29f9206a563164435792b0ad7b14fc20d566f828a59baa6fc61329bd5aee18187fcad73148c1fe8178abef17ccafb48f983161e641c4835e8013187c33680088b8b43cc60590ad0b8a23e2717d6b91eaa08a471756b983b608bc71750dba1b608426e3c0331b8d5ade2c683b108c95ad61c580fb0fca15a42b6848d0a3e06ea867c2f1219d512ea258780ad6756e448b87230add5ac60479092a2e345c42d54451a16e19dc2288274a20f441c86856af899e456c268485f90be0662b56c2ef1ffd38ae334918b014238aa866c6690142034c8668264ad5707640eb8362ad53136c174444188820fa637483e8ad4f016ca1156a5828a06cab51c0f922315a861bd8c5cad3f22b440a807ca1834304069569d828e372265dc5cd19755a6e1fd805d07b554fe2ff953ea2ff050c8bf56998a062002311c62326ae1014b4bc535078d5a56b4a905520661ba481a5695a06e40f43779040ad2706240d9569181be1644826568f80260baab46cef3044a376ab45c22b044a3d4a7f4cfe905e20bd47b34fe99eea0bcc7f44881849a2202b44c4a32b155a1e2c886af255d5a162f5909d0e7e0b8496050cf8656433cb225683ab1e19129f4c16d27d15a060189407226237cab3fc2971ce94fa601e8255298d462e2fd827f27d1231e2c280c72b76251c42188c7231559f636284a30f0a48c448f92059192434c902967b89fe1f4210ac1470429547e2c4951eab271614ac953ab895616b2437c86f275559d62c28698a0cb1e2483252d3831659d2496d2d307291cde191892d0e6d59e639391f2acef491c2f55675870a41e29b7c38b26dd59ce07d9671897a566ab37c1bd0a7a57f4b0f81b4acdb0ccc72d525fa3c623ba493c895124e211c86984f524bd47768ee946311dd55562969554a6074c0c3f2566b86fe28a48a25669a10656eab33c6a10bd54a0629583cd2501599606a80d70055598e0e481b4a5ff0e7497f5109a21223e2a26c4d909b6158c2b2944ca6534ca43f256618c0e0f1ab2fc43907c60eaab2ec2770d69596e3758473097159662879652acaf3c9c19c8f0284cf19a413356558c4e594e14a821b00ca148aa0fd41f03d9594606c964f815606cab26cccd093a3382b25c01900220252b24c01900220242a13c6eb284d591e0bb84110131591638e82dcac87029443680eb103e21d2b20c5f503d958fe10f81ec801308440048264ac7b03ec9c7563b86fe1a620acc52f02b144562a091150056021420a557b919242ac0be957aa4ef160c71c83a724ee064ab1cc307122d58de01c8855114a07ac34783aaac6b10bc2465633822a0642b18c6c523c52e4e2b985750af22e4ab17c7bd0e4958b641b88f10b5958ae25680c92c5357fcb13d3bb021558963cc91970852144c235847f259d588e879887b280e171c16e5621a10a47c2b0fc17900ae00f488c561d8c120812b0dc4dd09ae04cab0cc71f05c9537e18d94deac2f014401780ff00fd58562f7861b07ce1bbc32156138be6239cb08c3ab2c1f2294430560d84aa582e0b98090a86b1284af443ef89ee14041f7446f80ee12a4237506b83161e64835915ca01f0c54a1a467d8cfa09d27fbcff71f160bbc8074d5981ce3b4a6abcd571ab215ba9acc78506fe05f48a383950a064d628f1c8c921a64982427c37f0f0a1f5442791e2ac1320dc8f85607907647c2188c3112971581604f80d0ac070b649745601919242ac9eb5253a0f6039492955ff8aea12b42d64545923e24a446491530b5a16bc2a284f308e9576e32f808f293954062599500a4c311ec23c84ff24c1552686888fb231e46361be83948fb31284ac588ef2bb6552223ec1a7034a1404281854d0a9e11f48c687d8a35f039c0be81a1109a20a48d755fd828a06f40dc55fb802600441a3828f04ea177c17455f9805e17bc21f95f787ca0eaaafad59f199a12d467848f791ee4d22af9c4f5120d57c61bf8323072557be2bc85aaabdb06141bd81a4aba70dfcae955eb81f24fca994c6550c9a458a8eec1850f1647742d74807900e4ca2ae9d0d32156574aac5c8c92156562a9d6c84d275a233c279847aaa9316b42d785452a9157a62bb85aca4df489c477926e929b1d1c29a894c842b021c10a47c786461f1a5e7d417179d533622694cca6a7149c9a952578b1e495aaf3c4a30ded579626b81e2a8f315dca3c539382924e4a431c86322b51a062158680a95b15dca569514abc71d0c8ad55e18e3e) (ReplayFast.packedGroup 6 0x32141b4844722024a3245ccaa1117231746368e3900960e9c29891ff107620fc41b836f21a6479444b8c8f2516321489687f319461e243f68ca506fa1f5491b83930d7a1d5418f848b243e1e02945c9fb13fe59c425e87ed0fe61af49ca8ca519460de4ad851ff96d247c49c448b99c720e9c2c38b6908f22bfc55089fb13fe062c8ff8193018e32148ad88b518f2323c2978075093a0f341f588b11172202cada92d4a3ff062c71c804b074e161c26b85a3154227ec4ff883b107e210486991e511860dbc64788b5190a47fc2478385272947fe5b480c70b0611e457f84430a96107c2b790730f3231e4652852f00ea4a2c1f5512d88f22bfc1e583cf18f214bc89648b58b0e135ca8d9671232e4294315909c86df2104461883f23ca11e457f8b69106a32148ad8c790a5e01d424e836e906b160c06395028f4745243938b691542325c26a857f18da22d42ab858b0b12328c64280c7032620ec41f884111b6230c9a98c7920e6323c2cb8497084211143d18893030631742c48c850aae2da423c8aff018e064c41f88db26a631e48398c8f092e14ec41a48b5a292325c636847915fe14a45b4857f0e4e2a843f687f3194a328c3988c39116a3174450837d107620fc41b90d322de236c44b923707261d5428196cc916b2a843f68ca50fe6328c3c28b690a7611e457f85290afe22d464280c7032620fc42288db1292138c9a987ab074e31e421c953106ca47fc6478835adb60c7c193883517f147fe26082fd29f64dc474448b5916a323c852851f25a922d63f68ca50fe6328c3c28b690a7611e457f85290afe5b7445a838524b204dc8d38831106e1924841819309c647fc3d548b58316168c23c8aff13f627fc18f832717f220d424e8c791cb6144c28e87610eba4bec2f595bf248d20d623c8aff0a520e1492c85211cb631e403a81370a4205543c088350c6622d2b6ec5b929095b6e23c8aff107e45bc8d3813725a94cce2cc857f09aa060c450878b26655b3618f83272d9a2fe2b61c06b00ea01ccb618c78adab2da423c8aff0af25172adac1370a1e2da423c8aff22aa0e9c0aa926300ea481e642915b18f1452664e8aa1240e2da423c8aff0af214b42d488f1106e07248a4948518b945268a78b6888f311e4b6a91490ff151e60be9478a2934524b6a8ca318da11e46528b69037a56d28a4d6d5194631b423c8ca516d256d45b48479194a31b48a48c392daa328cb6d837d2c0e5824444889720ca0e4c17891f12db3464c8f956d5ad0e2da455085792db2325cb6a89032bfe31e4af18c84adab2da42bc96d511e220dc9a3914f178e5b6e8b28c5cadab5b540de8c9d2db2325c5b48aa127be0e9cb6d8c85259757fc25692caadb75b540de8c9d2db2325c3a1858f09ae31b45b48579028a2a848ad8c79120623bc47888fb119220dc8c78197229e05ec2a68c5d2dae1e4c9f29197191d5b665b48579154214948298d3111e21c9c41b8649229e064c2718c5d017a031406383a7183632141b492b0adab1fcc0e256d383060df43c58197231b20ec41b90d311e21f4c27a85aaa2932da4636914918ba11e4652837d231a328cb65c5852a76453a8c6d18d2d0f1fcc64e5149a31a32748a48c6d08f232945b48aa12d962f1c1bf817d26b2328c093968701ce323c25e8c85018e325c5b4857f23ad5a1e5b4817d091e06944268829021603140638c1b190a1d14b4356cba31a170c64e518d88f232948a4848f18da2da42bc85ad11de463407295d3178e03d4077811d024652a28c6d18d1541477e2d287f8a31b11e46528c6d16d215e48a4848f0b5a23ec8c7918d23be2f1cb62c14525ab0e1492c52bf8b22549a8efc479194a31b45b485792292123c2d688f10c9220dc47790ab06fe05f48ef81a328f2317427b8ca3024e0d9c95f8c9691c7238c24652bf96d231b423c8ca502fa51e465185791a624b548cc84e30e4e02f40628c85074e4ac460d514998da11e46528b6913f627fc95f8c9d0af22a848a48bc706fe573c647811d024e325c82988ef2ba628a407286bd02464e428a4caa1257e3274b6280fb2292481e90384b318f15b1655092bf193a56448a4cc6d257e32745b485790b5a23ec8c7914908f2329463692bf193a2da42bc85ad11f6463cb62918da31a3172b62c14513f627fc08e92592d43048c95a56258af20dfc4938394a57f4afc55055b5a6b22f1a95fcc6d08f232945b492bf037a2f1c1bf817d2b6a3214b1290ab1452069435e80e501ce5b2ab12cc6d08f232941bf9144ab6b4afc5b481bd178e31b423c8ca50b06031c9b793898fe6328a9b7c17d06fe066441d90ab21a64bac2819236929720ec3aa894aa57f2da429e85bb0792155c2c48c97190a031c95f8c7926de125c6479073057e4b329b7c0c71e56393414e80dea57f0f741d484a91c9a4afc79c5207895a564483d8c848dbb4d5c330447996d21fb464e85790dba317423c848f230b47842d646ddad4205141c4925901ca2da43f68c9d0af211e424785ad11e220dc47788c90ebe4b3c35e847f191e4e240cb447996d21fb464e85792d8a317436e85ad11e220dc5b487ed193a15e4b628c5d0dba5a840a2838924b2039455084790dad1b76b508aa1028a0e2492c818b13f627fc259959118f203c407b86dd095a321236ec3cf0a82168421495850db21f8436e92070aaa))) (q (ReplayFast.packedGroup 6 0x557a1c7c10506df0e648d9815281e331b4078800d16d211e457f8aa10fe614ec3f68ca3194a16148f989471292210c0f788b711be463c0ca8c390326065c8a780c3018a031c05f817f18ba306c64283650b120dbc0a9832717f207c41c78c790a5e13940aa8c970a021d2c94783ea871f0f74262865f1f0640ccb2093830c8d0dbe60d8c3908f22bfc4fe89f900ea01cc0368c7917f21fec26281f110a6079c7c1419586460e620a8c8b9027304a48a440f181e2003423c8aff16d232742bc852d22e623c432484e5192e420c41b8aa118da07240a88c390272065462e81830332031460d836b2236328a0cacb690af20034550836506ce306c65180c510bd054623c8aff16d245cc47d918f11e645bc296857928ba31741918157026e4b641c7413988f20724006874b1e6503c60788c8508f22bfc5b48c9d22e623cc8b788ef215614b45508bc7027605f497a81a1191e039483d917b18f103c623c8aff16d232748b988f123fe2a82006cb6908f22bfc550800d178e04ec0be80f10272054464e857922e623bc47890ab106e46940d04151954211e457f813900ea31e403580f1001a2f1c3938151190a06fc8af415196d205f423c8aff018e054464b8529123601bc1d3883b29f655ec647415196d2031c2c1817d08f22bfc09d8e39074e498c8cc884910820dbc0d088c3191e0394221841f20e504e60788b69001a2f1c0be847915fe04ec3938aa10272325c0a88c850b06031c0ca8e39074e498c8cc8849116220c4420836f034205544618c8f01ca14bc221912d18f2107c838419595422da40a88c85018e160c078800d178e05f423c8aff193a47148b94151954200345e380f10272325c23c8aff02761c9c8ad8c790a5e0554550800d178e03c409c8c970e4e456c5b4817d08f22bfc09d882f22de42ac47992f5034245cc64780e5193a429425e83d71276001a09ccb6902fa11e457f813b0afe14a40aa882f106245bc85588370c9223cc97a806f2332138c8b98c8f017a32141d38c9d0852162425e846681e32da40068bc702fa11e457f813b0e4e2a840788139192e14a40aa882f106242ac41b81a1020201ba09ccaa10e4e00342478479240e327407bc5310b0e06fc2dd40f196d205f423c8aff027601d4082810318f20684424883700de325c8ad9199190901be2bf8194801b1c9c550847915fe472464b8151091e03c4035806f00ea01cc036810518f22fe40068ca30e6230e4197853f22d10036b43847915fe14a45b489fd13f212b49ba857f106e19240ca84e302fe06042fe800c81e331b40a8848f08f22bfc8e48c970a522da42bf87a30e4e2a840788ca30e5e1ca407b8c9d0966545463c917111e20c7c193813917f232940d8c75f1cb503de23c8aff0a521fb46528139106203dc0aa413996d211e457f85290afe20dc32490830326138cadd80bd018e0e9c3418469190903de23c8aff027a04e4281878501ca2da44fe8825129e1f4408380c3017e03ec64786c9244103c623c8aff2392325c5b4857f01e231748a7883711e21fcc8688c9c81e3054423c87a315421fcc64e81c9095a564464280f101ee10a4a3684dd1a4e00f4a544151a392325c48c8c9d02a230e4398938882a32a843d191c9192e246464e815118da039439391ad084a31741b281b0884b2da42bf914f084a21028d6cb691836031408688d1a37e064a0d8c0e50fe6328c23c8aff1542234418f832717f246b402b81b1127600f48af812d190a5b1c08b9458836311e40d8803d056204b408b8358a35b019c8d3c5b91bb5234623c8aff1c0a054a212c829021905466368aa108f22bfc0368075123232748e48c970a522da42bf872713fa27e40a891a7106220dc32491ad09c617f49984151954211e457f807518f201b4037806b123232748e48c970a522da42bf87a301ca27f44fc850102720544ab588d111c2138c1d385fd29f6323c23b8421084a00328d6c19316d1469e23c8aff00e62fe403a8c7900d614a45b4857f234e0c7c32f8e5b25f614741d396bd09c613144708c85108a46b248cc47915fe472464b852916d215fc3d180e5154227f44fc85a5261648f4b6a88f111e623ec2fe8c5d106e45bc416928b12320724a35807500da4cc6998817f032d51ae23c8aff02aa04dc8b352fb88f25b0c57f491982122464037807500da05fc0c0800ca5172da455091c9192e4c2c47891ff906e46b28e4c7a301ca472407d91fea40f12cc2569206a3ff11e457f8c9d0e4e2da45508c8f2b225abc8b988fb105a47fc642915b2a0231e28ffc47915fe2da48b988fb105a23c445f88ef1192031c210883529fa51ac08483a7079631e40358533082947263938e39074e1e8c5b48aa12392064c1b780fb191d47263938e39074e1e8c5b4847915fe2a844fd89ff018e32148ad8c7900ea472441f836f22de323c0a980f101ee467461c832318d947268e491ff18b94726550872716d238e42c385a303164a2c6518585032e15346368aa10b46161c3938e39031611e457f8b69018e32148ad8c792a36031460d804b0a62135c3d189fb13fe4bec18f8323064e30e45fc812103e25164adf82e10ade4724215805700c2572297dcaa108f22bfc03a80e502a620bc46480fb191e4b5624e9250a293048495a47a38e4e452445c87a2a517135c3c9856f16d202f406280c71836) (q (ReplayFast.packedGroup 6 0x3c0a20ec03307ca0eb4afb84df086a04cc010820c82ef001476b8277007e1a0c73a824b01c20c5465140e1ac960362002c68304ee46942fd827b04fe353472180e11baa00ec002825505a61b9c39c841d012a0264027805d00b605dc2918eed0ede45a41119148883b00ec13b841d01b11ce602c8165012110761ee825504ee0b4c3738d4d234a006405496491d3e05940bb877b22d2450c0efc2230c3601549f7400584f609fc72180e11baa00ec6a68683234a43b40ed827723f61ce41768859000a00e40ef917306320c0406f80d9235a3bfc22a801900421c7478390e722d21bbc86783dd22b6101c323812d1212057c04790f310f610748a1d4e31dd9433e00c8093029e433a873c2590812592a42cc73905da076c8fd827b04fe390c0708dd5007617ec13b80d910b23c2412c964b21ce22ac42d963f28563bb242cc68321da1ce413d8319235a0c0477f871d04fe390c0708dd5007609dc06c82ed03b647ec2fd822d03da214c42c885d21e621ec49888ed083a5064776868d047e191c1ee964aa1cf09ec0708dd50bf6076c34183dd0812103c8ff8f0708720eaa86dc43507551f263dc87c925c11ce613d827f1c8603846ea803b1a9a1a0c8d290ed04ee037c06c8021026604ac2c68537209a1ce422a926122a91ce613d827f1c8603846ea803b04ee1a0c06c80df25a23a7c21685fb1e0e5adcb25821d04b208fc8b48eed0dde13ae30d830d80aa436a070c27b04fe390c2fd868303b609dc01880e123fe0c348fd822b0e72010c8738f072cbe22ac42d80df01b207b4010842d05ea04cc23284eb1e19439e02180df01b210d422c8021026604ac26f8537075e4554455885b27c607b41778efe8e73076c18691fb04561a0c07091ff006209ec13f8e430bf609dc176957510a6216c87988ab2cbe3c1c39c95f71e121c5c02192d11d3e0144169824104163bb264ec24123051ce613b9206861b09dc186844f84ae1c54169430d8d06076c07091ff22d20c34227843521cd113e1f2822f006217ec64e83aa861b1a0c0ed80e123fe0f9413d803104ee1b9c34782d3047a584c77642db861a450a070c2770d0643b48d2827b04fe390c92f9221008e00c46a685fb01c207b4429885912620b6c7868319089d0b6e43d814f245e0c0477f82db09be04b4088964485b71c7439c87a124320b6a917c14f0256044408b96451dfd488613d827f1c86011c01885fb0d0609dc91780e103da216c409922100f5038687680471a9a469413b82ed089e46b41798eff022e0ddc1b681330b1e1e4c273904d22420382227c047222613b422f844f026604542b792618f720dda92fc22f04563c243bd8f00a45f011c06f92d108aa3a7c0818f06a44301449688e9ea40f10d406f51ffa2e63b828fdcedb04f63c028e4c27728f947164568815010146ce45288ed07561a3c3214ca3994639228d6cf0d04f63d2a8d2cd4b04f635728b9cf3d04f63c128b8c5ff07ca08bca9f885910ba24c447687350b8e19128b4cf0904f63d1a876d5771e5d038e38580e2a1cf0c5c13b90ed04f609dc87380df1c91452630d90daa1cf037c8738e50a1db037c721431784ee0c5c852914904f243b218bc31704ee45a46519171062a39d28b8cde304fa37528b4c31704ee183c7ce90e71bb53e7601f8f9ca293429476b827704fa4522896c04125e10c5e13b8317214a44b413e82792293439c7735145958e032c531512d862e429413b8ed721db09fc8738f0aa14b3c0c13c8edc862f09dc18b92a721da328c794860f009251f41018f33043a08dc12685fd1de6429479650ed862e4a9c69350e78f86550a693c27722060c542f6860f1a4d429630d83e5280e41ee7c78644a0e343cc4734d2784ee2204017804903fe087411b8ca504fa3d1c79e8d271df6186c02986451216243c45288130756032403f4ca59e163c247828eed2bf20f9430d9682862f09dc652907119460c5c8a150718f7a09dcaa14ca580d609dc6528ca30a6a183c26b81d30092536c1019415061e09343c0870f0a3a1adc35a87c10fe61784338867521ce437420d84cf2d461232693cf4707ca3cf2652c2770a6a349c2c782771949419e1ca90ed21a1349ea689154994b0c541bb4ca39e5e09f47814c9dab1e191a64bc27701bd323e1ee8092990b0c5c9ae4a2981ce05f4062810b10462094b0088372a710fbe1f7815892ab4ad448e4851864624ca27dc37f145113e627d84f920cd21364288955109a233c07386c524c131e64a788490f1613f471a4c6d839207140a2925898bb15fc61cc37b0d31306e1bf946322892fe60c2914695ff150c57f4bc78842522a5b4d25f26152bfe199817895434eec98749ff82fa451c1ca8503112a225c8698837236e1f4a4fec5790daf031436b49fb86f2598a4fcc37f22ed24ee2bc8fc6923715e48a749198a7e105245cc323234122c609d817d06fe419a42fd1fb0f55066e0cd854f26c51e8e2b6966282a31e643fc40f18afe1392006c00d16d211e457f87a31872217c64e80f1192e15fc29484e50f5e236c2a789430f524e22078c7a31872217c64e847901e2123c1e481bf13f627fc3a5815090bf03c40068b6908f22bfc55085790a5a4344478864909ca325c3a592068ff7236c2a7922e8f4703c45b4847915fe2a841c78c6c8a030ec4209438f86460e3c212c193106e) (ReplayFast.packedGroup 6 0x3072753c4af23b52a2675386e722be162c35b85870ae216c406f8c130d1646247a18e51153a10ec29484e311b61fb44a195bb15113a9e373915f0b161adc5a58b450d1616c4a608a529d3b1fdc0064e4f827646ba725c52f22f5212e073849d079a04ec42581589c8343dcb01462f82fa1eba0d1c17d268e18bc0d14e05a10a46626eec71f2c71372e77c822d1da935368a681549a4f518418e4ca5807a49ca642c0a9209130be01995f6915b007c014814d292121feb458dfc8343068447784f70b511bfe01e81308d9f1634367417182e2058429146fb82fa473a34cc57f0d311ad62c192e2889f01d470281588697180c37d86b28613015485680e90547207c43341778ce21bfc92440e18ce21bfc35a409d88aa487a002c09d000a05dc13e82a31c7e03847708edd04ee351c6a28308868b011c89b431590e209a204ec00502ee09f41518e3f01c23b840238edd1a8e3514334827701be036422f809d209a22b4176833706960d1476c8edf04d221c443f94090e3a372a186c61b044e0c32151c0e102ee09f413b8c2f194a392c1518f39008a321418a8d26854709dc13e8e4b28be3cec0228c851e7e17dc377831525a20a8cb3f8ea7046e377477a83e7089d3296617827729a130be070868304ee328c794861521763e7410e824d046e376c7968ef30c36014c4108f2b2c2a2206ab789089043115406f463f8c32190c8388908889f186c11486431f1e42b21bac6eb0c3e11cc07586cb11fe2082184c04701be0db41bb80d908be1e4c82640e182ee09f4002827701c218fc1ba844f0612092444082a31c9d113e2278ee4902b014401985f907c6597c081969e86eb18fc0028c2f1dca47ec0bb827d1c7e3534070827706ea0c0418c8eeb04ee09f471f804325a23a6c0288e411a8e351476c80df01b202bc40a871708b24134169821d04823b54105886121661ffc19b88ad8f6a0dca40ac051006617e41d386831dc611941f181032cbe1634456812d102a053c03e437580864b447208d47074e19a4721813309be14dc74e88a318160dd42c791550f7257921bace9b014a32941ba4e9d806617e490383ae9c87010c0958e4180420362617cd4d006618fc07085f902ee09f413b8e411c9e3c840228c851e92440c18a85d10546087411b8ef9122e3c541788c2f025e458409584df086a04441d79623114530be7908f151e920bc403583a728ca30bc1f18f4101be036422c80210e6a04ca720c0e11bbf09dc30491029b8309dca2f4d4d8c7e03840bb827d04ee35346ea8dc128be37826eac3152cfd35360028dd1000a18fc772827704b20b4c31f80050e2a3b923e4c76f2d3918fe07085f9074e0e740bb827d0cd2001413b863f07ba0f941f081cf1baa35146a38e3f1ba23b8c02180df01b24b4422c801900420274b258e9b012608746a6805502de186c108886121ae231413483371bbe0c643e483749bbf3bac8aa871d02660c0476c4dd5862a51f4024967f1b82377c693c0df01b21164010892f826604ac39ac53722a918fe07087350c7e107613b841c8c7f05dc13e800504ee38fc06f80050e6a05dc13e8e3f125e3b546a38d450bf210d415c8ee90c7e0eac01680331ba2016c98a809502be1504a71463f8c321ba4455863e994b0cdc134492f800a24bc6e8885984522162497c92f000a05dc13e8e3f0e6a09dc01d8ca51db603640b69648994b09f471f803b0c3609dc1138d27215a4b4474d492f8c3600140bb827d1c7e1cd42fc8277005a00cc6e880d925a2592474d816d23f6089c65247358bf205dc13e800504ee087439a802d0066353430d892f1c7e4b446528e9a9b970c64775492f9a9a186c10e85f904fa092c4978ca5a0f642b239acca50c36171c070817704fa001413b8d4d1b96092411b8ef11c8201146428efd0e6a0bb417886591dde174448b4dcb800a329430d86191b9532966ea8ca5043a17e40bb827d04ee390c11b8e411d3a191402280a91216037445290da9c8700146ea8ca51d360adc76a4dd5843a349c2fc817704fa001413b90ad1baa242c45283ab086a390c11b80df1c7d390e06f8e409bab08742fc86449b973b5415c8ee89a9b35346e982371ba1353611f824b1da9349e2fc8861236621a2652c21d10b205dc13e800504ee24bc1258e3f1d3624c601d92d0925f09dc6e88dc11b96011496840e1800a3b74070821d0496093411b8ddb1e5a216477948a9a1e6501a42cc61b07ca00cc2fc961311ce1a3c89c40e18d06001476e8ca301c205da323c71905a518fe487863e81c353147998277008a513c79681ff05da0c3c1818f1b1e22191c1ee83e501c2376a323c5f904ee216432386e705a5191e323863f044e186477982b91e61216638e85f9073a19a40e7890910f623aca0486191e4e0af479847358bf200cc118885907561a443478735125e191a42cc8a9115624c448787350d1a191a0bbc0051dae09dc0bb8858883b0c54ab041779e0608746938f050bf205dc1ee80051dae1a0c13b8315110259fc11b8f091baa3bb430d8ca50c8a390c48580450839349e0028ed704ee349a0bbc0051dae09dc0bb8f051a4f18548818f0282ef001476b8d4d049a3c2411b8eed0c3605dc2f7821d1e0637541f283a704ee0c540248d270c8a390c485841d914a107274fc049040535360028ed704ee216602481ff062a))))) (q (q (q (ReplayFast.packedGroup 6 0x12847d58f43138628ec3fc4fab9f5616940e44fab8f422f1c2d284990ff12f1e4f3896107370e6c4f149578a7e10621cdc4a10aee16b447888bf178e0b344e0419192c23eac4f38ea90736064450684a124de0dfc4ed41918b4a1d7c3cc8191252d0e6e00f80250736005c014948687373aa44f39165074a1364a368a0507361264506439b894216940c885ad11e2420c47790d30b46150c0a294910eaa10d43c287d306f231b4072839b0742005c0148025003e52344f7858d2cf245521cdc785094216940c885ad11de434c3e886c90d8e1b1447890830736005c0148025003e52344ab95bb23e627f42fb86930e5243f27e3c02902593eae00b80291c6a04b2754c13513ad38d61d08017005214d42c6917b22a931e6aa785ac95a346dc3d54a498f0a565a51fc073021906862bc817d0942039c9d6958b034128ee3cc91690712062c2f280292a1a09ac173836293bf15e40cb49b18e4e264a4bac58f0742005c0148974935b125c7544997a63e22824c9c58523e221144a4911a92fb1e2c4bcc37d0d8a1eea4bac97522a925de9d492a31ab5110624f930b11e6479447888bf0ae614ac1e68421075211047d549758ea204aa472c7890b2e1084472497380ee001a4b2c4c70d4e5ada4acc07513bd241e2a286f68fd323bca5f479f9fd23fda27cc09502f1108e1d080170052009400f89ad27be26c20c8c191132e16142bf8a34832315dc63c413593b6064409a87f31409064609a8423235a279c19b80170052009400f8191291a16143f687890f4216740c283370b2e13643cf8a0d0b1213e421089e2826b04d44fb4423826a108c48387e912b227dc3fb847892b325dc3fb8978920f0df451f8a0c8fd304d421189e70fd225dc4ac8965230625d42bf8183072a475c44a8897017a031c2d8908312e625f42c487e72b7a25ec34193668fd304d44f389f7093206f43f985430b460514a4887550742005c0148025003e2834502948d246e161477c890713c61c9c8af8e3912c2277c33389ee826b28ec00b8029004a007c09a94868ae30df451e413593ce28ec7e39117074204d45069469026e38d485588ef20a615c456885ad27be1fa452445718af2264a09ac37b13ce28ec7e3911723ba4c0424f81350ae615c288bc7890aee46248d6837b030a445c50651ad802e00a4012801f290d4626a348137002e00a4012801f290e2fe61bd8bf89f8f108c4b64a3b884628ec51fc49912d928ee2118a3b12da150c2d1814529221e247e3883b21a628fa7e3d1890aee453a51dca3b140931e62bc857313252b464f385ad0942127c09a8ad09477108c4b685430b460514a48875507424f7c50689ef0f160df499f905289330514a34413593ce12642478135266a28aa2b8c3a114764f7c52144238ae2108c4f344f986fa31e427c88bc9493127c51d4a3d8f161b143ea4423a3123f1c2118a3d235e552451a4a3d874228f49ef8a48946b0e8451a4423873628343c58597114220ec2bf84d50306224c2118837112e20fc46d90d3111214a41be87d5067e1f4c1c986c90eae3a9e1918ea69f8f46b48d780170052009400f948d0b0a3f1a8d7c14f230627ba8d6c017029e00a426f812c947f1d54506837d0fa528d651f93df1469264e1d080170052009400f899327be26622b8c5710fda46242bf8fc68ae315c44f751a5864e0e622b8c7ed0a6a0e840a78017005204ac3a591550ae23f1e00b8029004a007c4fb8fc72919462600b8029004a007ca4651838742005c0148e3922f71d2c09551738f2645a24e3c529138d45a62d1818b262543b68768edca2c3149c8e7514d82fa470c97551438aca157c29151399cae39a413d8e808333589c2d44109833204240bd927aa26f163c8aa4dcf9d823acc1158dcea26323fc43b43758cca0dd287bd0dd22b1439e17a953ea0cb4b248684311849e0c42333c94f210615f4aca8951124a222c3c5859909aa060c832921d067e22f49b487ab067a1c74397839f0cce029c132887110ea42c421386c90c6a579a872d1532bd1436ea8a84f5246d433e8e691c09f1f073430f90e49e834e1c1024f3b8b22465a79ac6c524092da624f86c516d13c2609b92589e0f1b148ea4c1d8fe6307277fc0fb25653a9e07884e30bfa56ca702c3232aa530a64178e4a984b1e2c3dd4c238ad611925a3ce052bfd2a2606395ff210a064a543c04b243d294e2518efe8b63434c46486c509464e8a261cc11151214f46078f051e0e294c261858b0fea520c2dd848f150a003477f8c148987457c29e84c30b0a471c9b744c3a2be037c54384c3290616ec612848f09923bfc61444c3950e457c61180c70aae16c47538e4d092e130c6124a539e0e1fdc529915f168a303c1bf8b49095e11f45a384c129063cd42ab82bd25993c1e3fb8f071e120b4a78ac14503660aec0da4f09811e2bfa753cc29150e3a9c6114f07828a2eca782c7ed183d3bfe1bf847c9df3125434587852b761b14902893c9deb230422248e591ca4da2777c399072a3bb618f8ee186f259ba23ec6c5109a039c23e48c78d1612bc4634dffa5da24f2544ca8918212d2e07d948495132a2457641a78276039c1bf884d034d1eee3dd87d495133a74373915f1512520c06f87f30d6e2d2c60e8a851bfe304a5a5cb45168e294c5a5967d0fda2d3276fd13111cd2a2674e858b1512) (ReplayFast.packedGroup 6 0x30bc1d58d2907ba487e12a816d013135ee38792350d6e171c93782db0bfe1594289860d08a61acc6c286711b161f943768641121621540f682f31afe487c6bd526f8c3618646ba82b91b15462e0058d7d231634cc1859220a46b15942898223291e35d28a5c3e522950b6e6c6800b1afa0b6c6bf50719b0600e46c3800b1afa2fa46f98255047a214c69490711ae9360617692208c871dec6c342dd85da0bcc16e400b801635fa2e3c4d7007200d46c186d11a650c06321871907ce3612005c00b1aea159c2b285130a2a48d42e3829d0602010c968948f056a36041b181bb24c32f3ca1745c78b8e002c6ba8d33006a4874694822b24c2361cb20885b1026361c694926f056e34fa937c4d709ba585c87e83e5029e360c025812ca4c34874694822b1a6648d42e3800b1aea135c12082b71a7e498487e814f278a50c2930c80f10aa54fc18c8d8ca43b48746a5525f87ba0f941f38d832a6a361292bcd890dd21902924c5130a0e1e0291ac5c709ae13749108d33006a04cc097803d0096053c6948d83045618040f6885b102643f469f800b245f0adc6ba52218086586a90fc4db09ba0d0418082e8a43b135c26e803d243921ee2b184d70aaa4ae41e1400b801617fc2fa8d8d0ee2361a005c00b10c221542e3963f005b00b42dec0311a52487c6a5400b8b8e087c26b800b10f6214c910921b0422361c2de963f007200c46c193d91a51488610f84d70002014cb1f96411a5218046c393d91b05171e17682ef05bb56e46bd400b843e43146bf821f0b8e48846bd82dd0016082a910c4db09ba0c04173521f89ae137490ec1670259142626b84dd2a9512e6283850886b70eac1ad84b8a367040c8d9437582020dd2903d0e9042546ce21c91b2a40b187ca0091ffaaca1b2a8fdc05508e64776a008867103e03aa8edc619006208bc1f393851be5475617a96ac9b731c642694db7887e36da680c43d1b7133fe25984b71a01138629384e0957f33fc25784ab157d33fe55e84b719fd38b62548e2ca39f33441d48ceca39b568c26951c38cda503486c8264a38300bc082807e86eb01541ba51b39fd20f8c45388d52cb50dd604f8374a35f1fe43b887cca35b045c09645afabbe16ba8c4c18b25f145ee2c69154a2e71c1c9b9492786fe249a8b4c5212cb141ae1c4906aa29700ccb0951178c0258da87ec02f2841439e2c295ba909b14bc4264ff78a52138a7f4c5f92cbd2a863008aa09f8f08ac873434b8ce20d2a6e3c06b1b8d03c629480f09f57096cb2342ff85fe57ea188c03f06213dee14c945e929b16344a64f518a5e495a277c58f09dd3d0e2c7928c9e73128c94c4ed18b1a4f6a754c59f2a4d23762bd88dc9bcb15f49844d5b8a56559a660c52d23952f1e1bf942c954300e41d74907893e241a521c4ad2c5128ee2c18a3b0a9a152c66091989477160c063844524f2230c2a789450f5528ce5508902946305f4a964a2fa28e0e5427b95aa945706142bb940e942b00ec05680d89427012418781fe9423011c368846127164bc24f3cf7b04523d424f1c5a30ade14540da449389262b324e1cf43087e3ce24dac5fb27d526ce3f68c9518d226cc62c8a9d0fd6003463483790fce32643f68c950aee4d2447d918f229623d449288f1210620dc25b85430ebe4b3c35e86f70c661e0439387a9236e2d924d9cb65135715e40c189ab178626be1bd940e935715e44d596d3193526ae3af8a9d1356322c4d6c6e32d691f6e1c586e301f65ad43ed9302935715e4250918493531fac64d49a58dc605141c580fb2d6a06ec28e923493371f9c64d4999893e1514ae2497f859a305a4bdc51d2d7925662bc9064909b127494147e9818a042a3ecc58f22e51786072962a884712844fe4135826a46b44ed87d913ce005c0148025003e1fdca5484230bc2283223ec4a308f917865298960834b05f40d241918946213209ac191026a27da2edc0c91d2904d609a81bd2306005c0de8fc6888311041cc4135826a1fb45064135826a275c3e789610fe6279c2f085db22ca3a7437386e5140a005c00f967d13c6457c04986c51bca25644b647d9832227da23cc5811df111069a08898884706443f689f6873714ac6ad88c90fd106460c889e712c211e42118441073626cc518857525c62662220c7f10847279c4b084a10b4a0e841d184cf0fb21e844bd80e7135626bc21187e708824c2c4da89a911ea1b1429f8413124a4c1a4bdc7d90b4a133c00f802501fa279c4b084a10bc2176c4bf87e70dca3b4c36289b512f628ca4bfc5a5135e28bc4bdc1c513591f662d284cf003e009407e89e712c2128409a85e10ba61ac44bd91df0ebe1e644bf8ed10fb226bc5178575252d1f66250899b24de1f641bc94fe933726ac34589b292ff128407389ab135e26ccae386bd0a8a48c24bdc5d30bc21ac45088a15134a284c073868b1da125de636948488f306444bb8ea913ce25842d280170bc200942ed897b01b6270c26786e51336278c25085a525a611e406480c712fd11e67268e9703921b1423c499b802e009406d84a10b4a28cc4cd80c723623934072838518d9270e3f8897b8322270c50249779d52270c4f38961094216941d083a30ebe1fac3f3849922ba133c5218a3112f61af429689770a8a1bdc51586330a7e104a4e1cea90f42174c2f08bc70d62169426789e712c2)) (q (ReplayFast.packedGroup 6 0x251c42180ef023e04948f8948c8b4f1e542b48b1f178a44cc2c281831ac61fac478800d0b5a169c247849f177a4b345e04d4b828a06f40da493f927e0e623d1cd3f06f22bfc3c6879906e22d6c5dc8d4b0f4614d409747a38f322d6c3c6837115fe0de469f8bb91a962bc43c187a3138e31623d1c7990f1a0dc457f8b5b1a962bc42c287a30e4e1fb48328c5a8f471fb42ac878d0f320dc457f8b5b1a964e7408987a29a9716143cc89d313ae1e5417287970ada1e0c0a281b5037a316c549893518b214dc3af91431a9604940b487810f3e21f4b0e4d4b93a6275c39387470f5217ac4a383d122a6240c6294d3f95fe1e543cb87990f060dec4eb8b5b13a6161469f831f06420c8ca088af110fa1d7c2a187ed0f02316c39389350f5231644a38d4b0e8e454c62985eb0b5a023c1e8848f2d7934fe3cc837b16b634fc57f4d638b0a340a6a5c52b2a9e545269fc17d0b0a0e6444b8d03906e065a57fc78d0f322bfca898d0295ff1e643c683711a522bfc3f681c49a670124b0e4d298fbe3c9a681c78d15fe2f22680d35707b52bfe1c58d0115fe1e342b68d291a661fb464f85a51a06598a699c78d037a327c55185790fd600348f093489a531e643c68c5e9a031e643c68c5f0ada2bfc3c68d011a061f7c0da4d03826e05145808323233d34063c687ed193d2bfe3c68b6a938308bc7a9490189ba5aa2261c7ed183e130c5f4833315fe1c9c60e8b4323e624044a4918f137a27045d98ee10729130e60e8a851a02130a57fcc1d15fe2d0c9ac8f049a034d645a14aff95fe2a145f484c38a862ecc0a281bd22ca30343f68c1f1d3a130c60e863d096a33f460985890b7612f460a92ed1e0d33f6345947326d12bfe5a18aff0fda307460f935917652bfe1998c1d0f42150c0a281bd22ca2bfc1b98f331e36096412587811dba1d7417a93cb18112a0e1c292b68c87190c6db8dbc91530cbc70b488182e6026242ec403249d1c1e2b184d70aaa4a9c864840108d513660eb84db09b219dc30785ea8d0f221c4324643887634022e3c22523850f0601f824f2c150946128961c8017002c6b183c10016358ca3e921d0016358c6c685c7043a08dc1268d751b0e17c43218615220635fa321cd870c3634a40298d8307ca220432245c78016358c02485130a0e284c10186090f0116f6309878087830a5c6bf42dd808255e2005d21d00150b6e1ee8098805b0af4246400b801635f43bd82db1a5200c46c385f5045e171c42d885d102623b401682dd07ba0f9c2de80751b0a34cc87e83c11a7e362432186410c3648ba321c6e70dd2134423f8d8a85bb361c6948031045e171c42e88ed0bea0b746c583018c32191216ecd871a5200c411785c710b6204c16d85670a2a0b7469f80510102352c0a781c7057a06ea16ecd871a5200c411785c710a643cc180402d9a5200c411785c710b6204c40d82db005a09dc3218d850d0e362c16e87071a520f742de8d330fea10d4068809f264a34fa3fac3dd09a51a1e69480310bea08bc2e3885b1026217447686431b0a214c87986190d0e0f0492b468780fe01441808d3e8c870f9c16ec07f00a2014c9178d3e85b734a4018802d001635f432182db043a095c11e85c71b0e35d442d885d00a6204c47682dd1b0a0f9cb0a91c11b120a8469943c189ae0f741f28d8308a60f02321c0310dce1c3c6c485fb0e2a361c11785c710ba23b438287191b16361430c940485b70b7416d45c7805a09dc00586431af90b6e6948031005a09dc0058d7d05b6171c321cdf30bfe17d46c687771b0d171e6c285630a22214c42d90f310260c0469f848700a2040c53f8a83093601fa180c2bf056e362ca068d7485bb16e46a542db9a52002c16d8d7c805b002c6be82dd005a34a416dc22f0c8500b601682dd043a0c0416d85ff001635f40e585550a0e0b4c38787150fea1c646c385bb24de088c0b986871aea010461042dd801635f416e80311a5222a46bf42dd85ba002c6be8d7f06160dda16ec301001635f43fa82d304aa34a412b8d8706021fd416d85ff001635f4169823d05ba171c6ba45bd89ae497a180c00b1afa0c0411e8d7504ae361c2de8d2905b617fc0188d0305ba171e76f81ec8603171c6818be91af634cc2de8d2900620b6c2ff800b1afa36040f6885d11da1dec6c3926f05a61b9c18045bd9a06171c16d85ff001635f412a8be91af634cc01d82d312621c1469f8d8b19fa36042de941f1ae935ee13f8d890f8635fa681cd7b1a0635fa6bdc00b0ef635f2681c00b1afa361c11788a91a5133f60058d7d00b6340a610c05b012122a626b84dd06161bfe0b686fe8b8f0b6c0058d7d0ef6361c93785c71b1233f44548d850dde35fc6108223045e35d4694805b0082340eb068d4a984317fc61048a999fa171c6c485110e321fe46818d33006a09fc4544d03808e115406e94d7099d22a60058d7d0ef6361c3fc923524de0b6c2ff8be91be6095411e88531a5222a46ba4cfd8b8e36240058d7d0ef6361c93782db0bfe072c6c180390d0e1c643fc923520e2487c6bf868f184351448c546879b060e746c48d870ac6135c28885550a0e3614209846507c210e46818c21075633f434388ab11d1171e0058d7d0ef6361c2e3870f0ff21adc91a84351af6360c90fc00b1afa49bc16d85ff24e622ac487864507ba0f9490f8d28a4e7) (q (ReplayFast.packedGroup 6 0x16f630485bc93671b4c63492d925c226ccb6852e1993651e464c52d98fce5774b684cc1893e478a4f7c8f12bdd1b4e4f78cc115f61b4c62c47db8ebe1f92369c5a519322d9486888f111f623d4841918f124a4b640c583852cc61484369800d0ff21f6c8ae8c8b0d7a571485e8c168da7148463491a517ea1b4c64c8c9b23e61c9c96452d996ca43444788837268e2f0a964c5210a1e0cbc32e8780a537147c92c5107aa5a153cac950bd86ca09ac47c49ef990233045b28afb18b2266c63490d111f6463c2d289f91786062c3c989eb18d227bc2c88745255e1aa434d916d07320e54911831f064e0de482f8bf50c9e42f4b314cc196ca2bec86888f322de23c441b85790b4a31a461a83231266441c6608197026e0de45e1817b2cc5480e062819282a70e6444c916f00ea054a857c37f0f0a57c41918899218e45bc27a91ca8e6f1e142bb852d215e545486a88ef11e223ec3ab875921a6420c8c787d52b760e4c2fb86650e6d3bb63dd8eed07314206a84929b210137ee1118dfaa273480c6f7502984463e9a70cc27d1c3135fe6bf8bee9fa70c841938aee9efb40a47e9913904f23df2963c0530c364dda962c79306c14ae608c814ca55b0e8c1d28485026915ee056827489c315ec27052a38daa04d4366416f82de586c7e052998036003c099528fa56a426290bc537242d4a3693c96329e170014785528b807624c4b28528381f604d290bd20d26be44da17fd21705fe081a93dc0210026036293cc011276149ce056820c9acb0bc46b2527182ce00f409552178b9e174490b82748cb3184c32c47658dbe1d94ae34dcba4e2372c7785271a4e23c8410f8ee4a4e3088c1138eda9ba737441118dd2a4df12dc9869050a4bf12dcb139050a4af1624a8e4f33896e1be2788cf1b1e220bbc1788f3329be3b72927c91f0de9436613090d927fd48d63c992338b225662917c9471086064a789cee31e3e0bbc7894f4180923d02911c2e10e49487e2c6853522a9487635785912b4547f629d85baa1d717dc87551c1a3822eb28f0c57726d212ac96251c197ee2fb45f78a2b86f628aa42fc4af0d16217a8cfc5792a5a0e544fe817b233d1e1e3c392ad0f55467e0729222a31723c4aff51898f320d8a86dc395112a2274869915321b5442e2c284af018e1a2c42f9198a20715e48f09052a0e304bc8d6831c91a7234ca6a5029a27209f413f8f5ca04f413410650258d5211b2811c18506f6555a801c5130cf645b27f6c58524653f9684593529e0f0e248c44f058e0a1f92726c60f05363e742298e4c9dc30bb40994e4d8536432485d824d0835386e2fa822f1be536f613c8d6c9b6f1734a214d8b8452362a39dc73b0e4936362c8846a9b1700bca784d898c0e1014b4b85229b0f00147288f0b04f23b9a6c2c58d232d360e29a85229b03182412686609afb164423349c3938639326bdcfe51d2a09e47ca42a58c1e0a948814d758af258b40c9485f8a9a153c42f84449a7f060ca944d29a73a04ba624ce1b1c120ce47064c4185ca1e7a57fc5312739222eb2b8f1090df003c9384595895621bc9b441d18fd61fb4445859515fe060c0e88c6b001a16146b188f10b5a12dc54a4c3f844238824e0c9c11bf92ede6b193748d63553435848cd802223325a8c58523321a2c06392c695ff07443cc8c50926b565c2d4488b83a22d723f7c6230cc11d6e303860522a919ae84282168b2b07443c68c6e884f004c04a42178af2240a0e8c78d042e30ec3f78aff0ada1f7c8fe81bd042e1f6c3ad87eb151630dc5a7857723c215dca1a93491891029e0e881830aee165441b888b210622f4a969199067a1ea43d5839f0cd6029c132871d0bee21c443a88772162109c40486c30d251d6e2b687ef0fb62bfc0a287df037603948fe81bd042e1e645a88c41151a30fc2c29435094223bc47888c9106e15b42b485650ab2150c83e83cb0eb611da3f7c799042e24d43ef82170fde2ed43cc8c2b145630da3f7c799042e1e341b887dd204e1e0c3f7949b169e161400686eb293e1eaa57fc7ed0f32085c6158c37169e4c845774935a216542c5db42178f1a1e641b88217126a2bfc3f681c895ff1f7c3ca87970f320b940b4815d1fda400ca3482f105de40a47bf81d329be51f443e87eb204600343ee90270dd20a6c81249c193823eca49ac2170f1a1e641b88d288f4718ac1ed45a7a77a3fc21d0c719082d085e57f87a30f06085c3f685a70b0a453c42289491bca0e822d3cb67126a2d921d0c9ab1929085e3af878d0f320dc457f879505ca0de43d18d3f0f2e15b42ac8535042e45543f683a11aea35f46bd85a7028a06d40b487810f3e21f487845a78a6a35ec2ac91550742169c30a934f02d21e7a6bec5590ada4e7457181132cc535d62ac85350fda2bfc2b6814f273a044cb318b1f26422f1210bc78d0f320dc457f87a31a7e35d4abe87ed0e8e1e343cc837115fe1e5469f87a306f235d46be91630ebe15b42d391332cc6147c0a484ed02561dcc3b88049007a18c49be82171b0240248028f751c2608bc1f28bf09b030c846bfc32315d135f60148017025535d63f68d7b1aea12644d14d7b8ada260c4cf89f30fb6060c4f2895d1ac623c4a1a4d758e8e1fb439385350ebe0de42b685650b42458c2d3814522864d5c0dd862b07a20f541ec87eb001a1344b4a86830f4e) (ReplayFast.packedGroup 6 0x1f4c1c987591d4d47e658b8af0a39722841be953a8f4b1e142bf92690a061e928becc9f2163414c47888371142317a58bc37d2d951ea62bf87312be64c8a272d1f909c918763018c9c8b972f24282c37f13fd0f7e0be859b0b2615fc26a85290c5e04ec0cb87270e521cbc5058a07107620fc420884522de236c4928949239605547fb8787063e0c9c03583a717fa44f463e83df07c60f9428286f70c3a172a379c5930ff11a6609b88508283050498e8b02828353cc34c8b16827f062c1c2966281471cc47f640719076166c26a884512921e1c42088292156039cb4492f509465804086929f0d86050409f810b014601c43d446358c7a18d48be832a862b1ab49fc42818d1a135441d8841106e211443c8925112e252437983990f4e1e1c31d822d0c6e1ca414082852162028418a5133906e420c9894ef5897a482a680c38b1a024dec09a928e9a030e2c4d680fb0a4206e265fc38903160d8a555c4971de92aa61908bac951b112c22c856e8b271fac3f68592907b1b8c09a91328b27003441e8593151a07145548cbf03a21d7c2bf8aab0fca0de436b4aab896e14942bf85ab11ea24942a1875f0d7a2aaa65fd31914d12aa6292857f0b5623d44928aa90afe14942d588f1106e4d1c2bf85250b5623c441b933e95530cc42a1875f2b8e1af43718135197e12dc68086f503ae00145544cbf8ebe571c371813512ba2a6c24f8d00951b20f42c98cbf1519426e545937915452a360e885250afe16ac47a89250a861d7c3f3838b0fca1af49ba8a8d096e2aae47b86f7063e18cc3c087271a5d2a36292857f0b5623c441b88a1151a4de45554cbf8b2620f41988499028a14942bf85ab11ea249447888370a861d7c1c5936f197e1f942b691430376018c077811d0246453c4e9802a997f453c84d483d801a20f49c18cbf0fce4dda65fca9f0ebe571c37186bd178a05f465f8c8ca7071f9c9ba9377993e316c61b873113254dd63af81d107161f949a0c2bf12ed317625a810c907b164c41e857f18ba2f14662d34118b53176198854318ba2f1241ec7e726de12640a283310a861d7c4d2838b153e316c4f98c9f191a128c41e8d010fca15b48a181bb00c626c43af87e5228615942d08cc49a031d7c35e86df0db21bdc894922c907b15fc41e8920998b1e046628d00a6df0e244bb875f057e45729b3c55b03654d7ea758c82a137275c4e9875f0d7a1b8c36f86d92136315a99fd14f1771426e894935e9a074c1c3c04c5d8ebe571c37181350db21af43b2817d0afe27cc646912928f61e0489986330caa31dc24d86f71a062482554c1d92a5e26f22c9c7ed0b262aa462e4cc58ebe14fc9948780997f474cb44883a98bb317457e8cb995c626bc5784c5d8ebe15fc3cc95c70dc62bf45268ae3252e2be2554c59315522bf4292857f0b5623c441b914f15e12aa60e4879926cd164e2c9800d15523174868931d11e220dc99f4c5d98b631745e24aa98ebe571c37186bd0fce2aa4868931d11e223ec41b9083231e2f24534931307322ecc1938cb785962eb2554c57f178a05f46468a9f111b5a2484d45938b26228441b88f121a221144a488970fce15fc0068c9f2b2a0e6460c832705962fda2c9c1c907164dec3af89ad0fce067c3e785930f32223465b459387161f9c0e4875f0b42137c3f28aa90b2632de2bf8c5f001a316c86888f1106e420c8db87ab0d163152554c1c907164dec3af89ad0fce067c3e79367111b10d465b83dd18be003462d888d096e127c554488d8afe316c697923d1aea1cbc01b83ab11462a4c44683830dad32de2688cbf196e32e46624cbf89be04b401e94af000d32e665b8cb9196e126c65f53678ebe0e2c3f282bf26fd164e0c59059036e14542c9535f8f02127c98347a58a521eac3d28947128a1c9c0f7892502ae570c379534f874e3fda3d4d5ad0f51164e2c980b4a6830dec0be953ca67f22845dc53358d1646dc2d75331871225da992c0fb271a41ca98fd2d3182d4c4e2c29106a61b31644d58c94a613468c1cc53038e4e48b297dc14702f13bd60638583084255ec77a52f99a7e0032521c0c714854b8ea5184cea37f032c6ba4a3b8d1612bc51d51938ad215ac1ae419ba10620dc0cd4d23ab2654448824d21832646fc0874d178b0a564c8c9952c926b15dc3c4893498db0df439b4c4ba6f64ad40dc4a398af24d2251bc0c523ad1b4e4d586d293d715642b48466935f060c2bc89ae93d301d494049c5830654b24d9c6c90cca43aa4d5c9ab18d11b4e3698b648daf54cc9a446d398b21b4c4d985a513d21b5c5e19165070a31b454e80e501f627ac51b89fd026a0e140a2818b023a28e44e28123256d28e61b2826b11f21fe251bc38503161e4c1b389ed85620d7a36bc9e90b4a2f0c8b2838518da039407d8a9d13d60e140a2818b0b4615e42a189ed0b5a27f44778c17119209ac36b875f2312571cadc86bd0a460f2c23d8c8a8daf27ac2bc85ad11e220dc64586d7236e065c2a6895319351b5e51b8a391896348c36b8d2093db4b4c4fe8c1693d712dc2508d168d2f1a5cb3349e98b4a1fc45e19165070a31b407d89e9023a04d40a2818b13d64b624f4c0fb01ca2a743f586e7193632644f689e9186a1b5c64552d982462a0a36bc4a12bd223bc8f186c90d8e23c484187850af256743d5872b0dae43aa91ac3692469)))) (q (q (ReplayFast.packedGroup 6 0x265c630433f80e2164c19f45cba62e2eca19fc7f3067e172c0e4838526fe039407d86bf953e2da454d45cb949a15fcb1d8a68867f05040c58385027e143c09b852116061e4cb558529127232845068c3d12660d9c3a29223063e0c9c1af878117fa09cc43e4107ac12253a05fc75921d501c60068071020e164c2bf84d51546317c0c18ca70b320df43c58c2523ae0e5451b86bf0d8a031c05f88951112224c403833c820f01c437981070b960cfc9ac88c70a761e9c1cfc785177231544eb89d3028a06f42c4951f23fa315c24786c525da2254776433f918e1e142cc857f09aa060c1be8c252a46475c1ca86bf0d821b14394872f017e22544448893067e0e7c45d47a78f0a2bc43abc13d0ff62fb41658c0c8c6f04dc29081551cb652ba2e5c10700e20f7e58b8a92820f041c03886f30b260f7c2bf8bcf072a225c41b914f18c10f7e2bf83df0b9631844c987311879172e0de8123028a31848a78837112e0e541bc8a09141a312a1efc3df17fa04f458143df98c2060c3c48d17270d041e2c98aa480e301c408386f30b26329c2e185ca8707128c36285b1249d0a0e25e922882b7028c190955e80e3003408386f30b2601c4141815b0b864d643c2857f176a1cc499180a3127e13d4293894f06421f445de8bad0d8a0f7a0adc5c3023a4d643c288c7066e2efc4d08383175a1fec261836504d6056c44b8921129e0e541bc952b05c220945e084a30d8a1e9c37a86f724d23c0c34486370eae24da412c5891346267c25e842925be209490583150dc24f72412c0d701aa521a3d3c4a30d8a1bd437b92690d1218dc3ab882482b71e149ac88c7177e2eb43fd89a1106e420c8f990e70e4e1ca4397868310f22f043d384a30d8a3c0c49b87590c6e056c3e848798b1212f490580bd03251e9e5d689a11782128c362815d0f4e1d543e88951124a1bdc31b8825926e16e47ed47a78b120cc429d859d0f0216e46d4903726ae427c3d2c17b23a50e0e3fd83828df712d42518bbd07bf576c5e042838b860a069ac8a6880e3041c3798593154a01c42e18bcb02fa30f437d80a322c213dc424889718fa4bd4ae88c932bb62ff2038c6f3020e164c55285c3066e14ec1418bcb17fa0a042618a07141605f42bf8197108220dc0388829124a225c649839506f254aca8682d507be12d42578c7d2b0632221efcb511912547c25e925318fa059c142c0771c1d0a065038a0b02fa166c2bf868d018a44cc51882811a2e225c412884100e21af42a5839910f2230c64994f9050a322411596cf2ce10a0e2c9857f1796166c0be828314620e0a141c21d05da053c19b857f09aa20ec4208837108a21e444b894907321e1c1958883110a302c42a828307070b2c26142838d1a03143d38283050a1cbc134800303d905fe2bf8382820f05fc580817f0b261bcc6538aa30afe58ec5e48385020e04f41658bfa820f14a42bf8c1d07be031441f8841106e45bc46d8829112e3fdc0788399074e1c9c18f832717f61e94083815501ca3c223d2c06b227a52c21efd203183905fe00686f302fe0f7c9ac88c70f0a15fc26f87a515c62bdc44887fb15da223c5778731127e3f4c1658d7e911f09ac1c2818b12da25a41b2952b269a0b7c2b482cb15d2235c40586832b76251449286f50df21b1431e888e91af035406b9239256d224625a84a3111f2bd499c8af88f4b4d6409e87a5196e1e9409e88c7111e0b2c5f947a58f0a1fec9ac87a51765223e26f812f04d60e141b2952b2aa24d3416f85690f3a0b2c17d84df2a9616242bf852909ca1c9c29d84df10161a0c35695bb128e25144a488df124a463c7fb8399074e0c9c23389b7091e45b491686f890171624155846d08d6131486447a58f0a1fec4e388c718121e9460947fb818a48bcac947a58f4a1fec1938be88ff722442bf852909ca1c9c3c2832f11ae1fecadd893d128e434c0f7888e8ff726ec4df857f0d061a1440587fb269d235e41d883f21a645bc447c88f0fa1224635e86c52ce63052447c7550a06396c7258c10901716240cb81930a9a02f42368469085246ec26285b9182a30448b386c5079a04dc23a91bd1c951fee294857f11ae2384869806d11d21d6436092688f4b0e1422087a5026e1b1492c80fb18290f7e3c2857f149a58ec4e38a6915160e141ef8a8506ca4d342b4880b0ff62a62405c68b1df256ec54d894701f6237c8399353152d1fee2bf963b14d20e141ef8a8503021e9419382cb14f51e961cc8441112a140c869926887bf15fcb1d8a690f0a14ec3469593127a251c869884303264edc0c087d10eaa1e920c0c6bd0d8a2a6c25e963c82ff1bcc2c9857f154a06040bf8395112e20dc32490832266442c0518c3d1606307c64483651fee16248db8193074e1eac05e868308da15a49a643838f5e1fec078417f82fe06062c98b0307be2f2a0bfc19f066e164c2bf8b031416281c1c18529111e224485c806d262604f6193807306dd01b64058845032e064c0c0817f0186201409e806d02a94c4e294946f0afe23844a48ff701e217f49c4868d018a4c4c420887928aa0a129c4cbfd270f0b2c60f538586fa30aa9a6c18b070a4d329c1c0fb2d894dde08e814525b3062c96c5375a1362a7a9a8d3510a454dbe9bc8c3ca63b4ad4b624ea797da29ec5fb837d0dad05060a08bca8cdf19bc38e85290afe) (q (ReplayFast.packedGroup 6 0x2bb2470d0d111e220dc2bc914f2352053c47089fb20cd23864e993df0096053c29a89750e86135c2d181370a4248e4499831f064e1e045f6864f0cae49d4216926c8d33434447888370af22384191819722a205ec34c48e1985627344e48c6d18751a660a78379270a1a64b3148d18f16320c93a85830f02252c8a7482582fe316c61b878b104922ee197874b0a6a512a04dc7d906ce026a448d55b100d223e3e787f881371d2c0c584d70b461e4c04d858f27be440483748258646201e86383930a0613d48da47d589ae553486f47a980da02e63f68c9a81371e4c0c5836728a6168c2c7818b09ae1e4c2b793df00961d0c29a8367110a4abc09092f121ba55348b685eb01361934015878101720bec96247a7895616b4478883721061e963458ad08f0f121c09a475989564cd2399c32717ed1cb64d8915a8de7196ca9245ab8af243442d5852b162919be1918c3c8cbb25a489d463780da4c322e5d19d229e274a2d4d0dd0d65164e3698d1e89c71b4c64a4481877e44ec90f433f874e0cfa220d3670b7510de86992368847165c961433f883e1192038d26b063901b603887f7067e01c4036842306fe15fc9ac86bf0fe2327a211cbc520a623c441b8a69032603141668bb2867f164c038806d0fe21fdc6538bcb0afe3284292833f059a307a19fd51511e220dc5188aa4867751e44fc8b0080db01c43f8806c8283031c0a0417f86fa316a0add2a3074a4cac09a40a784fe3922036c0710fee164c0ad806d014e42c4292951511e220dc9bc91f11855029e64f8ca118b60df43d48c3680db05fc0ad806d00e215fc2e58525014e201c62f40a7867e172c82988f111de434c44484d50f0a108c0c1837d0676029c3ea4423a0a623c484191f30e5223bc86988fb231e23cc8f288370a4a0cc40a285430afe0b3c5f68a8913aa27448f9872721ce1e143738c551dfe315c250919f08461d544d987d0884725043c08c530c66575219fc5cb15461b9c82988f1210647cc39490e711de434c3c28837111214942cc857f09aa256c4478a9312be43543ea8183268a1d6433288bd067a09f421b90ea836b159c0dd417f82b6164c0bf8ca70a4a545447888370b2622420bfc5931941056e03680710dce164c0da817f02b60cfc84d905311e2192441b88ef11921494036857f2d8a4e0c0728c3b192228048e984a11a622a240c984e30a9a478c399872d01864f9436386c925fd0cfe9ba905311e2420c8f9872911de4de44e489cd21ce23ec8c78837028a5b149c180e51866128454491e3233e26ca0adcc9f059e30dc0ad8bf682ff328419f936f0846301c292857f2d8a4e0c0728d1d2362128468a85a9247a28cc47d83a702fe20b432d84c726220432211c65d066614942a1857f2d8a4e0c0728d1d094216a4848923d11de23c439383a7119220dc3c091d320ae15349f2817e867f2b4c9bc8a90836b01b40389383059a06d4b6280e5026a047419f9377137a108c4f2433f826a2574b5041b5ad8a04d408e89f32d4105fe6858c4726f234220a0cfe5032501b603887f700d9042e5f9813d153102fe287813e80db01c43f8859300e2042c0a086e702fe01b48be905311e2420c2bf86bb0e52439c3c2883711de2224292859909aa2bc44b5896703060df419e934b117a1e1c86a827d086e02fa036c59300e2042c0a0817f22fa34bc2bf905311e219247fb85fd074e0e7441b88a1210623bc46488fb0a4a439c4ef8193087e153405e86830dce274462a8469152612fc26380c500da315c629891509021b1c349417f8b26042c2e581418de62c0a085c071027e0e144bb80e501f61c54166810b15fa2bb4526842315f1042e29081370a1e050464f8d2f021624ca0a0c521026e143c0bf87270f020c7c220410b8e4e5702038c00d00e21fcc0a0833f0b26042c31b81b50afe1b5c5e7857f0dae0df41bc905311e220dc0a2857f23a646dc0bd854d0376254c07d8c568c6f06d42e5d1cb18b506d6650905311e220dc448410b82820cfc03885930216172c0da905311e220dc31b857f0dae0de43d290788c6f12dc2bf86d706fe2ecc0628d748b9715fc96996c501ca03ec2e59053096e27f44788837032e46dc2a689531829172e60c8c8d018a128c362819323c620ea085c7a725a65b1407280fb021612dc4fe8c1e8217309c68d80c509462344085414180e21fcc0a084df025d06d62828bc48283164c038833f036a05042bf8bcf0dae164c038833f036a19bc0a0c1410c6e12dc82988f1106e14942bf892d06f20dfc57189df1aea05ec06290790b9518de0a08afd0afe58ec5e241b580e21d1419f81c90b2622ec470866f20a623ec8c788f322de23c441b8525039215fc412892d11ee22844ef91a506f20c7c0bd8ea70c6e06d2337c7a10b2619bc41248e18b261bcc41248bb8f260d9ca42818b070a27b219fc0710fe60cfa448c8a118c10cfe19f85930afe2a7c2928aa5125a223e1be8a928d7f1494496433f8b260cfc35f8aa50a0a29a2442c7930eba0b8439d487986fe0e523d3cca120a623c441b934717951afeb6280e501f61afc552433f80e21fcc19f85930f4e20962bf8afd0a4a2bc4581880786fa24b23d7c36b28ad1e9e54f8997152519be2c986f318b627d44f8818311424ccc1be878b0f5e20ec41f88371112434c46d8897067a19bc19d46f39942) (ReplayFast.packedGroup 6 0x1fb41c7800d0b0a217c644438f8b461fb40c5918304be19bc1b7807518f9097eabe8138842f1fdc05a918303161fb42d18b030e96161c26b853b194e28240068585027a217c5fe8c89065e25344cd87812b7e193c91187a482ff161c93e83852306135c0c587ed0a76168c57f939f02260d8c992896d0f3a42748b6935707a20b6431841398a7613141d8915b0e7a1dc4ae687a4816b1fb4552409b80da02d404d838f027205fc986889f15262a2444f8743028a15e462a95e318a612cc10b88ef11e223ec4648837231e065c8d4854d2dae494434c8c5706f23bfc36b800c82ff04e4986889f11c22bc209cc7a1146a2a7c09c930d13e6047c0928c5b02fe097c19ec7f10019097e3c58183184a0e5435e86c5112a225c6468889106e0cf48cc819304be320c05e908f2bd600aa09cc1390a02049c9864501953e1d14986812902fe316c57e889127be14d418f87330fe200341ca88d11132578c8f2916f18ee01d425a8f50871f026c05a806d071e164c98685cb0a0224542bc85e10d8e23c484191f30e4e1a641bc90da8d8f240c9a4943518a6003483a8c568d33275c4e981450af2456c08f812518a64adc10b9085235114062808699126d140698681270a011786544891518a9172e54989151545140698681c90a02164e44f8c5e8a03227c4e889d513a62bc44eb873706f212060948121251d113e1918890871f026c05a817f18b65b2c64f4139904a2bf204dc06d02721e4c04d8145071e026c0a28a9d192a1b4c25695ff11e223ec41b918f233e4c7a1c7c7d9023e04941dc409b8136072454e8c950da64b4ca4285e1182d04e605a806d0a020e3c09c8481140601b4280844f027112061c296c5024e03942c985cb089e55444f08377059a12022e5d6c501ca049c9c183850316113c4f296ab2aa21284a1a856906ee265c47783cd252627744b2800c8b2725742274139816a01b41c785010b2607245808a03027e04dc09c88511875164e0e480b500da0e3c2808385027e521407d813701ca164c2e581d912d2279442884a1139627f431bd52b1379172e03680b50a020e3c0e4813f026e164ca4280fb01ca0e149bd85350272172c428896b12ce2be4250943513fa23bc47891e32526420c36386c923e6439c39591b121d5172e57790d111e2420c8f98727273a16345448c308273521407d81350271164ea4280fb026a03d4077895d149a21448ce8a8a871f14041c789f3089f5b149c1813513650ee60c5838512a50e3e28081c9153e27dc4f98afd0b2630dc191838f11220de44bb905901de039409b9239027a0dbc2278bf700d631dc32f83b926f9164e0e489f313ee04e4a424501953a325436995ff11e232640cd897f127102d603680b50a02164c3f385cb27be0e9c3a18aa5259631844d48c888b971f9c6504593953a1f9c2c98d1f1986060c5a34501816a14042e58637154a252c0c18b47194e32244d889a98af2456c63e866b8cd6453a4a5c0b50a02172c6304637816a140465085cb8c6e15e42e5875f024e074424c85350fd626941c587e50d7a00344a5959111ee4d2418f88f111ea420c49286f70c661e04393913b1406446c4e9494b8ebe0e2c3f287eb024e1264549800d154625748f0913b12962a622e5c1c90af21fac00689a9269223c441b914f0fd600342bc934911f6463c47888370ebe26b409a89d315e234041cc800f00220c8c2e58c2a93532a4c5519321149918de31b875f024e074424c87eb07161f944f989bb2276320c4a5c94d0ffa25063b1883c8c6f072462d863706e21d7c1c581d10fca4dec17182b3111518de4f981291a01140631b80b580da250405a809b028a047c28085790fce1e4c3ec93df00962a940c587f112961b5c1bc8953ad564ada4a5c18b148a2a0a280c09b023e05149ef804b0fb21f9c0c58a411505026e9ef804b01361f64abe88cd247204fa05ac06d1282252c2808a89016a2a92280c0b50a025b140728aa5028a062c2d1853509ae28346538a09191225342c6895b1336324c29184a11351140605a8535031607245068ca7154a2c0c5048c8921a223bc47888c912ea1fe4367948519260394250847724a20f2c2808c7c9297250405a8ca08f4b135c4a6858d09d34274b3b40b5a6621fac07289b7016a12062bc800d095616b447888fb106e420c41687a520ba2a8a05ac9b70af21d7c8ae86bd0f32062c1c496ab266203943f5853509ae168c240814523de126429183cb090643843158863016a252c4a99349096e23d449286f702ce13a494a494b92962b1a240c75f266203948ae87eb039212048c393731532003457b8137096e214492f8f2b13fa30c41b291c6936f1fac4db89bb8b06003454f885f193d26de3af915d0f32062c1c496ab266214d426b85a3136e051424c852321c218ac4318c82936f07242408c828de7131c37949b3823e049495a49a98796265a280c65b098e14024cbc5790b5a23bc4cb88f093371d848b6909d248d265e464847712eb15346b1496da006427c315852292b7465c3ce909d22da56024a9cd131a1e50d4250933689030e2482c818b0f325aac3af915d1c6a12024a5cac3093e4cdc2d648638b1a218a240c58d13c610b424092389283266c4d48939953a003464c8c950b0a1b4c42fc0c710be54a249bcaf1160224563c2857906fa46348f848e98596))) (q (ReplayFast.packedGroup 6 0x26c036810b127205340c082a30346109458c42a3aa8205f4a89914683471d7c2bc87992b8e1b8c55192971921060649c814d07be0a8c0d1831f0301068e49c814d0e9614d43af82a30f0206040d1865f23820c9c65c41a3873e068c8bb439f873e26bc58341a382fa0dec5db8af0830315e4811800d11ee2a4a0a6cc9f0e9627cc36c81810ebe054c4a689bb1905042e04d806d0e56042c5e481a3029a0f6a395ca9d1932138c51d8be68de31fac65044918922494232ec66f0cb916ae0be857928f2215c2d546d98de21caca79817d2d321b62395c73315f91bc645d87550db3327c6508afd0f0a22c2364c52b25ad1b1eaa785ad1ab6127c63a46c1993e1a669ac8ca08cdf19bc34c833b16311a664fc813b10a2313a337d479160651e409d88511879197657e813b0cba3494626837f1c091976a7996748c6f04ec8bb88512a1517863af85a10a6a22b432e95c68b9715e43d3459393960482280cafd186e1f1c62d447782fa1d7c2d0853515fa22b44f9800d0276571c89d86e30d7a30dc64689110646468441d84f30a5e232463b915b26bd113e39e8747024110964fc8ca687bf51e412f8b0287b72b8c006857921a223c441b91a911f6463c29694150eb246945d688bb0ec21d744d1899f0f4a2efa1cfcaf115ea58846ad42a3801a097c3af874b2b8e1b8c35e896915f2054c24f8545129a1bd43458af684bf553c86841a395c6434447888370af24cfa0a6cbc90ebe0e1c3b28535282a22b43a5947b0f320534197800d03462b8a0a6c75f2b8e1b8c35e83870eca14d4a0a88ad0e9651ec3cc87810c66053400681a3120e2b9a0d1c5790a5a434447888fb106e463c8d48759234a5aac3d28bb0829b14d43af874b0f02571c37186d90eca22b4a3d84d7115206c443e81a3003a00540139155029a0f6c6c441a38ab615641c396ab02a506062c28afd1872316a0a9d47b024320f4ae3410b81362f12083d347034620dc27b89ee816b4c3464a86d3193216145e1810715f6150c00684ab0b5a23ec8c78121021602d2090c33317ea574461a410b8ebe1b4c64c85852b8e1af400684ab0d1616b447888f521062494a4c93030de1041e09d8851186902d69708bc28137026c3f9809b00da042c0de8107016a049c1b887ed0fee067c0908ca718be00341be8f27184a1b1436082bb056a0abc7528ef31e06029402a80ed0546084a090c0b50fda1fdc29d819f0302048458b800d118e0e7a090c7ed0242582444b8a0d14123bba090c7ed18c1041e64c8a9d016a1fdc3f681bd0a76326c62c837d25f200340838c81147a547c645410b80da026c05a810b04be1fdc3f68ca72306317c580837d0242113c61d41218e960484094837d02a6280c00692b5184a1af436296711921097e04d806d016a097c3fb87ed016a0f7c8fc8b0287bf1fb405a83df0f0a003458b875687bf31848f8884512921e242c287ab001a1a3409e938886df0b2c5fe425f81361fb40c0c3df1549042e0368c9901361fdc085417f8ebe26b2085c17f01f601b454e809b016a042c3c280b918b232041be96710d7a1eea0bfc06d013602d4085878518b200344bc8c8a82171ea404d40b98b0a217c00640b58b8602e405a810a82af460c12f410b8216460c5518b0102ae321c61d80c7064610920abc18b0b46280c61d8139064652c41b7410b8fee460c580874b024204a471c810b02a738e45518c87001a031c257813d1a4249dc5fd806b2962324493a949c82170ec40c58aa31406003463d94b1256a2a0c25a8d21247202f4ad740b58fee02d405c81530216055c4b4800d118e2bdc3c2858515de05fc393893f06422ba43fd88e882ff168c0c584d70b0e460c4a6899b02720e1429d8aff0036044c3fd90a712b62bb41ed826b26ae4a1c16591eb0f01054e05a80b902ae0034463810b0f0a16143fd818118622784609832302a609ac49f8c730e4e05fa0c0c7fb027a0e142c281810e4e24fc1918beb059630220c0c94d2306161c26b818b0a76168c57f915b2afa006c08990611336429c4ad80e507960f6c9ab8781063e0e641b78895112e01d4464897518ea128c23b410b82ae460c094812102161e140c58385001a25a446387fb256a4adc57b8aed247209ac46b95a882171e140ab800d0ff6231c0c0810b0596304a0c0c74b024204a48c187850ff60e1428092b522b60602280c1d90c6d06061c287850ff604f4a4292590296024c2dc818105fb12d48c0418197e20b2c60841578a0216148c1858709ae062c5268a8b001a2574191889106f2060454c8ef90d162a6cadd80fb129249648308157231e147c57f852f234a241439e8a9714f60bf49964181949a25748c1818b0b4604e40c08a970a5e055c07280fb1536126c1e6859282af161c92c9061026e2bfc0ab87271fda20c22c9c78508f6478c465882f12ea055c28192848a0316148c1818b0e9604a4090800d12ba0e1454192b526fe48e42808a991df22a6c2dc93928a0309c41c2895d0316168c09c88b5030210b454b8a9b0176126c05e88d703262a14adb88408173170c3fb8c99153a02d40068afb0f0a04f43fd80b8871f12f410bc429070a03ec94d848681732fd41658c16816b170c05a87ed160502d605c8217016a1fdc8c1818b0fda168c1c78a47189e0c8c1cc836f112e01d441b8d0b032604e40638d14871f) (q (ReplayFast.packedGroup 6 0x12d403a818b029e1b1404985b9290a459c0728137252630a2049d1830b0e135c29d859d10a2427c00385dd007a25b40a5809290a33294719483180da3192412c52928dd10de21b87c78fe61d523d4c06d18a11e960368c0e886f10dc3aac06d18d510de3d2806d0eae14f43ac8145037a1d1c3d38755086e0de4afe8d4b01f6156c3fb85bb001a123c616806d0f5231a46338dff1bc91ea60368cad19561cc4976893d23e510de0368c2d00da314421b8c688eab1ea40de81450eaa04941bc95fd2506312a3d4c06d13b11e9e0368c6e8eab1fdc00681bd0792123c0a2812509ae14f42ce806d18a2581c4ed89d921a64bb491b8c670eaa03ec977852303660f5c8bc47a58eae170c3acc06d177510de9918de509ea10dc49e475780da2bca3a3c06d18e11cee0c58a828e6f037c2c695e48e67059c6e5472b8f0a564a37dc6c519811bc6afe92832cdd1b667c788688d2f1a5c23240f7a3d203da36ac26f06bd1b3e11096808d9b4ab49c846c78e9222a2360c79d2a2d1aee2c890248d3309ec715466f806646ca32ec31f0f3d18fe37690628c6f14548b4413d874604f2311c799197d179614992728bc30c0c7a045d38062386a2e5c79b244516ae3ae873a8b2715fc7fb450580663fa204ec047013914062a096b889fb173431144bfaaa24972248c2290c7d11de28d917e884b1d7c9944309814a0c220efc5f503bd0fa60358e2e87bf167c95f43db8b0a28c21cfc31922b50e4e84e86cd2a310dbe23992048677440471c42a39c5e001a140c2cd25a1068621683b1098e047c88a4193a1ca22720adc421092104f62e985e502b503de1b5905b233502d6a7b949880db02d43fb806c813716e4819406d816a01b404d80f7027a00340c987ed0fe6141465341938fda05f4093819326b230f40d083951ac6225a0d0c58510be1fb49ac8c8914122834a0b81a11926069e96f853b2a3e25342c384d70b3a04940ae910d12b506863f69359094628a460f81a10e4e0dbc07384a30b0a0c84ae8893f253e22520d1d10d0f49068607384a30b0a217c9ac8c8902fa38e48ad83a718fa065c1e6883b107e2114855929f2d1247944a492f50f5613dc1f44193a6b22a9209ec00d027a1fcc5e4413d824e2ed43f68bcb0b0a1e14534885f177e04f439386bb127e25144a48aa9124a463c37d8395179e064c4a689a3133e161c26b853b0b3a1af43628bc125be59c4141851f12b6049488c4193a20a068a09ec127176a1fb45e58a690f0a1fec5d9858510be2efc8ad8bbd096a04f41e48167000e01dc65b413da2b62ef425a8bcb097a2f0436283cd027a574465b413d912a225c4648837211903de006806d016a026c09e80f70fe61fb424781932a82329c5808aa306fe069c8a68c91097a321a0c9c17d0b0a065c41f916f26b22c0c552813b10be392c64484c518f904f605a87f3001a026c05a819303422f245718785027a1fec5d681a385962eca0d0c7ed1795064e3f68a79050229da036c0b50fe602d403681930fda32649ac8c9a8327026c0368bc28303404c7bb82f31fd502d605a87f1013602d4036819303020684b1287e7001a4d1c41b88f114722a920d0c7e703422f2c44f8bb8834300343a181a1176648d45df8a8914d106860d08bbf095646fa0d0d5e3177a12c46ba80c514d1064e3f38c950af21b4c5e195dd001a12ac2d688ef11e242ac869883725d6326c8db84fc83031f9c5e294f313fe32820a6c0731bb1042e0c08a9c816b026c036810b016a0a8c0c9814d038a1fac2bc817d0a860f6c0d189af168e06846538a051406317c643837f124e573c1c98c91063e1b5476884bf256648a428f961e834351e45048a0d18c232240d0833b19263b44af5812522190ceeaa7943483431af436a81a119250a8e0c98c9f0fd61a620c9c14d178a2f0c2bc85430fd629a44d18bc9133e2f2c48a8a8917722efc15188ef11e2232441b90830d761c9c8ad921f23522ef41d386cf032e064c2598bc10a9a494407f92808547240ca1a8bbd1782196c1d89086816b01b404d810b029a02d4151833b073e1fe21edcaa528f22a8a1cfc579073e0034aa79348873f07443af800d12ba2a8c4b085cb15320e7c3f283792da10e7e2bc913b0dc6456c363433b8136042c036814d016a0a8c360810b0ebe026c036814d016a0a8c64f8585153e003419d95c719890cee0be86bd0dc6223464642a38ff22f142bc85430ebe074400689a3133e29a436b934911ee12dc1bc88f5063e1f9449286bd2276340a0a6c14d05461fac32e42a3829a2f142bc87eb15c62f245e590650e4e0a8a0a6c0b5029a0cec3e7865c867714d40a6817d067615e4006866f0ebe07441cf8a2f269212dc47b837911ea0c7c3f289250d7a1bdc31987810e7a1d1c1ed85e119710f6e3af83230b2618da1cfc17d149a2a8c545813b0a5a22e219dc14d193e140423b8ca0829b2f142bc8a69001a2b8c5da832311ed042e04d806d021605340938a9d178632540d1c17d030105360a6839f03460cec3e786d8873f05345e1874b17920a8e5e187cf178a15e457190d1134626844ce899f14d223c439b8a89106e2f3c5df91a922b6487c3678bbd074e27a45e0414d829a068c37887eb194e1d2c0be85ab22b62a945a38c88834705f454e8c9503032d1c369414d8fd62f2a085c88f00da042c09389388217) (ReplayFast.packedGroup 6 0x2f6c8448cb2861714f418592a095df01b45b54aed80da2ba62e18ad695cf0dfc58f4ae39c32381a569c48b0912142c2ab85ba959f2b3c7594ad180da2cca567c0ff1cb91a1e3438e3d020a3b4a343c10301fe3a5a248c5ef09210ca6343832892eb116c4ba4aaf94022aba549d05b15252b262498ace958f0be419a4ac19d7209e47584aa99552371255fc06d14f92af608c82e2955f40cc70f83e520551c968f4872520b5129e67d84a69553382413c8dee954b3f7413c8f84954700fc1024a9b8132482429f805d08251e1e0a4923a87470e8c1d28786953301b4670487b88120104330887b012e13f254bc00b1b7a34d2549c02320be037a548cf851d1609e47ee4a8b9efe3f5c13c8e84950b4294724477f8efe376a00cc00f003203622e2c27b0b890a460568291265d2a0e03a8dda94f73f6c9e48e88936b0a6499745c58b8a214c4da477f9c9203fc752477587564ff4451476f80b237223b4c7690eea29ea39cc76f0efe1ce453dd20113a529e613b80d894ef2ae403b8cd094d7156c611407f80a601fa4d4c03f0e02103c268809513524fca526ce631cf208946e24a479bb639240828f2a948b08c41148fa6948314d429f90c8946f156487f4a358ab249fa519c55b257928c60a281ba945f07240db4a29838a069a506c1c521d9282e30490f494133824711827d1b89281e7e5900b04f63dd2502c2f5207127d625a8abe90ff27d443f8fa693eb27d4110968b1ee927d66f7821f1c2527c64f889f52012087c7c24a039f1209ec7f04a01940240b41f38e1c94030f841f18e2093f327e481d49ff9bde388c13d8e088263044c0b0813093eb27d44f849e993d240d24fec9fd1f0a37bc1188f7493fb27f4115822d1c4127f6804822f1c2527d611382231ee927064fa89c093f73b2471d827f1d6127964f28fb493f33e1413d8fdc93eb27d411182291bdd27de758827b1d7127d67c28e2104423eca4f9c4d71b0527c67d98f53045a3e9a4f7d0351f0609fc74449ed9f0209ec7ec49e99fb609ec7c149e59ea6278e13d8fa493c305d40b1852293bf197c26849dda47206ea1d7d60f075d275e04f80ce93ab0114026846c80ff00bc03f49d3812a02642a1969c93a319941b749cd981600224b2c6270efe2592206c05b007610324e5c3dd0999272630c861f1f6526fe0b98f2e937b0f741e249bb8c3e47fca0649b783d640ba4d8c03b0e7126be334827d22111f267d587c8819f00bc07f80ce9033180401c822100a60f8cb0893fa81d7014408180ea89230f9c24847c9881e267c3e48098819f500440c80ce9353015c04a4701881e1c02123c05b048e267a4d1c173039125d615080de8e031c044ba46fd8dfa4a424d0c717081e134a206c739012a1034a71499f807650ca4b5c96b133b12b467f449389262b1a4cbd11710c125fe307829b1f3925b604f810112d925e601b90c1075525d6310825323e925ae4b584ab158125b61f0843b0be64fb24b5cac709622af24b4c60d2511259e0648b9692cb1dbcb2940cd813e03fc06640dd84ee03724b0c03b298d2576abf8b8a92b72d744a9d48116b5254613b82d2894f4f8468284a71a19253e60d8ba084c7098c2b7494daac62dbc1c08b8a92970df4535493f8b0256ea49cc93f19f10dee49c8cdd06f632f249fc38106fe32ca49cc37f070232a249bc68b16c1245648a8b49172e1a445d44915922a30743478b98922b1a3497949118bde4522065c0c501962b22482c5d10bbe1aca470c06d0b06161466d455180da31945dd800d26d2518c49e443780ea14bc8f2916f086d0cfe26a8593067e154245ec4d50b0a20ec41f88451126236c4a4841f0b264b943d548498b3222f4465894f2cf611d22cdc59b117a212446593d68e8f01b45e68cb1154e32cc655817d0321069e0028f2e8127069c3a388d7029e024c3f988e0920739e47ba82791f95029e79780a71db923a673c8f7504fe402a3a3c0930e8e1d52470c27700da2ad40e480c51c8639223a3c7470fee1e9c00687850ff6177246bc09300da31ac13b83770f4222b2468c06d17dd233e0ee8bee918f38fc7298d8705e60d1c72248bb896a318a45ccf8705de3fca45ac117033922c6458868d0d1e336a458ccf50d22336244fcd230d8a319a3d2cf891d1e09e47f040938f4a024c0d3806d0e8e31ac44f88ad80da22a63f98c6e913f14ec2ce814f02fa01b42c28785185a27644ed88252cea24446348379178e20ec42284d70b0e1fdc13590ab1292003492291f30f560394393868b15fe38e46328113031a0ef44ad83b1133625b472082c8834f1d543f981a6912301b463141a7812622240368c6f0e8e1fdc3ab85dd00da069c447c5c918a11f1e4a38843032d069e0be806d13b2276c637800d0b0a217c632819118ce069c63487312db2474a3acc589053e0a7477a419183221b1497a8f390a06233c4a8926881271f1c04940798eb229f403c8aae8eb301d40398bfe8dab427436a4437a4aa392a049c4370eaa024c3ac488d82264e72049c093111301b46164093812601b463787470f0a271c428c06d18d1024e3d380930bbb01b454a40938b0a01b43fb8093001a055e42f8c6481271d1c3fb806d1d3a024c1b881570e5a31420abc06d18c6053c03a84b502ae32948d34157994a387a049c94d029e16740c58157071e01b4631806d18ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe465d48c0f152a0cfc5ae431386ca170c3d0853d0dce0c4c06f8391122a2d7443c8921168a11e63c2936312710e4637387a10d6e01b460788b1276e3942189c5892a3e47f424783131752296460787c717010c4e036889f181d06ce18981b28707306c1ca91a315d10c4e0de86e717622d445ae8551037a2d445d887a106e6060c5dd8a950eb223720d9c93d02b200f4189811d036624f41c88159007a051408e853d174a01b45b08983130e1a2c23c92b516c611042608a55095e152c5af41b3828a14f42c4915f2a3e47f4247838303662ddc0368cac836715f40d984e580da2d6a0d9c13516de283c65592b525da06cc41d91a887070bb41c1839195fa31a21c1c14506f2053c035857d0cce01b452a8b6316be26044c292ed0a4e0e0c44a88af09ca4744344868507221ca431a466786f22a546318b5d18ce199c51e493d8a7a24f2189c7a1023a0dcc198853d02b224f4afe8145007a015c1898bbf131a52340368a3b152926364c6966f143601b44c7498d943201b44c64bbfabfa015c8af82cb28452cae5ea806d165524f6527893d127e2d446328a3b16b924f65d8951f12792ec65a88c50949f2bec5dd494394da01b4527493d927a24fe2ee8a54927b061446ec19116a2319a2a5c58126a6237446d854b12861eaa185cb0516260c2c5884939ab7615f4640430b86162b9218bc3171ca11f1e49f891f100e039c5dd472b8f8e1caa45ec17d0f8d0c2ea318b09127a24820accbb102b22a543fb800d02b21fcc63781590b4a1fb4049830b06ca22f2185c7f312720dcc3f681590fee0c2c00685a50fda024c3f981590fee2efc3a58c51177b2ef42d28093073e22ee45d8e39074e31bc8f88c63086e20fa5dfc7ed0fe605643fb8bbf0b7216cc6288bbd18e231a43c58599055231ba5dfc53b177e123c25785bb0b122ef46544bbf98a22ecc5decc6f25f231925d9c53b22be547c63481830afe065c41d883f22de31c46378c6318ce392c09b92ec861716941858092927305645ae8939177d11f65c58b6f129a518c23e893d17022484a8f8b7e92732ecc5d8474782fa33e449c8cb308fa518c672883b2a3e2ef22e4c53b0f4228ec5d6915f2a3e17243a38cb48b931724669884d19cd2f2e2948bc99a9a47c25dac17d17992ece5da8159152a05643fb87ed001a2ecc6388365111e2eea5e3c53d25412f166ec8e4701fe3a8a5e1c2b704b92f0655d8381870229b25dfc5a511af1fb446b4bbda332336a5dcc0771bc12ede9bd928e976b1fcc0ac8c6e913f1e1444f4bb3981e31c43c28d1702fa2eea185c30b15e522f66078c71067f1e143fd42a9830616148f8833f055222f25d8c15916b90cfe19f8196975b33742e48ca890bf2f4442f8a6c974b2d742c2815782ae2a525c8c06d16bd2d260368b4e964b2d7c1cf8b6495d32c9c9b48b2095cf1a341ca8ba5228d271e0368b4f215e2c7a425c6c515b513860368b3114ce2b840df832322be547c5c8884b174105660ac806d0fda2db20accb1709c23a740ac87bb8fa21e140368b490f760e5458f86bd112a59c485590d301ca541491b47d180da2b9a0acce9d162e1e84592837109c204e60c5806d071e2ba409a878500da16740ca8a55169e260c5b1889511320c8c4e386c521a645bc5b287d10272140c0ac8b5e964b1fb45928af6974b1524a764b258fee2c5c3f684e1001a2c945d28365175301b458f8b4309fe21e41bf966b0d1a12f421495bb0d7a12242a480e528ed2e963fb8b170fda13845928b5180da2c7c60d8b5a96931e1403687bb0d8a2d8a592c00d164a0d941c784ff8f0a01b452a8b430d1a13fc5b14b258f0a00340368b1d92b601b43dd86bd0d8a59cc5b140b5a10602d45d2487980da25248c78879163d13863f6806d16da3a7427087ed162e1e8403687f711be0d9448a86b701be29544a2c06d16c22d0c06485db0b72394246fc06d12b601b4398c395112e2d245b0414d864e0532270c7ed162e1e841b88e9d09c22bb458b87ed1d3a2c1c3988ba51292463c0ca4731962e1fb474e8b0716a2225c0cac06d032a2d3a270c06d17522c1c3458ba5128e25144a488df124a463c5cb8b31163a293c5958479095e1cc459486f909c218cca4e8b24974b01b4490949916b21cc45d24ba980da2c1c58f8b51112e2e5e1ca8b6980da55725a8c06d210602d449084af14cd02d63459083016a2d425aac06d15c224841bf949e91b301b40a781bf16aa1a2c5d8813b172e0c8c5b48ba911b22e925d4c68b172e0c8c5d48399112a23245b4813b00da161c1e4848f175a520c5d091d9084213cca644bb180da2cc458e892106464c225d6c68b00da04ec5cb832316d247642978b90975301b48578a66972f01b45b48b5896ab01b45cd8b27215e2d52427c6c5109d2da63c2837f0276451c1ca854922d5252e1bf894a96a322fc84190a8927f1b14251910492431a2c49f44ff8d8a128c882891f1242232486990830fa256ec27f956c96931a2c841893e92a701b44a94b198946489a58bc7f315dd201e251963090030dfc09d88010a9e201a58ac7f315bd2c1e0368b608bb712bc34785da960704ec5fc430b837a0c2a19fc83f108a236c19f4b0182fa1e14aa28c6495ff024c5ae438187022a9a57ec06d16c92bee0368b1e95f301b452a4af780da2db257ac06d15ad2b8e5718dc295e3) (ReplayFast.packedGroup 6 0x15dc0368a55001a23dc19382cb16650c2e3f58479071e0c6467a8a230b920cc42a1875f2b8e054c35e86e30e920c2c3c0849f0a8a4c1a1c7c5c90a9a15dc1c789a7131605f40938a1f10ae414a1c7c3190aee0d94607875f0b920cc42a1854d2b8e054c35e86e30e921e0432a8ccf024e16b44788837071e47dc5c3852917050e3e5ec852917a90c664ec8c6f0b9215344ed8373071e1d7c1988543063218cc2bb875f09fe1af43ee86e30b32319c94b8a948b332f644838bd289ff1a24093875f0b420de421287e52b3e16642ac85650f0615a42d786832b3e02d40e2811d024e0cc42a181232cc2274c0bc851f028e00aca44829d09a213fc4e1846d19511666292941a89ff2d748f888371c5231a21c7c47909fe16645118a21141e0d94607898b071e258a2ccc5990ebe17242a186c702a60dca344cbbb020e2d720a9c75f02421cfc0a9459989fe16622a6c6890a9a31441b282d28a9b1a242e48499028a02d4091854d195e04743cc83b88e6307640eb87308a9b17242a186890ebe0cc42a6831986321e02398c623141d15364d2838b0a860514091875f0d8e126432f959f063204742a6898b02a62dba2a6c5790b5a23bc47888c9106e065c0bd854d03764adc0728963142e4b5450e472b8a861e0439394ac8d1302d43448c6a8dc3136c41e46898b92049c344857320a623c441b86e1229e2e22370d05311ea249429289a5071612643af83310a8605142d094ad0dc21c9c4c58b8714b21e0425b86330dee1af43f284250aca15b48a1935725ba06ea370d62120a51a2605a8ce913562e0a333c57710e5172605a8c6b15e631bc3f58b5d264217222edd6212a2914a6294930a8b9343444788837210631441b28c0f236e564c006459986ca31422a8c1c9176d153e8688d2f11e233b40cd86d28a5356dc47a44ff85964862270c535216a487a1cfc06d073d130e0cd918a88fb0f6c54a4479816a31aa1c7c585071d0fae2c088e4873f02d45b3438f947223c441b9083220d0e0e3c4818311250cfe1918b4e830b06145b7430b973e01b467242a997b601b4597419586fa30920acc17d027611e20abc95d170d04e6415810e821b1b849cc40df80b2017485340b59d3a037c3f687f306e2055c0ac82a900da2dac036810d16da01b452a8139160e065405a8896821b01b459887bb11b1037e3f987ed02ae01b40ac810d06ca2bec5b5806d16da01b452a806d0dce13fc5a1838f0d1a037c35b8944821b055c577810d02b2055c29d830b15ee1e140368b1d11bd0c2e0368b2f166206fc590837d0986547c1c142a9821a2bd40abc8a916ba169446b81570fda31c41b28c0f067e2a520d9c6c5116647420abc1b30fda16140ab8c7102b21e841b98bbb29ea0c2c2dc8c510b3216243d086e705522a54634874b17790c2e2c4853b0f42457c2dd848f18a22a545d9874b117506ce0868af282b31fb40ac830b033e04340df81b3073e1fcc0368b5717560c8c400439f821a0c2c036819f11b214ec1cf84e116b10e7e0cf89c6836701b458a87a10a760e7a0acc30b00da067c086815900d606fc3f9853b073e06cc1f58bab183629945cc837f16f2176ca9b43eb82760434185806d033e06fc37383eb06ca1adc48a80df1ca2557457391c687d701b44a68395112e2c0c8418b7b12422dca0d9c53b0fe6067c08681bf061601b4a8f81b3175629945298b9e83670c2c0ac806b021a01b40cf87f3037e14ec1cf858922be547c8fe848f03660d9409d955d0f762b9c5a641b380da25340d983eb1756306c5bc43eb80da11f41f5818516e10fae297806d08fa15242a7818507d6295a23ec06d2a42213c533439f80da2b7c5708a4b16aa294c56c951f15b50c2e3f9855116ba0c2c3f6839f115911e62948d4d23a50e7e1b28c710b0a05f43958c0e861704341858a590fda0dc4086815900d611e467c8b13196a161409d88bd26d22f2c5d68cef073e334c2978bc888f3067c086815900d6223c5888cb302762bc4a3184f5105e0552185c19f037e0c2c23c87ed0a7611f2185c19f037e1fb4185819f0dce33e42e48b12861705f40cf86e70f9e14ec3a381910b922c2ca8f830a8bb712bc06483952d82043a086c7f3021906ce036894f16e904360d983710bb604343f68667029e2bb457d466780da29540368b6b172e225c03680b50cce2e6a05ac4af0169199e036837f0e6104363f685db00da1a240de810d0f8e2cba086c5db00da0564035866714ca2eac086837f2cd60e545cf86bd11365614b388829171e039462e46678d1206f42ed806d0cce1eec533466782b21a240de81b306ee176c0358759021a01b4333410d89460432344c58903660dc42ed806d0a7a0564035951f0b76123c2e18689165e29940868b9e8d131a243e3c06d0f762cc2344c06d00d629540cf853d0b1216ec247951f00da0434333c7bb17410436073810d10462da458c4635a8e227822edc1b30aa32d742a5c5a50fda024a261c06d16622c844be8b28836706cc58b81b3115111e63f98b8888eb01b45a141b383660e421f5c3cd072a225444b88991136232484191e510521eac1f591d1021e1a0c1d386e9017a455c23a43918fda0c4e57b8c708367049c0d98365062606f42dc87a10dce0e4406f86b70a9624542a8887908f2130a2a8cb7f181e176c52c454b80da16146078b0110bd)) (q (ReplayFast.packedGroup 6 0x5560cb8079270617740368155027a15e42d688fb105a065c03c815ba5a65b1460780e50fd104f62bc85ad11de065c3e7807900da042450e96c5070a0394aa886fb06ee0b3451041098aa20fac8ef8079027a065cb6289b300da0424676905311e220dc9018436821301e4b6280e527060e142a181450af201b434b8cdf0da61284aff80c711de23c447d88c9106e22fc416815b0212332c035865b09311a5e0369379185919ae621937919c915461f591df027a01e403681972d8a2a3c55c937913662a721f5d1df00f205140cb811d027a4b620d0cceb188a4de467a419780da3144085c06d13b21cbc2ee81970216060c03c81450b462d1c26b8541063201b41f58c65098e16341d8915b03421cf434b4437859a303a0cbc5dd0af219ac4484155ab425692085c18300f205142bc806d0aa21d7c3a387e7021610dc0cb94b5106e23c42d68a390942338a085c18300f205140368ab71572440c085872d296a2ac40aa8ab28aa3060c2bc806d23be1d1c39795e30aa2065a3a3c57900da567c8c2472f8306440c085459589ae1d0c9ef84050f01154641b88f1152a57fc632454f83b2074c18e44f18ed6480221bc579032e4cf408543eb80da276a18cc761241d01e63ab831900f201b43f587e7152a00346378825086e31a218cc3eb00f201b43ab90d111e62a5427887f118de25643938a89063113c60368c69104a1fc46374437a1a223cc036895914761c9c18ccc65243e456c1d3831918c50fae036875721a223c441b85a5152a480c607893b18a24b4c3fc4319896610da169c4d71b0905561f584f10b2904fe1f18cc680f3222403c872f25a601e439790bd00f20b348ef4137865e07c43a287af0e561c8472d40798e5e0b4c0368c0f0b4a04fc09b85210fe21d5c18c807902a60e14aa8813d0aa101e6036854f0e4e4344479916f0a5a24cc0aa831f242201e22a8c1290aa10b4e0a985a505a61cbc1c2813f2aa2143c29087471e0e0b8436381208e8f1cbc16985a5027e14842878153070a55440c5836700da276c197838f0e8a1fe2397c757092b01b449d8c50881b413c9dd84ad27710e0e2c28382874b125479a438192960e02121c24308190916122896483430e940d0409b816a026a395c15327951ca605a94968d8702d4a4a43a387464e52033c15300cd1a260a990ce867f01b419f45c584421712066c02f019918de0de8bc68bd309544d845c9824e485a2d7c153233516ae28d8636863b054c18e437782a60dda1b6c15306d90dc60a983708b3311844b4413d8bd204f22a6c78f0b55130e0a992208933125c84044818a26266a23ec1531a4d068609281a080e3054c0384479816a202a23ac229258d05be01e816e87b702d4a4d439b9c9a4a9a1c7c5cb10fa1e0209ac0fb026a4ad21b3c79d25ed06660728579018a12dc0cc4153816a054c185436596c22d7c1cd8b6282a7054c3f8838f06ca01b40a9836716b60d94036815306ce256c1ca8895113a0f6c869915309be2bdc1b2806d0f161f4c00684f51ab64ea45928b6087b722748a99558871f1f9c0a9436586ca2d721bfc0051e6d0dae2508c6686cb0dfc0c1836502a6049c2bc836b181e042c82988f1106e271454a436586ca0dfe0a9836718a10d9649d8af282a70d94036815316d50d960a98c6e86334b24393874b0a9d0c2e18c8c6a82a702d40a98b67016a01b4635815382a60c2c1b28af68617054c2cc838f06ca0dcc24c8b8b181e0c2c55d83db024e20dc7148cee86170d940a98af706150dce598806d17b90d961bf836506e60dee23a8c0e86e711e41b9837b08f22d740938c6920a623c441b847c88f30e3c57d838f17750dfe2cc84e50b5d0dee1c7830b15f60dce1bf90da86172d741858365181e0e3c2bb8af321a223c441b931b240629b2185c38f0b320c2c0a98373179a2c146078aa7027614b423c924102fa45dc07280e7168e0dec9598caa871f0e3c0a98af70b920e3e24084c3071e0474b6280ef01ea01b4091948c871f130c240806d0f0a0c2c05a813f15ea14b4a8a866711f61c9c8c792c9071d130e2cc84e50903130c09385af098616645ae80b503920d9460784810a9a0d0c270c2b112ed12064b7897120da12021e6c3cd09c1130e2d78365181e1a242618b828d132d7454a905311e220dc1b28685a406303a2d7c59918a1130e54e84c30da516662cc815315ee054c63885998b5e166460782cd061517260a98c708b5f0df486d437384ee0dca2ccc277243115362bb90d1000a29222a4cbd700da2cb22a2c55b232914a61ca8895124e42ac86985490a8e28b227fc7a716d512661b28cb488f30d945b7430b816a1fe40a9c153073e0c2a18cc06d16cd054e3f5830b00da054c1b98b6b001a1d7cae386e30d7a01b45a1899916c5054e185806d02a62dac1b2806d16b628ac57d41538ebe054c0a2831906e60e248ae82bf24b10c660a9830b00da1fac18c8b6a884b15cc36b431986ca01b45ad838b0ebe26b42bb812709320cc40a7806d05da260c4c2898114aa0034ac88b6516c623dc9a4852511e623d439594ad126a479449286330e521cbc34286f70d7a1b0c21288eb16be220c8e880770655054e185831906e62bbc3af818b0f320e24b55806d016a04fc0a9850f0d8e2b5c036852d2a2a23ec8c7838f87320c9c5994319861601b45b587eb15ea) (q (ReplayFast.packedGroup 6 0xa741bd42a185420dea06bc0d706f50a3e147837a850f0a1c1bd428d851a0dea145c28b06f50a26144837a84db09b41bd40d581aa0dea0f8c1f106f5080613b8200840709dc10141ff84ee07fa168c2d106f50b36166837a8d4f1a9c1bd46b784ee1ada35cc2770d7109d613b82748d5b1ab41bd46ab8d560dea0fac1f506f507ee0fd837a83f307e41bd46b384ee1aca1bbc27706ed0db613b836c92e348cc1bd46af8d5e0dea4b7c1e1098649e42c6904c92d7159c2b0856d03c525a6969837a81b3006406c88d9015a0d7a196c145065a048c24c811d026a5a4c015496790fa259649a878092c7162c3e645518aa208941188fb88f8f1f1c7ad8f6305e23d724aeca8100e229424aad0f31399199e112940c802f005c333426f802e09ba4a7c0172965109e00b8426886f005c21b494d802e59924a5c017274d0e3e00b838e928b005c5db4725802e1c9249ec017152524ee00b89dc8dab005c36a44e9802e13a20d1c017034503de00b80f68727005c1c94939802e255218ac0170629120600b8480926b005c8b64933802e4ada39dc0170e75249e00b913a923b005c91c4477802e11da25fc017097d241e00b968491d7005cb0f48e5802e445243ec01710f9237e00b926c91bb005c88c48d9802e443246bc0172131194600b865091a3005c8f448bf802e44a23a0c0170e8122f600b91909177005c8b148b3802e4272457c017123922b600b905e9153005c82d45eb802e17aa015c0170055178e2ea85e28b7b16f474f489f8a0e14540bc4899845e3b6a449c893045a40a2449cf53044e3dd21dcc0170771217e095812f009644da270c4e10e131f0c14f44e185da1e7c48b889100960d442708145025e1484287913722aa163438494c289c32244007885f26c10d4617684f10f3e224402182ab06aa146c44c96b306a2161c449435185da13c43cf889100860aac1a8800f10be4d8427082aa84d709ac1bd489985da155c448804b0a1e4554449c85f025d2246176879f022e217c095488f85660aaa444ca051f05220e006954718dd21e66bf8321064a2bca439cbd100da2c9a431c3dd0cc1217e0ae917490af333c6668ce1093633c2427c8d1166520e630595e0905f0e1c1b8412182421fe214fc29f06ed20965ae83211665208eacf95f5156920061c388009017201c6b48da105e6363a403c8071aca35c2403c2ef05ea365a400c0b50ff11fa62a187808fb31f6474182f31ce11f6617782f51ced1f3e0a98b4e84c7240413147c78f8e3f541778fc88f8f0bd41798fc28f770a6485d47af853208dca0e42ff82a60bfa3d3cf631f4209f472f478b9ed63e641788f788eb34514062896689271d342498759092e1284688475995921d364ca874d093e128c562474d932a2b0c25b8d0c8927346424984ad1a1d1436286851d0832114c20d46a58d4a0dea3a3c74713b10b2e165837a8e8f01b44c14731a46a0dea397c559270102ce00b81d701651cb687182e50e461f32390c72b0d125a3c1014029838a361a012c45b1509007e3fc87672bad005e00b8029004a007c4ed806d291916b65c985ac85570aac9da837a8327127c0c98398871f0cbc1c746fb87ee101c29146f395322e72375ccd700da2e52372c58f0e9a1d6c1de861684df075c13746dd8dda1bac7cd8fbf044238da34bcbaf00da2c6a342c5b91b7119c61798eda8cd7163439a462b801a12c45af41978c56065a333c5650abe4d5c8f44649a1e20124a5c87348c5726744fa8d07095234422a8cfa9203208a470a44f18ffa1e7a24cc08325f5120e08b831c886f10dc28f83d7123910de83f848d0ad62772213c0f301f2467218cc53f06310fae25a930e879713c436e43b98f3244341af436b8a16147c0bc41a18a5a01cc41c9050833301c4049419792d62a7a0adc721299d055624f84b714bd04f6173879e821719c437241098f0a14b433340798036109a038c07100da01e43f58a250fe2042203cc1970316177403c81450216168c2d2806d027a0554a3487e70ebe4cc4398915d13e6039435e83cb21c2120c315886302b62a2466c415b80da12dc51c88ef119211ec6728a3b19a9055609e81970bba01c40368cf723be1d0c51c8a8911e2337441b92350d0904f60cb85a500da05543f39331027a06840aa875f135a01b42ee81550fce056c3698a3b19d9056e0cb8389031601b42d285dd2662039425b8a3911f620b43f48c0f04d6462447788c900f204f43af915d0d7a1f9c0a285430b46056c23d83cb2b72148a0adc06d0cd504f63af813c82ab01c40368cef00e201b467b852523be065c2ee807900da4b4cb628199181d04f60a9906a80e304f43f8815b027a01c403c81550f9e01b4084836b151228621b5c1d303aa1bcc32d816d02ce023c6e589b8827b01e4038813d024a065c3ec8793028a047c1dc413d82b6065c3e7807900da042451084b7270604f20adc07100f2065c3e7806d12c6042409287d9023e258c98e407180f2065c9c185dd00f2065c03886d32d8a0394521407180e21fc42ee905311de01c40ad8079032e01b496996c5181e0394b158cd5100e3362038c7cf00da042450f905311e21924038415b832e01e49c184350da6177482988f10c9201c40cb88fb105a01e4036815b00da0daa038c5250f9e01e42bc806d0212288c0ec81d30f0a38c44e7833100e1) (ReplayFast.packedGroup 6 0x25c7b8852d1039025e37380a10cd2500c438887721d2229c40490ef1ed2181c2008779193a3d3c3338deb04b2025c1e5481d814220747b4803701a3034415f8eaf01fe256240ec607080243d412c84d11bd611fc0178eaf01fe034240bc6930dce0c7c317865d0e123dbc4808a6f0f8e028405e878b126e14b4068802f006e37ac7b482590d2b181c43d452d863e18bc32e87091ede240453787c7014219a47b985f704cf205c40e8c0b1012099c29686948cf719ec2f54937820a04046f58ed91d5e096402b93be8d270c7c317865d0e123dbc53787c7014219a43498264920310d421f89008d273dcc2fb887110ee229c404869321de24da537c2890cb9256676c88571bd524de21a8901887a3da4543878a8d330c7c258865d05de0bd405a89010e121a648ea462f863e18bc258865d0bca1c248ea8289126e1f1a296c3370a5924de17782f5016a24dc0e48f18926f3c640b38e110d3308ac34c49019e32215c708462f8cba0a742f2c2f505de19743178043131a3af4403837706da1e4c3dc91d504f63f243e280ad069a17941598345148615bc22590011ff638443378ffc8f730c7c24c462f85de0bd418f84b104fe12647ff45498a920bd41778d988a9335cc1788d6689631f6448044998e121e7a168cda305e635aa084c05523b9007e16881090666377400f41098e4e1d1c24c8a710e860dc42278108893302d416887270e8e1efc1b887f909322e14697844f170512661b880b50e4e1d1c24c8549161e18bc2278ce889330dc4393874709322b9498c844f161912664ac90d12a9e0aa2084c0b500da05ec2a48ad506e60424597401f852e1d1c05a801f14de1d0c49b8370803f1f3c496877102a61d1c05a8543093229cc2588f1309a6134400f859f0852130c4a68459022a15bc0e887b90ff129ceb58808f0286448ca32401f8e1202d49558a0f08d20dc400f84d094e302d4036817b165a34bc5954a6f82a604ba49bc7f9089f1d7c227492d816a0712493c3330fd1240672a82f11cbd0d6e1f080370be60d6a42bc16703910d6e21d835a904722ec3f244b1816a208c0bd84b10a91211e58d817b166d1cf6480880a8ce33c943388f0e8d7f3d1478f82f51dc5115e22b90948c57054c1a4811b05c515de8228f8d05e63fe2294c529156a14ae257800c8a5312b42558ab6896312c425b84b317c512c653784b114e9127e0368b62873f02d427b817b073e12dc24f8a7089ef13dc67084a3156913de25b849f15650e7e1cf84a306c9139698c86d289371cf48ad43cd816a215c0bd800d016a0f341cf849b17c10f36258849f17bd0e7e05a8be502f633821b2c0b514e605ec55a42d3954e1fe20d8c34706d9064e7e8901d04fa39fa0bdc52902f60cdc1b8417b80da14a45b58ac30fd613941cf806d0a522dac561875f0f3202d418587cf001a05ec1bc87e52bae2d8c24f95e911f6463cae88b330666064c9bc8b64832702d41858747124e06c20bdc00d09ca01b42948b6b15861e6405a830b0aee1f3c1b28b33104a57448888193125a211c5b28b6309ee05ec169893729dd0d9603680b5061614a45b5857709ca0e7c561833306ca1afc5b243658ebe02d41858747089e06c6006875f00da06c45af862b0a56356c47991e52b8e575c35e8b63079a0d92561c0b5061601b45b68b6921b514a605a830b00da1f9c5b68b690a5114b63d08370873f0e7c3e78af5064604ec29691d88d73437430686b8957701b45704aa78ebe4b3a549c0f12116480a3e7ca9300da1f3a54cc071169d2a4e0a98c2c951f00c40f3493b84ea062c49d4a89974e1b145ce49678a0e136c4b343d987b229b2540c5d70856237a536c93513e5299e038830a94af18c42f54a5580da01c46794a5393721192528c5f307ca11d2525c26d017529263ae876111a222a43e6496f85921144146427784ee25ba4b5c27712d5036613b80d88c8f09dc3234a4384ee46e22bdc2770af50bfe13b82fe8e4309dc3904a3d84ee443a2f1c2770bc516f613b93b286f709dc2de426f84de0dea516d36d06f525364a6837a826f04dc1bd4a2b84ee32ea392c72506f5008e13b8022803309dc00c4a2584ee511a511c2772839241613b8904944309dcab045c984ee17220f0c27703c11bf613b86fc922b09dc48a473784ee1cda36ac6d506f503de07b837a88f311e41bd4315862a0dea2d4c2770b51287e9a6837a943709dc6db4a1784ee5a4250ac277204d078e13b81e28cb309dc32c4a1384ee4cba507d21d06f5281613b927a91a709dc469445184ee11424fac27722b1277613b928a93b709dca6949d384ee284a4e7c2771429273613b90f681c709dc07149c784ee4a421a5c2770695038613b80e0926309dc49849c384ee50f20bbc27702ed208613b8820868b09dc1a249b984ee483223ec27708f926ce958837a8cfb09dc33e49b184ee4d72277c27709dd26b613b94bc935709dca6d49a584ee4d924cec27729b1266e13b94ba933309dca1b499584ee51224c7c277287d263613b92d0931709dc73a498784ee4eba344c2770d11083613b820c930b09dc85d498384ee42da4c0d07906f522a6454837a8d3f1a7c1bd469d8d3a0dea4bec27720950a9e153837a85370a6c1bd41f383e60dea0fbc1f706f5081e13b8206852f0a5c1bd436986d20dea149c29306f50a6614c837a853b)))) (q (q (ReplayFast.packedGroup 6 0xacc2e3450789ae0a9c864800b054a13642b1855508da32041d484cd09ae0a9c864800b054a1364304824d21ea158c0e984dd0a221234024894e89b3135c2b1855508da320438c83a98c8634e469e84391a750a9614d839b0a26141c4fe91c9049a1e02005c00b07520a6c4fe8237049a0874152897f09ae0a9c8648509192e053c21a8da71a5636b46bb80530e710ea6005829b13fa08dc024897f03a613642e382bf03a6002c4bf8049053627f411b84d90b8e0aec289800b03a601241d482a50aca1f946d2856709ba145449992608b8f159c2b185c689b308dc12685110a261364159863087530a6c4d58303054a159c2b29445201d002e26b84dd0752002a2e3c0bb102d11f632c829887530124181813280170e6c0058d9f1b2a0ea43e7829705e247246df43a99b5e002e005823729be0e6c15392490c4e1c546c0400b89ae1374024800b02a604ca005c3a90e0e11f469a828709ae0a9c864839b0016158c2aa846d157202846bb8d2b1b4e26542e38d9a932b0a9c1f283e31b5a36a46d9824d0e2e282a23ec3a90736158c2aa84d7054e4324383846d1b26366c8e48d351b4e36d4695843f05e231cc61883e508fa36b21d4c39b0ac6155426b82a721921c1c236824b29be0ea44ca92488753375456184d7054e4324143800b15720ea45604ac389ae0a9c8648da6958320c45b04a5d95b201b4584470785323dec1cd85130a0e47243c0439b861e297218dc15307350a9e18d8153054e0e6e4dc829686370e6c18d82a713722a721cdc39b054e185412494e087370a9c38384d70a22141c1cd8dae8e0f0a9c28987071cb62612383c6830e0d2a7616590f08e0f0a9c289850705321c1c3c042a794ba2a740a982a707ba0a64143829b001636bc55ccda71a6a17e4050843f106225e223ec60908f92a76289850714ba0c3c18d878114ba0c6c18780490a26182472d820294bb135c26e9570854f297415384c70ac614442aa8507153a11b455c897f08312ae61268950953b29746e082a714ba131c28885070832092c4a84a5d8ac6155414c829b08d90a9e2b185110aaa141c2328467082a104c4ca82a692cf00f401547d9895612dc52e44b189621f6472b40cb92ce032c5cc4a5b8906045c3cf86d8895b3d946b38096894b12945c684b314b9129625684a514b5294e6d58da921b9212e4258ae0935b26b452945d78bae173454e4ab78f82118c35b4a9f85da44ac3cf4a61a01609f473c473987ca30bc01991c486530ca439c415594c205542518b9c953b14d44894a9987ae03e42434a6182aa2982543ce211c26089c6fe4a818ede024253bd00b044e3ed253ac2750b9e177c3904a73ad1a3c6a0efcf2d1de63cc475286e903bd205e28a851109ba205a538ced5044a3742537d15f192d27de4fb8ec894cb40ec71182312015298e5608e3a94b3124c6ab4a518f6616a24fec60f135f012410149a9987e3e124b3c0cb019229924b2c0b5014d258e5a48b5292b32a6461b46d9969230b22bac5752755179e36c82128a5b179c29644f1890613c22a8c06b0aa1250e2e78a80926f1d1c4b349138e8e25921bdc9d306f524061768c40918f0bb427848938066294239cc22724351b9635486e480c3075403042ff816a258a147c2ff051d1c960ec871f0bd51b5646387ce8a9f1aac392425b84b61ce2129c25313511466aa886d489031464240447d8a9e11f243dd267298d207638782aa902f01a40154809860626aa403d04d14251ee67ba87150e1e27f4804900b112609fc98a8e788eb302d43cf812f022e4e82349c46b13064ed2347c417082601749df4667801636bc13d8d6c8cbb35046bb81df1b5918be6688cdb239e2ae46028a771c5917de85180790d9911be5bf8b7d14b211bc59b452d917e172a254cbff09523002272c6af08d112660388b3688ff19b4052826880c302a4030802a887b2a746978a9e86cb062c1b6427784ee325a1a7cc6b00e22d72068c1c51dd5033e55a807114b1025e04b862f0cba3b6405a8856812f0c7c31780cf0f1637ac04b865d05da0ddc1b6879301a21ee413b8f6f1cce12c415882ad05663abc7a783751ee1034632e80b5063e325c2588105276e298452e84ab087a298c3878f6e819f18bc6f580d11d5e0c7c176809708fe12c407f80cf0f723dbc38c8759276e1a3c52e40cf85da025c23f80d10c5e1c6432e8377086a37ac757831f096203fc04f865d016a164424c836d12a2399c1a78343069a0ab4159821d1d5225dc7a78f712d5e250c1b284e5019d11fe0f08c9724f2233422a866a81a3025c15880d104cf010c4c640d1863e126473340978cba0c7c04b829d0961025e317865d0e123dbc18f8a6f0f8e025c7b680d11ee21ba4006865d0e123dbc7b9831f04ce1c643c54267814217dc21e94272686244a068c7050c5e3dcc04b8f6d0cba1c247b785f701a2099c15f8eae84cf0c3415c8f4e81a318bc04b8f6d063e29bc3e380a10cba1c247b780b50dde1e2c0688435087e45cc7b48eaf285221c440882670d0a3b62133c3dd080637ac118961681a3197405a862f0e1229bc18f87c7012e3db47b786ef0f1611fc05086691ee617dc13380d088ff3dbc01780371bd63da415c84031e9e1344113861b08fe26bc75740d18142034204bc65d0e1229bc18f87c70c5e3dbc7b980b5100e240434986e7102e) (q (ReplayFast.packedGroup 6 0x3c548b281450a860aec47593c306620e860cc895a86ff0114509898d2c9d03661d482cf059a288438c82cf059a190c01185cf07420ea430787f70952071c4c285d503fa10f41bf8c970e5e036221ec3a900460b3c16686430c1e1fdc25481c70c122614651846908790dfe930857b06fd12a601183a90c12184c16782cd130a1fdc2a184a90b7a011419887e90e32148428e8413038a006427c44a980460ea4304860f059e0b344c287f70c862a5438c81c5194610f61588f2d1c923a947948f2b276e25b21d4c3a90fee190c166870f0d2504f60b6813c87530ea421e8022827b296c09e86d887531fdc32182cd072628321d0c7f7055e0ea41c68337057a0aec32187190e2a12a4804900d1f96401c1d08ebe89530b3401182af05761c3c38a82b50bda1b9c254430d9f6a3b24186903a895307140028eab1df60c347a343a98fee0b3c1d482af0c860b340e3870f13a643b21d4c023075212a421ec2cd0d42325a1d4c4a9059a0b3c1d483310b790ea615d82b5055e0de401185ed0c860b3437389f70e2a27e438c89e906621b6421e81dd09d60ea2254c2af0c860b341678331103a261c3fb8a2889431f7c16442298076011c20b80cf00da27045008b38819f205c06741df94c23f2a011c0231356008c03682cf1665008e38c8229059a076c0ef80230c861284198870f11d229a450344a5845e088c70144a18452076c0118643059a1ee4387871509421db438a870f0452077ca0a8643059a0b3c3738099094a12a41ee8a9b126217a432e86fa89531c3c3fb822903b6190c32544a5855a4c5451344a193820ab44ff822f13f108a63fb87150452008c16682cf135e190c3738f75062e3e143b987050e1e3e2c7c48f870be218643328641121243cc47e86cb08e63ac415b90c51ea508a60ef80230c860b3416789af1eea0c5c198848f0e0a1c3c0e48707059a006432182cf039248246e8870f0e2a43b477282ad040308a476a41df8c860b3416786d90402077c25081dd062d1286167884e88df0ac415543178e323e0a0efc2cf059a08040ef87eb062e1fdc0678199170a12842378b80862f0b3c36c8643059a0c5c3f58afe862f16940e288cf1db9077e16682cf0402190c0368af9062e169425984a10e0a1c3c38a849f08de07145068f2f1dba0ac415681de88df3bfc83a84a4887b190c1668f7f0e0a1c3c38a82af05760e347c48f851ebe27dc19b83a18c7e44c423f43178fee0c2a0f2c643059a3dd40ee81e5062e1c3c50343178c861b9c15982b1055a403475f8fa700aa0dbc8a4866520121c2c80542e194064102011c2cf059a0c7c01182010e1e190c18b82b305620ab41c982e113f50e4e02190a0862f0b3c16680230db2190c3fb87eb04021c3c412819914190b8637387190e2a27bc4f882e102022be453e42e19cc63a3c4e88e8c80471fdc18f831703920c7c18b8167059a0b3c4d782cd024e0c7c011870f0c860b3c17082ab055a21fc38c89ef26b60e4c25442e1863e0b821c9c65b074104fe4c284150c5e11bc9db8e8d1d0e37147448691027d0c5e011870f059a0b3c1c98a23062e0b3c1668a250c86288c15782b1055a1fac7938643059e10f4539869716d22fba21ec643290a256c3bf806d00e21fdc55a43938e1e190c16680a705c3278c011c70f059a0b843a5839300462814aa5402387261fdc16682cf1446190c5348a0d0046156c4b540238c860b345348023003228143a58727059e1c644f48689057627dc87693bf13fe040c21e4689828a010c49943938fee190c166839305560abc15886890d2628c438c8a328d27071405346898c861fdc325c2cd0baf07240534393859a0b3c54a42e18e1e0b3416787470d120b843918721072615b42ac87470e32120432585d7146e1cbc908926485c30b3c16686890e8e1c3c321869314462ae452d82b3055a02b40218a7500561b0417089350bd6192ca7446938e321d1c3878643059a0b3c2348a33130a0aac025871515860f1c29a858d0f0212043494ac3859a0b3c29f921112261d74139872095730b3c16686890fee50543218a230cce2ae402181e30b1a46b255cc667282a150c00c90ed02ce057455c94e300da21fc5994ab98cce05ac0ae890b29c621fa54ac9850e3211a2534c0ad03c1282e9308f2689532b442548a7c93c7325c16649ab859e2fba4cacdd104623b92485c1c5093312646014817ac9a12cc664426384c6234a39cc0051b0e357c39b4317800a0c5a383cd871c7e3b9c7748ee305620ab474d83751da9190e16687f106ed18c611382311bd1171e89c822f044637f218dcf6104fa39720bac17502c6538a0c9cf7d0326171c18d8ae31baa39e413e8fca8637171c7be831b0c6209f47d18fcb046e1072318ce61046e107473c431b8b8e21647be863104fa3f3418d8fca8c633df473d8e69063629822e3cf7d1d02402c6ea8ae320160c6c80b85f3083a0f9410e82371f5a01fe30d864507ca242c48788a5102630bc064807e8a1317cc2f885ef208d141e0df81a689b340ec8a5902e8753278c7da439b80ae00aa152ca6902f62a52041c0830055002e3838507054e0e6c289800b04960264a6f87e88017012426b82a72192002c15284d90ac615542368c810752074c26e84cd129e158c152855509ae0a9c864846d001632041d484d9099a074c288848d0572) (ReplayFast.packedGroup 6 0xb2c1b6826f06ca0d3406882771ef909be3a380b50ade13a433f842f094e132c50a831a8303193c05a837106ee1fe41378623038a0b443e740978ef61de43b8843d0f9e054c14f83710f8a1f9c144851b02260524694849305c606049308381012e0bbc7c84289887a1dc43bd829f095a0dc43b58779017e1f3c0a980b505120a4c0cb849909520f2c33081c521250a4e144843d0ee21dec14f84ad06e21ed43e28709017e054c149839f8f9e02d40e28d611a8e0bd46a7429385ca176433085df0ef61dac3bc83cb0b2a10142059279251a22d42194289887a1dc43bd829f095a02fc3bc876b06e21f143da87e7073e00343d0836d0e121f3c0a980b50b46066424c84a90cc2165493c893f07961404b5f840508160554915828905ca22d42ef84e5086606ac3438a8902ae2e4c2d688f711de0c848698b35167615c45a042898e121d1c96085eb0cc60a24149868120910a263e7878b0e1212c414487c70d32028480a83a1203512b63e781530e7912a63e781530bb24d5c172880a8933217c097801309ba4f7c2ca87ee887f054c55e439fa1ea18841b88153073e159c2b081151a5218ac21f84930b2a14040d6928c892705141c6443f8f9e10fc0ae82d0887f04542b0856706e20db43e78153016a1654202840b2d7e4a340ce84e50332124c4ad882520210e7e0a987fd0e8e1f3c40592c1032e19ea0a4c149028a34a2014c029068b054c2618344805302d40144345916a0d149ef429f853e02d43fc82cf06d103463e78197016a0e042f280d0853f1dacae387e3073e0a7a137c26f068e1d8a1cfc0b526810a7e05f90f50ef61f9c14f837702a6074419b876b0ee210f43e780b50512523c15f95d7038a00341cf86bf081e126221ecddf052d10ce23489190a2e0f3c21943cd89a23cec26943a1806e17e421f90c2853b01b414e41978a92065a168c67107023bac1778549012d0a760bd8b1e832f0b446c84181871a49840c040bf817e1c5430386050c12174432a83cd06e21f9c1b8836d053a1f3c0a980b505ca283c6dc81970aee0e8493043cd8c12181438a80bf0ef6195c32a82cf0f9e02d41b487f9154e0afc3718977079a13440e286be817f02fc38a86070c0618242e681530f9e02d43bd929909520db41b8829d05121f1425686570caa1f9c10d81992846568c41282bb1b72065c21e44ad86e21f9c1c644a98ef60e140a980bf0c1249e41a18603095212b41b481e11ef912b638a88008953182430287cf068202d41c08549012e0bbc06840bf817e1c543038605016a14dc89b882f0ff102fe0a984a90c0e181405a84ad06ee0db409780bf226d12b60a9812f0952181c25682890e2a17440a980b506d21fe448b86228953181430485d10f9e054c05a81c30ef612a448b8670895312a43e744ada7be0dc2254c65710f1126624c8edb1e023a8c7918ef10b8a376224cc49905ea3c347568de71e96171477e44999d363b5453890d91dad10f69158fcf1f523de476085c5203505560aa806d09ed0e0617a82f109590c6e6bd838104fe0c6a03fc3e500fd0ea6737827b1d310e0672e8e9504f639b21bfc2cf04920ddc1b6879302a602d419981c90e7204ba083c10717750dee601806d167d0c360ce866b224d0b3e09f895081e303c4845806e85033f8c13c8e9084eb37bc70682f31c4d08a6837872c83fb116c35b4139827224a20efc76d254904f6458806d1229032e4a794b7005502b64a786cc80470e045568bc0803302b41668705027a0b3c01185cd03be011c065828100320b22065c0cb0c860b34056870f0fee07f20efc0230b9a0b3409e82cf03be006600c821a83bf077c05686430e1e0b3406587050fee0b240fec38b1419077e38787150e32077c39780cb015a190c16689e90e0a1fdc09e82cf056e0aec0548f050a3a48a4506822914f102b609e80ad03c20b320f2c7930cf9077e1668c97027907761c58932830f1c6438789ee827f1fac065413d8c860b34387881d055e0ac43fb85d70d260514b6281bb031209d42e7802281b315b422840cf838a2a12065c7f7019e036401185cf0c860b3438780cb0392061a065c0230ba2175406c80cb027a1c543a4870f0c2e04fc3b6877d019e168c2e68643059e14542d5804b15022704186413f8e56120c025873b0a1e3d6209ec0cf0196190c16786d9066a21e438c81e5200d033e06580d90b46008c2e885cd0c860b34167830d019e1b640cc882503ba35b47ba87150eda1dcc3be8f852ca604f42e340cf859e03641868643059a051406580230b9a033c00c821b0e2a00644e089f113ba00ecb0640cf8046032c06c86430e1e0b3c18682ab055a194c19889f081970b3c16686430fe2008c307860901b2077c38c8543019e26142ea85cd13a60124510812710ae04741bd868f026a14741868a6503fa0ad410d8a31003228cc09f806d019507f60a781fc861b2b4424c41fd950e291453285511d8e205481641df8392033e16782cd0c86008c06c86090c26183c2ea85cf019e061c28785210f020cd40fe8945055e069a0c3d16725ce09d40d340cf859e0b3432180230fe2036430486130c1e26142f685d50b9e1b9c2a1814522ca0dfc97382750e3211a478a855b0ad6061c39a83a90372490c15a89d32542077c01f830d11ca032c03693b7019e3a22065cb610d22032c5d18e868753))) (q (ReplayFast.packedGroup 6 0xdc4406880f21e62154a0085d31f6a08f41674371800a3e1c1178e8d21fa053c07f8051006a257c2fa809f0396012c1cd8fb52802507c43082ed06e21f2a1cdc005055a0aaa1c0c0051f0e40ec2fa8e8d006a0aac805822d0702388c1bf800501fe3e1c805822d0bea00d4a0f8d8b1c160e261ee92aa870300147c38041080652947da941f2556382a1adc00503ae3b24746809f0d7a40d408084730702388c1c4903b2d2a0d6c81780410736402c11691fb1f6a08fc1cfc5f714fd0e6e02082550bee04fc5664389800a3b2474690350202027c1568fb523f60d9610f83648703001476490351d1a040404f8005206a0e04110837e8703001476491fb06ff0ab47da4377a8023ed21b8c11102550126176804886db18143924369a1964a9c4bd85c086cb1dec8054363800a3cba1abc00507ba0f941e2902e86ab00140e981d715090d36871835506ae115a1a4c005155d0d1e2898148868b00145294343800a36a2068c0d103ff08dc16740d1800a00cc7d98053239240fc2fe80d1029e078464b93c7086a137c1d7820a81a300140688fb300a60bb489a820a81a3001402293550cb207fc06882071372087481f85d10bda262c11b8e21068626347634343800a40b47d9805300660e7485080051f66073481d8fdd0cd202941a182bd207a2724a00886121ae1f2c462847f02221c7419b82e91fe10d0e0028fdd014a40ec33481cd27fe218486b87cb04d2044419b82e90b4d0d060028f2c834f00140d3433d86621fa2053c005014d0c6e19982ce85e70cbc16742f1800a43b2171c169039104960928df705c637ec6f642e3845e279a169cf2111323762168c12b0cd604ca166c03b01520e6a127c24f15450aa625a807724550a9625e84290b1243c48f6935508cd0a762ec85d111a225c214bc455008e266a149c5b912c90a3ea3681be8513182c1374277818a3a32137c6770d65097e29e8178847317442ec8660838f10ac4ea41a3a4c2065e533895a832700e4b204181a326260a0bdc2f31fe5054e38984d0820f145c20c40b5a43e1d2c8934063a54e457c86440298ada15842b3855b06aa114200fd3d31bf21ba42528ee6800b001400f91eb02a60b2a002c1530596054c14b8107003e001401480b5027e1fe40e3875f00c6571c15c8dcb0d2e0dec423817b04be2baa03fc5f300fd054e00283768293144426d8a56824b37dc11686308147440435c4063800a0dc200fc00502a61d1c01487cf016a05240368371003e168c0a28a55033201c48c38389156a4cc407281930a8600345538a3b0d7a1bac0318ce928de028c2798527119633340928167272d049667084f708f5018e3af84d713e604940c083d100c6126c0d14193803e054c0a487eb033106063f0950e803f001405a801f0ff20ddc166401f829202d40368c6b0052052400283770ebe007c03681530fd600340e882a5016a0dc43e7857903024a5caeb8c66830312dc3af85430b4207143a382a90d2e28ec9bc88730da6163426b86492bb21d9422796532d5e3bda0a4cb5d053a041e0028371070a02d409f934105a5007e00f8926800b00143f38148800b2d743f3806d000a0da40834149816a24fc185806d000a0da44ad833d00da1b5c1ca8547112a227486991532b4e13d43e98b6c820f054c049819924c2041a024c1692255001601487bf0f860014024819702921ed411c818106ca0db405a81c90b920e140a9957306c506060c9836d0f9e054c05a818107020d0408b9271059e2f0c4bb42398b46054c13b41b18016201a0a4c19706ca0db43e287bf0686054c15881bb0a1e05220cbc92d000901261678333000a02d40e44005836201245348004809306c43da87c50f7e00a40cb8005059e08dc124800b1baa054c4be82b10092234c1578d548093054c4be8049000a0a244dc87470f9e0d0c137893b054a2f1411c82f11bce3bf47a488591e7d08e67228dd701fe3a820cbc2cf047206c43da87c50f7e00a43e780051dca35146a38eeb1c7e17bc0cb82d11db208f412a871d1daa374430d805305620acc74d8ee901fe19944af85e6832f054c0cb4289868e0a3a11cc7bf0f8606c413f823903b61b541b6423984f608e4534827b03b61f3c1bf87c684730db41a38f0a841b095416741b184721f0c3da87c50f7e1f3c0a98f4b1abe357477382f31e2e06c46c3904d116a0a24106836d09ce4482144c153116a1cd489542398f861ed43e287bf0052054c4dc841d043a3d1c6af8d5d1e7a14241448f23049e08e46f18efb0526011492d829f886a452a149cde300fe3942144cf4b02a626e43e782f11e2e012408b892e84df23342e4927884c7098c37786ed1f3d098e7ca86e91f2d065e1a3898304c506160c28183176906160c28b2283031e9c1d4827904fe3f9a08cc71504ae2542068c0450c12081a05fc607223d025e08a819c80531c543bc8771087a034401480970f861f143da843f06920d1c1b48119017e146c1a2815d1b0d02fe0a9885e812f02fc04b4029812e00a405fc377059500a606880970ef61dac3bc8771087a02fc0a987c30f8a1ed401483690ff900a632f864f00520db41a092590b460d1c0a98747022e217c15f944d270603d49744029873e0db41a483470051034604b865f0c9e1dec3b8843d017e054c3a387cf1016065c0c087c30f8a1ed42a6800d10fa) (q (ReplayFast.packedGroup 6 0xa1c167824d20760ab47da802f2a0e01fc7464001800a123c01780091fbe0d8c000824b049a08dc711903b1f6a272401a940d10d223b40278081205e17cc05940818012013430a89b921f2049c123404f800a00247ef80010496388c11b8fb5005e5034433881310c2435c01a824d139219b421a84d91372115474680a104d2013c15d8ec901fe0c2487e819f029e141a027c00500120c0ca494001800a0d8c336802f00120b3c14c8e8d014216e4132887110ea43a440d804f1c460004040843501a601b44854081800a0d8c0278e230cda002416782991d1a02841328871121a16e401793e71b72268481783dd207617cc1804001800a00bc000803727f640bc7da84032d4d013e002866d00120b3c14c8e8d0142099443a881b005e00d47da82b71d9203fc55f80cc806b001401780090532470c0508e8c805f0014004821d005e00fc01a8ec903a60d8c0748081009e01540488fb502c60ad44574081800a00d47648009043a00bc03c8e8d0102040481a8363059e0a1c7ef886d10ea207c04f80e9033e03b423880eb000a04fc01f81d30392268c26784d102c6094c04288af20760ad453b40eb800a00d47648009043a01e4746808102021ca2074c005006a3b24004821d00f23a34040810101d60d8a040c00506c6087416780351d9200241438fdf10da21d440f80791d1a027c040964301d211cc0cf80ea8103001401a8ec9001208740178363007e36bc6d8804f00aa02440ba8fb4805f00140048081005e01f61438fde805f0014004821d006a3b2403c80811c463a3401780ff00a20294436964310e221d423884731022206c40f90352c0a03a421a819f027e13341ee807d029e084a040c21d059d00d600480350102087400282cf1c460adc7da805301ba3a341588fdf0cda0284132920710e1020610e8078806b0874004803500f30b3c14c4035856e00147468009006a087416782871fbe028481a803f298e015c04a83dd1b5e36c4a018871114e079c53b903b081240bc01b843b075617f4797904302c61da201ac2b7000a002410e8057007e0254207903b27d229da004c0051f0e01e40048081006a388c02b846f000a08746d78db1133e40ec111822d04723ed201ac005044200d206ec0050c3e00d2040c0051f0e0204711800900f20adc1588fb505565034054886110aa078412140b387ca1912040c00500f2015c0048081207609644cf846e8103001403c8081201602cc0048f8703d2191c11f82b11f6a0aac40180a900760374430845510aa064c81741e9800a3e1c2fa80790102402c05981e910a6001415b82b11f6a25547ef4081a7d201e2004c00500f2020471193e90011079e00289be8013001403c8f872016002410f8035856e3ed2004c00500f2020471180571f0e00f401a903b0012214c12c8095059e10244db4009800a00d481d80811c4601e48058f8721e6002416088031f6900260028c0b21e601e47ef82b704b23ed41678008806b001403c80811c46402c05990351f0e17d430c86ed28a200147c381e903da00d44988e8c8167001402b88b90e8e00f408b80b3059a0aaa040c00500f23e1c035803106b6091415b80811f6a402c43f861f0d9e18042ff902f20860d940f382ed224a22e21b2c0051f0e214c8798802848b001481a86bd20765a542fa91da810300141ad80791f0e0adc7da808105623f7a040c00504422554429824527d501eea068867102619b4029808100f6127425a89ba86b7001403c82b104ce0aaa123c7290391090e00285d303d640ec04e902e8473090c80540eb8e52071203cc00500f23b247c38daf1b6203ac711803b04720a2c7ef886d10e242e4874835b206a0ddc1b28fb5048e5294121903b0806402c2fa902f045a00e46f94377800a087411f837686cb00146d78db12802087c111900b0f9240ea1adc00501d6388c03c823905163f7c764886d10ee23fc31f903b10e243a47c3942b000a3b247da8365280108e600286bd01d6388c03c803b1d920b3c11c821d047e096481a96951f6a0dbc33690a11fbd08e600280eb1c4601e47648f87192e2084167820d086a40bc10e823f201600e43008fb52802507c43082ed1172229445a84df154103ae00280791d923e1c01880eb059e281464b821d086a08e41ad8821207640bc2fa861907ca5a0c6174371921e19121adc005043a09047da940110c22154452809d205e1804550804303da137c7704239800a3b2435e90352b36040c2398ab300da297a075c00505163f7c052886d10e221d485c881f0ba640ec11c81eb205e027481a847301d508e6002828b1fbe21b443890b90ba608e481d42458bfe1ddc8214239800a08ac80582211f6a36bc6d8824480f300147648f871d1a0aac1ad80791c46001402880ff013e0ab47da82212802219c409881f21fa03a40a7819f042706fc7974079800a0dc438b82ab1f0e103c12c82ad013201e411c8fb5029e263c02a861f04d60bac1098865110e1dec80588b9043e0caa1b8c00505563e1c81d837104460dfa1b8c00506e240bc81d8e8d05560e0471183e52c2e2034879940106fd0e0600282ab055a00141b8902f073a3e1c81d85f51d1a00d404f81cb1f6a0154a00941f10c20bb442a87cb244a0444106900b1c164f8c45c4371800a40ec1c083711c46100c12a88811e5d0dc60028f87045e) (ReplayFast.packedGroup 6 0x146fe425b800a376a129c005200d091e0028eba848b00146a14243800a3b3211dc0051d8d08e60028eb0842f001471d4213800a0d82107c00506b108360028fda841700147e241eb800a3ae20f4c0051e05079e0028fa4839b00147ee41a3800a39aa0cec0051fc506660028e08832700146e6417b800a3afa0bac0051d4905ae0028e78825b001470941098d1a0002066c6e90019009e0118745004e05ac2414027800a04240118747004e04b406e813f0fce00343f987b3282a033c066810d0392068c0918a8b026a0af40d683df08ae05549e6416b80460bcc013414b80960f1a096c747021211849ef80230e8a1aa434d8935025a0cf4aa5412d804e008c08487b30e8a50543bd81e10d521a6c50b89371331047e0029032822b001453140cf800a033a086c00503160e141af4109800a164401187450f9a1e3c837802701d31d14179872a809f00144e04025800a3caa011c02701d2013c011846127be0c6c0974023800a03a40138119152200949e680dd041a013c35187b30f7a1f9c00686ed0f4a0af415f8a8b021a042408a906106be03dc011410d801a1644007804b1afa105c2ae856b08521e8c84f81550c5238e40b8812e82130c6c09540e9800a013c3de86d90f3e045c0748461061903a60748005009e1a8c0068027004a4f343f98155042e071406640f7800a2aa40818a6281d3001402786d90f7a231a027c0050db2009c2c8804f13f2046407487cd20de1e3c48040e9800a009c027877113f1013e09f8005004e00944f4804f00190096002802701d216e401290ec81d700140008009229627b2012c005004e03a42dc802481d3009c074845527be28140ce40e9800a1b6401382ab01ba1ef422480cd038a0724a36831b118d03760028a9681a70f5408640cd804e02d60028a8481671ea45ad4061a6f6075403088d6813b001400090090dde1b0a041c13f001902066fc86dd054501fe0028d5080fb16e40e2404f8dde0002013c0050d5e0aac013804f000a1d1c4a680d702661d0c0408970809f1d1400289710e621e3c04180050d5e25c43c78791009e009c15580d7025a01f41de807f0e8e253203fc5a3003a052c1ec80f6809f00143f981c500fe25c4398878d009d020e198872a81031e442af8133224e14dc372814707b2234203fc0050d5e0aac01380d70e8a1d0c099407d81ae02d409640278fe61f9c0028115022e4b141658027038a013e002838d1415009e00281170a9a04fc0068113022a1374013801b0b4601244a193bf05c607240b5811d023e06644b189010e820b649ab8125032e0dec4ae8b3d084a2cda024c78705764dea01dc5f50446447201ac11d0105002600289e480070014731827d1f49000649f80050002410401a80050076002474680031f6a0004820810101fe40d47978e2300920a1c12587011fbe40ec15e804f14ee05cc440831107820f742018509003640bc01b807d1146302c1308ac7292501f61d684df061e1bfa027c00500024104380903b0c363f7c02a821110c2435c13083370bc2524a024c0050002223c820403b800a00240009041059e00ec711824b111d00ee00280091d1a000482080ff006b0afc7644009800a0024711803500760b3c027824d0091013e00280091c4600d401d82cf00063ed4805822500a6000482082b31fbe07346d78db11f0e09740188621057a0afc76480a502064ffc81a886110ce027442a902f1f8e0e743009043100a58fc302811105da22e485f8747273622cc0f1403b800a000c7da900b044a014c14c8f870416218442a8a8f03d60bb470588b9205e13b445a4035800a00247118363000241041598fdf00063ed40178f870076088412b82cf057e1ddc7649043006a083a01dc0050012388c0178f8700063ed481d803b0093325c00280091c46000c7da8001208210d415f8ec909b2040c22a903480773b7c2e9402f849201e2004c00500024104382800506c6000c7da8009000a0a647c3803b000241041598fdf1b5e36c415f8ec9005e1dcc8218035041e088c12d903a806b00147c3804902f500be0028f872016087c10790d91c1622e419b90e2801300140049035000241040018fb5059e0afc10e824b04b23b247c3903b00aa17d430d821110d223b400684b50c89002603580bd0002123c087882d12561bd40064003800a000415c90408003000401a81ff001100060028fb5006a0b3c002807d009e388c0009035005e0024126903b20aa0f9c03f8ec906de47ec2df800308e901fe0028001206a013c7118009049a40ec1f3807d00fe362c746407f800a00d4004807d009e388c0009035049a415481d8893205e01344c6407d800a013c7118035000240d4004810502063a3476480451319013e01a804f001100d6002802f001200d4746807d050e03747ef866d0142099415b887128263ed203ec005006a3a340009035005e002435e8ec9013e11cc08081091f6a01fc71180512c8601f203fc1d3007e08ec1cf403585320022000c0050012000414380351c46013e12582ce806b00140048001055a3ed414382cf049a40ec01a902f052e013430a8e8d00fe0d5c027407f800a00240008287006a40bc14b8e8d055a3ed4017843505623b2407f85dd13ad013e00282b11b1603fc7644035800a00240008287059e093481d82ad1f6a0a7c00280090002))))) (q (q (q (ReplayFast.packedGroup 6 0x19e427c800c842b027464b84550c2a26e47bd81d3027e01ec07b8a410e8a1cfc89787f9117e22ec41e87db055e1a0204ec9b9027e432404e874b01ed0276864865913720bb464b8455008e117c21286150f5e00bc7bd813f059e087449f807b0606428439b898d042a003425a82fd09f20274003811f05e60f9c15e8051041e0d944a98328842b1f7425040f780f6052c07b4207800213e415985e90dde17b20cbc2b301c1052e4c2804d0c2a092412693d5080a1e4434b891281ef2614124824d1482028a070c3af04fe0e6a051d13f0ff101ee03d813f01c21adc1d88659098e24fc22985710c1a1acc33983bf08ba052c26b93f1014600340cb84b50356132c0df8127040d03863f3813f127e052c03d84c70c1a003407b8553032e0384b2e82150cea26e414785f0842b049c3f981c8832f114c1d882150cb103de09f87c1029601ec26380f70fe61d44093893f03920d542b884272d5d03de15d84d70c1a26e401180f70af6597486e87f3019e062c0cb44518b7202d2147c1150da216e4971414b80f604fc263860d0562516c22983b10cb224fc10a800c80f7183403d814a842b12d400386d1096a0f9a0f3c1e704f212b203dc07b08a6529a101c93f25c6068e2dc855281ef129ca05827927ed01ee2cc807b08ba183409f8291089a12e4263893f059e15c49f886992202075c33b865080f716641da844d08ba04fc263860d040624fc1678571043a03dc15f82b1056e06ac32284cb0be206fc082814f03460e04256803100f503de49f8571059e0a4410a826f01ee132a10ac5610ace009c0eb845111b20854147450d85761f6a101c60d0b320ed4101824d0a1a09248e48e5a8da3040c07f82d8852315942af82908d331a6406e91008ca3144426d86510835166609f84c70c1a038435b965d28b64a9c33a84cb259a00343f9874c898f118426385990e221c2c50845998d6e286c4d2899d1279131e36884d70b321184023860d0a2e0f4409f86b7133a1f04468925a8833106432c44258aba50544d6439391a21644202413d8fe604f2148c56d14a103ae263865881a325d44108c97086a0e4c2f680eb0c51011609f800b005e0a640228701000220844da829101561c1c15e86ff06360c4406884248e0f26340d385b90cce0712380c1fd08b62adc9e087b324b51bfe37483c1074221641ef46fb9222127237ac70d0ff11b963ed87f88dbb1d7c3fc41eb887a19bc0f546d7801a2c243458b108dab3dec2d546d38ef616aa23ac47504a60f8418846cf87820f7c1f283bc8d9b099420e83e509350cee26b833a8cc71e0c3314087810e1962365c29b08d11b061e786588a7314e432c45298a52335c55884b719b11afe5e9806d16511ae60ec81d709d6141c4c446a3a032087c7dc46a1974201b4673469b823a048c015422f837a5472100d3d3045e080234cc9b9054e505488046978a7e5a5a153c4d7054e43221a4c3490d27105c32c4691811e1962347d15f0cb11a263a88e388d0f12d433fc429259a196233ec58923f919ee31e83408ce316e4003466b8c7a047a334c8e30915199e5188a2e8cc71a0c20246618596213a32ec683055519665c88c628caf18f425a95868ca716e412d464f9702128c5c341fd8e1a07f2173c14305cd11ce27385e908e60b82144c2891c2e09ba325c7bd051116a62b787b70b51060643e8935124d00160028180853b001414e4277800a09da323c0051411191600287a484eb001413a4187800a061a321c005120519060028a7a8b4f00142d34229800a08a218bc005062d0a0600282808baf00142eb463f800a1a4a318c00513e118be0028a908c5700143334629800a27fa311c00513f517fe00289a885c3001417045f7800a281a2fac00511d117c60028aa889e3001427845ef800a2a7a2f6c00513f117a600289e889df001427745e7800a287a2f2c005149117860028a4c8bbf001462445dd800a26ca2e9c00512e10ee600283b88b9f00144f745c9800a22421a8c00506a1171e00288888b7f001454145bd800a24022d5c00510fd16560028a2c86cf00141b3457b800a2a2a2bbc005154915c60028a468aa700143bf4551800a479a28cc0050a31152600290708a8f0014788451b800a1e7a284c005235d141e002888a8a03001447c44bf800a12fa27cc0052d2913de002906e89eb00147a144eb800a5542274c00528a5139e00289f689b300147fa44cd800a154a265c0052799130e00293ce896300149cd44ad800a398a254c0051ea5129e0028d36894b00146bb449d800a3a2a24dc0051f6512660028e9089270014743447b800a3b0a23ac005200911be002901e887f001470e443d800a3f6221dc0051fdd10ce0028f28884b0014816441d800a3eba205c0052055101600287cc87cf001476243df800a40c21ecc005206d0f060028e24877b001481e43af800a3a3a1d6c0051d950ea60028f30874300147db439f800a3d9a1cdc0051f110e360028f5e8703001472c437f800a3e02155c00505550dee0028dee86ef0014739436f800a36aa1b2c00520410d8e0028e0c86c30014695435f800a354a1aec0051a590d6e002835e86b300141ae4357800a350218dc0051c410c460029008861b00147134309800a3e2a179c0051f610b660028e88859b00146e242c1800a392214fc0051f050a5e0028eb484cb) (q (ReplayFast.packedGroup 6 0x2410e940c814300bc01d8001069217b424786e9062e003201dc37b0076000a02ac975069100ee01d8975053d00ee01d8267047100ee081893e800700ec02a80c10006028410a82388143032407b80e101da19dc060803b027e015401780031b8e24fc16780a1020a03fc15682b30c02027414b8357048a05ec1d6825d1006180c4fa80e310c21f0422488551f8e07b412182ef0b5200a412340c981da030401d8055005e24fc16780a101fe032412b823d052e452c11d40f781da000c15685ab0ef6013a076c03b00aa030400182150229030601d80e100aa00bc0018dc705620adc15f82bb0c8a15ec49f82cf01920874060827903ce10f48a5940d0c0215dc430825710aa22943218fc703da2a8414082ed05de137c26187bd1071030610e80c901823d346e3837f071a12a41ce866d00a6187c8a5940d0aee2184432825721ae22943e588870c8609a4088833706720e7c07b807501da231438d82e905da0caa07bc3ab01db17f48718308807703b410b82b701da085c017849300060e0402a84ad044203dc24e83e5057e0ebc01d940c81ef01540018381095a088402980ed042e00bc24986011b8e0afc1d7861f0422218442a81ed059e095c0b58fc701ed03b6017849300060e0430080e1027e01546e382cf043a03b432c83e5093a180c30e8257095a05ac0a9941f075e0acc0cbc9c7004e28f20a9c2f501ef0bbc24c8ddd06ed03b616783dd0cbe0b3c10e8055005e124c00183810c02127407688a3115643cc48788e7095a0ae418083ae81db038402a802f0006371c09f8493070224fc167849d01da126430586d101ca30bc21a965d0dfa19d410140ed843a180407681ed10b622ac61784350d6e1e848b840ed843a0bd40b5823d095a4fd401dc86911da00ea070c055005e000c6e38001055603dc07685cf07c6054c15881b101c1054e00082ab02a6041428288a711aa0f8c21c965b032d03b6001805501da0aac49f80ff02a70ac431140ed81da00bc001800101ee04fc02a819902a60f740cf40e18c4601441c082ab00020ab415984ad01c2088417b940c833f0e041558001059e087412082b3056212b4070862300a60ca44cb940c82a704fc0cc80ed00060aac017893f02a6473415782b3056219a42ad85530a3e06ec0e241998006067c15540ed800600041558199005e000c02a8001055604fc15680ec81ef124c13f837e80f700bc388870b0691000e001805503fe12b40178493059e0874126849d11ce0f9430d85f320f5000e02a81ff0006099407b802f05b21b34017893f00ee0304147807b0476073415f82bb05fa1b3a147c02f127e03041f288e7014211ec430843d057e0aec86b828f0d9d0b66167821d127e032416c841d052e126c2f982bf185e0e84455861906e10b66167821d127e030416c807b0476073415f82bb077a0bf6336940d10c2435c13488090b4d0b6649f80c90182239c8a58861014211ec86b843d057e0aec1ef828f88de19b44048269067210ea132c055042b03fc49f40f7849a27f2001c05503fe00bc07b800100060d2409f821501db03b416782b3056209941d78217093a12b4374805106510996158893f00f603fc42c8296842b000c0cfc00103330d5449f40ed8926028649f80ff056211ea03dc93f01fe0ac411d400381ee00bc00080a103fe000c02a885900f50286249827d087901ee0e6827d09390156166807b033202842f88647059e087412682370636099430d805503260afc15d83c10cda431443090d704d220242ef405580f617c4167824d063608dc132861b005e10fc2f98249025a087416681990142073c323839d006e42b402a886121661f2c07683c1057a20241b185df0ffe472418640eda1ae073c017843f073a19b423f88c505ae20241b1407b805e10fc166803706ba0d8410a82b10cee064c03d80e305660ab41e08265127e0b3c080821d049a095c003837b025a1804a0f82f505de0c341a6836280f70b3c10e802f087e0c6c2f98215059a0ac40c9809f006e24fc0648553055a099403d8861114a0eac1ee802f06921c4418d821d055a099403d8867103e0ac40c980550b72134423880ed033e071210ac2cd005e00041568265042a0c6c167821d05660ac437f819300aa244210ac27f06f603de12682ce80f70ac49fa8192805f01ec000893f059e00bc07b828f059a191c13f837b046e0852147c0f7005e01ec147836505fa0b642dc82c086cb03dc017893f00f600041aac2ad042b0acc1588553042a0d52147c93f020a0a3c07b802f127e0ac42a983558b720272147c93f020a01ec000827d01ee00bc78585b90c8103de017807b051e0aac09f91c901ed0bf600082cf055608dc001824d127e123c0d88105057e12741d784f909210a3e09f802f059e087449f807b00020ab415982b1042a027414782fd01fe01441d784ad281a218442a83290dd21274126825708020e042fa8fc725561262194c665043a481423884d10cbe1bea17ec02f059e01ec0008623075a0934066823a851f00bc167807b00020b341e0827f06f60934066831a842b06c416683c104ca0dd40c941b18206041410b409d800e1b441f3402f805e325c22a804700f6428449f86290bd2040c4c684e6805f325c22a845f027e011c03d8f7b005e26e4212809d12f6085453785b7225e06c40e98781117e) (ReplayFast.packedGroup 6 0x4f5432490cb011e4a94b36408f808202640668615254e432c9ea8127011e1922066d113019903461359618819b0264066812705ba03442aa85650809034604c815f0fe6026402080cd024e0f0c0478407010a2174700813f109e505406894e30e6605cc77b40cd8132380400280cd0d3a1aac16e853702da03e2066ce0101ee03849b880cd055503de04c8041080621741e2858f02da174427b85bd0db1038600280e10596592a070c005008200843a3809907ee04cc0b6815f0b1e46ac26685e50b81026606e809910de484a06ec0050595026600280dd0596026206ec0dd0082101c07085550b1e4f543a7810d04aa505408c40e1880e505407b80dd0082001407090f90e9e101427b8565022204dc08cc76d1501045613182231f761ba47de41118e9e04368d6831c820f1a8c7c940e181ee03742d787510f261e3c39580f70b5e46ac26b8407282a09543c88041021a038207bc041000a1a7435582dd225a135c29980f7282a041c086832f01c1043600e82552425041e16e912d1c02041a07bd12d07ee100c02080050d564f5416e87bd0a661d1c00286a50d561a7407b888d14d9041e29980050d561a7407c41058a3617249a840f98e86244a07bc59d0aba157c2b0859f284a2962070c93515010376002829b2196010430a93d5254e38043a18533080a1e4406e824f12250376187891281b31ecc51b40c187c20f9400340a78352029a014c64d11a1001609f8029000a02940604005800a00a406e40c1804e325a002c029000a03040134005800a03064bf8002814f06ac0d688ae800b00a400280e10fe6325c26784ca811309540014029814e0b3c044867705620abc15682b303ae001407087f30182134426786a9126a0524a5581d70cee1aa449a84530a7e22b43a088d10a9a396c0148255020e115a060c0c101d2168c4bb866701b203b628a81b4819303247aa82250ef63de2064c22b04421dec7d44089814a038453485cf000a0b3c14984d10192175a002c005059e038404487f301da023400140ed992e0b3c26980ed0142132a076c2b3055e0ac49c780e9838a0092071c09b0681029e1678259000500160448005014e325c07080a509961fcc26940dd814a0aaa053c0050112038464b80a7134a267407184cb01ba1304067908f0f661ef448e810d2d7e03a43b685bd12b1038e04480a7133a0f3c2cf80c10016038c30786fd2cba4374b1a80f911b9029e0448c97059e001405082aa800b02242cf80c103ae0acc15782b1086e03b42b18569000a496c07b8405020a029c83b863e814f0384060925b080a04142e78685014d041618289b081ef03b42b480890ac60abc002842f0ad60ac415994dd01ee122c1678105000613bc04791ac820b1fcc1e640f781da15a4157800513060f5c08b84be81db0ac415782ad0566075c2cf80c1091a14441eb80ed0f66052c2b740ed820a0ac415980a50112325c14994a28113167c06080ed0852560c08a84bd02220acc15682af056257ac246851d0a220f5404490a1086e04640a980f72399054e07686a911a2237c0a5c8d912dd0466076863f0d52234408c88de81130b3c25e8429018200440f28f3b0fca052c08c84050a121dcc12e89cf0112175a08cc0ed0231052e00881e501da03044ea8119915a00a4b17411588520414088c0a5004d041615982b1091103860708659127e040e25a808281ef052c8648751137103b60e981d7004d0386070813f2b061fcc0aa800c81c70f3c2cf82cf01c6092c12683690a1e425a070c7f301c10346068893e81c70b3c125824d082d0306060858b0b22038649f813f01a314a4295800d00da1f6437540cd827e003415984f88193023c00140c18f82164464b858b0aae02940c385cf0556133c15882b32945029616780a18496000a03ed0730cb101ee260865880ab0e2cb62850105862a9a029c49f18cd01462a08658808b01b41b98b131c9e3372021c4af094631fa01dc6250c42122a01ac33120d100ce3b8877b090500c64ab8658805f022401a40098ae648fa001c13f001a0024001802f1ef60d241678237043a0112004c009057200c4001800905661c0c0198629127e0b3c15f84e7020617a40d38c97004e16e43fc86e313bd00ce30181968063000c01780d1069100260048a6900050026001802f0066002401d83c107be010c3008031059e325c10e8241086a116c1d083d900a60f8c3ba4043805e002402a800280770024001802f007601541ae836100f60144001403b801200bc01d83490c0600cc03d800300860b3c120807d0142325c21a8463004e2064a1c84a50522078a050c26707cd01f649f810306de0d0c028c1e1192e02ac23180271399010e2058043127e040c4c6847a807700244ba8002801300cc001802f000218a4170827b006210f41ce803b0e32099c2738051001203340e64009834e139c167821d000209ec2fd82e10cca072c08c82410bee002430f93fb283e218417682ef05ea23143a3820b033a1c6c021811721c601f490a873a8077000413d802f0c5210f4106843903d60adc40c8008806700bc1bd837f07360e341ce80330cda073c01d80010bf2028406085e913860874120800900a6187c9fd886121ae231438d80c909ce029423f87cb066e0b5c08882eb073d0326133800281830004282866f114608e487982b7059e))) (q (ReplayFast.packedGroup 6 0x4d415a8085035601a20e1c085005503be09080090a7a06f40a292e70dce0cc408e80ef0de2048cb5284410ad6272c15e80ca833709ac05941219d3a002207ac2b10555024e03b867080e316ec01284b50a710026004809309fe03d40368070818704fc3fc400980da00246354071985a4de4635400981ea149404984ff0bb602cc061819b00e234bc3938009074e048c49f8331038a0484042813f001a12dc01281b301561fe2090c3310e8e01441b592a50832172c0f681cd0241066e3aa80f520a623d449288fb105a23cc8f280710a4e04fc49f800d096e07140cd8025109e1fd41f580e506c9069626e85630ace292c015419b812613fc09f82cb001a1a3406284b500020b040fe802481ef051492540938fce1d54049874501ee2b04147819a81ef03d43aa857f0126030c19887470fe200343a285430386221407b868304c6093c14b891303c618cca3a40f781261d5407a905311de434c2bf87f1001a12ac07b817d0e8a2324855806d0aa20564161837925d606947ab850301ca31c43eb836f0d7a014c24692bb0d81070e3aa819b81660c4c07a857f260203da00bc745000a0a7413d872b0f2207e400b891282b3155c2b484048127024c07a90531a5e23c43938837123602cc1478ac102b205f407b415981ea149499d893e8187030c0cf4137828e0caa07ac75500da03d409f800d123620dc4788136829301b444140f58166052463440c382b20b3c0a7875500e2070c0ac884f127e434447d882d01ea04fc00684b7021e030c012926f081a053c12d82db042e06cc21983410be60eac4518c0b092a0cdc135826103d10566165875521a223c4002800309fe01ac0cd82cd01660524271815901ed0b3686888f1106e15e44e2893e832712d401240f580e624fa077c33101ea03bc31b811d12cd02be1668101032502ae3af91410f02323c0d3407980f21fb40e481c50716000c5218931015628c203cc93f192e29a41678005015e07243fc87190e1e1c14001807912621a442f4959b08e612cc37940af800624fc64b87f70b6e16e42c4859d14d20b3c03c8a4304b208fc12a8931004202bc0559271192e0d142b783930a3a1d743b08767090e427c18e872b06a60b221c9c00509fe003434686c70f0216a40004345801a144c288862b0d8e1184149823b096a0d121c6c05f01f90e0622989bc86ff143c28f823a86f718844314377861a1b0497e43758cfa1fe21b9c1ab0ede08f21b8c507041e02ca1b7c6c525390c660f1831886d30d346f043658dce18f432b82472b121bda191c3230d850d8e11d808f04790d8629c80e10b750c36214830c86bb1b0407d823b047a01041d141ef83de22dc1f7435788521b0492681be86ab09fc00043518352148a1a7c05b01290d3603b84b50ce10d2e3488002869308549ef433b8ede148c04a820a86731af433f432f8d4e0032195c1ab0a450ca60fc81e70c2d0c660d4823a862f1b04245430f847a2b2c11c430d8d82121a064c0c907d10c262ce833a840301ac10041818e8e060213ec27d21990c161768758860313841a840098a4a0022148c55905210bf6128839285ef1d7429642f589d60ee2177c25109e907f600281fc853b001414e415b82b64a92137c00504dd0ba600284e485c300142ee42d984a2363216bc00513e905de0028176858700144c04297800a22a2149c0050d6501e61258078851f00143984281800a25a213fc0050d6d09ee00285d284f300142f14269800a28aa133c00512090996002834a84c7001434e4251800a1aba127c0050d5502561ee8094848f0f74268424587ba0f1a121c3dd078508f620d86588477104c32c4239882a196211bc4bb0cb108962008658842f100c32c421587621962109c3b50cb108461fd865884170fdc32c420387ea19620ffc3f30cb107b632d8658811b023432c41eb876e19620f3c3b30cb107961dd865883c7193432c41e187fa19620e7c4110cb1073632a865883970fe432c41b5881219620d9c40f0cb106b61ff8658810b021432c408b811619620d5c3d30cb106a61e88658834f14fc32c419f95ea2bca0cecb0b00da2b6a0cccabb1625065e50e806d1321061e25181b282ab00142f2415387aa572a0a5c26b04250526041806d029200149ef8743074e1cc46328575095623c4931893e829305240a586e723bd052e1c3875f09d6575c227814b22b61b2432c414b8b4a15e43a68c788293169407b4137947224fa08cc51129c904463388552821b197c32c40f98992196207bc06d069e293a070c4c50cb1026615984368053023c0e9804d0c2a0a9c95390cb27aa0264014874301c25aec2a680cd061e09443a187f10fe614cc07b888d0631033600288d1019903860268029061e09443f887f32196023c07080f78a2e167c26796bc81c30014026861527aa4a9c3a184f700520c3c12881d30bca02648658533011e03841f9888d0b810336454840480534a9c3a180cd009a00a493a90f08053013430a93d5019a432c0e98005060600a420285e50c9a153a014d0cb019a18540e98028819b074c30a92a7009a4f54865853301990386002853303a644bc2a78303273d033600287430bca1e0204cd2a7024e013430a93d50c9249d404c81692226013430a93d503a600142f287e881334a9c093804d0c2a4f543248333254e444c093804d0c2a) (q (ReplayFast.packedGroup 6 0x1574223842b0bd606a438f87670ee2148c20c82e7007e01641258090818b01242c88251000a275405cc2cb2971024e2c882510ac60a9c236406d80921ec43f9809300da2a3426e93e280eb012403a809382364f8a03ac04900ea1e4cb0c4075ab721fc43f98f3b048d01b62d181c506bd01263a3829d051e0b9201ac023000a0342005c3870b290026005854b0011002e004893f00160314001806b006a1fdc00684b51a4100d60058035027e012201ac00b000600d4004858906c206fc34882ce80d3022c0e140158a3e058c11e400b8016005449f8035001201b43f687f318ce13fc418812917ba011609f967d001900ee2158934801700d405c80090b120d840df8167006a02e4004858906c206fc19882cb008a002c3dd828b01aa0a84427893f006a02e4004858906c206fc3fb800d0426079c07080150a721674036811d18ce00ec25189a7000e253406481ab028e0ae410c823d289a1dac6c4400b806a02e4004858906c206fc022821303ce038429c859d00ea047403481d300160a6c235842b085a00ac49a813680eb00d405c80090b120d8419881be80d301d449f80b900120b2c42787f7001a038400a803b80da319c25180e7000e373c15b80c8802b002405c80f1008a031c95380b90d82002403d87f70a7201a4049823d002a011c0f280f5090e0c5c01d842f056617ac15587f3298503d600487f7057e0ac4242806f85561fcca664069a54e0b7403493a501e901a6360800900f6121c18b843105664dc41554045801202e429c80450b3a01b4037806900f61b0411c823b01e2297450c808b027a121c2ab85632a3a1dac4f0413d8b3a253c26e814321f503c6360807b061a0afc1414069827e0034036806909fe319c078806f027e003449f806d006a02e4004806909fe20c42c48c67094614e407083190fda161406389a717aa2f7426a87850d8a04f41508a6b08ca107c2158849117e07f40c2413d8172002429c80e10632162401a806d08d2119c34f86ad083e241c0c2884881e324fc0be819101e104ee1458299004d01be03a8009017214e449f81290fee01ec360800d047208ec257806b277220b449580090fee24fc319800d095e1be4345806e825324fc35a8052818f02e4022893f006a002403680c7024e38e40df8ae50ea20f24347813f0dae01ec52e8aab1615031e05c8045127e00d4004806d042a049c0df8ae514ba0f2435a807b033902e6165893f109e01dc05c8035024e06fc09e40b980ea002403782cb01e202e449f80c7158102e649f80090fee02e2063c84f00ee05f400487f70b12003425a819100a612f496f80c681e30e4400440c7800e025406b80f0808b01d4022893f0252031c2c1817d027620cc7254045927e04a40638583086a00d40a781bf001201b40a08c670fda1fcc24b842109fe009407c800d008a4c9c3c283a5118105063fb807b001a12bc0124129806a053c0df800900da14ec09488312a3e319c03a884d127d04f616d825a825300d4004814f037e1a3c5604121870e02ca078c42924161ab423380410489024e29c86c1061d01d601a8a4e80df1fcc27f4035806a24fa024c009027a0d5201ac00902421b9c0248035027a09fc64b8276806b0124560812100de002401a853900ea13fc69f80b310a2179c3ce879b070a024c27594cf060e38e40f5891303c622ca03ac121006a12bc0048075074e1a24037885080eb031c2c1800900da0a040598183233221044618835088604a4633406f80922b0403a80c7024212bc2bf84d5001200d429c804900da050405981831a7e01bc07884ff10762104393858b118624940a48c6701f601ec36083630916121c31986bd2b1a05620a4c4210846198c222414182420a0451d84fe8253107c07d807c806b00d4024885102822b0201ac1490e4e04840248035001238e409480090a62161c4de875b0596213c16d863d00ee0da20a4c0490242061c05980090fe6060c27f88e10f1205243d689471086466456041498dce05220c3c2cb024212d402480350dce002442782db00ee001c4e585b91695024e1c285948093048401a8049030e062c25a82cb0012213c16d8092831712d400180c500d634820c3c00903da07e4070853900d213fc01a81210b3a1fb44288261049e0e9c0f3826303160e142f3836709d61e6c459893503c6061a131c06d04c620fc46d859315e5098e45080b2849f048403484ff00121fb40f681f910a2098426a806d049e02cca7a818323a600242c480e10b0a01b441d884512921eac34191ed08ca319c20f8597070509863fd87850625093e0c5800901c214e418c858903fa1a7c35682f7070a14620fec72f08ca13a42158907039a0ca20fcc2151c7107b60f6806d0e9631a20f6c7270012038429c806909fe00d42ce87490e7e1d9c3b880751526264c059818783160e142f385190aca0c640d4837304260b2c077c091047901d601a875680d31fcc004404980121fcc004867d097a014c02480090b120d8427f8121096a00d43ab80690c7a213c18987850d8a348c1654069862614bc03a818680931fb40044035801206f4034925701c214f40908747065a213c31e8123001206f478a85670e8e01240a292e70056002429e859d006a1dbc3b5834080d301b44ec8145001206f497380ef00d2003c34d40698092051497389450056) (ReplayFast.packedGroup 6 0x6400a8217044a012c04c81ff035a04fc15c82b7055a0ad41b88117013646b409581eb042a13b417d84cf2c6a244a04dc15b1bba1e0419e81612c360d7c2914099a7a608046e940198032026c00a81c50196012c0538243048a11542ea80990555032e04d80cb077e02ea065c09b0176029c00c809b038a005422a82ab03ae026609f82b1048e0abc04c40198196005402580a70032115413682aa8033026c3fa80150031032e02580a70136005405d8455088e0aac0eb82cb055a0ac4159813f109e0034123863d0b3e032caf5815302324aa408980950a3a02fc9e940bb827e1fd2053c60d0701026e74e893f002a123c05382cb0dce213c31e8077013602ec18d860710c6189c36940bb909e18f47008340813719c4700809a814f123c00a845308aa0aac165884f00ee0ac408885b90082025416d81470a7a213c31e86e70b3a0d0403f86070795018e37483a8809b07142d180a70add00a68a087f8802b2a7400a802909fe2b0409f800d0d160a6c00040158c2a07c4a70893f002a018c02680dd03e2213c0cf8073064e1b0c0968299298e05ac080817a80c724fc00a81c9050e0a6c0f8801505325054031804d0c2a1a5c15381d305b6024410b876f146e1d8449a875f0d021d9c17e870506e9018e031830306e1018e15d855280771e041018522802b07c4a0a804d0c2a0a9c0e98075017600540ab8217010a059c08e815f0076253419d842d08d61a7c49a401787da13cc1f840158c2a013403a81f1002a005c0ab80e1047a1474a6f833c802f1fdca0a804d054e049c031815d09fa1dac05f401583e2537c0bc856d0ad2055c09f80bb002a074c00b8521028e050c4a6861503a605f406c8225067905f63fc83310fd2078c45d40178c2a013403a82a7002e031419882030145005e30a804d00ea074c198801682f30a640ab813f01761854026807503e250541538179026e537c13d86dc82f350540e9811d005610b42b780b1031224fc0e2855282af1854026817c817704fc2c8858908be156c2ac80bb050e56a415d82bf0dc902ee30a804d0b1a09142c8858900ea505415381d3023a00ac36e8136807704740bc401583e200540ab811d05320a1c01d85570ab6162425885e70576071405d8178807707c40ab811d282a0054153818f02f2179c0e281d3009a00ac143829b0532185403a8127048a11e401d813682f31854026807503a600ac0a3817900d205f6093824482f353840bc416d926a1dba0abc015127e07c40ab884f0bce06fc12d8073033d055e00a81f105b6085c0da829905360a1c519835b027e003415e84f882a306fc34740ef926a148a00ac13f02da18540e988b302ae06a42b6855903e2505402682a702a21a3c29c848103c60dcc291801501dd05be25b84a30de505463c9815082db055c3c9879901d603843fc4157827e1854026824502ae07c43c9879929c21d2c3fc884f001a24fc03b84b50ca6019a0abc1f10c2a0134122812705b505560ae81c08013002435c414f801255a20a4c0090c9d0506004827c827b0024425413b80122092098c00902ad04be0048978825300244ad40f580124daa073c00915b903760048b5c81a7183414940d1899e008c36e40c785620afc16586450c5e1bb426540c58ff2069c83e40b9842a08ea049c13f001a008c0498097821213fa049c009127e035c42789630b9a081409f800d00461d8404981e30c4a1dc43bd82a90bde51040b740938ec224fc09f884f0046173400685d9012606a40d38319047a08543a993d10f01024e31e84b5023d008e3f8802280db001409d403f9c2a03fc760403583920092011c0090046258c01a87f3001a164412880050e8e24fc01f829d04f608a43c8806d025e07240c9834880db0ccc0c081f50a3500fe002806d08fa00fa036c03504a21d1c17782e905b249e409792990096158c2ae842b02b2150c01587410ece0e240a18350804700244b180350fe61f9c2c882510e8e213c03682ef05d20b6406c920b24f24a64878804b02b2142401580230ee6045c05c800080db00d4128800500da09ec39790f1007d01b6004800501ae586c42789630fce164412887430f621dcc3b894e7116a025c0008023232e02e201fc28b004500d6002803f0fe20a1c00480dd109e258c036803f006a1f9c12880050fe61dcc3b88001017208dc1458092817302e415984d88173002400681570dd20c8418840938b2209441238389260901d60288537048901b6004806d0692069c4b1827b007e00d4002828b050e0b8428d821303fe1db403a406d81ba00fc01a8005127e0024427896300ee0a1c28d827502da0b6a01fc591000a1d1c013803f01260a7413d879100da07d43f987f10e8e0334123815510fa034a036c59104a2009c049815900d9024e01f80270b22094404994e721e211b438c84290fe6091a049c0270c26024c01f800503e609142c882510fe61fc4123842908fa11b2049c535004e00143a18a9d226d00fe0d3803e80eb04c48a1403f804e09440028747007e0a7413d81590f2201d40fa887d0492244a03ac59104a2009c036c9d5000a081487882990d7500fe013859104a200143a3803f0e82071c05c403f8ee2009c0d4806d009a00fc20c406d804e001405c40498352450a01ac075034e01b401a804880db031403680930092184c03a871f0e8e)))) (q (q (ReplayFast.packedGroup 6 0x1de41e5404b802a1b2a021c2b3055e1b92020c5550ac6119a013c4db03c61d1c2f5400f804e010c49f82cb027e010402582b100b203c43478015001a0064427800f055602a402b86d30101003e021893f059604fc00780410096009c02c80f1001a01942518197002a213c0f3868f0b3a1a7c49a806f0da60b2c00780410096009c2ce893f027e010c02c868f03ce03c400680650946065c34f8015126a01bc03ac04f109d01be0da820b298e0d1c4f040658596213c021893f027e003c020804b0562009c02c81e70d1e14e400a859d00ca0aac34f806f036a531c0b18747126a0d1c19d406f802a0b2c42780410032029a032c027008624fc165813f0082012c02c80f10d1e005400c82a10152029c02bc05710f606f407e406180ae025202cc00d01ca0e9c42784b507d6209c03b863d23ca005a021c04b0562003c00a8043137a183464282aa8087009c02582b10082003c09f82cb127e006400a80590a721674006884f0086018415180570122023c9d282ab2af20f242c387d5037a02c407e4061801a010c42781b5014d0166013804b0562003c09f8019002a03cc360848501b601ba013c13f001a24fc00c8027096a12bc25184b7008f1bac33f86f2804f012c15d800f0032009c2d08059008e0d0c03087db0f2e1d1c00f84fd035e0552030c0190096009c02c8343008e010400782cb002a168442781c503920a8c0d780750ebe0cea023c13f001a00643068046804f04fc3fc804b05620b2c00a80410032009c04780be80970064032804b00c203a202cc0190049012e032813f001a24fc00c80930596003c06f8059027e03e403280410032005401280ff2c1a1d1c42788af0716012a07fc01500320b2c007804100ca037c09f80f9004a03fc006404b801a041c08a804b0ff103fe42781c902e6021431e810680b301640a2809081f3168c30381b527b2218c16d84d7028a13f206fc01900c201041658015017f001c064884e812712d425184b7062e1bca032c041001e04fc00682cb003200542ce80930232122c1ea8ad309120c5cacd850b0a3e14742d98569085e090c4de80bf067601943588081109d024e00a801905960104030884f014e037c07c82cb003204fc00682a109f2181c0da8e0127b20b6c4318127012503e61658019109e01842ce8041027e03e408080ff1d6e088411180070d2a3b3a080c13f1cca088411180070d2a3a4a07fc0f9059600640308041001e24fc07f8007004a06f416d80910a7206d4427859d020103e61658019109e01842ce8041001e24fc00a8eb31cba03fc0038025037a0b6c0488539036a03e206fc0610b3a010409f800d059624fc00c801501be0b24146828b0cc213e434a8007020a088456741059d6e03fc73240df81be018409f893f00321fb463381311ab22eea06fc66106f2037a080c1050d4636ec0804105845a088c6bc8fa902031db43b740f99f2635bc7aa82270ede1db47bc40df8032018400a829f00320b2c0078061002a01040648007027e003406f84f90d0603e411182f281f33ee437c821f2941037e0da93d90ed6037c04a4061803204fc0068061127d026e25a81510085018625a831700b60032020c2b7003204fc006893f008212d418b805b8946014a020c00f027e0034165801900820a8402d834f036a13e202dc01900820b2c09f82a1000e003400a884f09f20a7c3bd822b04a5011e30384f88083003c1658019008e0d3c0204047856e006400a82ad0556075400782cb008e1174226804100b6082c0d280610abe15849f88d5680c3308402d821b0c5a278401240478032010400a82ad055604fc165804b00b60402020c2b7013a24fa007c13f001a0b2c49f8019002a003c023804100c20adc15682ab013603e4003884f00ee084c3f98101a996086a07cc4b504260c5c021409b803224fc030804700820adc09f800d01360272030c041027e0034165893f00320054030884f014e026e25a84af096e084c37540618fe6010409f800d059624fc00c884f00c2084c25a897280c3005400c893f059601844278041008e026c053c0c9000d026e09f800d096a010c1018317090a0ac4a6682aa80c304fc00682cb127e006400a8061109d0196306861105fd018602082a3096a12bc25b821300861b0411e85390dd5012e128808e803f22f441140198cc200641128217002a007c15c804e803f006404d80f9001a16e40808225042e005400f809b0b7201fc04d85b9056a005408082ad0556011c030804b0032167411281ff042e06b424780a71be23c743b6852300ca4d82053c09b0b720ad400a8101055a0aac02380610032012c2ce822503fe085c0d6810524c2083c05385230eda096c169822b132904163f6809a82030b2c4278019013624fc1128217002a0a8402782b70345029e03292b880c70d0403180008097026c165801901c2089410b81ad002a041402580a7109e1674092825f254a594c2e68100814f026c00c8217020a012c2ce81ff03be05c2025c4dd09ae227c025813305da029a082c5b901350406025911326b6049c2e486d881b30bb4082409b81361982065ca310ad615b424684cf004e1b92053c3310db1026e0258019044a07fc10b81ad002a026c0e481c505c605742d1812503aa1c6415c82b7055a0ad421b80ed0376133c291856d08a6079c34089348137) (q (ReplayFast.packedGroup 6 0x19c1f3822b0b8a213c12082f28037002400d40138012012c009801b8ee2171c1294013801200ac07480130db21fb4008943900121a7c30180b30ef21dac3b881bf0e8e028c0ae80f9003601049ab402b802200240258013051a1a7c301893f01121de43b5877100461d1c2c4822f060a1b6407c831d0152078c16a884f05b60a1200dc3150c42003a009c00908d200540cd82aa80230944004806d05d2001402582ab0566003a006c539047500260378013002200bc42780d7127e00240708e9d00ee16e4006809504b50036427807704b6213c31e853d0b3a0d0403f96c88013020c026802f0026004406b893f00120254035884f017a123c31e81012bd61af409c86f680130134009801100da0a64145806f005e112c22c80d701aa24fc0068085042200240ea82b5013200ac0e284dd028603141b84009842202140d9806b109e02f4247801b0196372c0048d4906e2059401580c582360312065c84f03660214b06863080370de4087882900350136009801100da0a64037802f08b6112c22c80d7020e24fc085804d0019026615a82b70572032a026c051109e008ca1d8111083206a40d5804d0ee6086c092404d80a210640d581a90a221d7c42787470c2e22ec0269653013104463af80510396078c0e6877b0e8e22ec23b90690a46071426e856703b9042e427807701060404011817f038a096a037c06f034e004c00880e1039200bc427829900da020c22c80d7020e008ca1d875f0216044498a80911a921dba088c099052a1062085c7710ef645542a4406f80260044017884f0532020c06b8107127e01dc16d806f097a072412d406f820216e403787710ef638e42a4406f85b601ba083c01100310416373810a80b31b9c02c40cb8dce032a080c6e7048d03fe37384ce818b1b9c06240fd8dce1b92059c6e706e9002e00580b281d7052c059400d81d60032069c6e701a503e648380b281e71b9c14840f18dce052206fc6e70c95036e373826e81b30cdc27840d18dce09fa067cb4b016502fe17a80b2816b1b9c13c40b18b2a02ca054c38f0165029e3738268814b0cdc09440a38b9602ca04fc6e705ad025e2e180b281270cdc4ed408fab8e02ca044c5010165019625f80b280c713ac05940618dce532a02bc8d90165015625880b280930634059404384e602ca01bc799016500ce1ad80b280530d6405940238dce1fe2010c2df0165007e2d09466802704fc00f80110026003401086ad127e0ac415582cb0c1207ec42780770c7a018418d4021803e0afc008801901c2015c00f80130d5a28d4286401f804204fc014801100261ab400f82ab003228d4019861700861d3c01140338c0a09ec02140298022004c356801f055600642a28a35091e24fc2c484bd08da107c014860504f638e427f8033055e09ac0db80b30fda51fc1ed403398ce31a426a857d055e09ac0db80b3030a2eec3c4859a8053004400986ad001a007c15582b300c5007e00f80218e3216e4008801900261ab42a281c9038a03dc02b401f8026004400c86ad050e10d421982c1000207a401b8140803713fc44d88f52bd20e54635401380220064024801f0042004400c813f0596213c01482bb05620adc15f8055154e0dc43728a3503a21e5414d82eb0036004c019811d0122026202ac13f00421fe2014c13f0042007c00882cb0052091c427800d003e24fc02a81b30aa5015600f8011003210d40ba843305820d0404f863b025d00a6427800d046e10a40a9863d10c60d0200fc13f004207240e281450b46004400c8057071605fc1238051003e1d1c01181d101a201543ed883d09b6148c10881cb00521dcc1998941109e0a547a0804e8053028c0e882cb291e213ca6f8124803f00840e481c50022006402b817f048e01441c581450b461f9c3af8331003e1d1c014817d03961f6c3708522803f00840e483310022006402b87e70ee21cfc1658011004207240e281450032015c1c5817f048e0144427801f107a0ae40e98630803f004400c802100ae1b9451a8747003d015e3fc804980ca008a00fc2510d3e1b9449a8049003d0086017893f0fee038402b84bd004216e43f6884f00ee02241bd800d078216fc09e4089801a01be427863d1771008629e893f0fee003442780e10c7a015c25e85890b3a004400c848f00de1be4341854508da4b6c2b1842b0b72154c78a802080df24fc3fb858901c2015c491886b0a7a0034427863d00ee167400880190b72077c037831f0276097c44f86d9028e050c0918de12caa1d1c01592db053616aa037c84f025a08cc3bd94e10bfd015e02b801100de0b2c2ce80110d3e16d400e80e1007a025200ec01d02d901be2dc807e80af16743fb80e10b12004400c846d0ac601bc01780570b72022202bc15f00ad0226006867b109d01be07082db005f0044165402181fa0e3400e89348023029409f802108b600441678005005e1bd4037834b048e05fc067406f839202d2017c02108b60044228402180220aac03c82f0802301bc002943b055a0b3c09f84530c960044059827100421fe425e8e390b6a022433b82d70c9609a40eb800504ba0a2401e969b0a26152406c802f0db10086229801101660abc1598aa6802304fc3258267059e0cdc00189db04aa0044010872b05a101be09f800d000a025a032c74505c1016613784ca80af) (ReplayFast.packedGroup 6 0x7a018c6bd0dc613ec189401f808623ec8c781430062007c18f8b69072d00f6008884f009e067c185832701ea00f2027c30b109e0084012804b019e05fc052819f064e5552018c11d022e151c36c401185960016002801109fd000e0008003009600643608030809b04140414001800202ea025c083000203fa024c001061d011e000814e808715d40414041800216b201ec1a1010500e67998082806f2484041403599fa020a019c5b1010500be041800100c100ae918808280534da404140278002444a011c68b0105008625b8082803b18f4041401b8dee020a009c6f901050046000808301a20422005c083095e002656080018012004c00d804b00160044004925702ce0074009800100121a4c00782cb057201d200ec0110016002492b8083002624fc00e834d0cc1007600880090016059c92b400b803a002c008c01d01060044004893f004600840748687004d008e008808300461d7c014801b0026002400789eb0fc900a63718027803a020c004893f02de03a200ec083002600040088009127e168c00e8015001e0afc16582b9057a213c076802700461d7c0bf86df02de013c01a86350049009e009801d002a003c165884f05720004027801d0106002433e80130596213c0de8027042616dc00a801b001e0acc155869f0d5a0afc15e80ed0b4600aa00ec0110026002400d8469065e0074011817f127e05bc01a801d0022002400d89eb002611a41978023071603f415f802901ed00760098009003611a4197867d037a0b2c427801d004f24fc16d834c803b004c004801b08d20b2c33e85b7037a1a7c35680410b46000400e869280431f8c011401b80260a8400d8e9d004e004c14c801b0042002415c82cb109e495c000802f02e618c2017c001009d0086009800900363a74150800109f2006c00582bd0041002e74e85890012002c49f40218026008414c800101da0b2c15c884f009e006c2ce80130532035c000800901220b6c02e853906e602e43b687670a91009e004800109f1008615b801b1d3a004c15082990002002416582bf109e2584040401b8106004c150829901ae002449f82cb109e006c0b780e9004207240138051028a004c00080110012008c1c584f906860ae415f801f054628c410580298ab6010a013c93f02de0004004866a8043002449f801301ae0b2c427801b02de009200dc0130596002449f84291532006c25a809512e5006e00483768027002449f80830036000c01080790d1e004c49880268027008403c80128043020c01080b500360b3c0018087011a092c004802f09960164157860d13d600cc02b8065022e00a2019c0090042020c1678003049600bc02c860d13d6132c06f801b011a1a4412a8093016e15241848034805f002400d82cf0006092c0418001018e0c3401080a7010e023412a802f0c5e1bb4322817701560412017c009003624fc16780030496020c00080c7061a008405a8087011a1a4415780db0c1a0dfc457809b0012006c49f82cf0006092c0418001018e009e186816e8043002416780030496020c000820680370b3c0508083127e12d40008009023e020c49f84b50012008400d84ca804324fc16780090042030411f8255074e020c31c84b5043a000415882b3053e0bcc1f384f907b211d401c941f01be171a010c083127e12d401082b301060004004840b09f219dc06940218012132c2f484610815004e0048024801706fc03840018ef60374009800300120004129800700160a7c11586608003004449f8083001210d425b84a3096a0004011816f0dc6011a000c013001224fc01780010016213c05e85ab056e0082000c589004e00241178083127e12d42518001002600bc42787ed00660c3433f82c50daa1782019c6a118361afa017c083127e12d408640278026020c004893f004e213c0178af300e604b419286d90ee2019c25b84b501e231ac1ab868e805f020c013884f00260004004802f04a6001c005822b053d00be49f884f0066002425184b5005e06640ce8339032900ce1938073025900be49f884f096e1fb40e4814d01cd009e00980030595004e12c80110106002449f8013096a0b6c3a3803d02ce495c0598d0101d1004e1678083004e00440098009036a07840178033008211a4301869f0e8e24d47e04033836a00bc167800b000203543b8874700d2036424186d8805f0b3c0058027005e035c3b8917b0a9100be1678083004e00440098009008211a4301869f003b007401e8090805700740484027839e150c16d4021813a06c405740138b3a1684011400b80123dec12682cf00950006041802f0002004c010800b0022008c017862100561b6c0098009127e000425a86c108520b1c058836d00c6167c29c81cd0ed6043407c80270a460a9418086d8801724fc25a80090b42022401b800b02421b8c0ec8055006605bc2b3856b009214e404d87e1026e02fc4a6821308cd010e004856b14d60a84233402f927e000425a80090cfe00ae000805b127d00860cd8013800224fc25a810d059d0006000801300120b3c1268043013e173c00dc0790049004e167824d002200242f484cb0c0601e413280f3016604843ed400180260a6400d86d900021dc418e40018026076414c801b0db200844a682a1000200241a1829f04a60a2c10694150ee21de43b5876f00be))) (q (ReplayFast.packedGroup 4 0x213c03983270ad615a4000800507321b0c44d8829124a066c075810f00260be405e865c802b1b6419f8323002a0cd200cc7f300010056361825701c5001e1c88000800700043f984ff006a0022000c0190392059c002830b004200640e281c90022006c00f80070002000c0f181cd00961b040a285a30ee21dac3a385230aaa136c066817f0185001e42781450b46001c03b8015004a08e40b480271b3a1dac01d40258b460514003884f00ee005400381690e8e0a540648d3303ee0a6408e8e7d026a00fa00ac84f0d2608f400a85110356538c1f4401b8022213c1858021003618cc118822d004a000c6fa402590ae006200dc0190392059c00c81c90022213c2a183210db21d1c0e281450b460c2c010811d0246049c02088ef11ea249400d86bd004a012c00080030d82252c08c81cd2c6a03ba012c84f000e01dc02486c1035624e41c58379062600cc029401f8032150c0e4401986160084012804b00021b0401e8019028a03ec78a81b90ad600b200cc005059600241858a4f0e8e00840128001007a014402586c1008623bc0189489003e01a41858021004a012c527804311de00c447a89252156000401e80510d82001400c84190c6600e4341802309fe013c24680e505760ac4ae995ed06e20c4c0ad808e809f1dc40ac401f89ba) (q (ReplayFast.packedGroup 3 0x13fc3f6853d000a04740048313008a014c03d86c1001a247c018800f015a022c11c400d804600ac00986bd0c66003c006401b803213fc003c0010fda0e6444b9083001200dc1894003800e006427f80010a76000c3198009008a005400d837900c60044427801d00a61f4403d835c8037006427f800900461604b348394802b00a41be949e8007000400c800b033e1fb400d80131256463c00f839706f2248c43589291056000c00280150596213c0398a3f03de08cc11a810f01ca08240ed80bd03360aac164802f00fa013200fc19f000a0c9c3304015800a0b2c00a401b89fe008c00440158002002c0cf80150006) (ReplayFast.packedGroup 2 0x127e0374008884f0032000427f80030206007400386d900ee0012003c321000d001609380470012005c01191e51246004a000c001003213fc00180050016025c527400b8722005400440058016000c427801b0e8e0c8436c80010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38628 : (runProg 6 (evenMask 217) (s38628,get4 s38628 0) p38628).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h64 h72 h74 h78 h87 h88 h91 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3321,Z7730,(R u1 Z3 1)⟩,⟨Z931,(R (R Z4505 u27 27) u91 91),Z931,Z931⟩,⟨Z1875,(R Z5374 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2532 49),Z6801,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z165,Z3559,Z165,Z165⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z4794 u72 72),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2038,(R (R Z5681 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2731,Z6997,Z2731,Z2731⟩⟩,⟨⟨Z357,Z3769,Z357,Z357⟩,⟨(R u74 Z1339 74),(R (R Z5000 u27 27) u91 91),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u43 Z2223 43),Z5792,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2872,(R Z7322 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z627 45),(R (R (R Z4141 u27 27) u78 78) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1588,(R (R Z5150 u78 78) u96 96),Z1588,Z1588⟩,⟨(R u45 Z2337 45),Z6418,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3102 124),(R Z7454 u30 30),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3390,(R Z7770 u30 30),(R u65 Z28 65)⟩,⟨Z992,(R Z4574 u96 96),Z992,Z992⟩,⟨(R u45 Z1892 45),Z5473,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6851 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1137 88),(R (R (R Z4845 u27 27) u72 72) u91 91),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2058,(R (R Z5701 u27 27) u91 91),Z2058,Z2058⟩,⟨Z2772,(R Z7057 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u74 Z495 74),Z3827,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1424,(R Z5062 u78 78),Z1424,Z1424⟩,⟨(R u107 Z2240 107),Z5858,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),(R Z7357 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4207 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5177 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6562,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3158,Z7484,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,(R Z7791 u30 30),(R u65 Z65 65)⟩,⟨(R u88 Z1022 88),Z4706,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1964,Z5603,Z1964,Z1964⟩,⟨(R Z2650 u60 60),(R Z6918 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z250,Z3671,Z250,Z250⟩,⟨(R u87 Z1186 87),(R Z4872 u72 72),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2080,Z5734,Z2080,Z2080⟩,⟨Z2792,Z7131,Z2792,Z2792⟩⟩,⟨⟨(R u43 Z530 43),Z3875,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1493,(R Z5087 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2277 107),(R Z6134 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2983 124),(R Z7383 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4324 u27 27) u91 91),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1778,(R (R Z5251 u27 27) u91 91),Z1778,Z1778⟩,⟨(R u49 Z2492 49),(R Z6715 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3198 128),Z7558,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1063 u23 23),(R (R Z4763 u72 72) u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1988,(R (R Z5662 u27 27) u91 91),Z1988,Z1988⟩,⟨Z2677,Z6949,Z2677,Z2677⟩⟩,⟨⟨(R Z298 u78 78),Z3715,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1287,(R Z4920 u78 78),Z1287,Z1287⟩,⟨Z2176,(R Z5769 u96 96),Z2176,Z2176⟩,⟨(R u87 Z2832 87),(R Z7300 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u74 Z594 74),(R (R (R Z4004 u27 27) u72 72) u91 91),(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1517,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1517,Z1517⟩,⟨(R u109 Z2321 109),(R Z6288 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7417,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z896,(R (R Z4482 u27 27) u91 91),Z896,Z896⟩,⟨Z1849,Z5280,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R Z6774 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3242 128),(R Z7602 u30 30),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3328,(R Z7736 u30 30),(R u1 Z8 1)⟩,⟨Z936,(R (R Z4510 u27 27) u91 91),Z936,Z936⟩,⟨Z1879,(R (R Z5431 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u113 Z2552 113),(R Z6809 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z3589,Z181,Z181⟩,⟨(R u88 Z1123 88),(R Z4812 u72 72),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2046,(R (R Z5686 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2745,(R Z7003 u30 30),Z2745,Z2745⟩⟩,⟨⟨(R Z375 u16 16),Z3793,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1344,(R Z5013 u96 96),Z1344,Z1344⟩,⟨(R u107 Z2227 107),Z5810,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z2877 128),(R Z7327 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4146 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1614,(R (R Z5155 u78 78) u96 96),Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z6434,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3115 45),(R Z7458 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3395,(R Z7774 u30 30),(R u65 Z32 65)⟩,⟨Z999,Z4596,Z999,Z999⟩,⟨(R u109 Z1918 109),Z5504,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),Z6857,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3637,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1141,(R Z4852 u72 72),Z1141,Z1141⟩,⟨Z2062,(R Z5709 u96 96),Z2062,Z2062⟩,⟨Z2777,(R Z7062 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u74 Z505 74),Z3831,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R Z1434 u27 27),(R Z5066 u78 78),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u43 Z2246 43),Z5978,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2952,(R (R Z7363 u16 16) u30 30),Z2952,Z2952⟩⟩,⟨⟨Z751,Z4220,Z751,Z751⟩,⟨Z1742,(R Z5188 u78 78),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R Z6578 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7525,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3462,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u88 Z1026 88),Z4732,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1972,Z5634,Z1972,Z1972⟩,⟨(R Z2654 u60 60),(R (R Z6923 u16 16) u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z263,Z3680,Z263,Z263⟩,⟨(R u87 Z1200 87),(R Z4881 u72 72),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2092,(R Z5754 u96 96),Z2092,Z2092⟩,⟨Z2804,(R Z7141 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z551 107),Z3879,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1498,(R Z5098 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2301 45),(R Z6238 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z2987 124),(R Z7390 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (R Z4421 u27 27) u91 91),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1782,(R (R Z5256 u27 27) u91 91),Z1782,Z1782⟩,⟨(R u49 Z2499 49),Z6725,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3203,Z7586,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z139,Z3506,Z139,Z139⟩,⟨(R Z1068 u23 23),(R (R (R Z4772 u27 27) u72 72) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1992,(R (R (R Z5666 u27 27) u91 91) u96 96),Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z6961,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3739,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1305,(R (R Z4940 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u74 Z2199 74),(R Z5774 u96 96),(R u74 Z2199 74),(R u74 Z2199 74)⟩,⟨Z2841,(R Z7304 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4074 u27 27) u91 91),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1554,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1554,Z1554⟩,⟨(R u109 Z2325 109),Z6310,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3080 124),Z7437,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z905,(R (R Z4489 u27 27) u91 91),Z905,Z905⟩,⟨Z1858,(R (R Z5315 u27 27) u91 91),Z1858,Z1858⟩,⟨(R u113 Z2520 113),Z6779,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u128 Z3292 128),(R Z7688 u30 30),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7742,(R u65 Z20 65)⟩,⟨(R Z960 u27 27),Z4524,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1883,(R (R Z5445 u27 27) u91 91),Z1883,Z1883⟩,⟨(R u113 Z2556 113),Z6837,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3611,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1127,(R Z4837 u72 72),Z1127,Z1127⟩,⟨Z2050,(R (R Z5691 u27 27) u91 91),Z2050,Z2050⟩,⟨Z2754,(R Z7007 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z406,Z3800,Z406,Z406⟩,⟨Z1348,(R Z5019 u96 96),Z1348,Z1348⟩,⟨(R u107 Z2232 107),Z5828,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u88 Z2882 88),(R (R Z7344 u16 16) u30 30),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4162 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5164 u78 78),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z6496,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3139 109),Z7466,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,(R Z7779 u30 30),(R u1 Z38 1)⟩,⟨Z1009,Z4644,Z1009,Z1009⟩,⟨(R u109 Z1931 109),(R (R Z5590 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,Z6870,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z3653,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4860 u72 72) u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2066,(R Z5713 u96 96),Z2066,Z2066⟩,⟨Z2781,(R Z7073 u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z509 74),Z3847,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u124 Z1455 124),(R Z5072 u78 78),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u107 Z2269 107),Z6008,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2965,(R (R Z7367 u16 16) u30 30),Z2965,Z2965⟩⟩,⟨⟨Z758,Z4246,Z758,Z758⟩,⟨Z1768,Z5200,Z1768,Z1768⟩,⟨(R u128 Z2475 128),(R Z6588 u30 30),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨(R u128 Z3185 128),(R Z7533 u30 30),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1030,(R (R Z4752 u72 72) u78 78),Z1030,Z1030⟩,⟨Z1979,(R (R (R Z5653 u27 27) u91 91) u96 96),Z1979,Z1979⟩,⟨Z2664,(R Z6928 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z270,Z3688,Z270,Z270⟩,⟨(R u88 Z1240 88),(R Z4899 u72 72),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2100 u72 72),(R Z5759 u96 96),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2820 87),Z7159,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z573,Z3884,Z573,Z573⟩,⟨Z1503,(R Z5116 u78 78),Z1503,Z1503⟩,⟨(R u45 Z2312 45),(R (R Z6258 u16 16) u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z7401,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4469 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5269 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z6764 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),Z7592,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z153,Z3521,Z153,Z153⟩,⟨(R u87 Z1082 87),(R Z4777 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1996,(R (R (R Z5671 u27 27) u91 91) u96 96),Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z6982,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z341,Z3759,Z341,Z341⟩,⟨Z1311,(R (R Z4991 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u43 Z2210 43),(R Z5779 u96 96),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2861 u64 64),(R Z7310 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u74 Z607 74),(R Z4084 u96 96),(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5139 u78 78),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨Z2329,Z6342,Z2329,Z2329⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7441,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z920,(R (R Z4493 u27 27) u91 91),Z920,Z920⟩,⟨Z1863,(R (R Z5354 u27 27) u91 91),Z1863,Z1863⟩,⟨(R u49 Z2524 49),Z6785,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 (R u124 Z3301 124) 128),(R Z7700 u30 30),(R u128 (R u124 Z3301 124) 128),(R u128 (R u124 Z3301 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7754,(R u65 Z24 65)⟩,⟨(R u87 Z981 87),(R Z4558 u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1887,(R (R Z5449 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u49 Z2576 49),Z6844,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3616,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u88 Z1133 88),(R (R (R Z4841 u27 27) u72 72) u91 91),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2054,(R (R Z5696 u27 27) u91 91),Z2054,Z2054⟩,⟨Z2764,Z7032,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u74 Z1352 74),Z5056,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u107 Z2236 107),Z5843,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z7351 u16 16),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4184 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5170 u78 78),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6528,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),Z7477,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3439,(R Z7785 u30 30),(R u1 Z45 1)⟩,⟨Z1017,Z4679,Z1017,Z1017⟩,⟨Z1955,(R (R Z5594 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2640,Z6875,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z239 65),Z3660,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z4866 u72 72) u96 96),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2072,Z5720,Z2072,Z2072⟩,⟨Z2785,(R Z7098 u30 30),Z2785,Z2785⟩⟩,⟨⟨(R u43 Z516 43),Z3866,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1477,(R Z5079 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z6074,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2971,(R Z7377 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z775,(R Z4274 u96 96),Z775,Z775⟩,⟨Z1772,(R (R Z5247 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u128 Z2481 128),Z6638,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3191,Z7552,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3493,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z4758 u72 72) u78 78) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1984,(R (R Z5657 u27 27) u91 91),Z1984,Z1984⟩,⟨Z2670,(R Z6937 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3708,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1275 u27 27),(R Z4913 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5764 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2828 87),(R Z7296 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z590 u16 16),(R Z3976 u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1513,(R Z5126 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2316 109),(R Z6272 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),Z7408,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4474 u27 27) u91 91) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),(R Z5273 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R Z6769 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,(R Z7598 u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z161,Z3531,Z161,Z161⟩,⟨Z1101,(R Z4783 u72 72),Z1101,Z1101⟩,⟨Z2020,(R (R Z5676 u27 27) u91 91),Z2020,Z2020⟩,⟨(R u113 Z2718 113),(R Z6992 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3763,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1335,(R (R Z4995 u27 27) u91 91),Z1335,Z1335⟩,⟨(R u43 Z2217 43),(R Z5788 u96 96),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7315 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z616,Z4108,Z616,Z616⟩,⟨Z1572,(R Z5146 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7447,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z927,(R (R Z4497 u27 27) u91 91),Z927,Z927⟩,⟨Z1869,(R (R Z5359 u27 27) u91 91),Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6790,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 (R Z3314 u96 96) 128),Z7706,(R u128 (R Z3314 u96 96) 128),(R u128 (R Z3314 u96 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3322,(R Z7733 u30 30),(R u1 Z4 1)⟩,⟨Z932,(R (R Z4506 u27 27) u91 91),Z932,Z932⟩,⟨Z1876,(R Z5377 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2549 113),Z6802,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z175,Z3581,Z175,Z175⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z4795 u72 72),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2041,(R (R Z5682 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2734,Z6999,Z2734,Z2734⟩⟩,⟨⟨Z360,Z3771,Z360,Z360⟩,⟨(R u74 Z1341 74),(R (R Z5001 u27 27) u91 91),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u43 Z2224 43),Z5794,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u88 Z2873 88),(R (R Z7323 u16 16) u30 30),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4142 u27 27) u78 78) u91 91),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5151 u78 78) u96 96),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2338 45),Z6422,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3105,(R Z7455 u30 30),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3392,(R Z7771 u30 30),(R u65 Z29 65)⟩,⟨Z993,(R Z4582 u96 96),Z993,Z993⟩,⟨(R u45 Z1904 45),Z5486,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),(R Z6852 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3632,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1138,(R (R (R Z4847 u27 27) u72 72) u91 91),Z1138,Z1138⟩,⟨Z2059,(R (R Z5703 u27 27) u91 91),Z2059,Z2059⟩,⟨Z2774,(R Z7058 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u74 Z499 74),Z3828,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1425,(R (R Z5063 u78 78) u96 96),Z1425,Z1425⟩,⟨(R u107 Z2241 107),Z5859,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),(R Z7358 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4208 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5181 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6564,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3163,Z7491,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3456,(R Z7792 u30 30),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1023,Z4716,Z1023,Z1023⟩,⟨Z1965,(R Z5610 u96 96),Z1965,Z1965⟩,⟨Z2651,(R Z6919 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z258,Z3672,Z258,Z258⟩,⟨(R u87 Z1190 87),(R Z4876 u72 72),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,Z5742,Z2081,Z2081⟩,⟨Z2793,(R Z7138 u30 30),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z542 107),Z3876,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,(R (R (R Z5090 u27 27) u78 78) u91 91),Z1494,Z1494⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6136 u30 30),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z2984 124),(R Z7384 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),Z4340,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1779,(R (R Z5252 u27 27) u91 91),Z1779,Z1779⟩,⟨(R u49 Z2493 49),Z6721,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u128 Z3199 128),Z7578,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3501,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1064 u23 23),(R (R Z4764 u72 72) u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1989,(R (R (R Z5663 u27 27) u91 91) u96 96),Z1989,Z1989⟩,⟨Z2681,(R Z6950 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3716,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1301 u91 91),(R (R Z4925 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R Z2177 u10 10),(R Z5770 u96 96),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R u87 Z2833 87),(R Z7301 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z596,(R (R Z4010 u72 72) u96 96),Z596,Z596⟩,⟨Z1518,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1518,Z1518⟩,⟨(R u109 Z2322 109),Z6298,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3037 107),Z7421,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z899,(R (R Z4484 u27 27) u91 91),Z899,Z899⟩,⟨Z1850,Z5281,Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R Z6775 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3246 128),(R Z7603 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R Z7737 u30 30),(R u1 Z9 1)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R Z4511 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1880,Z5435,Z1880,Z1880⟩,⟨(R u113 Z2553 113),Z6812,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z3591,Z182,Z182⟩,⟨(R u88 Z1124 88),(R (R (R Z4826 u27 27) u72 72) u91 91),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2047,(R (R Z5687 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2748,(R Z7004 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3794,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u74 Z1345 74),(R Z5014 u96 96),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u107 Z2228 107),Z5816,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2879 88),(R Z7328 u16 16),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4150 u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u87 Z1618 87),(R (R Z5156 u78 78) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2358 109),Z6438,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 Z3121 45),(R Z7459 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3397,(R Z7776 u30 30),(R u65 Z34 65)⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨(R u109 Z1924 109),(R (R Z5587 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),Z6858,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3639,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1146,(R Z4857 u72 72),Z1146,Z1146⟩,⟨Z2063,(R Z5710 u96 96),Z2063,Z2063⟩,⟨Z2778,(R Z7064 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R (R u74 Z506 74) u78 78),Z3832,(R (R u74 Z506 74) u78 78),(R (R u74 Z506 74) u78 78)⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5067 u78 78),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2247 43),(R Z5994 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2953,(R (R Z7364 u16 16) u30 30),Z2953,Z2953⟩⟩,⟨⟨Z752,Z4224,Z752,Z752⟩,⟨Z1754,(R Z5192 u78 78),Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6580 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7526,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3463,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u88 Z1027 88),(R (R Z4733 u72 72) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1973,Z5639,Z1973,Z1973⟩,⟨(R u124 Z2659 124),(R Z6925 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z267,Z3682,Z267,Z267⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z4884 u72 72),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2096,(R Z5755 u96 96),Z2096,Z2096⟩,⟨(R Z2810 u23 23),(R Z7142 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),Z3880,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1499,(R Z5100 u78 78),Z1499,Z1499⟩,⟨(R u45 Z2309 45),(R Z6242 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2988 124),(R Z7393 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4422 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,(R (R Z5257 u27 27) u91 91),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R Z6732 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3204,(R Z7588 u30 30),Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z141,Z3510,Z141,Z141⟩,⟨(R u87 Z1070 87),(R Z4773 u72 72),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1993,(R (R (R Z5667 u27 27) u91 91) u96 96),Z1993,Z1993⟩,⟨(R u49 Z2693 49),(R Z6962 u30 30),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3741,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1306 u91 91),(R Z4942 u96 96),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u74 Z2200 74),(R Z5775 u96 96),(R u74 Z2200 74),(R u74 Z2200 74)⟩,⟨Z2843,(R Z7305 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R u74 Z604 74),(R (R Z4075 u27 27) u91 91),(R u74 Z604 74),(R u74 Z604 74)⟩,⟨Z1563,(R (R (R Z5136 u27 27) u78 78) u91 91),Z1563,Z1563⟩,⟨(R u109 Z2326 109),Z6312,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7438,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z906,(R (R Z4490 u27 27) u91 91),Z906,Z906⟩,⟨Z1859,(R (R Z5340 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u113 Z2521 113),Z6782,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 (R u124 Z3295 124) 128),Z7689,(R u128 (R u124 Z3295 124) 128),(R u128 (R u124 Z3295 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7746,(R u65 Z21 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4540,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1884,(R (R Z5446 u27 27) u91 91),Z1884,Z1884⟩,⟨(R u113 Z2557 113),(R Z6839 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3613,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1129,(R (R (R Z4838 u27 27) u72 72) u91 91),Z1129,Z1129⟩,⟨Z2051,(R (R Z5692 u27 27) u91 91),Z2051,Z2051⟩,⟨Z2757,Z7022,Z2757,Z2757⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3810,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1349 74),(R Z5020 u96 96),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u107 Z2233 107),Z5833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z2883 128),(R Z7347 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),(R Z4166 u78 78),(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5166 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),(R Z6498 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 Z3141 109),Z7474,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R Z7782 u30 30),(R u1 Z39 1)⟩,⟨(R Z1014 u24 24),Z4648,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1939,(R (R Z5591 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2628,Z6871,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3654,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z4861 u72 72) u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2067,(R Z5715 u96 96),Z2067,Z2067⟩,⟨Z2782,Z7076,Z2782,Z2782⟩⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z3854,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨(R u124 Z1459 124),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2270 107),Z6050,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2966,(R (R Z7368 u16 16) u30 30),Z2966,Z2966⟩⟩,⟨⟨Z772,Z4248,Z772,Z772⟩,⟨Z1769,(R (R Z5210 u27 27) u91 91),Z1769,Z1769⟩,⟨(R u128 Z2477 128),(R Z6590 u30 30),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨(R u128 Z3186 128),(R Z7534 u30 30),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1031,(R (R Z4753 u72 72) u78 78),Z1031,Z1031⟩,⟨Z1981,(R (R Z5654 u27 27) u91 91),Z1981,Z1981⟩,⟨(R u124 Z2665 124),(R Z6930 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z272,Z3690,Z272,Z272⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z4903 u72 72),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R Z2101 u72 72),(R Z5760 u96 96),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2822 87),Z7160,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z586 u10 10) u16 16),Z3885,(R (R Z586 u10 10) u16 16),(R (R Z586 u10 10) u16 16)⟩,⟨Z1505,(R (R Z5117 u78 78) u96 96),Z1505,Z1505⟩,⟨(R u109 Z2313 109),(R (R Z6260 u16 16) u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2997,(R Z7402 u30 30),Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4470 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5270 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z6765 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3234 u64 64),Z7593,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3522,Z158,Z158⟩,⟨(R u87 Z1083 87),(R Z4779 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2006,(R (R Z5672 u27 27) u91 91),Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z6983 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3760,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1316,(R (R (R Z4992 u27 27) u91 91) u96 96),Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R Z5781 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7311 u16 16) u30 30),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z608,Z4092,Z608,Z608⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5140 u78 78),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2330 45),Z6344,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7442,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z921,(R (R Z4494 u27 27) u91 91),Z921,Z921⟩,⟨Z1864,(R (R Z5355 u27 27) u91 91),Z1864,Z1864⟩,⟨(R u49 Z2525 49),Z6786,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7701 u30 30),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7755,(R u65 Z25 65)⟩,⟨(R Z986 u91 91),(R Z4560 u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1888,(R (R Z5450 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u49 Z2579 49),(R Z6848 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3617,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1134 88),(R (R (R Z4842 u27 27) u72 72) u91 91),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2055,(R (R Z5697 u27 27) u91 91),Z2055,Z2055⟩,⟨Z2768,(R Z7053 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z449 65),Z3823,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u74 Z1353 74),(R Z5057 u78 78),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u107 Z2237 107),Z5846,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2893,(R (R Z7353 u16 16) u30 30),Z2893,Z2893⟩⟩,⟨⟨(R (R Z696 u10 10) u30 30),(R Z4188 u78 78),(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨Z1678,(R Z5171 u78 78),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6534 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3150 109),Z7479,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R Z7787 u30 30),(R u65 Z62 65)⟩,⟨Z1018,Z4680,Z1018,Z1018⟩,⟨Z1956,(R (R Z5596 u27 27) u91 91),Z1956,Z1956⟩,⟨Z2641,(R Z6892 u30 30),Z2641,Z2641⟩⟩,⟨⟨Z244,Z3665,Z244,Z244⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z4867 u72 72) u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2076,Z5721,Z2076,Z2076⟩,⟨Z2786,(R Z7119 u30 30),Z2786,Z2786⟩⟩,⟨⟨(R u43 Z519 43),Z3868,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1489 u30 30),(R Z5081 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6078,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2973 124),(R Z7378 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z776,(R (R Z4321 u27 27) u91 91),Z776,Z776⟩,⟨Z1773,(R (R (R Z5248 u27 27) u91 91) u96 96),Z1773,Z1773⟩,⟨Z2483,Z6654,Z2483,Z2483⟩,⟨Z3193,Z7553,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3495,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R (R Z4759 u72 72) u78 78),Z1035,Z1035⟩,⟨Z1985,(R (R Z5658 u27 27) u91 91),Z1985,Z1985⟩,⟨(R u124 Z2671 124),Z6939,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3710,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1276 u27 27),(R Z4914 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5766 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2829 87),(R Z7297 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z591 u10 10) u16 16),(R (R (R Z4001 u27 27) u72 72) u91 91),(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨Z1514,(R (R (R Z5127 u27 27) u78 78) u91 91),Z1514,Z1514⟩,⟨(R u109 Z2317 109),(R Z6274 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3021 u27 27) u60 60),Z7412,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z883,(R (R (R Z4476 u27 27) u91 91) u96 96),Z883,Z883⟩,⟨Z1833,(R Z5275 u96 96),Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3238 128),(R Z7599 u30 30),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨Z162,Z3553,Z162,Z162⟩,⟨Z1102,(R (R (R Z4787 u27 27) u72 72) u91 91),Z1102,Z1102⟩,⟨Z2021,(R (R Z5678 u27 27) u91 91),Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z6994,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3764,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u74 Z1336 74),(R (R Z4996 u27 27) u91 91),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u43 Z2218 43),Z5789,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2867,(R Z7316 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z618,Z4116,Z618,Z618⟩,⟨Z1575,(R Z5147 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2334 45),Z6406,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7448,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z928,(R (R Z4498 u27 27) u91 91),Z928,Z928⟩,⟨Z1870,(R (R Z5361 u27 27) u91 91),Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6796,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,Z7716,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R Z7734 u30 30),(R u1 Z5 1)⟩,⟨Z933,(R (R Z4508 u27 27) u91 91),Z933,Z933⟩,⟨Z1877,(R Z5380 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z6803,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,Z3582,Z176,Z176⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R (R Z4801 u27 27) u72 72) u91 91),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2043,(R (R Z5683 u27 27) u91 91),Z2043,Z2043⟩,⟨Z2736,(R Z7001 u30 30),Z2736,Z2736⟩⟩,⟨⟨Z366,Z3773,Z366,Z366⟩,⟨Z1342,(R Z5002 u96 96),Z1342,Z1342⟩,⟨(R u43 Z2225 43),Z5797,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u128 (R u88 Z2875 88) 128),(R Z7325 u16 16),(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4143 u27 27) u78 78) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),(R (R Z5152 u78 78) u96 96),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2339 45),Z6426,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u45 Z3108 45),(R Z7456 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3393,(R Z7772 u30 30),(R u65 Z30 65)⟩,⟨Z997,(R Z4586 u96 96),Z997,Z997⟩,⟨(R u45 Z1905 45),Z5492,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),(R Z6853 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3633,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1139,(R (R (R Z4848 u27 27) u72 72) u91 91),Z1139,Z1139⟩,⟨Z2060,(R (R Z5704 u27 27) u91 91),Z2060,Z2060⟩,⟨Z2775,(R (R Z7059 u16 16) u30 30),Z2775,Z2775⟩⟩,⟨⟨(R u74 Z500 74),Z3829,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1427,(R Z5064 u78 78),Z1427,Z1427⟩,⟨(R u43 Z2243 43),Z5868,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2942,(R Z7360 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z748 u16 16),Z4212,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5182 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2435,(R Z6570 u30 30),Z2435,Z2435⟩,⟨(R Z3179 u64 64),(R Z7492 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,Z7806,(R u65 Z67 65)⟩,⟨Z1024,Z4718,Z1024,Z1024⟩,⟨Z1967,(R Z5613 u96 96),Z1967,Z1967⟩,⟨(R Z2652 u60 60),(R Z6921 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z261,Z3675,Z261,Z261⟩,⟨(R u87 Z1193 87),(R Z4878 u72 72),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2086,Z5743,Z2086,Z2086⟩,⟨Z2795,(R Z7139 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z545 107),Z3877,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1496,(R Z5094 u78 78),Z1496,Z1496⟩,⟨(R u45 Z2299 45),(R Z6234 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z2985 124),(R Z7386 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),Z4346,(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1780,(R (R Z5253 u27 27) u91 91),Z1780,Z1780⟩,⟨(R u49 Z2495 49),(R Z6722 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3200 128),(R Z7579 u30 30),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3503,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1065 u23 23),(R (R Z4766 u72 72) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1990,(R (R (R Z5664 u27 27) u91 91) u96 96),Z1990,Z1990⟩,⟨(R u49 Z2682 49),Z6953,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨(R Z1302 u91 91),(R Z4927 u96 96),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R Z2178 u10 10),(R Z5772 u96 96),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2834,(R Z7302 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z599,(R Z4052 u78 78),Z599,Z599⟩,⟨Z1550,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1550,Z1550⟩,⟨(R u109 Z2323 109),Z6306,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),Z7434,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z901,(R (R Z4486 u27 27) u91 91),Z901,Z901⟩,⟨Z1853,Z5293,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R Z6776 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,Z7619,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3351,(R Z7738 u30 30),(R u1 Z18 1)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4512 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1881,(R (R Z5443 u27 27) u91 91),Z1881,Z1881⟩,⟨(R u113 Z2554 113),(R Z6830 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z183,Z3606,Z183,Z183⟩,⟨(R u88 Z1125 88),(R Z4827 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2048,(R (R Z5688 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2749,(R Z7005 u30 30),Z2749,Z2749⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3795,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1346,(R Z5015 u96 96),Z1346,Z1346⟩,⟨(R u107 Z2229 107),Z5818,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z2880 128),(R Z7330 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4158 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5157 u78 78),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,⟨(R u109 Z2360 109),Z6442,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3134 109),Z7462,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z35,Z3399,(R Z7777 u30 30),Z35⟩,⟨Z1004,Z4624,Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R (R (R Z5588 u27 27) u91 91) u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2616 113),Z6863,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3641,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4858 u72 72),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2064,(R Z5711 u96 96),Z2064,Z2064⟩,⟨Z2779,(R Z7066 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R (R u74 Z507 74) u78 78),Z3842,(R (R u74 Z507 74) u78 78),(R (R u74 Z507 74) u78 78)⟩,⟨Z1453,(R Z5068 u78 78),Z1453,Z1453⟩,⟨(R u43 Z2249 43),(R Z5996 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2956,(R (R Z7365 u16 16) u30 30),Z2956,Z2956⟩⟩,⟨⟨Z753,Z4232,Z753,Z753⟩,⟨Z1755,(R (R Z5196 u27 27) u91 91),Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6582 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3183 u30 30),Z7527,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1028 88),(R (R (R Z4739 u27 27) u72 72) u91 91),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1975,Z5645,Z1975,Z1975⟩,⟨(R u124 Z2662 124),(R Z6926 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z268,Z3683,Z268,Z268⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z4885 u72 72),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R Z2098 u72 72),(R Z5756 u96 96),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2817 87),(R Z7143 u30 30),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z559 u91 91),Z3881,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1500,(R Z5101 u78 78),Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R Z6244 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2989,Z7398,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4423 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5258 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z6739 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,Z7590,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z146,Z3517,Z146,Z146⟩,⟨(R u87 Z1071 87),(R (R Z4774 u72 72) u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1994,(R (R (R Z5668 u27 27) u91 91) u96 96),Z1994,Z1994⟩,⟨(R u49 Z2694 49),Z6965,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z326 u23 23),Z3756,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1307,(R (R Z4954 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u74 Z2201 74),(R Z5777 u96 96),(R u74 Z2201 74),(R u74 Z2201 74)⟩,⟨Z2846,(R Z7307 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4076 u27 27) u91 91),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2327 109),(R Z6314 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7439,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z907,(R (R Z4491 u27 27) u91 91),Z907,Z907⟩,⟨Z1860,(R (R Z5352 u27 27) u91 91),Z1860,Z1860⟩,⟨Z2522,Z6783,Z2522,Z2522⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7697 u30 30),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7748,(R u65 Z22 65)⟩,⟨(R u87 Z968 87),Z4548,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1885,(R (R Z5447 u27 27) u91 91),Z1885,Z1885⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3614,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1130,(R (R (R (R Z4839 u27 27) u72 72) u91 91) u96 96),Z1130,Z1130⟩,⟨Z2052,(R (R Z5693 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2759,Z7023,Z2759,Z2759⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3816,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1350 74),Z5028,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u107 Z2234 107),Z5837,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u128 (R u88 Z2884 88) 128),(R Z7348 u16 16),(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),(R Z4168 u78 78),(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5167 u78 78),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6518,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3143 109),Z7475,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3436,(R Z7783 u30 30),(R u1 Z41 1)⟩,⟨(R Z1015 u24 24),Z4676,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1943,(R (R Z5592 u27 27) u91 91),Z1943,Z1943⟩,⟨Z2634,Z6872,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4863 u72 72) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2068,(R Z5716 u96 96),Z2068,Z2068⟩,⟨Z2783,(R Z7086 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R (R u74 Z511 74) u78 78),Z3855,(R (R u74 Z511 74) u78 78),(R (R u74 Z511 74) u78 78)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z5077 u78 78),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6066 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z2968 u60 60),(R Z7371 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z773,Z4252,Z773,Z773⟩,⟨Z1770,(R (R Z5235 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u128 Z2478 128),(R Z6594 u30 30),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨(R u128 Z3188 128),(R Z7535 u30 30),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1032 88),(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1982,(R (R Z5655 u27 27) u91 91),Z1982,Z1982⟩,⟨(R u124 Z2668 124),Z6935,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z283,Z3691,Z283,Z283⟩,⟨Z1254,(R Z4904 u78 78),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5761 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2823 87),(R Z7293 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z587 u10 10) u16 16),Z3886,(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,⟨Z1509,(R Z5119 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2314 109),(R Z6264 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z7405,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4471 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5271 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R Z6766 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3235 u64 64),Z7595,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z159,Z3524,Z159,Z159⟩,⟨Z1093,(R Z4780 u72 72),Z1093,Z1093⟩,⟨Z2017,(R (R Z5673 u27 27) u91 91),Z2017,Z2017⟩,⟨(R u113 Z2713 113),Z6988,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3761,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1322,(R (R Z4993 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u43 Z2213 43),(R Z5784 u96 96),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7313 u16 16),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z609,Z4100,Z609,Z609⟩,⟨(R Z1570 u78 78),(R Z5141 u78 78),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u45 Z2331 45),Z6350,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3092 124),(R Z7444 u30 30),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z922,(R (R Z4495 u27 27) u91 91),Z922,Z922⟩,⟨Z1866,(R (R Z5357 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6787,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 Z3304 128),(R Z7702 u30 30),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z7759,(R u65 Z26 65)⟩,⟨Z989,(R Z4562 u96 96),Z989,Z989⟩,⟨Z1889,(R (R Z5452 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u49 Z2586 49),(R Z6849 u30 30),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z194,Z3618,Z194,Z194⟩,⟨(R u88 Z1135 88),(R (R (R Z4843 u27 27) u72 72) u91 91),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2056,(R (R Z5698 u27 27) u91 91),Z2056,Z2056⟩,⟨Z2769,(R Z7054 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u74 Z488 74),Z3825,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1355,(R Z5060 u78 78),Z1355,Z1355⟩,⟨(R u107 Z2238 107),Z5852,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),(R Z7354 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R Z4205 u27 27) u91 91),(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5173 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6546,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3151 109),Z7480,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3452,(R Z7788 u30 30),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 Z1020 88),Z4692,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1959,(R (R Z5597 u27 27) u91 91),Z1959,Z1959⟩,⟨Z2647,Z6898,Z2647,Z2647⟩⟩,⟨⟨Z247,Z3668,Z247,Z247⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4868 u72 72),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2077,Z5731,Z2077,Z2077⟩,⟨Z2787,Z7126,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z521 43),Z3873,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1490 u30 30),(R Z5082 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2275 107),Z6086,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u124 Z2975 124),(R Z7379 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z810,(R (R Z4322 u27 27) u91 91),Z810,Z810⟩,⟨Z1774,(R (R Z5249 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6658,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3195 128),Z7554,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3496,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R (R Z4760 u72 72) u78 78),Z1039,Z1039⟩,⟨Z1986,(R (R Z5659 u27 27) u91 91),Z1986,Z1986⟩,⟨(R u124 Z2672 124),Z6940,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z296 u72 72),Z3712,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1278 u27 27),(R Z4916 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5767 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2830,(R (R Z7298 u16 16) u30 30),Z2830,Z2830⟩⟩,⟨⟨(R u74 Z592 74),(R (R (R Z4002 u27 27) u72 72) u91 91),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1515,(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),Z1515,Z1515⟩,⟨(R u109 Z2319 109),(R Z6278 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7413,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z894,(R (R Z4478 u27 27) u91 91),Z894,Z894⟩,⟨Z1837,(R Z5276 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R Z6772 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3239 128),(R Z7600 u30 30),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z163,Z3555,Z163,Z163⟩,⟨Z1105,(R (R Z4789 u72 72) u96 96),Z1105,Z1105⟩,⟨Z2022,(R (R Z5679 u27 27) u91 91),Z2022,Z2022⟩,⟨(R u113 Z2725 113),Z6995,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3765,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1337,(R (R Z4997 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u43 Z2221 43),Z5790,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2869,(R Z7318 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z622 45),Z4120,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1576,(R (R Z5148 u78 78) u96 96),Z1576,Z1576⟩,⟨(R u45 Z2335 45),Z6410,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7449,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z929,(R (R Z4499 u27 27) u91 91),Z929,Z929⟩,⟨Z1873,(R (R Z5362 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z6797 u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,Z7721,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7735 u30 30),(R u1 Z7 1)⟩,⟨Z934,(R (R Z4509 u27 27) u91 91),Z934,Z934⟩,⟨Z1878,Z5417,Z1878,Z1878⟩,⟨(R u113 Z2551 113),Z6808,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z177,Z3585,Z177,Z177⟩,⟨(R u88 Z1122 88),(R Z4811 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2044,(R (R Z5685 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2743,(R Z7002 u30 30),Z2743,Z2743⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3774,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u74 Z1343 74),Z5008,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u107 Z2226 107),Z5807,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u88 Z2876 88),(R Z7326 u16 16),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u87 Z1613 87),(R (R Z5153 u78 78) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z6430,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3113 45),(R Z7457 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3394,(R Z7773 u30 30),(R u65 Z31 65)⟩,⟨Z998,Z4592,Z998,Z998⟩,⟨Z1913,Z5502,Z1913,Z1913⟩,⟨(R u113 Z2605 113),(R Z6854 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3635,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1140,(R (R Z4849 u72 72) u96 96),Z1140,Z1140⟩,⟨Z2061,(R (R Z5707 u27 27) u91 91),Z2061,Z2061⟩,⟨Z2776,(R Z7061 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z501 74),Z3830,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1430,(R Z5065 u78 78),Z1430,Z1430⟩,⟨(R u43 Z2244 43),(R Z5966 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,(R (R Z7362 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),(R Z4214 u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1731,(R Z5186 u78 78),Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R Z6574 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7522 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,Z7828,(R u65 Z68 65)⟩,⟨Z1025,Z4730,Z1025,Z1025⟩,⟨Z1970,Z5624,Z1970,Z1970⟩,⟨(R Z2653 u60 60),(R Z6922 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z262,Z3677,Z262,Z262⟩,⟨(R u87 Z1194 87),(R Z4879 u72 72),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2087,(R Z5753 u96 96),Z2087,Z2087⟩,⟨Z2801,(R Z7140 u30 30),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z547 107),Z3878,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1497,(R Z5095 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2300 45),(R Z6236 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z2986 124),(R Z7388 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),Z4356,(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1781,(R (R Z5254 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2496 49),Z6724,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3202,Z7584,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1067,(R (R Z4767 u72 72) u78 78),Z1067,Z1067⟩,⟨Z1991,(R (R (R Z5665 u27 27) u91 91) u96 96),Z1991,Z1991⟩,⟨(R u49 Z2687 49),Z6960,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨(R Z1304 u91 91),Z4930,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u74 Z2196 74),(R Z5773 u96 96),(R u74 Z2196 74),(R u74 Z2196 74)⟩,⟨Z2840,(R Z7303 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4073 u27 27) u91 91),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1552,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1552,Z1552⟩,⟨(R u109 Z2324 109),Z6308,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7435 u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z904,(R (R Z4488 u27 27) u91 91),Z904,Z904⟩,⟨Z1856,Z5299,Z1856,Z1856⟩,⟨(R u113 Z2519 113),(R Z6777 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7628,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R Z7739 u30 30),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R Z4514 u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1882,(R (R (R Z5444 u27 27) u91 91) u96 96),Z1882,Z1882⟩,⟨(R u113 Z2555 113),Z6833,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,Z3609,Z187,Z187⟩,⟨Z1126,(R (R Z4828 u72 72) u96 96),Z1126,Z1126⟩,⟨Z2049,(R (R Z5689 u27 27) u91 91),Z2049,Z2049⟩,⟨Z2750,(R Z7006 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3799,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u74 Z1347 74),(R Z5016 u96 96),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u107 Z2230 107),Z5819,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 (R u88 Z2881 88) 128),(R Z7343 u16 16),(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4160 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5163 u78 78),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u109 Z2361 109),Z6494,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3137 109),Z7463,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R Z7778 u30 30),(R u1 Z36 1)⟩,⟨Z1005,Z4636,Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R Z5589 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),Z6869,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3652,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4859 u72 72) u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2065,(R Z5712 u96 96),Z2065,Z2065⟩,⟨Z2780,Z7071,Z2780,Z2780⟩⟩,⟨⟨(R (R u74 Z508 74) u78 78),Z3843,(R (R u74 Z508 74) u78 78),(R (R u74 Z508 74) u78 78)⟩,⟨(R u124 Z1454 124),(R Z5071 u78 78),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u43 Z2251 43),Z6006,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2963,(R (R Z7366 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨Z755,Z4240,Z755,Z755⟩,⟨Z1756,(R Z5198 u96 96),Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6586 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7532 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z88,Z88⟩,⟨Z1029,(R (R Z4751 u72 72) u78 78),Z1029,Z1029⟩,⟨Z1976,Z5652,Z1976,Z1976⟩,⟨(R u124 Z2663 124),(R Z6927 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z269,Z3684,Z269,Z269⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z4894 u72 72),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R Z2099 u72 72),(R Z5757 u96 96),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2819,Z7158,Z2819,Z2819⟩⟩,⟨⟨Z565,Z3882,Z565,Z565⟩,⟨Z1501,(R (R (R Z5115 u27 27) u78 78) u91 91),Z1501,Z1501⟩,⟨(R u45 Z2311 45),(R Z6256 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2990,Z7400,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4430 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5267,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z7591,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z152,Z3519,Z152,Z152⟩,⟨Z1077,(R Z4775 u72 72),Z1077,Z1077⟩,⟨Z1995,(R (R (R Z5670 u27 27) u91 91) u96 96),Z1995,Z1995⟩,⟨(R u49 Z2700 49),Z6969,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3758,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,(R (R Z4979 u27 27) u91 91),Z1309,Z1309⟩,⟨Z2202,(R Z5778 u96 96),Z2202,Z2202⟩,⟨Z2852,(R Z7309 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u74 Z606 74),(R Z4082 u96 96),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R Z1567 u96 96),(R (R Z5138 u78 78) u96 96),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2328 109),Z6326,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3087 124),Z7440,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z908,(R (R Z4492 u27 27) u91 91),Z908,Z908⟩,⟨Z1862,(R (R (R Z5353 u27 27) u91 91) u96 96),Z1862,Z1862⟩,⟨(R u49 Z2523 49),(R Z6784 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3298 128),(R Z7698 u30 30),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7750,(R u65 Z23 65)⟩,⟨(R u87 Z969 87),(R Z4554 u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1886,(R (R Z5448 u27 27) u91 91),Z1886,Z1886⟩,⟨Z2574,Z6843,Z2574,Z2574⟩⟩,⟨⟨Z191,Z3615,Z191,Z191⟩,⟨(R u88 Z1132 88),(R (R (R Z4840 u27 27) u72 72) u91 91),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2053,(R (R Z5694 u27 27) u91 91),Z2053,Z2053⟩,⟨Z2763,Z7024,Z2763,Z2763⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3817,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1351,Z5050,Z1351,Z1351⟩,⟨(R u107 Z2235 107),Z5839,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u88 Z2885 88),(R Z7349 u16 16),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R Z4172 u78 78),(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5168 u78 78),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6526,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),Z7476,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R Z7784 u30 30),(R u1 Z42 1)⟩,⟨(R u88 Z1016 88),Z4677,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1953,(R (R Z5593 u27 27) u91 91),Z1953,Z1953⟩,⟨Z2635,Z6874,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z237 65),Z3658,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4864 u72 72) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2069,Z5718,Z2069,Z2069⟩,⟨Z2784,Z7089,Z2784,Z2784⟩⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1466,(R (R Z5078 u78 78) u96 96),Z1466,Z1466⟩,⟨(R u107 Z2272 107),(R Z6068 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z2970 u60 60),(R Z7373 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z774,(R (R Z4268 u27 27) u91 91),Z774,Z774⟩,⟨Z1771,Z5236,Z1771,Z1771⟩,⟨(R u128 Z2480 128),Z6630,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3189,(R Z7536 u30 30),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3491,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1033 88),(R (R Z4757 u72 72) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1983,(R (R Z5656 u27 27) u91 91),Z1983,Z1983⟩,⟨(R u124 Z2669 124),Z6936,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z292,Z3707,Z292,Z292⟩,⟨Z1273,(R (R (R Z4909 u27 27) u78 78) u91 91),Z1273,Z1273⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5763 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2827,(R Z7294 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z3926 u27 27) u91 91),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨Z1510,(R Z5125 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R Z6270 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3011 43),Z7406,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4472 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5272 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R Z6768 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3236 u64 64),(R Z7597 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3525,Z160,Z160⟩,⟨Z1095,(R Z4782 u72 72),Z1095,Z1095⟩,⟨Z2018,(R (R Z5675 u27 27) u91 91),Z2018,Z2018⟩,⟨(R u113 Z2714 113),Z6990,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z344,Z3762,Z344,Z344⟩,⟨Z1334,(R (R Z4994 u27 27) u91 91),Z1334,Z1334⟩,⟨(R u43 Z2214 43),(R Z5785 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7314 u16 16),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z611,Z4104,Z611,Z611⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5142 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u45 Z2332 45),(R Z6366 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3093 124),Z7445,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z926,(R (R Z4496 u27 27) u91 91),Z926,Z926⟩,⟨Z1867,(R (R Z5358 u27 27) u91 91),Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z6788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 (R u124 Z3307 124) 128),(R Z7703 u30 30),(R u128 (R u124 Z3307 124) 128),(R u128 (R u124 Z3307 124) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3388,(R Z7769 u30 30),(R u65 Z27 65)⟩,⟨Z991,(R Z4566 u96 96),Z991,Z991⟩,⟨Z1890,(R (R Z5453 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u49 Z2588 49),(R Z6850 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1136 88),(R (R (R Z4844 u27 27) u72 72) u91 91),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2057,(R (R Z5700 u27 27) u91 91),Z2057,Z2057⟩,⟨Z2770,(R Z7055 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R u74 Z489 74),Z3826,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1413,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1413,Z1413⟩,⟨(R u107 Z2239 107),Z5856,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),(R Z7356 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R Z4206 u27 27) u91 91),Z724,Z724⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5176 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6554,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3153,Z7483,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,(R Z7789 u30 30),(R u65 Z64 65)⟩,⟨(R u88 Z1021 88),Z4704,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1962,Z5601,Z1962,Z1962⟩,⟨(R Z2649 u60 60),(R Z6917 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z249,Z3670,Z249,Z249⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z4871 u72 72),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2078,Z5733,Z2078,Z2078⟩,⟨Z2789,(R Z7128 u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u43 Z525 43),Z3874,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1492,(R Z5083 u78 78),Z1492,Z1492⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6118,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2976 124),(R Z7381 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R Z4323 u27 27) u91 91),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1775,(R (R Z5250 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6694,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3197 128),Z7557,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,(R (R Z4761 u72 72) u78 78),Z1042,Z1042⟩,⟨Z1987,(R (R Z5661 u27 27) u91 91),Z1987,Z1987⟩,⟨(R u124 Z2674 124),Z6944,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3713,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1286,(R Z4919 u78 78),Z1286,Z1286⟩,⟨Z2155,(R Z5768 u96 96),Z2155,Z2155⟩,⟨(R u87 Z2831 87),(R Z7299 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u74 Z593 74),(R (R (R Z4003 u27 27) u72 72) u91 91),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1516,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1516,Z1516⟩,⟨(R u109 Z2320 109),(R Z6280 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7414 u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z895,(R (R Z4480 u27 27) u91 91),Z895,Z895⟩,⟨Z1841,Z5278,Z1841,Z1841⟩,⟨(R u113 Z2515 113),(R Z6773 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3241 128),(R Z7601 u30 30),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨Z164,Z3557,Z164,Z164⟩,⟨Z1114,(R Z4792 u72 72),Z1114,Z1114⟩,⟨Z2032,(R (R Z5680 u27 27) u91 91),Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z6996,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z354,Z3767,Z354,Z354⟩,⟨Z1338,(R (R Z4998 u27 27) u91 91),Z1338,Z1338⟩,⟨(R u43 Z2222 43),Z5791,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u88 Z2870 88),(R Z7321 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4132 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1582,(R (R Z5149 u78 78) u96 96),Z1582,Z1582⟩,⟨(R u45 Z2336 45),(R Z6414 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3098 124),(R Z7453 u30 30),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z930,(R (R Z4500 u27 27) u91 91),Z930,Z930⟩,⟨Z1874,(R Z5373 u96 96),Z1874,Z1874⟩,⟨(R u49 Z2531 49),Z6800,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3319,Z7728,Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38628 ok38628)
